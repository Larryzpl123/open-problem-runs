// A399658 lower-bound conjecture: is the deficit of every vertex at most 3?
// Reformulation (Ferudun's notes): q = 2k+1. U0 = {y in [1,2k] : y is not -2^t mod q}.
// U_j = {y in [j+1, 2k-j] : the whole cycle of (y-j) under doubling mod (q-2j), shifted back by +j, lies in U_{j-1}}.
// a(k) = k(k+1) - sum_j |U_j|; the max deficit is the number of nonempty layers. Conjecture: never 4.
// Build:  clang++ -O3 -mcpu=native -std=c++17 -pthread walk.cpp -o walk
// Test:   ./walk test        Run: ./walk 1 1000000   (k range; prints every k with max deficit >= 3)
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <thread>
#include <vector>
typedef long long ll;
struct Res { ll a; int layers; ll sizes[8]; };
static Res solve(ll k, std::vector<uint8_t> &L, std::vector<ll> &cur, std::vector<ll> &nxt) {
  Res r{}; ll q = 2 * k + 1; L.assign(2 * k + 2, 1); L[0] = 0;
  ll x = q - 1; do { L[x] = 0; x += x; if (x >= q) x -= q; } while (x != q - 1);
  cur.clear(); for (ll y = 1; y <= 2 * k; y++) if (L[y]) cur.push_back(y);
  ll tot = cur.size(); r.sizes[0] = tot; r.layers = tot ? 1 : 0;
  for (int j = 1; !cur.empty() && j < 8; j++) {
    ll M = q - 2 * j; nxt.clear(); if (M < 3) break;
    for (ll y : cur) {                       // L[y] == j  <=>  y in U_{j-1}, still undecided at this layer
      if (y < j + 1 || y > 2 * k - j || L[y] != j) continue;
      ll s0 = y - j, s = s0; bool ok = true;
      do { if (L[s + j] < j) { ok = false; break; } s += s; if (s >= M) s -= M; } while (s != s0);
      if (!ok) {                              // decided: no vertex of this cycle is in U_j
        s = s0; do { if (L[s + j] == j) L[s + j] = 200; s += s; if (s >= M) s -= M; } while (s != s0);
        continue; }
      s = s0; do { L[s + j] = 100; nxt.push_back(s + j); s += s; if (s >= M) s -= M; } while (s != s0);
    }
    for (ll y : cur) if (L[y] == 200 || L[y] == j) L[y] = j;   // not promoted
    for (ll y : nxt) L[y] = j + 1;
    tot += nxt.size(); r.sizes[j] = nxt.size(); if (!nxt.empty()) r.layers = j + 1; std::swap(cur, nxt);
  }
  r.a = k * (k + 1) - tot; return r;
}
static int test() {   // compare with direct simulation of the walk
  const ll N = 3000; std::vector<int> cnt(2 * N + 20, 0); ll x = 0, t = 0, ret = 0; std::vector<ll> A(N + 1);
  while (ret < N) { int j = ++cnt[x + N + 5]; x = x > 0 ? x - j : x + j; t++; if (!x) A[++ret] = t; }
  std::vector<uint8_t> L; std::vector<ll> c, n; int bad = 0;
  for (ll k = 1; k <= N; k++) if (solve(k, L, c, n).a != A[k]) bad++;
  printf("checked a(1..%lld) against direct simulation: %d mismatches\n%s\n", N, bad, bad ? "TEST FAILED" : "ALL TESTS PASSED");
  return bad != 0;
}
int main(int argc, char **argv) {
  if (argc == 2 && !strcmp(argv[1], "test")) return test();
  if (argc < 3) { puts("usage: ./walk test | ./walk K0 K1 [threads]"); return 1; }
  ll K0 = atoll(argv[1]), K1 = atoll(argv[2]); int nt = argc > 3 ? atoi(argv[3]) : (int)std::thread::hardware_concurrency();
  std::atomic<ll> next{K0}; std::mutex mu; ll hist[9] = {0}, done = 0; const ll B = 64;
  auto work = [&] { std::vector<uint8_t> L; std::vector<ll> c, n; ll h[9] = {0};
    for (;;) { ll s = next.fetch_add(B); if (s > K1) break; ll e = s + B - 1 < K1 ? s + B - 1 : K1;
      for (ll k = s; k <= e; k++) { Res r = solve(k, L, c, n); h[r.layers]++;
        if (r.layers >= 3) { std::lock_guard<std::mutex> g(mu); printf("%s k=%lld max deficit %d  layer sizes %lld %lld %lld %lld %lld\n", r.layers >= 4 ? "*** COUNTEREXAMPLE ***" : "   ", k, r.layers, r.sizes[0], r.sizes[1], r.sizes[2], r.sizes[3], r.sizes[4]); fflush(stdout); } }
      std::lock_guard<std::mutex> g(mu); done += e - s + 1; if ((done / B) % 2000 == 0) { fprintf(stderr, "\rup to about k=%lld   ", s); } }
    std::lock_guard<std::mutex> g(mu); for (int i = 0; i < 9; i++) hist[i] += h[i]; };
  std::vector<std::thread> th; for (int i = 0; i < nt; i++) th.emplace_back(work); for (auto &t : th) t.join();
  fprintf(stderr, "\n"); printf("DONE k=%lld..%lld  max deficit histogram:", K0, K1); for (int i = 0; i < 9; i++) if (hist[i]) printf("  %d:%lld", i, hist[i]);
  printf("\n%s\n", hist[4] + hist[5] + hist[6] + hist[7] + hist[8] ? "COUNTEREXAMPLE FOUND: conjecture a(n) >= n^2-5n via deficit<=3 fails, see lines above" : "no vertex with deficit 4 in this range");
}
