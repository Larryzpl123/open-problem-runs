// Check for Theorem 6 in proofs.md.  g++ -O2 check_stacks.cpp -o check_stacks && ./check_stacks   (a few seconds)
// Lists every union-closed family with at least two members on five points, computes the numbers d(c) and the
// numerator polynomial of T(w), and tests that no coefficient is negative. Integer arithmetic only.
#include <algorithm>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
int S[32], k = 0; bool in[32]; long total = 0, bad = 0;
set<vector<pair<int,int>>> seen;                       // distinct lists (f, sum of d over points of frequency f)
void polynomial(const vector<pair<int,int>>& v) {
    vector<long long> num(max<size_t>(v.size(), 1), 0);
    for (size_t i = 0; i < v.size(); i++) {
        vector<long long> q{v[i].second};
        for (size_t j = 0; j < v.size(); j++) if (j != i) {          // multiply by (f_j + w)
            q.push_back(0);
            for (size_t a = q.size(); a-- > 0;) q[a] = q[a] * v[j].first + (a ? q[a-1] : 0);
        }
        for (size_t a = 0; a < q.size(); a++) num[a] += q[a];
    }
    for (long long x : num) if (x < 0) { bad++; break; }
}
void test() {
    if (k < 2) return;
    total++;
    int f[5] = {0}, V = 0, o[5] = {0,1,2,3,4};
    for (int i = 0; i < k; i++) { V |= S[i]; for (int q = 0; q < 5; q++) f[q] += S[i] >> q & 1; }
    sort(o, o + 5, [&](int a, int b) { return f[a] != f[b] ? f[a] > f[b] : a < b; });
    map<int,int> d;
    for (int i = 0; i < k; i++) {
        if (S[i] != V) for (int q : o) if ((V >> q & 1) && !(S[i] >> q & 1)) { d[f[q]] += f[q]; break; }
        for (int j = 0; j < i; j++) for (int q : o) if ((S[i] ^ S[j]) >> q & 1) { d[f[q]]--; break; }
    }
    vector<pair<int,int>> v;
    for (auto& x : d) if (x.second) v.push_back(x);
    if (seen.insert(v).second) polynomial(v);
}
void go(int s) {        // members are added in decreasing numerical order, so closure is checked when s is added
    if (s < 0) { test(); return; }
    go(s - 1);
    for (int i = 0; i < k; i++) if ((s | S[i]) != s && !in[s | S[i]]) return;
    S[k++] = s; in[s] = true; go(s - 1); k--; in[s] = false;
}
int main() {
    go(31);
    printf("families %ld, different lists %zu, lists with a negative coefficient %ld\n", total, seen.size(), bad);
    return bad != 0;
}
