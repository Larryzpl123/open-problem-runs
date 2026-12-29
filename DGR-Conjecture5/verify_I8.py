# Checks the I = 8 partition of [1, 80] into 8 Golomb rulers with 10 marks each,
# found by `python3 mirror_sat.py 8 0 kissat404`.
R = [
    [1, 8, 11, 33, 37, 38, 49, 51, 57, 72],
    [9, 24, 30, 32, 43, 44, 48, 70, 73, 80],
    [3, 16, 20, 26, 31, 34, 58, 60, 67, 79],
    [2, 14, 21, 23, 47, 50, 55, 61, 65, 78],
    [4, 10, 12, 36, 41, 52, 53, 56, 66, 75],
    [6, 15, 25, 28, 29, 40, 45, 69, 71, 77],
    [13, 19, 22, 27, 42, 46, 63, 64, 74, 76],
    [5, 7, 17, 18, 35, 39, 54, 59, 62, 68],
]
I, J = 8, 10
N = I * J
assert sorted(p for r in R for p in r) == list(range(1, N + 1)), "not a partition of [1, 80]"
for r in R:
    d = [b - a for i, a in enumerate(r) for b in r[i + 1:]]
    assert len(r) == J and len(d) == len(set(d)), "not a Golomb ruler"
for i in range(I // 2):
    assert sorted(N + 1 - p for p in R[2 * i]) == sorted(R[2 * i + 1]), "mirror pairing fails"
print("I = 8: valid partition into", I, "Golomb rulers with", J, "marks; lengths", [max(r) - min(r) for r in R])
