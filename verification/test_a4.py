import sys, time
from common import verify_matchings
from analysis4 import construct

cases = []
for L in [1, 3, 5, 7]:
    for b in [1, 3, 5, 7]:
        for a in range(1, 9):
            if (a * (L + 1) + b * L) % 2 == 1:
                cases.append((a, b, L))
# larger ones
extra = [(10, 3, 9), (12, 5, 9), (9, 9, 11), (15, 3, 3), (20, 3, 3), (5, 3, 3), (6, 11, 5), (14, 7, 7),
         (11, 13, 3), (3, 21, 5), (16, 9, 9), (25, 3, 5), (8, 15, 11), (13, 1, 13), (7, 17, 7)]
for c in extra:
    a, b, L = c
    assert L % 2 == 1 and b % 2 == 1
    cases.append(c)
ok = fail = 0
n_c1 = n_c2 = 0
t0 = time.time()
for (a, b, L) in cases:
    n = a * (L + 1)
    which = 1 if n < b * L else 2
    try:
        M = construct(a, b, L)
        good, msg = verify_matchings(a, b, L, M)
    except Exception as ex:
        good, msg = False, f"exception {type(ex).__name__}: {ex}"
    if good:
        ok += 1
        if which == 1:
            n_c1 += 1
        else:
            n_c2 += 1
    else:
        fail += 1
        print("FAIL", (a, b, L), msg)
print(f"analysis4: {ok} ok ({n_c1} via Case 1, {n_c2} via Case 2), {fail} failed, {len(cases)} total, {time.time()-t0:.1f}s")
