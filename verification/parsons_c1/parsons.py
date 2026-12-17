"""Parsons' path-star Ramsey numbers, three independent formulations.

Convention (Parsons / Li-Ning):  R(P_n, K_{1,m}),  P_n = path on n vertices,
K_{1,m} = star with m edges.

(1) Parsons' recursion, as restated by Li & Ning (arXiv:1401.3545, Thm 1):
      n,                                     2 <= m <= ceil(n/2)
      2m-1,                                  ceil(n/2)+1 <= m <= n
      max{R(P_{n-1},K_{1,m}), R(P_n,K_{1,m-n+1}) + n-1},   n>=3, m>=n+1
    with R(P_2,K_{1,m}) = m+1.
(2) Li-Ning explicit formula t(n,m) (Thm 2).
(3) Li-Ning Lemma: t(n,m) = min{ t : t not in L[t-m+1, n-1] }, L[a,b] = set of
    sums of integers from [a,b] (0 included).
"""
from functools import lru_cache
from fractions import Fraction
import math, sys

sys.setrecursionlimit(100000)


@lru_cache(maxsize=None)
def parsons(n, m):
    """R(P_n, K_{1,m}) by Parsons' recursion (n>=2, m>=1)."""
    assert n >= 2 and m >= 1
    if m == 1:
        return n            # K_{1,1}=K_2: colour 1 unusable, need K_n
    if n == 2:
        return m + 1
    c = -(-n // 2)
    if 2 <= m <= c:
        return n
    if c + 1 <= m <= n:
        return 2 * m - 1
    # n >= 3, m >= n+1
    return max(parsons(n - 1, m), parsons(n, m - n + 1) + n - 1)


def lining_t(n, m):
    """Li-Ning explicit t(n,m), n,m>=2."""
    alpha = Fraction(m - 1, n - 1)
    beta = math.ceil(alpha)
    gamma = Fraction(beta * beta, beta + 1)
    if alpha <= gamma:
        return (n - 1) * beta + 1
    return (m - 1) // beta + m


def representable(t, lo, hi):
    """Is t a sum of integers each in [lo,hi]?  (0 is the empty sum)"""
    if t == 0:
        return True
    if lo < 1:
        lo = 1
    if lo > hi:
        return False
    # p terms: need p*lo <= t <= p*hi for some p>=1
    pmin = -(-t // hi)
    pmax = t // lo
    return pmin <= pmax


def lining_L(n, m):
    t = 1
    while True:
        if not representable(t, t - m + 1, n - 1):
            return t
        t += 1


if __name__ == "__main__":
    bad = 0
    cnt = 0
    for n in range(2, 151):
        for m in range(2, 401):
            a = parsons(n, m)
            b = lining_t(n, m)
            c = lining_L(n, m)
            cnt += 1
            if not (a == b == c):
                bad += 1
                if bad < 20:
                    print("MISMATCH n=%d m=%d parsons=%d t=%d L=%d" % (n, m, a, b, c))
    print("checked", cnt, "pairs (2<=n<=150 path order, 2<=m<=400 star size); mismatches:", bad)
