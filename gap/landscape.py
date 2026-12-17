"""Arithmetic landscape of the gap: for each (m, Sigma, ell) compute, for every j, whether
N = Sigma + j admits a partition into parts in [j, m-1] and the maximal deficiency
D = sum q(q-j) over such partitions.  Prints the 'clique criterion' value J."""
import sys
from functools import lru_cache

def gap_pairs(mmax):
    for m in range(5, mmax + 1):
        for S in range(m, 400):
            s, k = divmod(S, m - 1)
            if 2 <= k <= m - 2 and s + k < m - 2 and s >= 1:
                yield m, S

def maxD(N, lo, hi):
    """max sum q(q-lo) over partitions of N into parts in [lo, hi]; None if none."""
    best = [None] * (N + 1)
    best[0] = 0
    for x in range(1, N + 1):
        b = None
        for q in range(lo, min(hi, x) + 1):
            if best[x - q] is not None:
                v = best[x - q] + q * (q - lo)
                if b is None or v > b:
                    b = v
        best[x] = b
    return best[N]

def clique_ok(m, S, ell, j):
    N = S + j
    D = maxD(N, j, m - 1)
    if D is None:
        return False, None
    if N % 2 == 0:
        return True, D
    return D >= ell, D

def dirac(m, j):
    d = j - 1
    return d >= 2 and 2 * d + 1 >= m

if __name__ == '__main__':
    mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    for m, S in gap_pairs(mmax):
        s, k = divmod(S, m - 1)
        rows = []
        for ell in range(S % 2, S + 1, 2):
            oks = [(j, clique_ok(m, S, ell, j)) for j in range(2, m - 1)]
            J = max([j for j, (ok, D) in oks if ok], default=None)
            mono = all(ok for j, (ok, D) in oks if j <= J)
            ub = dirac(m, J + 1)
            rows.append((ell, J, mono, ub))
        # compress by J
        summ = {}
        for ell, J, mono, ub in rows:
            summ.setdefault((J, mono, ub), []).append(ell)
        print(f"m={m} S={S} s={s} k={k} par={(m+S)%2} ZH-lb=S+{s+k} (m-k)={m-k} :",
              '; '.join(f"J={J} (R=S+{J+1}) mono={mono} diracUB={ub} ell in [{min(v)},{max(v)}]" for (J, mono, ub), v in sorted(summ.items())))
