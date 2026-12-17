"""Closed-form conjecture for R(K_{1,n_1},...,K_{1,n_c},P_m) in the gap
(m >= 5, s >= 1, 2 <= k <= m-2, s+k < m-2), and the DP 'clique criterion' it summarises.

  j1 = m-1-k,  j2 = floor(Sigma/(s+1)),  J0 = max(j1, j2)
  if j1 >= j2:  R = Sigma + j1 + 1 = Sigma + m - k          (any ell)
  else:         E = Sigma - (s+1) j2 (= Sigma mod (s+1)),  u = m-1-j2,
                D* = j2*E + u^2*floor(E/u) + (E mod u)^2
                R = Sigma + j2 + 1  if Sigma+j2 even or ell <= D*
                R = Sigma + j2      otherwise
"""
from landscape import maxD as _maxD, gap_pairs, dirac
from functools import lru_cache
maxD = lru_cache(maxsize=None)(_maxD)

def params(m, S):
    s, k = divmod(S, m - 1)
    return s, k

def in_gap(m, S):
    s, k = params(m, S)
    return m >= 5 and s >= 1 and 2 <= k <= m - 2 and s + k < m - 2

def formula(m, S, ell):
    s, k = params(m, S)
    j1 = m - 1 - k
    j2 = S // (s + 1)
    if j1 >= j2:
        return S + j1 + 1, dict(case='A', J=j1, j1=j1, j2=j2)
    E = S - (s + 1) * j2
    u = m - 1 - j2
    Dstar = j2 * E + u * u * (E // u) + (E % u) ** 2
    N = S + j2
    if N % 2 == 0 or ell <= Dstar:
        return S + j2 + 1, dict(case='B1', J=j2, j1=j1, j2=j2, E=E, u=u, Dstar=Dstar)
    return S + j2, dict(case='B2', J=j2 - 1, j1=j1, j2=j2, E=E, u=u, Dstar=Dstar)

def dp_criterion(m, S, ell):
    """R = S + J + 1 with J the largest j <= m-2 such that S+j has a clique partition into
    parts in [j, m-1] and (S+j even or maxD >= ell)."""
    J = None
    for j in range(1, m - 1):
        N = S + j
        D = maxD(N, j, m - 1)
        if D is None:
            continue
        if N % 2 == 0 or D >= ell:
            J = j
    return S + J + 1, J

if __name__ == '__main__':
    import sys
    mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    bad = 0; tot = 0; nodirac = 0; nonmono = 0
    for m, S in gap_pairs(mmax):
        for ell in range(S % 2, S + 1, 2):
            tot += 1
            R, info = formula(m, S, ell)
            Rdp, J = dp_criterion(m, S, ell)
            if R != Rdp:
                bad += 1
                if bad < 10: print('MISMATCH', m, S, ell, R, Rdp, info)
            # upper bound provable by Dirac+counting at N=R?  need d=R-1-S >=2 and 2d+1>=m
            d = R - 1 - S
            if not (d >= 2 and 2 * d + 1 >= m):
                nodirac += 1
                print('no Dirac at R', m, S, ell, R, info)
            # criterion monotone below J
            for j in range(1, J + 1):
                N = S + j; D = maxD(N, j, m - 1)
                if D is None or (N % 2 and D < ell):
                    # j fails although J works: only allowed if j is below all partitions (small j)
                    if 2 * (j - 1) + 1 >= m:
                        nonmono += 1
    print(f"pairs*ell checked: {tot}, formula/DP mismatches: {bad}, Dirac failures at R: {nodirac}, nonmonotone: {nonmono}")
