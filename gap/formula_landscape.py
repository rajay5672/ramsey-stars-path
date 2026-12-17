"""Formula landscape: closed form vs the general clique criterion (DP), the distribution of
R-(Sigma+m-2), the characterisation of R = Sigma+m-2, the size of the window, and the unified
criterion in the main range s+k >= m-2 (compared with Theorem 1.1 of main.tex and ZH Thm 1.2(1))."""
import sys, collections
from common import formula, gap_pairs, max_deficiency

def crit_table(m, S):
    return [(j, max_deficiency(S + j, j, m - 1)) for j in range(1, m - 1)]

def crit_R(tab, S, ell):
    J = None
    for j, D in tab:
        if D is not None and ((S + j) % 2 == 0 or D >= ell):
            J = j
    return S + J + 1

M1 = int(sys.argv[1]) if len(sys.argv) > 1 else 40
M2 = int(sys.argv[2]) if len(sys.argv) > 2 else 20
tot = mism = win = char_bad = 0
dist = collections.Counter(); subc = collections.Counter(); zh_eq = 0
for m, S in gap_pairs(M1):
    s, k = divmod(S, m - 1)
    tab = crit_table(m, S)
    for ell in range(S % 2, S + 1, 2):
        tot += 1
        R, info = formula(m, S, ell)
        if R != crit_R(tab, S, ell):
            mism += 1
        dist[R - (S + m - 2)] += 1
        if info['case'] == 'B1' and (S + info['j2']) % 2 == 1 and info['Dstar'] < S and ell > info['E'] * (info['j2'] + 1):
            win += 1
        if info['case'] == 'A':
            sub = 'A (Vizing)'
        elif info['case'] == 'B2':
            sub = 'B2 (R=Sigma+j2; H-R at even N)'
        elif (S + info['j2']) % 2 == 0:
            sub = 'B1, N even (H-R)'
        elif ell <= info['E'] * (info['j2'] + 1):
            sub = 'B1, N odd, ell<=E(j2+1) (Thm 4.3)'
        elif info['Dstar'] >= S:
            sub = 'B1, N odd, D*>=Sigma (H-R, not overfull)'
        else:
            sub = 'B1, N odd, window W (open)'
        subc[sub] += 1
        if R == S + s + k:
            zh_eq += 1
        Dst = info.get('Dstar', 10 ** 9)
        pred = (k == 2) or (2 * s + k >= m - 3 and ((m + S) % 2 == 1 or ell <= Dst))
        if pred != (R == S + m - 2):
            char_bad += 1
print(f'gap triples with m <= {M1}: {tot}; closed form vs criterion mismatches: {mism}')
print('distribution of R-(Sigma+m-2):', dict(sorted(dist.items())))
print('characterisation [R = Sigma+m-2 iff k=2 or (2s+k >= m-3 and (m+Sigma odd or ell <= D*))]: failures', char_bad)
print('window triples:', win)
print('lower-bound method by sub-case:', dict(subc))
print('triples with R = Sigma+s+k (ZH lower bound attained):', zh_eq)
bad = n = 0
for m in range(5, M2 + 1):
    for S in range(m, (m - 1) ** 2 + 3 * (m - 1)):
        s, k = divmod(S, m - 1)
        if not (2 <= k <= m - 2 and s + k >= m - 2):
            continue
        T = (s + k + 2 - m) * (m - 1)
        tab = crit_table(m, S)
        for ell in range(S % 2, S + 1, 2):
            n += 1
            thm = S + m - 1 if ((m + S) % 2 == 0 or ell <= T) else S + m - 2
            if crit_R(tab, S, ell) != thm:
                bad += 1
print(f'main range (5 <= m <= {M2}, m <= Sigma < (m-1)^2+3(m-1), 2<=k<=m-2, s+k>=m-2): {n} triples; '
      f'unified criterion vs Thm 1.1 / ZH(1) mismatches: {bad}')
