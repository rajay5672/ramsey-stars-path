"""c = 1: compare the paper's formulas (Thm 1.2 / Cor 1.3 / Thm 8.2 plus the quoted
results) with Parsons' theorem.  Paper: R(K_{1,n}, P_m); Parsons: R(P_m, K_{1,n}).
Sigma = n-1, ell = [n even]."""
from collections import Counter
from parsons import parsons
from paperformula import paper_value, in_gap_range, F_value, gap_quantities

M_MAX = 300
N_MAX = 3000
stats = Counter()
mism = []
for m in range(5, M_MAX + 1):
    for n in range(1, N_MAX + 1):
        S = n - 1
        ell = 1 if n % 2 == 0 else 0
        val, src = paper_value(m, S, ell)
        par = parsons(m, n) if n >= 2 else m
        stats[src] += 1
        if src == 'W':
            stats['W-hit'] += 1
        if val != par:
            mism.append((m, n, S, ell, src, val, par))
print("pairs checked:", sum(v for k, v in stats.items() if k != 'W-hit'))
for k, v in sorted(stats.items()):
    print("  %-10s %d" % (k, v))
print("mismatches:", len(mism))
for x in mism[:30]:
    print("  m=%d n=%d Sigma=%d ell=%d src=%s paper=%d parsons=%d" % x)
