"""Validation on known values (data/res_m*.jsonl, earlier independent computation):
 (1) the clique criterion R = S+J+1 reproduces every recorded R with m <= Sigma;
 (2) the finest-decomposition witness pipeline builds a verified good colouring of K_{R-1}
     for every recorded vector in the range 2<=k<=m-2 (checked by data/direct.verify, which does
     an exhaustive longest-path search, and by common.verify_colouring);
 (3) the upper-bound certificate (Dirac + clique reduction + counting) exists at N=R.
"""
import sys, json, glob, time, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'data'))
from common import criterion, choose_partition, finest_decomposition, assemble, verify_colouring, upper_bound_certificate
from direct import verify as dverify

t0 = time.time()
recs = []
for f in sorted(glob.glob(os.path.join(os.path.dirname(__file__), '..', 'data', 'res_*.jsonl'))):
    for line in open(f):
        r = json.loads(line)
        recs.append((os.path.basename(f), r))
print('records:', len(recs))
n_cmp = n_agree = n_wit = n_wit_ok = n_ub = n_ub_ok = 0
cache = {}
for fname, r in recs:
    ns = tuple(r['ns']); m = r['m']; S = sum(n - 1 for n in ns)
    ell = sum(1 for n in ns if n % 2 == 0)
    if r.get('R') is None or S < m:
        continue
    key = (m, S, ell)
    if key not in cache:
        cache[key] = criterion(m, S, ell)
    R, J = cache[key]
    n_cmp += 1
    if R == r['R']:
        n_agree += 1
    else:
        print('DISAGREE', fname, ns, m, 'recorded', r['R'], 'criterion', R)
    s, k = divmod(S, m - 1)
    if 2 <= k <= m - 2:
        N = R - 1
        P = choose_partition(m, S, N)
        Ms, pieces, st = finest_decomposition(P, S, ell)
        n_wit += 1
        if Ms is not None:
            col = assemble(ns, P, Ms, pieces)
            c = len(ns)
            ok1 = verify_colouring(ns, m, N, col)[0]
            ok2 = dverify(list(ns), m, N, {e: (c if x == 0 else x - 1) for e, x in col.items()})[0]
            if ok1 and ok2:
                n_wit_ok += 1
            else:
                print('WITNESS FAIL', ns, m, N)
        else:
            print('NO WITNESS', ns, m, N, P, st)
        cert = upper_bound_certificate(m, S, ell, R)
        n_ub += 1
        if cert['ok']:
            n_ub_ok += 1
        else:
            print('NO UB CERT', ns, m, R, cert['reason'])
print(f'criterion vs recorded R: {n_agree}/{n_cmp} agree')
print(f'witnesses at R-1 (2<=k<=m-2): {n_wit_ok}/{n_wit} built and verified')
print(f'upper-bound certificates at R (2<=k<=m-2): {n_ub_ok}/{n_ub}')
print(f'time {time.time()-t0:.1f}s')
