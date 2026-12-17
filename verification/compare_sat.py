"""Compare the formula with the earlier SAT data; for each in-range record with m+S odd, also build
the proof's colouring (case A: S+m-2 via matching lemma; case B: S+m-3 via SAT-Hoffman-Rodger, small N)."""
import json, glob, time, sys
from collections import Counter
from e2e import params, build_caseA, build_caseB, check_colouring
import analysis3
D = sys.argv[1]
recs = {}
for f in sorted(glob.glob(D + '/res_m*.jsonl')):
    for line in open(f):
        r = json.loads(line)
        recs[(tuple(sorted(r['ns'])), r['m'])] = r
t0 = time.time()
st = Counter(); bad = []; methods = Counter()
for (ns, m), r in sorted(recs.items()):
    S, s, k, ell, T, inr = params(list(ns), m)
    if not inr:
        continue
    formula = S + m - 1 if ell <= T else S + m - 2
    st['in-range odd records'] += 1
    if r.get('R') is None:
        st['SAT R missing'] += 1
    elif r['R'] == formula:
        st['formula == SAT R'] += 1
    else:
        st['formula != SAT R'] += 1; bad.append((ns, m, r['R'], formula))
    if ell <= T:
        L = m - 2; a = s + k + 2 - m; b = m - k
        if a == 0: methods['a=0'] += 1
        elif L % 2: methods['A4 case1' if a*(L+1) < b*L else 'A4 case2'] += 1
        else: methods['A3 ' + ('greedy' if b*L >= a*(L+1)+2*L else 'case3-A')] += 1
        N, col = build_caseA(list(ns), m); ok, msg = check_colouring(N, col, list(ns), m)
        st['caseA built ok' if ok else 'caseA FAIL'] += 1
        if not ok: bad.append((ns, m, msg))
    elif S + m - 3 <= 24:
        N, col = build_caseB(list(ns), m); ok, msg = check_colouring(N, col, list(ns), m)
        st['caseB built ok' if ok else 'caseB FAIL'] += 1
        if not ok: bad.append((ns, m, msg))
    else:
        st['caseB skipped (N>24)'] += 1
print(dict(st)); print('methods used for matching lemma:', dict(methods))
for x in bad[:20]: print('BAD', x)
print(f'{time.time()-t0:.1f}s')
