import sys, json
from collections import defaultdict
recs = [json.loads(l) for f in sys.argv[1:] for l in open(f)]
recs.sort(key=lambda r: (r['m'], r['Sigma'], r['ell'], r['ns']))
bad_conj, bad_cand, pf_unsat, none = [], [], [], []
summary = defaultdict(lambda: defaultdict(set))
for r in recs:
    key = (r['m'], r['Sigma'], r['s'], r['k'])
    summary[key][r['ell']].add(r['R'])
    if r['R'] is None:
        none.append(r)
    if r['conj'] is not None and r['R'] != r['conj']:
        bad_conj.append(r)
    if r['cand'] is not None and r['R'] != r['cand']:
        bad_cand.append(r)
    if r['parity_feasible_but_unsat']:
        pf_unsat.append(r)
print("Table: (m, Sigma, s, k): {ell: R values}  [Sigma+m-1 = conj]")
for key in sorted(summary):
    m, S, s, k = key
    print(key, 'N0=Sigma+m-1=%d' % (S + m - 1), {l: sorted(v) for l, v in sorted(summary[key].items())},
          'bound (s+k-m+2)(m-1)=%d' % ((s + k - m + 2) * (m - 1)), 'm+Sigma', 'odd' if (m + S) % 2 else 'even')
print('cases:', len(recs))
print('R undetermined:', [(r['ns'], r['m']) for r in none])
print('conjecture fails in', len(bad_conj), 'cases')
for r in bad_conj:
    print('   ', r['m'], r['ns'], 'Sigma', r['Sigma'], 'ell', r['ell'], 'R', r['R'], 'conj', r['conj'], 'cand', r['cand'])
print('candidate fails in', len(bad_cand), 'cases')
for r in bad_cand:
    print('   ', r['m'], r['ns'], 'Sigma', r['Sigma'], 'ell', r['ell'], 'R', r['R'], 'cand', r['cand'])
print('parity-feasible structures that were UNSAT:', sum(len(r['parity_feasible_but_unsat']) for r in pf_unsat))
for r in pf_unsat[:20]:
    print('   ', r['m'], r['ns'], r['parity_feasible_but_unsat'])
print('max time', max(r['time'] for r in recs))
