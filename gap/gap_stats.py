"""Summary statistics for NOTES.txt: counts of pairs/triples/vectors, verification status,
window cases, cross-checks, Conjecture W sweep, direct checks."""
import json, glob, os, collections, sys
from common import int_partitions, formula, gap_pairs

here = os.path.dirname(os.path.abspath(__file__))
F = []
for fn in sorted(glob.glob(os.path.join(here, 'finest*.jsonl'))):
    F += [json.loads(l) for l in open(fn)]
T = {}
for r in F:
    key = (r['m'], r['Sigma'], r['ell'])
    if r.get('witness_ok') and r['ub']['ok']:
        T[key] = r
print('finest records:', len(F), ' good triples:', len(T))
bad = [r for r in F if not (r.get('witness_ok') and r['ub']['ok'] and r['R'] == r['R_criterion'])]
print('records not (witness_ok and ub_ok and R==criterion):', [(r['m'], r['Sigma'], r['ell'], r['sat'].get('result')) for r in bad])

ms = sorted(set(k[0] for k in T))
_P = [1] + [0] * 400
for part in range(1, 401):
    for n in range(part, 401):
        _P[n] += _P[n - part]
def p(S):
    return _P[S]   # number of partitions of S = number of vectors n (n_i >= 2) with this Sigma
tot_pairs = tot_trip = tot_vec = 0
for m in ms:
    pairs = [S for (mm, S) in gap_pairs(m, m)]
    full = [S for S in pairs if all((m, S, ell) in T for ell in range(S % 2, S + 1, 2))]
    ntrip = sum(1 for k in T if k[0] == m)
    nvec = sum(p(S) for S in full)
    alltrip = sum(len(range(S % 2, S + 1, 2)) for S in pairs)
    print(f'm={m}: gap pairs {len(pairs)}, complete pairs {len(full)}, triples done {ntrip} of {alltrip}, vectors in complete pairs {nvec}')
    if len(full) == len(pairs):
        tot_pairs += len(pairs); tot_trip += ntrip; tot_vec += nvec
print('fully covered m: pairs', tot_pairs, 'triples', tot_trip, 'vectors', tot_vec)
zh = sum(1 for k, r in T.items() if r['R'] == k[1] + divmod(k[1], k[0] - 1)[0] + divmod(k[1], k[0] - 1)[1])
print('computed triples with R = Sigma+s+k (ZH lower bound attained):', zh)

# cases
cases = collections.Counter()
win = []
for k, r in T.items():
    i = r['info']
    c = r['case']
    if c == 'B1':
        if (r['Sigma'] + i['j2']) % 2 == 0:
            c = 'B1 even N (Hoffman-Rodger)'
        elif i['Dstar'] >= r['Sigma'] and r['ell'] > i['E'] * (i['j2'] + 1):
            c = 'B1 odd N, D*>=Sigma (H-R not overfull)'
        elif r['ell'] <= i['E'] * (i['j2'] + 1):
            c = 'B1 odd N, ell<=E(j2+1) (Thm 4.3 / Prop 4.4)'
        else:
            c = 'B1 odd N, WINDOW (computer)'
            win.append(k)
    cases[c] += 1
print('proof method counts over triples:', dict(cases))
print('window triples verified:', sorted(win))
Rminus = collections.Counter(r['R'] - r['Sigma'] - (r['m'] - 2) for r in T.values())
print('R - (Sigma+m-2) distribution over triples:', dict(sorted(Rminus.items())))
print('max over triples of R-(Sigma+m-2):', max(Rminus))
methods = collections.Counter(r.get('method', 'sat-matchings (v1 encoding)') for r in T.values())
print('witness methods:', dict(methods))
sat_t = sorted(((r['sat'].get('time') or 0), k) for k, r in T.items())
print('slowest witness SAT calls:', sat_t[-5:])
print('total witness SAT time (s):', round(sum(t for t, k in sat_t), 1))

# per-vector results
rv = collections.Counter(); rvv = collections.Counter(); rx = collections.Counter(); rxo = collections.Counter()
allmode = collections.Counter()
seen = set()
for f in sorted(glob.glob(os.path.join(here, 'results*.jsonl'))):
    if os.path.basename(f) == 'results.jsonl':
        continue
    for l in open(f):
        r = json.loads(l)
        key = (r['m'], tuple(r['n']))
        if key in seen:
            continue
        seen.add(key)
        rv[r['m']] += 1; rvv[r['m']] += r['verified']
        assert r['R'] == formula(r['m'], r['Sigma'], r['ell'])[0]
        if 'xcheck' in r:
            rx[r['m']] += 1
            rxo[r['m']] += (r['xcheck']['result'] == 'SAT' and r['xcheck'].get('verified', False))
print('per-vector records by m:', dict(rv), 'verified:', dict(rvv))
print('independent per-vector SAT cross-checks by m:', dict(rx), 'ok:', dict(rxo))
print('total per-vector records:', sum(rv.values()), 'verified:', sum(rvv.values()),
      'xcheck:', sum(rx.values()), 'xcheck ok:', sum(rxo.values()))

# conjecture W sweep
for name in ('conjW_sweep.jsonl', 'conjW_targeted.jsonl'):
    fw = os.path.join(here, name)
    if os.path.exists(fw):
        W = [json.loads(l) for l in open(fw)]
        c = collections.Counter((w['result'], w['ok']) for w in W)
        multi = sum(1 for w in W if w['ok'] and max(q - w['L'] for q in w['parts']) >= 2 and w['D'] < w['Sigma'])
        print(f'Conjecture M {name}:', len(W), 'configs', dict(c), '; confirmed with a part of excess>=2 and D<Sigma:', multi,
              '; max N:', max(sum(w['parts']) for w in W), '; total time (s):', round(sum(w['time'] for w in W)))
