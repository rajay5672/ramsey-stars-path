"""Summarise the earlier SAT computation (data/res_m*.jsonl, data/direct_m5.jsonl) and compare it with
Theorem 1.2. Recomputes every number quoted in the first paragraphs of the computational section of
the paper.

The range of Theorem 1.2 is m >= 5, 2 <= k <= m-2, s+k >= m-2, m+Sigma odd (this version of the
paper). The previous version also assumed m <= Sigma and (m-3)^2 <= Sigma+1; the script reports how
many records satisfy those extra conditions as well.

Usage: python -X utf8 sat_data_summary.py DATA_DIR"""
import glob
import json
import os
import sys
from collections import Counter, defaultdict
from functools import lru_cache


def params(ns, m):
    S = sum(n - 1 for n in ns)
    s, k = divmod(S, m - 1)
    ell = sum(1 for n in ns if n % 2 == 0)
    T = (s + k + 2 - m) * (m - 1)
    inrange = (m >= 5 and 2 <= k <= m - 2 and s + k >= m - 2 and (m + S) % 2 == 1)
    return S, s, k, ell, T, inrange


def in_old_range(ns, m):
    """Range of Theorem 1.2 in the previous version of the paper."""
    S, s, k, ell, T, _ = params(ns, m)
    return m >= 5 and 2 <= k <= m - 2 and m <= S and (m - 3) ** 2 <= S + 1 and (m + S) % 2 == 1


@lru_cache(None)
def partitions(nn, mx):
    if nn == 0:
        return [()]
    out = []
    for x in range(min(nn, mx), 0, -1):
        for rest in partitions(nn - x, x):
            out.append((x,) + rest)
    return out


def main():
    D = sys.argv[1]
    files = sorted(glob.glob(os.path.join(D, 'res_m*.jsonl')))
    recs = []
    for f in files:
        rs = [json.loads(line) for line in open(f)]
        ms = sorted({r['m'] for r in rs})
        sig = sorted({r['Sigma'] for r in rs})
        print(f'{os.path.basename(f)}: {len(rs)} records, m in {ms}, Sigma in {sig[0]}..{sig[-1]}')
        recs += rs
    keys = Counter((tuple(sorted(r['ns'])), r['m']) for r in recs)
    dup = sum(c - 1 for c in keys.values() if c > 1)
    print('total records:', len(recs), ' distinct (vector, m):', len(keys), ' duplicates:', dup)
    print('m values:', sorted({r['m'] for r in recs}),
          ' min n_i:', min(min(r['ns']) for r in recs))
    print('records with R undetermined (None):', sum(1 for r in recs if r['R'] is None))
    # consistency of stored parameters
    badp = sum(1 for r in recs if params(r['ns'], r['m'])[:4] != (r['Sigma'], r['s'], r['k'], r['ell']))
    print('records whose stored (Sigma, s, k, ell) disagree with recomputation:', badp)

    # ---- in-range records (Theorem 1.2) ----
    inr = [r for r in recs if params(r['ns'], r['m'])[5]]
    by_pair = defaultdict(list)
    for r in inr:
        by_pair[(r['m'], r['Sigma'])].append(r)
    print('\nrecords in the range of Theorem 1.2 (m>=5, 2<=k<=m-2, s+k>=m-2, m+Sigma odd):', len(inr))
    print('  of these, also in the range of the previous version (m<=Sigma, (m-3)^2<=Sigma+1):',
          sum(1 for r in inr if in_old_range(r['ns'], r['m'])),
          '; records in the previous range but not in the new one:',
          sum(1 for r in recs if in_old_range(r['ns'], r['m']) and not params(r['ns'], r['m'])[5]))
    gap = [r for r in recs if r['m'] >= 5 and 2 <= params(r['ns'], r['m'])[2] <= r['m'] - 2
           and params(r['ns'], r['m'])[1] + params(r['ns'], r['m'])[2] < r['m'] - 2]
    print('  records with 2<=k<=m-2 and s+k<m-2 (the gap, either parity):', len(gap))
    le = gt = agree = disagree = 0
    for (m, S) in sorted(by_pair):
        rs = by_pair[(m, S)]
        _, s, k, _, T, _ = params(rs[0]['ns'], m)
        got = {tuple(sorted(r['ns'], reverse=True)) for r in rs}
        allv = {tuple(sorted((x + 1 for x in p), reverse=True)) for p in partitions(S, S)}
        complete = got == allv
        cle = sum(1 for r in rs if r['ell'] <= T)
        a = sum(1 for r in rs if r['R'] == (S + m - 1 if r['ell'] <= T else S + m - 2))
        print(f'  (m,Sigma)=({m},{S}) s={s} k={k} T={T}: {len(rs)} vectors'
              f' [{"ALL" if complete else "sample of"} {len(allv)} vectors with n_i>=2],'
              f' l<=T: {cle}, l>T: {len(rs) - cle}, R agrees with Theorem 1.2: {a}/{len(rs)}')
        le += cle
        gt += len(rs) - cle
        agree += a
        disagree += len(rs) - a
    full = [p for p in by_pair if len({tuple(sorted(r['ns'])) for r in by_pair[p]}) == len(partitions(p[1], p[1]))]
    print('  pairs covered completely:', sorted(full), ' vectors:', sum(len(by_pair[p]) for p in full))
    print(f'  in range: l<=T {le}, l>T {gt}; agreement with Theorem 1.2: {agree}/{agree + disagree}')
    for r in inr:
        S, s, k, ell, T, _ = params(r['ns'], r['m'])
        f = S + r['m'] - 1 if ell <= T else S + r['m'] - 2
        if r['R'] != f:
            print('  DISAGREE', r['ns'], r['m'], r['R'], f)

    # ---- direct (theory-free) SAT cross-check ----
    dpath = os.path.join(D, 'direct_m5.jsonl')
    dr = [json.loads(line) for line in open(dpath)]
    vecs = defaultdict(dict)
    for x in dr:
        vecs[(tuple(x['ns']), x['m'])][x['expect']] = x
    print('\ndirect_m5.jsonl:', len(dr), 'runs on', len(vecs), 'vectors; m values', sorted({x['m'] for x in dr}),
          '; N range', min(x['N'] for x in dr), '..', max(x['N'] for x in dr))
    print('runs with result == expectation:', sum(1 for x in dr if x['got'] == x['expect']), '/', len(dr),
          '; timeouts:', sum(1 for x in dr if x['got'] == 'TIMEOUT'))
    print('SAT runs whose witness was re-checked ok:',
          sum(1 for x in dr if x['expect'] == 'SAT' and x['verify'].startswith('(True')), '/',
          sum(1 for x in dr if x['expect'] == 'SAT'))
    recR = {(tuple(r['ns']), r['m']): r['R'] for r in recs}
    both = sum(1 for v, d in vecs.items() if set(d) == {'SAT', 'UNSAT'})
    consistent = sum(1 for v, d in vecs.items()
                     if d['UNSAT']['N'] == recR.get(v) and d['SAT']['N'] == recR.get(v) - 1)
    print('vectors with both runs (N=R: UNSAT expected, N=R-1: SAT expected):', both,
          '; N values consistent with the stored R:', consistent)
    m5 = [r for r in recs if r['m'] == 5]
    cov = Counter(r['Sigma'] for r in m5 if (tuple(r['ns']), 5) in vecs)
    tot = Counter(r['Sigma'] for r in m5)
    print('coverage of the m=5 records by Sigma (direct / all):',
          {S: f'{cov[S]}/{tot[S]}' for S in sorted(tot)})
    print('m=5 vectors with Sigma<=9 not in the direct check:',
          [r['ns'] for r in m5 if r['Sigma'] <= 9 and (tuple(r['ns']), 5) not in vecs])
    dinr = [v for v in vecs if params(list(v[0]), v[1])[5]]
    print('direct vectors in the range of Theorem 1.2:', len(dinr), sorted(dinr))
    print('max R among direct vectors:', max(recR[v] for v in vecs))


if __name__ == '__main__':
    main()
