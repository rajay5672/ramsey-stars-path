"""Table of small exact values for Appendix A of the paper.

Reads the earlier SAT computation (DATA_DIR/res_m*.jsonl; m = 5, 6, 7 and a sample with m = 8) and,
for every pair (m, Sigma) in the data with m <= Sigma, prints s, k, T, the parity of m + Sigma, the
number of vectors (and whether that is all vectors with n_i >= 2 or a sample), the computed values of
R grouped by the threshold ell <= T / ell > T, and the published or proved result that gives the
value. It checks that every computed value equals the value given by that result, and finally prints
the rows of the LaTeX table exactly as they appear in the paper.

Results used for the comparison (the computation itself does not use them):
  k = 1, m <= Sigma:                          R = Sigma+m-1        (Wang [W20], (c3) in [ZH])
  2 <= k <= m-2, s+k >= m-2, m+Sigma even:   R = Sigma+m-1        ([ZH, Theorem 1.2(1)] =
                                                                    Theorem 1.1(1) of the paper)
  2 <= k <= m-2, s+k >= m-2, m+Sigma odd:    R = Sigma+m-1 if ell <= T, else Sigma+m-2  (Theorem 1.2)
  2 <= k <= m-2, s+k <  m-2:                 the gap (not determined; none occurs in the data)

Usage: python -X utf8 appendix_table.py DATA_DIR"""
import glob
import json
import os
import sys
from collections import defaultdict
from functools import lru_cache


@lru_cache(None)
def npart(n, mx):
    """Number of partitions of n into parts of size at most mx."""
    if n == 0:
        return 1
    return sum(npart(n - x, x) for x in range(1, min(n, mx) + 1))


def regime(m, S):
    s, k = divmod(S, m - 1)
    if m > S:
        return 'm>Sigma'
    if k == 0:
        return 'k=0'
    if k == 1:
        return 'k=1'
    if s + k < m - 2:
        return 'gap'
    return 'odd' if (m + S) % 2 else 'even'


def predicted(m, S, ell):
    s, k = divmod(S, m - 1)
    T = (s + k + 2 - m) * (m - 1)
    r = regime(m, S)
    if r in ('k=1', 'even'):
        return S + m - 1
    if r == 'odd':
        return S + m - 1 if ell <= T else S + m - 2
    return None


def fmt_ells(ells):
    """ells: sorted list of ell values (all of one parity)."""
    return ','.join(str(x) for x in ells)


def main():
    D = sys.argv[1]
    recs = []
    for f in sorted(glob.glob(os.path.join(D, 'res_m*.jsonl'))):
        recs += [json.loads(line) for line in open(f)]
    print('records read:', len(recs))
    by_pair = defaultdict(list)
    for r in recs:
        by_pair[(r['m'], r['Sigma'])].append(r)
    skipped = sorted(p for p in by_pair if p[0] > p[1])
    print('pairs with m > Sigma (outside the table, R given by [W20]):',
          [(p, len(by_pair[p])) for p in skipped])
    rows = []
    n_vec = n_agree = 0
    for (m, S) in sorted(by_pair):
        if m > S:
            continue
        rs = by_pair[(m, S)]
        s, k = divmod(S, m - 1)
        T = (s + k + 2 - m) * (m - 1)
        reg = regime(m, S)
        total = npart(S, S)
        complete = len({tuple(sorted(r['ns'])) for r in rs}) == total
        by_ell = defaultdict(set)
        for r in rs:
            by_ell[r['ell']].add(r['R'])
        agree = sum(1 for r in rs if r['R'] == predicted(m, S, r['ell']))
        n_vec += len(rs)
        n_agree += agree
        lo = [r for r in rs if r['ell'] <= T]
        hi = [r for r in rs if r['ell'] > T]
        print(f'(m,Sigma)=({m},{S}) s={s} k={k} T={T} m+Sigma={"odd" if (m + S) % 2 else "even"} '
              f'regime={reg} vectors={len(rs)} ({"all" if complete else "sample of"} {total}) '
              f'agree={agree}/{len(rs)}')
        print('   R by ell:', {l: sorted(v) for l, v in sorted(by_ell.items())})
        rows.append(dict(m=m, S=S, s=s, k=k, T=T, reg=reg, n=len(rs), total=total, complete=complete,
                         lo=lo, hi=hi, all=rs))
    print(f'vectors in the table: {n_vec}; computed value equals the value from the cited result: '
          f'{n_agree}/{n_vec}')
    print('regimes in the table:', sorted({r['reg'] for r in rows}))

    # ---------------- LaTeX rows ----------------
    # Columns: m, Sigma, s, k, T (odd rows only), parity of m+Sigma, vectors (count, or count/total for
    # a sample), R for ell <= T with the number of vectors, R for ell > T with the number of vectors,
    # source. For rows where R does not depend on ell the two R columns are merged.
    # Theorem thm:ZH of the paper is [ZH, Theorem 1.2]; its part (1) is the even case.
    src = {'k=1': '\\cite{W20}', 'even': 'Thm.~\\ref{thm:ZH}(1)', 'odd': 'Thm.~\\ref{thm:main}'}
    print('\n----- LaTeX rows (Table tab:small) -----')
    for r in rows:
        m, S = r['m'], r['S']
        par = 'odd' if (m + S) % 2 else 'even'
        nv = str(r['n']) if r['complete'] else f"{r['n']}/{r['total']}"
        if r['reg'] == 'odd':
            cols = []
            for grp in (r['lo'], r['hi']):
                vals = sorted({x['R'] for x in grp})
                cols.append(f"{','.join(map(str, vals))} ({len(grp)})" if grp else '--')
            val = f"{cols[0]} & {cols[1]}"
            Tcol = f"${r['T']}$"
        else:
            vals = sorted({x['R'] for x in r['all']})
            val = f"\\multicolumn{{2}}{{c}}{{{','.join(map(str, vals))}}}"
            Tcol = '--'
        print(f"{m} & {S} & {r['s']} & {r['k']} & {Tcol} & {par} & {nv} & {val} & {src[r['reg']]}\\\\")
    # the ell values that occur among the vectors of each odd row (all ell = Sigma mod 2 up to Sigma?)
    print('\nodd rows: ell values occurring among the vectors (min..max, step 2), complete?')
    for r in rows:
        if r['reg'] != 'odd':
            continue
        ells = sorted({x['ell'] for x in r['all']})
        full = ells == list(range(r['S'] % 2, r['S'] + 1, 2))
        print(f"  ({r['m']},{r['S']}): ell in {ells[0]}..{ells[-1]}, every value of the right parity occurs: {full}")


if __name__ == '__main__':
    main()
