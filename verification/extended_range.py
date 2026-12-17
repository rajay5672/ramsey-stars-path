"""Extended-range check for this version of the paper.

Theorem 1.2 now assumes only m >= 5, 2 <= k <= m-2, s+k >= m-2 and m+Sigma odd. The previous version
also assumed m <= Sigma and (m-3)^2 <= Sigma+1. This script checks the pairs (m, Sigma) that are in the
new range but NOT in the old one ("newly covered pairs"), and the arithmetic of the new statements.

Part A (arithmetic, no constructions), for 5 <= m <= 79 and 1 <= Sigma <= 2999:
  A1  Lemma 3.1(d): 2<=k<=m-2, s+k>=m-2, m+Sigma odd  =>  s >= 1 and Sigma >= m+1.
  A2  Corollary 1.3 range: m <= Sigma, 2<=k<=m-2, s+k>=m-2  <=>  s >= 1, 2<=k<=m-2, s+k>=m-2.
  A3  Lemma 3.1(a): 2<=k<=m-2 and (m-3)^2 <= Sigma+1  =>  s+k >= m-2 (so the old range is inside the new).
  A4  Remark 1.5(b) in the new range: T = 0  <=>  Sigma = 0 (mod m-2) and Sigma < (m-2)^2.
  A5  Gap (2<=k<=m-2, s+k<m-2, any parity): T < 0; the equation alpha(m-2)+beta(m-1) = Sigma+m-2 has no
      solution in non-negative integers (this is what the proof of Proposition 4.3 shows); Sigma is not
      0 mod (m-2), so [ZH, Thm 1.2(2),(3)] never apply; m <= Sigma iff s >= 1; and
      Sigma+s+k <= Sigma+m-3 (the bracket of Proposition 4.3 is non-empty).
Part B (lower-bound constructions for ell <= T, K_{Sigma+m-2}) on newly covered pairs with
  7 <= m <= MMAX (all such Sigma): for each pair, vectors with several values of ell <= T (the
  smallest, T, T-2, and one random value), built by
    Implementation I  (analysis3.py / analysis4.py / common.py, via e2e.build_caseA), and
    Implementation II (matching_check.py, via lower1_check.build),
  and every colouring checked directly (star degrees and path-colour components).
Part C (lower-bound constructions for ell > T, K_{Sigma+m-3}) on newly covered pairs with
  Sigma+m-3 <= NMAX_C: the partition of Proposition 5.1 (a parts of size m-1, m-k-1 of size m-2, one
  of size m-3), with the Hoffman-Rodger step (a proper Sigma-edge-colouring of the complete
  multipartite graph) carried out by a SAT solver; checked directly.
Part D (exact values by the earlier SAT method) for every vector of the pairs listed in STRUCT_PAIRS,
  with data/struct_solver.py (Dirac-based enumeration of the colour-0 graph at N = Sigma+m-2, SAT for the
  star colours, clique-union witnesses at N = Sigma+m-3); the computed R is compared with Theorem 1.2.
  This uses Proposition 4.1 (upper bound Sigma+m-1) and Lemma 2.2, but not Theorem 5.2.

Usage: python -X utf8 extended_range.py MMAX SEED NMAX_C STRUCT_PAIRS
  e.g.  python -X utf8 extended_range.py 14 2026 40 7:10,8:13"""
import os
import random
import sys
import time
from collections import Counter

import e2e
import lower1_check
from e2e import check_colouring, random_vector

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'data'))


def params_new(ns, m):
    """Same output as e2e.params, with the range of this version of Theorem 1.2."""
    S = sum(n - 1 for n in ns)
    s, k = divmod(S, m - 1)
    ell = sum(1 for n in ns if n % 2 == 0)
    inrange = (m >= 5 and 2 <= k <= m - 2 and s + k >= m - 2 and (m + S) % 2 == 1)
    T = (s + k + 2 - m) * (m - 1)
    return S, s, k, ell, T, inrange


def in_old_range(m, S):
    s, k = divmod(S, m - 1)
    return m >= 5 and 2 <= k <= m - 2 and m <= S and (m - 3) ** 2 <= S + 1 and (m + S) % 2 == 1


def in_new_range(m, S):
    s, k = divmod(S, m - 1)
    return m >= 5 and 2 <= k <= m - 2 and s + k >= m - 2 and (m + S) % 2 == 1


# e2e.build_caseA asserts that the vector lies in the range of the previous version of Theorem 1.2
# (it calls the module-level function e2e.params). Point that name at the new range; nothing else in
# Implementation I changes.
e2e.params = params_new


def part_A():
    bad = Counter()
    n_gap = 0
    for m in range(5, 80):
        for S in range(1, 3000):
            s, k = divmod(S, m - 1)
            T = (s + k + 2 - m) * (m - 1)
            if not (2 <= k <= m - 2):
                continue
            if s + k >= m - 2 and (m + S) % 2 == 1:
                if not (s >= 1 and S >= m + 1):
                    bad['A1'] += 1
            if (m <= S and s + k >= m - 2) != (s >= 1 and s + k >= m - 2):
                bad['A2'] += 1
            if (m - 3) ** 2 <= S + 1 and s + k < m - 2:
                bad['A3'] += 1
            if s + k >= m - 2 and (m + S) % 2 == 1:
                if (T == 0) != (S % (m - 2) == 0 and S < (m - 2) ** 2):
                    bad['A4'] += 1
            if s + k < m - 2:
                n_gap += 1
                N = S + m - 2
                sol = [(al, (N - al * (m - 2)) // (m - 1)) for al in range(N // (m - 2) + 1)
                       if (N - al * (m - 2)) % (m - 1) == 0]
                if T >= 0 or sol or S % (m - 2) == 0 or (m <= S) != (s >= 1) or S + s + k > S + m - 3:
                    bad['A5'] += 1
    print('Part A: arithmetic for 5<=m<=79, 1<=Sigma<=2999 (only 2<=k<=m-2):',
          f'gap pairs checked {n_gap}; failures {dict(bad) if bad else 0}')
    # A6  the remaining range of Section 1: m <= Sigma, 2<=k<=m-2, s+k<m-2 (any parity). Count the
    #     pairs (m, Sigma) for each m (Sigma < (m-1)^2 suffices, since s <= m-5 there) and compare with
    #     (m-4)(m-5)/2; report the smallest pair.
    cnt_ok = True
    smallest = None
    counts = {}
    for m in range(5, 80):
        c = 0
        for S in range(m, (m - 1) ** 2 + 1):
            s, k = divmod(S, m - 1)
            if 2 <= k <= m - 2 and s + k < m - 2:
                c += 1
                if smallest is None or (m, S) < smallest:
                    smallest = (m, S)
        counts[m] = c
        cnt_ok &= (c == (m - 4) * (m - 5) // 2)
    print('  A6 remaining range (m<=Sigma, 2<=k<=m-2, s+k<m-2): number of Sigma for m=5..12:',
          {m: counts[m] for m in range(5, 13)}, '; equals (m-4)(m-5)/2 for all 5<=m<=79:', cnt_ok,
          '; smallest pair (m, Sigma):', smallest, flush=True)


def newly_covered(mmax):
    out = []
    for m in range(5, mmax + 1):
        for S in range(1, 2 * (m - 3) ** 2):
            if in_new_range(m, S) and not in_old_range(m, S):
                s, k = divmod(S, m - 1)
                out.append((m, S, s, k, (s + k + 2 - m) * (m - 1)))
    return out


def part_B(pairs, rng):
    statsI = Counter()
    statsII = Counter()
    casesII = Counter()
    fails = []
    tvals = Counter()
    nmax = 0
    for (m, S, s, k, T) in pairs:
        lo = S % 2
        ells = {lo, T, max(lo, T - 2), rng.randrange(lo, T + 1, 2)} if T >= lo else set()
        for ell in sorted(ells):
            if ell > T or (S - ell) % 2:
                continue
            ns = random_vector(S, ell, rng)
            if ns is None:
                continue
            S2, s2, k2, ell2, T2, inr = params_new(ns, m)
            assert inr and ell2 == ell <= T2 and S2 == S
            tvals['ell=T' if ell == T else ('ell<=1' if ell <= 1 else 'other')] += 1
            nmax = max(nmax, S + m - 2)
            # Implementation I
            try:
                N, col = e2e.build_caseA(ns, m)
                ok, msg = check_colouring(N, col, ns, m)
                assert N == S + m - 2
            except Exception as ex:
                ok, msg = False, f'exception {type(ex).__name__}: {ex}'
            statsI['ok' if ok else 'FAIL'] += 1
            if not ok:
                fails.append(('I', m, S, ns, msg))
            # Implementation II (all checks are assertions inside lower1_check.build)
            try:
                case = lower1_check.build(ns, m, rng, Counter())
                casesII[case] += 1
                statsII['ok'] += 1
            except Exception as ex:
                statsII['FAIL'] += 1
                fails.append(('II', m, S, ns, f'{type(ex).__name__}: {ex}'))
    print(f'Part B: colourings of K_(Sigma+m-2) for ell <= T on {len(pairs)} newly covered pairs '
          f'(largest N = {nmax})')
    print('  vectors by ell:', dict(tvals))
    print('  Implementation I :', dict(statsI))
    print('  Implementation II:', dict(statsII), 'cases of the matching lemma:', dict(sorted(casesII.items())))
    return fails


def build_lower2(ns, m, budget):
    """Proposition 5.1 literally: parts a x (m-1), (m-k-1) x (m-2), 1 x (m-3); colour 0 inside parts;
    a proper Sigma-edge-colouring of the rest by SAT; colour i takes n_i - 1 of the matchings."""
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Cadical153
    S, s, k, ell, T, inr = params_new(ns, m)
    c = len(ns)
    N = S + m - 3
    a = s + k + 2 - m
    sizes = [m - 1] * a + [m - 2] * (m - k - 1) + [m - 3]
    assert sum(sizes) == N and N % 2 == 0 and m - k - 1 >= 1 and m - 3 >= 1
    part = [j for j, sz in enumerate(sizes) for _ in range(sz)]
    Hed = [(x, y) for x in range(N) for y in range(x + 1, N) if part[x] != part[y]]
    Delta = N - min(sizes)
    assert Delta == S
    pool = IDPool()
    X = lambda e, j: pool.id((e, j))
    sol = Cadical153()
    inc = [[] for _ in range(N)]
    for e in Hed:
        inc[e[0]].append(e)
        inc[e[1]].append(e)
        sol.add_clause([X(e, j) for j in range(Delta)])
    for v in range(N):
        for j in range(Delta):
            for cl in CardEnc.atmost([X(e, j) for e in inc[v]], 1, vpool=pool,
                                     encoding=EncType.seqcounter).clauses:
                sol.add_clause(cl)
    # symmetry breaking: the edges at the last vertex (in the part of size m-3, degree Delta) get
    # the colours 0, 1, ..., Delta-1 in order
    for idx, e in enumerate(inc[N - 1]):
        sol.add_clause([X(e, idx)])
    sol.conf_budget(budget)
    res = sol.solve_limited()
    if res is not True:
        return None, ('UNSAT' if res is False else 'budget exceeded')
    model = set(l for l in sol.get_model() if l > 0)
    ecol = {e: next(j for j in range(Delta) if X(e, j) in model) for e in Hed}
    grp = {}
    j = 0
    for i in range(c):
        for _ in range(ns[i] - 1):
            grp[j] = i
            j += 1
    assert j == Delta
    col = {}
    for x in range(N):
        for y in range(x + 1, N):
            col[(x, y)] = c if part[x] == part[y] else grp[ecol[(x, y)]]
    return (N, col), 'ok'


def part_C(pairs, rng, nmax_c):
    st = Counter()
    fails = []
    done_pairs = []
    for (m, S, s, k, T) in pairs:
        if S + m - 3 > nmax_c:
            continue
        done_pairs.append((m, S))
        ells = [e for e in (T + 1, T + 2, T + 4, S) if e > T and e <= S and (S - e) % 2 == 0]
        for ell in sorted(set(ells)):
            ns = random_vector(S, ell, rng)
            if ns is None:
                continue
            S2, s2, k2, ell2, T2, inr = params_new(ns, m)
            assert inr and ell2 == ell > T2
            out, how = build_lower2(ns, m, 2_000_000)
            if out is None:
                st[how] += 1
                fails.append(('C', m, S, ns, how))
                continue
            N, col = out
            ok, msg = check_colouring(N, col, ns, m)
            st['ok' if ok else 'FAIL'] += 1
            if not ok:
                fails.append(('C', m, S, ns, msg))
    print(f'Part C: colourings of K_(Sigma+m-3) for ell > T (Proposition 5.1 partition, SAT edge '
          f'colouring) on the {len(done_pairs)} newly covered pairs with Sigma+m-3 <= {nmax_c}: {dict(st)}')
    print('  pairs:', done_pairs)
    return fails


def partitions(n, mx=None):
    if mx is None:
        mx = n
    if n == 0:
        yield []
        return
    for p in range(min(n, mx), 0, -1):
        for rest in partitions(n - p, p):
            yield [p] + rest


def part_D(spec):
    import struct_solver
    fails = []
    for item in spec.split(','):
        if not item:
            continue
        m, S = (int(x) for x in item.split(':'))
        s, k = divmod(S, m - 1)
        T = (s + k + 2 - m) * (m - 1)
        assert in_new_range(m, S) and not in_old_range(m, S)
        t0 = time.time()
        cnt = Counter()
        byell = {}
        for part in partitions(S):
            ns = [p + 1 for p in part]
            ell = sum(1 for n in ns if n % 2 == 0)
            rec = struct_solver.analyse(ns, m)
            pred = S + m - 1 if ell <= T else S + m - 2
            byell.setdefault(ell, set()).add(rec['R'])
            if rec['R'] == pred:
                cnt['agree'] += 1
            else:
                cnt['DISAGREE'] += 1
                fails.append(('D', m, S, ns, rec['R'], pred))
            cnt['vectors'] += 1
        print(f'Part D: (m,Sigma)=({m},{S}) s={s} k={k} T={T}: all {cnt["vectors"]} vectors with n_i>=2; '
              f'computed R equals Theorem 1.2: {cnt["agree"]}/{cnt["vectors"]}; '
              f'R by ell: { {l: sorted(v) for l, v in sorted(byell.items())} }; {time.time() - t0:.1f}s')
    return fails


def main():
    sys.stdout.reconfigure(line_buffering=True)
    mmax = int(sys.argv[1])
    rng = random.Random(int(sys.argv[2]))
    nmax_c = int(sys.argv[3])
    spec = sys.argv[4] if len(sys.argv) > 4 else ''
    t0 = time.time()
    part_A()
    pairs = newly_covered(mmax)
    print(f'newly covered pairs (in the new range, not in the old one) with 5 <= m <= {mmax}: {len(pairs)}')
    print('  by m:', dict(Counter(p[0] for p in pairs)))
    print('  list (m, Sigma, s, k, T):', pairs)
    fails = part_B(pairs, rng)
    fails += part_C(pairs, rng, nmax_c)
    fails += part_D(spec)
    print('failures:', len(fails))
    for f in fails[:40]:
        print('FAIL', f)
    print(f'time {time.time() - t0:.1f}s')


if __name__ == '__main__':
    main()
