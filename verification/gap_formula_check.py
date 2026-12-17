"""Check of Section "The remaining range" of the paper (the gap m <= Sigma, 2 <= k <= m-2, s+k < m-2).

This script was written independently of the programs in gap/ (it imports nothing from gap/; Part F
imports Implementation II of Theorem thm:matching from this folder). It recomputes the closed form of
Theorem thm:gapmain, checks the arithmetic used in its proof by brute force over partitions, recomputes
every count quoted in the paper, and compares the closed form with the data files gap/finest.jsonl and
gap/results.jsonl, re-verifying every stored witness colouring with its own checker.

Notation: Sigma = s(m-1)+k, j1 = m-1-k, j2 = floor(Sigma/(s+1)), E = Sigma - (s+1) j2,
u = m-1-j2, f = floor(E/u), r = E mod u, D* = j2 E + u^2 f + r^2, T' = E (j2+1).
Gap: m >= 5, s >= 1, 2 <= k <= m-2, s+k < m-2.  Case A: j1 >= j2.  Case B: j2 > j1.
Window W: case B, Sigma+j2 odd, E(j2+1) < ell <= D*.
Closed form: case A: R = Sigma+j1+1; case B: R = Sigma+j2+1 if Sigma+j2 even or ell <= D*, else Sigma+j2.

Part A  arithmetic of Lemma lem:gaparith and of the proofs, 6 <= m <= MA (brute force over partitions
        for m <= MB): feasibility of partitions, parts count and maximal deficiency, ranges of j1, j2,
        D* < Sigma, the Dirac hypotheses of the upper bounds, the partitions of the constructions.
Part B  the clique criterion (largest j such that Sigma+j has a partition into parts in [j, m-1] with
        Sigma+j even or deficiency >= ell; partitions enumerated by brute force) against the closed form
        on all gap triples with m <= MB, and against Corollary cor:all in the main range.
Part C  counts quoted in the paper (gap triples, W, distribution of R-(Sigma+m-2), special cases).
Part D  gap/finest.jsonl: R against the closed form; every witness re-verified as a colouring of
        K_{R-1} for the finest vector (2^ell, 3^t).
Part E  gap/results.jsonl: R against the closed form; coverage; every witness re-verified for its n.
Part F  end-to-end constructions of the case "Sigma+j2 odd, ell <= E(j2+1)" (the proof of
        Proposition prop:gaplower(d) with Theorem thm:matching), built with Implementation II
        (matching_check.py) and verified directly, for the pairs with m <= MF.
Part G  Conjecture M with an own SAT encoding (different from gap/common.py) and an independent check
        of every solution: the graphs K* for the window triples with m <= 10, and every complete
        multipartite graph of odd order N <= NG not covered by Theorem thm:matching.  Needs PySAT;
        skipped if it is not installed.  (The graphs K* for m <= 16 are in conjM_window.py.)
Part H  generates the rows of Table tab:gap of the paper and compares them with the paper; the
        window entries are marked as verified when conjM_window.log or Part G reports a verified K*.

Usage: python -X utf8 gap_formula_check.py [MA MB SEED MF NG]   (defaults 60 30 2026 13 25)"""
import json
import os
import random
import sys
import time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
GAP = os.path.join(HERE, '..', 'gap')

FAILS = []


def fail(msg):
    FAILS.append(msg)
    if len(FAILS) <= 50:
        print('FAIL', msg, flush=True)


# ---------------------------------------------------------------- arithmetic
def in_gap(m, S):
    s, k = divmod(S, m - 1)
    return m >= 5 and s >= 1 and 2 <= k <= m - 2 and s + k < m - 2


def q(m, S):
    s, k = divmod(S, m - 1)
    j1 = m - 1 - k
    j2 = S // (s + 1)
    E = S - (s + 1) * j2
    u = m - 1 - j2
    f, r = divmod(E, u)
    Dst = j2 * E + u * u * f + r * r
    return dict(s=s, k=k, j1=j1, j2=j2, E=E, u=u, f=f, r=r, Dst=Dst, Tp=E * (j2 + 1))


def closed_form(m, S, ell):
    p = q(m, S)
    if p['j1'] >= p['j2']:
        return S + p['j1'] + 1
    if (S + p['j2']) % 2 == 0 or ell <= p['Dst']:
        return S + p['j2'] + 1
    return S + p['j2']


def in_window(m, S, ell):
    p = q(m, S)
    return p['j2'] > p['j1'] and (S + p['j2']) % 2 == 1 and p['Tp'] < ell <= p['Dst']


def subcase(m, S, ell):
    p = q(m, S)
    if p['j1'] >= p['j2']:
        return 'A'
    if (S + p['j2']) % 2 == 0:
        return 'B-even'
    if ell <= p['Tp']:
        return 'B-odd-matching'
    if ell > p['Dst']:
        return 'B-odd-drop'
    return 'W'


def gap_pairs(mmax, mmin=6):
    for m in range(mmin, mmax + 1):
        for S in range(m, (m - 1) * (m - 1) + 1):
            if in_gap(m, S):
                yield m, S


def ells(S):
    return range(S % 2, S + 1, 2)


# ---------------------------------------------------------------- partitions (brute force)
def reach(n, lo, hi):
    """bitmask of the sums <= n of (zero or more) parts in [lo, hi]"""
    mask = (1 << (n + 1)) - 1
    x = 1
    for p in range(lo, hi + 1):
        sh = p
        while sh <= n:
            x |= (x << sh) & mask
            sh *= 2
    return x


def feasible(n, lo, hi):
    if lo > hi or n <= 0:
        return False
    return bool((reach(n, lo, hi) >> n) & 1)


def partitions(n, lo, hi, cap=200000):
    """all multisets of parts in [lo, hi] with sum n (non-increasing tuples)"""
    feas = {p: reach(n, lo, p) for p in range(lo, hi + 1)}
    out = []

    def rec(rem, maxp, cur):
        if len(out) > cap:
            raise RuntimeError('too many partitions')
        if rem == 0:
            out.append(tuple(cur))
            return
        for p in range(min(maxp, rem), lo - 1, -1):
            r2 = rem - p
            if r2 == 0 or (r2 >= lo and (feas[p] >> r2) & 1):
                cur.append(p)
                rec(r2, p, cur)
                cur.pop()
    if lo <= hi:
        rec(n, hi, [])
    return out


def deficiency(parts, j):
    return sum(x * (x - j) for x in parts)


# ---------------------------------------------------------------- Part A
def part_A(MA, MB):
    print('== Part A: arithmetic of the gap lemma and of the proofs ==', flush=True)
    t0 = time.time()
    npairs = Counter()
    checked_bf = 0
    nB = nA = 0
    for m in range(5, MA + 1):
        for S in range(1, (m - 1) ** 2 + 3 * (m - 1)):
            s, k = divmod(S, m - 1)
            if not (s >= 1 and 2 <= k <= m - 2 and s + k < m - 2):
                continue
            npairs[m] += 1
            p = q(m, S)
            j1, j2, E, u, f, r, Dst, Tp = (p[x] for x in ('j1', 'j2', 'E', 'u', 'f', 'r', 'Dst', 'Tp'))
            # gap: k <= m-4, s <= m-5, m >= 6
            if not (k <= m - 4 and s <= m - 5 and m >= 6):
                fail(f'A0 {m} {S}')
            # (a)
            if not (3 <= j1 <= m - 3 and k <= j2 <= m - 3 and j2 >= (m - 1 + k) // 2 >= (m + 1) // 2
                    and j2 >= s + k and u >= 2 and u == -(-(m - 1 - k) // (s + 1)) and 0 <= E <= s):
                fail(f'A(a) {m} {S} {p}')
            # (c)
            if j1 >= j2 and not m >= 3 * k:
                fail(f'A(c1) {m} {S}')
            if j2 > j1 and not k >= 3:
                fail(f'A(c2) {m} {S}')
            if k == 2 and not j1 >= j2:
                fail(f'A(c3) {m} {S}')
            # upper bound, case A: N = S+j1+1, d = j1
            if j1 >= j2:
                nA += 1
                d = j1
                if not (d >= 2 and 2 * d + 1 >= m):
                    fail(f'A-ub-A Dirac {m} {S}')
                # construction A: N = S+j1 = (s+1)(m-1), K regular of degree s(m-1) = S-k <= S-2
                if not (S + j1 == (s + 1) * (m - 1) and s * (m - 1) == S - k and S - k + 1 <= S - 1):
                    fail(f'A-lb-A {m} {S}')
            else:
                nB += 1
                # upper bound B: N = S+j2+1, d = j2
                d = j2
                if not (d >= 3 and 2 * d + 1 >= m):
                    fail(f'A-ub-B Dirac {m} {S}')
                # second upper bound: N = S+j2, d = j2-1 (used when S+j2 odd)
                d = j2 - 1
                if not (d >= 2 and 2 * d + 1 >= m):
                    fail(f'A-ub-B2 Dirac {m} {S}')
                # new facts: u < j2, (u-1)s < j1, D* < S, E(j2+1) <= D*, width formula, parities
                if not (u < j2 and (u - 1) * s < j1 and Dst < S and Tp <= Dst):
                    fail(f'A-B-ineq {m} {S} {p}')
                if Dst - Tp != u * (u - 1) * f + r * (r - 1):
                    fail(f'A-B-width {m} {S}')
                if f + 1 > s + 2 or s + 1 - f < 1:
                    fail(f'A-B-maxdef-parts {m} {S}')
                # construction partitions: P1 = E parts j2+1, s+2-E parts j2 (N = S+j2)
                P1 = [j2 + 1] * E + [j2] * (s + 2 - E)
                N = S + j2
                if not (sum(P1) == N and s + 2 - E >= 2 and max(P1) <= m - 1 and N - min(P1) == S):
                    fail(f'A-P1 {m} {S}')
                e2 = sum(x * (N - x) for x in P1)  # 2|E(K)|
                if e2 != N * S - Tp:
                    fail(f'A-P1-edges {m} {S}')
                if N % 2 == 1 and not ((Tp - S) % 2 == 0 and Tp < S):
                    fail(f'A-P1-odd {m} {S}')
                # maximal-deficiency partition
                Pst = [m - 1] * f + [j2 + r] + [j2] * (s + 1 - f)
                if not (sum(Pst) == N and len(Pst) == s + 2 and deficiency(Pst, j2) == Dst
                        and min(Pst) == j2 and max(Pst) <= m - 1):
                    fail(f'A-Pst {m} {S}')
                if (N * S - sum(x * (N - x) for x in Pst)) != Dst or (N % 2 == 1 and (Dst - S) % 2 != 0):
                    fail(f'A-Pst-def {m} {S}')
                # B2 construction (S+j2 odd): N' = S+j2-1 even
                if N % 2 == 1:
                    N2 = N - 1
                    if E >= 1:
                        P2 = [j2 + 1] * (E - 1) + [j2] * (s + 3 - E)
                    else:
                        P2 = [j2] * (s + 1) + [j2 - 1]
                    if not (sum(P2) == N2 and N2 % 2 == 0 and N2 - min(P2) <= S and max(P2) <= m - 1
                            and min(P2) >= 1):
                        fail(f'A-P2 {m} {S}')
            # brute force over partitions
            if m <= MB:
                checked_bf += 1
                for j in range(1, m):
                    if feasible(S + j, j, m - 1) != (j <= max(j1, j2)):
                        fail(f'A-LemmaP {m} {S} j={j}')
                # upper bounds: no partition at N = S+max(j1,j2)+1 into parts >= N-S
                jj = max(j1, j2) + 1
                if feasible(S + jj, jj, m - 1):
                    fail(f'A-ub-nopart {m} {S}')
                if j2 > j1:
                    P = partitions(S + j2, j2, m - 1)
                    if not P or any(len(x) != s + 2 for x in P):
                        fail(f'A(b) parts {m} {S}')
                    if max(deficiency(x, j2) for x in P) != Dst:
                        fail(f'A(b) D* {m} {S}')
    for m in npairs:
        if npairs[m] != (m - 4) * (m - 5) // 2:
            fail(f'A-count {m} {npairs[m]}')
    print(f'pairs (m,Sigma) in the gap with m <= {MA}: {sum(npairs.values())} (case A {nA}, case B {nB});'
          f' count (m-4)(m-5)/2 per m: ok unless FAIL above')
    print(f'brute-force partition checks (Lemma lem:gaparith, upper bounds) for m <= {MB}: {checked_bf} pairs')
    print(f'Part A time {time.time() - t0:.1f}s', flush=True)


# ---------------------------------------------------------------- Part B
def criterion_R(m, S, ell, cache):
    for j in range(m - 1, 0, -1):
        key = (m, S, j)
        if key not in cache:
            if feasible(S + j, j, m - 1):
                cache[key] = max(deficiency(x, j) for x in partitions(S + j, j, m - 1)) \
                    if (S + j) % 2 == 1 else None
            else:
                cache[key] = False
        v = cache[key]
        if v is False:
            continue
        if (S + j) % 2 == 0 or v >= ell:
            return S + j + 1
    return None


def part_B(MB):
    print('== Part B: clique criterion (brute-force partitions) ==', flush=True)
    t0 = time.time()
    cache = {}
    n = bad = 0
    for m, S in gap_pairs(MB):
        for ell in ells(S):
            n += 1
            if criterion_R(m, S, ell, cache) != closed_form(m, S, ell):
                bad += 1
                fail(f'B gap {m} {S} {ell}')
    print(f'gap triples with m <= {MB}: {n}; criterion vs closed form mismatches: {bad}')
    # main range: 5 <= m <= 16, m <= Sigma < (m-1)^2+3(m-1), 2 <= k <= m-2, s+k >= m-2
    n = bad = 0
    for m in range(5, 17):
        for S in range(m, (m - 1) ** 2 + 3 * (m - 1)):
            s, k = divmod(S, m - 1)
            if not (2 <= k <= m - 2 and s + k >= m - 2):
                continue
            T = (s + k + 2 - m) * (m - 1)
            for ell in ells(S):
                n += 1
                expect = S + m - 2 if ((m + S) % 2 == 1 and ell > T) else S + m - 1
                if criterion_R(m, S, ell, cache) != expect:
                    bad += 1
                    fail(f'B main {m} {S} {ell}')
    print(f'main-range triples (5 <= m <= 16, m <= Sigma < (m-1)^2+3(m-1)): {n}; '
          f'criterion vs Corollary cor:all mismatches: {bad}')
    print(f'Part B time {time.time() - t0:.1f}s', flush=True)


# ---------------------------------------------------------------- Part C
def part_C():
    print('== Part C: counts quoted in the paper ==', flush=True)
    for MM in (11, 13, 20, 30, 40):
        tri = sum(len(ells(S)) for m, S in gap_pairs(MM))
        w = sum(1 for m, S in gap_pairs(MM) for ell in ells(S) if in_window(m, S, ell))
        print(f'm <= {MM}: gap pairs {sum(1 for _ in gap_pairs(MM))}, gap triples {tri}, window triples {w}')
    wl = [(m, S, ell) for m, S in gap_pairs(13) for ell in ells(S) if in_window(m, S, ell)]
    print('window triples with m <= 13:', len(wl), wl)
    print('all with u = 2:', all(q(m, S)['u'] == 2 for m, S, _ in wl))
    print('window empty for m <= 8:', not any(in_window(m, S, ell) for m, S in gap_pairs(8) for ell in ells(S)))
    wm = Counter(m for m, S in gap_pairs(30) for ell in ells(S) if in_window(m, S, ell))
    print('window triples per m (m <= 30):', dict(sorted(wm.items())))
    wp = Counter(m for m, S in gap_pairs(30) if any(in_window(m, S, ell) for ell in ells(S)))
    print('pairs (m,Sigma) meeting the window per m (m <= 30):', dict(sorted(wp.items())))
    # sub-cases
    sc = Counter(subcase(m, S, ell) for m, S in gap_pairs(30) for ell in ells(S))
    print('sub-cases (m <= 30):', dict(sc))
    # distribution of R-(S+m-2), all and outside W
    dist = Counter(closed_form(m, S, ell) - (S + m - 2) for m, S in gap_pairs(30) for ell in ells(S))
    dist_out = Counter(closed_form(m, S, ell) - (S + m - 2) for m, S in gap_pairs(30) for ell in ells(S)
                       if not in_window(m, S, ell))
    print('R-(Sigma+m-2), m <= 30, all triples:', dict(sorted(dist.items())))
    print('R-(Sigma+m-2), m <= 30, outside W:', dict(sorted(dist_out.items())))
    agg = Counter(min(-x, 5) for x in dist_out.elements())
    print('Sigma+m-2-R outside W (m <= 30), 0,1,2,3,4,>=5:', [agg[i] for i in range(6)],
          '; total', sum(agg.values()))
    print('max of R-(Sigma+m-2) over all gap triples m <= 60 (must be 0):',
          max(closed_form(m, S, ell) - (S + m - 2) for m, S in gap_pairs(60) for ell in ells(S)))
    # characterisation of R = S+m-2
    badc = 0
    for m, S in gap_pairs(30):
        p = q(m, S)
        for ell in ells(S):
            lhs = closed_form(m, S, ell) == S + m - 2
            rhs = p['k'] == 2 or (2 * p['s'] + p['k'] >= m - 3 and ((m + S) % 2 == 1 or ell <= p['Dst']))
            if lhs != rhs:
                badc += 1
    print('characterisation [R = Sigma+m-2 iff k = 2 or (2s+k >= m-3 and (m+Sigma odd or ell <= D*))]'
          ' failures (m <= 30):', badc)
    # Zhang-Hou lower bound attained
    zh = [(m, S, ell) for m, S in gap_pairs(30) for ell in ells(S)
          if closed_form(m, S, ell) == S + q(m, S)['s'] + q(m, S)['k']]
    print('R = Sigma+s+k (m <= 30):', len(zh), '; in W:', sum(1 for t in zh if in_window(*t)),
          '; first:', zh[:4])
    print('R >= Sigma+s+k for all gap triples with m <= 60:',
          all(closed_form(m, S, ell) >= S + q(m, S)['s'] + q(m, S)['k'] for m, S in gap_pairs(60) for ell in ells(S)))
    # first value <= S+m-4
    first = min(((m, S, ell) for m, S in gap_pairs(30) for ell in ells(S)
                 if closed_form(m, S, ell) <= S + m - 4), key=lambda t: (t[0], t[1], t[2]))
    print('first triple with R <= Sigma+m-4:', first, 'R =', closed_form(*first), 'in W:', in_window(*first))
    # the family m = 3k, Sigma = 4k-1
    okf = True
    for kk in range(2, 40):
        m, S = 3 * kk, 4 * kk - 1
        p = q(m, S)
        if not (in_gap(m, S) and p['s'] == 1 and p['k'] == kk and p['j1'] >= p['j2']
                and all(closed_form(m, S, ell) == S + 2 * kk for ell in ells(S))):
            okf = False
    print('family m = 3k, Sigma = 4k-1 (2 <= k < 40): in the gap, case A, R = Sigma+2k = 6k-1 for all ell:', okf)
    # Corollary cor:gaprange: Sigma + max(j1+1, j2) <= R <= Sigma+m-2, max(j1+1, j2) >= floor(2m/3),
    # and R - Sigma = floor(2m/3) is attained for every m >= 6 by the triples listed in the paper
    okb = True
    mins = {}
    for m in range(6, 61):
        vals = [closed_form(mm, S, ell) - S for mm, S in gap_pairs(m, m) for ell in ells(S)]
        mins[m] = min(vals)
        if mins[m] != (2 * m) // 3:
            okb = False
    print('min over the gap of R - Sigma (closed form) equals floor(2m/3) for 6 <= m <= 60:', okb)
    print('  min R - Sigma for m = 6..20:', {m: mins[m] for m in range(6, 21)})
    okc = all(max(q(m, S)['j1'] + 1, q(m, S)['j2']) >= (2 * m) // 3 and
              all(closed_form(m, S, ell) >= S + max(q(m, S)['j1'] + 1, q(m, S)['j2']) for ell in ells(S))
              for m, S in gap_pairs(60))
    print('R >= Sigma + max(j1+1, j2) >= Sigma + floor(2m/3) on every gap triple with m <= 60:', okc)
    okd = True
    for t in range(2, 40):
        for m, S, ellmin in ((3 * t, 4 * t - 1, 0), (3 * t + 1, 4 * t + 1, 2 * t + 3), (3 * t + 2, 4 * t + 2, 2)):
            if not in_gap(m, S):
                okd = False
                continue
            for ell in ells(S):
                if ell >= ellmin and (closed_form(m, S, ell) != S + (2 * m) // 3 or in_window(m, S, ell)):
                    okd = False
            if ellmin > S:
                okd = False
    print('R = Sigma + floor(2m/3), outside W, for (3t,4t-1, all ell), (3t+1,4t+1, ell >= 2t+3), '
          '(3t+2,4t+2, ell >= 2), 2 <= t < 40:', okd)
    oke = all(min(max(m - k, (m - 1 + k) // 2) for k in range(2, m - 3)) == (2 * m) // 3 for m in range(6, 200))
    print('min over 2 <= k <= m-4 of max(m-k, floor((m-1+k)/2)) = floor(2m/3) for 6 <= m < 200:', oke)
    okk2 = all(closed_form(m, S, ell) == S + m - 2 for m, S in gap_pairs(60) if q(m, S)['k'] == 2 for ell in ells(S))
    print('k = 2 gives R = Sigma+m-2 (closed form, m <= 60):', okk2)
    # greedy (Ore) remark: triples of W with ell <= (N+1)/2 - j2 - u, N = Sigma+j2
    for MM in (13, 30, 40):
        g = sum(1 for m, S in gap_pairs(MM) for ell in ells(S) if in_window(m, S, ell)
                and ell <= (S + q(m, S)['j2'] + 1) // 2 - q(m, S)['j2'] - q(m, S)['u'])
        print(f'window triples with m <= {MM} settled by the greedy remark: {g}')
    # k = 2 always case A
    print('k = 2 implies case A (m <= 80):',
          all(q(m, S)['j1'] >= q(m, S)['j2'] for m, S in gap_pairs(80) if q(m, S)['k'] == 2))
    # examples quoted in the paper
    for (m, S) in ((6, 7), (7, 9), (8, 10), (9, 27), (10, 13), (10, 30), (11, 53)):
        p = q(m, S)
        print(f'example m={m} Sigma={S}: {p}; R by ell:',
              {ell: closed_form(m, S, ell) for ell in ells(S)}, '; W:',
              [ell for ell in ells(S) if in_window(m, S, ell)])


# ---------------------------------------------------------------- colouring checks
def check_colouring(N, edges_col, m, caps):
    """edges_col: list of colours of the edges (x,y), x<y, lexicographic; caps[c] = max degree allowed
    for colour c >= 1. Returns an error string or ''."""
    if len(edges_col) != N * (N - 1) // 2:
        return 'wrong number of edges'
    deg = defaultdict(int)
    parent = list(range(N))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    idx = 0
    for x in range(N):
        for y in range(x + 1, N):
            c = edges_col[idx]
            idx += 1
            if c == 0:
                a, b = find(x), find(y)
                if a != b:
                    parent[a] = b
            else:
                if c not in caps:
                    return f'unknown colour {c}'
                deg[(x, c)] += 1
                deg[(y, c)] += 1
                if deg[(x, c)] > caps[c] or deg[(y, c)] > caps[c]:
                    return f'colour {c} degree too large'
    sizes = Counter(find(x) for x in range(N))
    if max(sizes.values()) > m - 1:
        return 'colour-0 component too large'
    return ''


ALPH = '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'


def decode(w):
    out = []
    i = 0
    while i < len(w):
        if w[i] == '(':
            j = w.index(')', i)
            out.append(int(w[i + 1:j]))
            i = j + 1
        else:
            out.append(ALPH.index(w[i]))
            i += 1
    return out


# ---------------------------------------------------------------- Part D
def part_D():
    print('== Part D: gap/finest.jsonl ==', flush=True)
    t0 = time.time()
    n = 0
    bad_R = bad_w = 0
    per_pair = defaultdict(set)
    window_done = []
    for line in open(os.path.join(GAP, 'finest.jsonl'), encoding='utf-8'):
        r = json.loads(line)
        n += 1
        m, S, ell = r['m'], r['Sigma'], r['ell']
        if not in_gap(m, S) or ell % 2 != S % 2:
            fail(f'D not a gap triple {m} {S} {ell}')
        R = closed_form(m, S, ell)
        if r['R'] != R or r.get('R_criterion') != R or r['N_witness'] != R - 1:
            bad_R += 1
            fail(f'D R mismatch {m} {S} {ell}')
        t = (S - ell) // 2
        caps = {c: 1 for c in range(1, ell + 1)}
        caps.update({c: 2 for c in range(ell + 1, ell + t + 1)})
        labels = [int(x) for x in r['labels'].split(',')]
        err = check_colouring(R - 1, labels, m, caps)
        if err:
            bad_w += 1
            fail(f'D witness {m} {S} {ell}: {err}')
        per_pair[(m, S)].add(ell)
        if in_window(m, S, ell):
            window_done.append((m, S, ell))
    complete = sorted(p for p in per_pair if per_pair[p] == set(ells(p[1])))
    incomplete = sorted(p for p in per_pair if per_pair[p] != set(ells(p[1])))
    print(f'records {n}; R vs closed form mismatches {bad_R}; witnesses failing the check {bad_w}')
    allp = [p for p in gap_pairs(11)]
    print('complete pairs: ', len(complete), '; all gap pairs with m <= 10 complete:',
          all(p in complete for p in gap_pairs(10)), '; m = 11 pairs complete:',
          sum(1 for p in allp if p[0] == 11 and p in complete), 'of', sum(1 for p in allp if p[0] == 11))
    print('incomplete pairs and their ell:', {p: sorted(per_pair[p]) for p in incomplete})
    print('missing triples with m <= 11:',
          [(m, S, ell) for m, S in gap_pairs(11) for ell in ells(S) if ell not in per_pair[(m, S)]])
    print('complete triples (m <= 10):', sum(len(ells(S)) for m, S in gap_pairs(10)),
          '; pairs:', sum(1 for _ in gap_pairs(10)))
    print('window triples with a verified witness:', sorted(window_done))
    print(f'Part D time {time.time() - t0:.1f}s', flush=True)


def npart(n, cache={}):
    """number of partitions of n"""
    if n in cache:
        return cache[n]
    p = [1] + [0] * n
    for x in range(1, n + 1):
        for y in range(x, n + 1):
            p[y] += p[y - x]
    for i in range(n + 1):
        cache[i] = p[i]
    return p[n]


# ---------------------------------------------------------------- Part E
def part_E():
    print('== Part E: gap/results.jsonl ==', flush=True)
    t0 = time.time()
    n = bad_R = bad_w = 0
    per_pair = Counter()
    seen = set()
    dup = Counter()
    per_vec = set()
    xc = Counter()
    for line in open(os.path.join(GAP, 'results.jsonl'), encoding='utf-8'):
        r = json.loads(line)
        n += 1
        m, ns = r['m'], r['n']
        S = sum(x - 1 for x in ns)
        ell = sum(1 for x in ns if x % 2 == 0)
        if S != r['Sigma'] or ell != r['ell'] or not in_gap(m, S) or min(ns) < 2:
            fail(f'E params {m} {ns}')
        key = (m, tuple(sorted(ns)))
        if key in seen:
            dup[key[0], S] += 1
        seen.add(key)
        R = closed_form(m, S, ell)
        if r['R'] != R or r['witness_N'] != R - 1:
            bad_R += 1
            fail(f'E R {m} {ns}')
        caps = {i + 1: ns[i] - 1 for i in range(len(ns))}
        err = check_colouring(R - 1, decode(r['witness']), m, caps)
        if err:
            bad_w += 1
            fail(f'E witness {m} {ns}: {err}')
        if key not in per_vec:
            per_vec.add(key)
            per_pair[(m, S)] += 1
        if 'xcheck' in r:
            xc[(r['xcheck'].get('result'), r['xcheck'].get('verified'))] += 1
    full = sorted(p for p in per_pair if per_pair[p] == npart(p[1]))
    part = sorted(p for p in per_pair if per_pair[p] != npart(p[1]))
    print(f'records {n}; distinct vectors {len(seen)}; repeated records {sum(dup.values())} '
          f'(by pair: {dict(dup)}); R vs closed form mismatches {bad_R}; witnesses failing the check {bad_w}')
    print('pairs with every vector n (n_i >= 2):', len(full), full)
    print('vectors in these pairs:', sum(per_pair[p] for p in full))
    print('pairs with a sample:', {p: f'{per_pair[p]}/{npart(p[1])}' for p in part})
    print('independent cross-checks (result, verified):', dict(xc), 'total', sum(xc.values()))
    print('vectors in all gap pairs with m <= 10:', sum(npart(S) for m, S in gap_pairs(10)))
    print(f'Part E time {time.time() - t0:.1f}s', flush=True)


# ---------------------------------------------------------------- Part F
def part_F(seed, MF):
    print('== Part F: constructions for Sigma+j2 odd, ell <= E(j2+1) (Impl. II of thm:matching) ==', flush=True)
    t0 = time.time()
    sys.path.insert(0, HERE)
    from matching_check import matching_lemma, ekey
    from lower1_check import petersen, rand_vec
    rng = random.Random(seed)
    stats = Counter()
    nok = 0
    cases = Counter()
    for m, S in gap_pairs(MF):
        p = q(m, S)
        j2, E, s = p['j2'], p['E'], p['s']
        if not (j2 > p['j1'] and (S + j2) % 2 == 1):
            continue
        Tp = p['Tp']
        cand = sorted({S % 2, Tp, max(S % 2, Tp - 2)} | {rng.randrange(S % 2, Tp + 1, 2) for _ in range(2)})
        for ell in cand:
            if ell > Tp:
                continue
            ns = rand_vec(S, ell, rng)
            N = S + j2
            try:
                Kg, M, case = matching_lemma(E, s + 2 - E, j2, rng, stats)
                assert Kg.N == N and len(Kg.A) == Tp
                d = [(x - 1) % 2 for x in ns]
                while sum(d) < Tp:
                    i = rng.choice([i for i in range(len(ns)) if d[i] + 2 <= ns[i] - 1])
                    d[i] += 2
                t = [(ns[i] - 1 - d[i]) // 2 for i in range(len(ns))]
                colour = {}
                V = Kg.V
                for i, x in enumerate(V):
                    for y in V[i + 1:]:
                        if not Kg.is_edge(x, y):
                            colour[ekey(x, y)] = 0
                Al = list(Kg.A)
                rng.shuffle(Al)
                pos = 0
                for i in range(len(ns)):
                    for _ in range(d[i]):
                        for e in M[Al[pos]]:
                            assert e not in colour
                            colour[e] = i + 1
                        pos += 1
                rest = [ekey(x, y) for i, x in enumerate(V) for y in V[i + 1:] if ekey(x, y) not in colour]
                facs = petersen(V, rest, rng)
                assert len(facs) == sum(t) == (S - Tp) // 2
                pos = 0
                for i in range(len(ns)):
                    for _ in range(t[i]):
                        for e in facs[pos]:
                            assert e not in colour
                            colour[e] = i + 1
                        pos += 1
                idx = {v: i for i, v in enumerate(V)}
                lab = []
                for x in range(N):
                    for y in range(x + 1, N):
                        lab.append(colour[ekey(V[x], V[y])])
                err = check_colouring(N, lab, m, {i + 1: ns[i] - 1 for i in range(len(ns))})
                assert not err, err
                nok += 1
                cases[case] += 1
            except Exception as ex:
                fail(f'F {m} {S} {ell} {ns}: {ex!r}')
    print(f'colourings of K_(Sigma+j2) built and verified: {nok}; cases of thm:matching used: {dict(cases)}')
    print(f'Part F time {time.time() - t0:.1f}s', flush=True)


# ---------------------------------------------------------------- Part G
def conjM_instance(parts, solver_name='cadical153'):
    """Conjecture M for the complete multipartite graph with the given part sizes (N odd, D <= N-L):
    find D pairwise edge-disjoint near-perfect matchings, vertex v missed exactly e_v times.
    Encoding (different from gap/common.py): the list of missed vertices is fixed in advance
    (v repeated e_v times; this is no loss of generality, as the matchings may be permuted), and
    matching r must be a perfect matching of K - w_r.  Returns (result, seconds)."""
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver
    N = sum(parts)
    L = min(parts)
    part_of = [i for i, p in enumerate(parts) for _ in range(p)]
    e = [parts[part_of[v]] - L for v in range(N)]
    D = sum(e)
    assert N % 2 == 1 and D <= N - L
    w = [v for v in range(N) for _ in range(e[v])]
    edges = [(x, y) for x in range(N) for y in range(x + 1, N) if part_of[x] != part_of[y]]
    inc = [[] for _ in range(N)]
    for i, (x, y) in enumerate(edges):
        inc[x].append(i)
        inc[y].append(i)
    pool = IDPool()
    X = lambda r, i: pool.id(('x', r, i))
    cl = []
    for i in range(len(edges)):
        if D > 1:
            cl += CardEnc.atmost([X(r, i) for r in range(D)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    for r in range(D):
        for v in range(N):
            lits = [X(r, i) for i in inc[v]]
            if v == w[r]:
                cl += [[-x] for x in lits]
            else:
                cl.append(lits)
                cl += CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.seqcounter).clauses
    t0 = time.time()
    with Solver(name=solver_name, bootstrap_with=cl) as s:
        ok = s.solve()
        model = set(l for l in s.get_model() if l > 0) if ok else None
    dt = time.time() - t0
    if not ok:
        return 'UNSAT', dt
    # verify independently of the encoding
    used = set()
    miss = Counter()
    for r in range(D):
        M = [edges[i] for i in range(len(edges)) if X(r, i) in model]
        cov = Counter()
        for (x, y) in M:
            if part_of[x] == part_of[y] or (x, y) in used:
                return 'BAD', dt
            used.add((x, y))
            cov[x] += 1
            cov[y] += 1
        if any(cov[v] > 1 for v in range(N)):
            return 'BAD', dt
        missed = [v for v in range(N) if cov[v] == 0]
        if len(missed) != 1:
            return 'BAD', dt
        miss[missed[0]] += 1
    if any(miss[v] != e[v] for v in range(N)):
        return 'BAD', dt
    return 'SAT-verified', dt


def int_partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in int_partitions(n - p, p):
            yield (p,) + rest


def part_G(NG):
    print('== Part G: Conjecture M, own SAT encoding ==', flush=True)
    try:
        import pysat  # noqa: F401
    except ImportError:
        print('PySAT not available: Part G skipped')
        return
    import pysat as _ps
    print('PySAT version', _ps.__version__, '; solver CaDiCaL 1.5.3 (cadical153)')
    t0 = time.time()
    # (1) the window triples with m <= 10, for the maximal-deficiency partition
    for (m, S, ell) in [(m, S, ell) for m, S in gap_pairs(10) for ell in ells(S) if in_window(m, S, ell)]:
        p = q(m, S)
        parts = [m - 1] * p['f'] + [p['j2'] + p['r']] + [p['j2']] * (p['s'] + 1 - p['f'])
        res, dt = conjM_instance(parts)
        print(f'window triple {(m, S, ell)}: partition {parts}, D* = {p["Dst"]}, Sigma = {S}: {res} ({dt:.1f}s)',
              flush=True)
        if res != 'SAT-verified':
            fail(f'G window {(m, S, ell)} {res}')
        else:
            VERIFIED_KSTAR.add((m, S))
    # (2) every complete multipartite graph of odd order N <= NG with at least two parts, D <= N-L
    #     and some part of size >= L+2 (the cases not covered by Theorem thm:matching)
    cnt = Counter()
    tmax = 0.0
    for N in range(3, NG + 1, 2):
        for parts in int_partitions(N):
            if len(parts) < 2:
                continue
            L = min(parts)
            D = sum(x * (x - L) for x in parts)
            if D > N - L or max(parts) < L + 2:
                continue
            res, dt = conjM_instance(list(parts))
            tmax = max(tmax, dt)
            cnt[(res, 'D=Sigma' if D == N - L else 'D<Sigma')] += 1
            if res != 'SAT-verified':
                fail(f'G conjecture M {parts} {res}')
    print(f'all complete multipartite graphs of odd order N <= {NG} with some part of size >= L+2 and '
          f'D <= N-L: {dict(cnt)}; total {sum(cnt.values())}; slowest {tmax:.1f}s')
    print(f'Part G time {time.time() - t0:.1f}s', flush=True)


# ---------------------------------------------------------------- Part H
VERIFIED_KSTAR = set()   # pairs (m, Sigma) whose graph K* was solved and checked (Part G, conjM_window.log)


def read_window_log():
    """pairs (m, Sigma) reported as SAT-verified in conjM_window.log (JSON lines)"""
    path = os.path.join(HERE, 'conjM_window.log')
    got = set()
    try:
        for line in open(path, encoding='utf-8'):
            line = line.strip()
            if line.startswith('{'):
                d = json.loads(line)
                if d.get('result') == 'SAT-verified':
                    got.add((d['m'], d['Sigma']))
    except OSError:
        print('conjM_window.log not found')
    return got


def table_rows(mmax=11, verified=frozenset()):
    """rows of Table tab:gap (Appendix app:gap), generated from the closed form"""
    rows = []
    for m, S in gap_pairs(mmax):
        p = q(m, S)
        lo = S % 2
        if p['j1'] >= p['j2']:
            case, dst = 'A', '--'
            val = f'${S + m - p["k"]}$'
        else:
            case = 'B'
            F = S + p['j2'] + 1
            if (S + p['j2']) % 2 == 0:
                dst = '--'
                val = f'${F}$'
            else:
                dst = f'${p["Dst"]}$'
                if p['Dst'] >= S or p['Dst'] < lo:
                    fail(f'H: D* out of range at {(m, S)}')
                a = f'$\\ell={lo}$' if p['Dst'] == lo else f'$\\ell\\le {p["Dst"]}$'
                b = f'$\\ell={S}$' if p['Dst'] + 2 == S else f'$\\ell\\ge {p["Dst"] + 2}$'
                val = f'${F}$ if {a}; ${F - 1}$ if {b}'
        w = [ell for ell in ells(S) if in_window(m, S, ell)]
        if w and (m, S) not in verified:
            fail(f'H: window entries of {(m, S)} without a verified K*')
        ws = ', '.join(f'{ell}' + ('$^{\\dagger}$' if (m, S) in verified else '$^{\\ddagger}$') for ell in w)
        rows.append(f'{m} & {S} & {p["s"]} & {p["k"]} & {case} & {p["j1"]} & {p["j2"]} & {dst} & '
                    f'{val} & {ws if ws else "--"}\\\\')
    return rows


def part_H(texpath):
    print('== Part H: Table tab:gap in the paper ==', flush=True)
    verified = VERIFIED_KSTAR | read_window_log()
    print('pairs (m,Sigma) with a verified K* (Part G and conjM_window.log):', sorted(verified))
    rows = table_rows(11, verified)
    print(f'{len(rows)} rows generated (all gap pairs with m <= 11)')
    for r in rows:
        print('  ' + r)
    try:
        tex = open(texpath, encoding='utf-8').read()
    except OSError:
        print('paper not found; comparison skipped')
        return
    a, b = '% BEGIN gap table rows', '% END gap table rows'
    if a not in tex or b not in tex:
        fail('H: table markers not found in the paper')
        return
    block = tex.split(a, 1)[1].split(b, 1)[0]
    got = [ln.strip() for ln in block.strip().splitlines() if ln.strip()]
    if got != rows:
        fail('H: the table in the paper differs from the generated rows')
        for x, y in zip(got, rows):
            if x != y:
                print('  paper:    ', x)
                print('  generated:', y)
                break
    else:
        print('the table in the paper agrees with the generated rows')


if __name__ == '__main__':
    MA = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    MB = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    SEED = int(sys.argv[3]) if len(sys.argv) > 3 else 2026
    MF = int(sys.argv[4]) if len(sys.argv) > 4 else 13
    NG = int(sys.argv[5]) if len(sys.argv) > 5 else 25
    print(f'parameters: MA={MA} MB={MB} SEED={SEED} MF={MF} NG={NG}')
    T0 = time.time()
    part_A(MA, MB)
    part_B(MB)
    part_C()
    part_D()
    part_E()
    part_F(SEED, MF)
    part_G(NG)
    part_H(os.path.join(HERE, '..', 'paper', 'main.tex'))
    print(f'TOTAL FAILURES: {len(FAILS)}')
    print(f'total time {time.time() - T0:.1f}s')
