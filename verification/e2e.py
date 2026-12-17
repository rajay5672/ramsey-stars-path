"""End-to-end: build the colouring of K_{S+m-2} from Analysis 2 (+ matching lemma) when l <= T,
and the Part-3 colouring of K_{S+m-3} (Hoffman-Rodger step done by SAT) when l > T.
Verify directly: colour i has max degree <= n_i - 1; path colour has all components <= m-1 vertices."""
import sys, random, time, json
from common import E, mpart, two_factorise, verify_matchings
import analysis3, analysis4


def params(ns, m):
    S = sum(n - 1 for n in ns)
    s, k = divmod(S, m - 1)
    ell = sum(1 for n in ns if n % 2 == 0)
    inrange = (m >= 5 and 2 <= k <= m - 2 and m <= S and (m - 3) ** 2 <= S + 1 and (m + S) % 2 == 1)
    T = (s + k + 2 - m) * (m - 1)
    return S, s, k, ell, T, inrange


def check_colouring(N, col, ns, m):
    """col: dict (x,y) x<y -> colour; colours 0..c-1 stars, c = path."""
    c = len(ns)
    for x in range(N):
        for y in range(x + 1, N):
            if (x, y) not in col:
                return False, f"edge {(x, y)} uncoloured"
    if len(col) != N * (N - 1) // 2:
        return False, "extra edges"
    deg = [[0] * (c + 1) for _ in range(N)]
    padj = [[] for _ in range(N)]
    for (x, y), i in col.items():
        deg[x][i] += 1
        deg[y][i] += 1
        if i == c:
            padj[x].append(y)
            padj[y].append(x)
    for v in range(N):
        for i in range(c):
            if deg[v][i] > ns[i] - 1:
                return False, f"star K_1,{ns[i]} in colour {i} at {v}"
    seen = [False] * N
    for v in range(N):
        if seen[v]:
            continue
        comp = [v]
        seen[v] = True
        st = [v]
        while st:
            x = st.pop()
            for y in padj[x]:
                if not seen[y]:
                    seen[y] = True
                    comp.append(y)
                    st.append(y)
        if len(comp) >= m:
            return False, f"path-colour component of size {len(comp)} >= m"
    return True, "ok"


def matchings(a, b, L):
    if a == 0:
        return {}
    if L % 2 == 1:
        return analysis4.construct(a, b, L)
    M, how = analysis3.construct(a, b, L)
    return M


def build_caseA(ns, m):
    S, s, k, ell, T, inrange = params(ns, m)
    assert inrange and ell <= T
    c = len(ns)
    N = S + m - 2
    L = m - 2
    a = s + k + 2 - m
    b = m - k
    assert a * (L + 1) + b * L == N
    n = a * (L + 1)
    assert n == T
    M = matchings(a, b, L)
    if a:
        ok, msg = verify_matchings(a, b, L, M)
        assert ok, msg
    # budgets (Step 1)
    d = [(x - 1) % 2 for x in ns]
    tot = sum(d)
    assert tot == ell
    i = 0
    while tot < n:
        if d[i] + 2 <= ns[i] - 1:
            d[i] += 2
            tot += 2
        else:
            i += 1
    assert tot == n
    tt = [(ns[i] - 1 - d[i]) // 2 for i in range(c)]
    col = {}
    for x in range(N):
        for y in range(x + 1, N):
            if mpart(a, L, x) == mpart(a, L, y):
                col[(x, y)] = c
    # assign matchings: colour i gets d_i of them
    Alist = list(range(n))
    pos = 0
    for i in range(c):
        for _ in range(d[i]):
            v = Alist[pos]
            pos += 1
            for e in M[v]:
                assert e not in col
                col[e] = i
    # remainder R, 2t-regular
    Redges = [(x, y) for x in range(N) for y in range(x + 1, N) if (x, y) not in col]
    tfs = two_factorise(list(range(N)), Redges)
    assert len(tfs) == sum(tt) == (S - n) // 2
    pos = 0
    for i in range(c):
        for _ in range(tt[i]):
            for e in tfs[pos]:
                assert e not in col
                col[e] = i
            pos += 1
    return N, col


def build_caseB(ns, m, time_limit=60):
    """Part 3: N = S+m-3, blocks of sizes in {m-3,m-2,m-1}; edge-colour H with Delta colours by SAT."""
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    S, s, k, ell, T, inrange = params(ns, m)
    c = len(ns)
    N = S + m - 3
    assert N % 2 == 0
    p = next(p for p in range(1, N + 1) if p * (m - 3) <= N <= p * (m - 1))
    sizes = [m - 3] * p
    rem = N - p * (m - 3)
    for j in range(p):
        add = min(2, rem)
        sizes[j] += add
        rem -= add
    assert rem == 0
    part = []
    for j, sz in enumerate(sizes):
        part += [j] * sz
    Hed = [(x, y) for x in range(N) for y in range(x + 1, N) if part[x] != part[y]]
    Delta = N - min(sizes)
    assert Delta <= S
    pool = IDPool()
    X = lambda e, j: pool.id((e, j))
    sol = Cadical153()
    inc = [[] for _ in range(N)]
    for e in Hed:
        inc[e[0]].append(e); inc[e[1]].append(e)
        sol.add_clause([X(e, j) for j in range(Delta)])
    for v in range(N):
        for j in range(Delta):
            lits = [X(e, j) for e in inc[v]]
            for cl in CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.seqcounter).clauses:
                sol.add_clause(cl)
    # symmetry breaking: edges at vertex 0 get distinct fixed colours
    for idx, e in enumerate(inc[0]):
        sol.add_clause([X(e, idx)])
    assert sol.solve(), "no Delta-edge-colouring found (Hoffman-Rodger would be violated)"
    model = set(l for l in sol.get_model() if l > 0)
    ecol = {e: next(j for j in range(Delta) if X(e, j) in model) for e in Hed}
    # group matchings: colour i gets <= n_i - 1 of them
    grp = {}
    j = 0
    for i in range(c):
        for _ in range(ns[i] - 1):
            if j < Delta:
                grp[j] = i
                j += 1
    col = {}
    for x in range(N):
        for y in range(x + 1, N):
            col[(x, y)] = c if part[x] == part[y] else grp[ecol[(x, y)]]
    return N, col


def random_vector(S, ell_target, rng):
    """Random n-vector with sum(n_i - 1) = S and exactly ell_target even n_i (if possible)."""
    for _ in range(2000):
        parts = []
        rem = S
        # even n_i <-> n_i - 1 odd
        odd_parts = []
        for _ in range(ell_target):
            odd_parts.append(1)
        rem -= ell_target
        if rem < 0 or rem % 2:
            return None
        # distribute rem in pairs over odd parts or new even parts (n_i odd <-> n_i-1 even >= 2)
        evens = []
        while rem > 0:
            r = rng.random()
            if odd_parts and r < 0.5:
                j = rng.randrange(len(odd_parts))
                odd_parts[j] += 2
            elif evens and r < 0.75:
                j = rng.randrange(len(evens))
                evens[j] += 2
            else:
                evens.append(2)
            rem -= 2
        ns = [x + 1 for x in odd_parts + evens]
        rng.shuffle(ns)
        return ns
    return None


if __name__ == '__main__':
    rng = random.Random(12345)
    t0 = time.time()
    statsA = {}
    statsB = {}
    failures = []
    maxN = int(sys.argv[1]) if len(sys.argv) > 1 else 70
    perS = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    doB = (len(sys.argv) <= 3) or sys.argv[3] != 'noB'
    for m in range(5, int(sys.argv[4]) if len(sys.argv) > 4 else 13):
        for S in range(m, maxN):
            S_, s, k, _, _, inr = params([S + 1], m)
            if not inr:
                continue
            T = (s + k + 2 - m) * (m - 1)
            # case A vectors: ell = T (boundary), ell = 0/1, and random in between
            ells = sorted(set([T, S % 2, max(S % 2, T - 2)] +
                              [rng.randrange(S % 2, T + 1, 2) for _ in range(perS)]))
            for ell in ells:
                if ell > T or ell > S or (S - ell) % 2:
                    continue
                ns = random_vector(S, ell, rng)
                if ns is None:
                    continue
                S2, s2, k2, ell2, T2, inr2 = params(ns, m)
                assert inr2 and ell2 == ell and ell2 <= T2
                try:
                    N, col = build_caseA(ns, m)
                    ok, msg = check_colouring(N, col, ns, m)
                except Exception as ex:
                    ok, msg = False, f"exception {type(ex).__name__}: {ex}"
                statsA[m] = statsA.get(m, 0) + 1
                if not ok:
                    failures.append(('A', ns, m, msg))
            # case B vectors (ell > T): small N only (SAT)
            if doB and S + m - 3 <= 26:
                for ell in range(T + 2, min(S, T + 7) + 1, 2):
                    ns = random_vector(S, ell, rng)
                    if ns is None:
                        continue
                    S2, s2, k2, ell2, T2, inr2 = params(ns, m)
                    assert ell2 > T2
                    try:
                        N, col = build_caseB(ns, m)
                        ok, msg = check_colouring(N, col, ns, m)
                    except Exception as ex:
                        ok, msg = False, f"exception {type(ex).__name__}: {ex}"
                    statsB[m] = statsB.get(m, 0) + 1
                    if not ok:
                        failures.append(('B', ns, m, msg))
    print("case A (l<=T) colourings of K_{S+m-2} built and verified, by m:", statsA)
    print("case B (l>T) colourings of K_{S+m-3} built and verified, by m:", statsB)
    print("failures:", len(failures))
    for f in failures[:30]:
        print(f)
    print(f"time {time.time()-t0:.1f}s")
