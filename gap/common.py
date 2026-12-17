"""Shared code for the gap computation: R(K_{1,n_1},...,K_{1,n_c},P_m) with
m >= 5, s >= 1, 2 <= k <= m-2, s+k < m-2 (Sigma = s(m-1)+k).

Notation: b_i = n_i - 1 (star caps), Sigma = sum b_i, ell = #{i : b_i odd} = #{i : n_i even}.
A colouring of K_N is 'good' if colour 0 is P_m-free and colour i has max degree <= b_i.

Contents
  * partitions / deficiency bookkeeping for clique-union colour-0 graphs
  * build_K(parts): the complete multipartite complement of a disjoint union of cliques
  * finest_decomposition(): split K into ell matchings (each vertex v missed by at most
    e_v = |part(v)| - (N - Sigma) of them; found by SAT) plus t=(Sigma-ell)/2 subgraphs of
    max degree <= 2 (Euler orientation + Konig edge colouring, no search).  Merging gives a
    decomposition for EVERY vector with the same (Sigma, ell).
  * verify_colouring(): independent check of a full colouring of K_N.
"""
import itertools, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


# ---------------------------------------------------------------- arithmetic
def sk(m, S):
    return divmod(S, m - 1)


def in_gap(m, S):
    s, k = sk(m, S)
    return m >= 5 and s >= 1 and 2 <= k <= m - 2 and s + k < m - 2


def gap_pairs(mmax, mmin=5):
    for m in range(mmin, mmax + 1):
        for S in range(m, (m - 1) * (m - 1)):
            if in_gap(m, S):
                yield m, S


def int_partitions(n, mx=None):
    """All partitions of n into positive parts (non-increasing)."""
    if mx is None:
        mx = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, mx), 0, -1):
        for rest in int_partitions(n - p, p):
            yield (p,) + rest


def bounded_partitions(N, lo, hi):
    """All partitions of N into parts in [lo, hi] (non-increasing tuples)."""
    def rec(n, mx):
        if n == 0:
            yield ()
            return
        for p in range(min(n, mx), lo - 1, -1):
            for rest in rec(n - p, p):
                yield (p,) + rest
    if lo < 1:
        lo = 1
    yield from rec(N, hi)


def deficiency(parts, j):
    """D = sum over vertices of (|part| - j) = sum q(q-j)."""
    return sum(q * (q - j) for q in parts)


def max_deficiency(N, lo, hi):
    """max of sum q(q-lo) over partitions of N into parts in [lo, hi] (DP); None if none."""
    best = [None] * (N + 1)
    best[0] = 0
    for x in range(1, N + 1):
        b = None
        for q in range(lo, min(hi, x) + 1):
            if best[x - q] is not None:
                v = best[x - q] + q * (q - lo)
                if b is None or v > b:
                    b = v
        best[x] = b
    return best[N]


def formula(m, S, ell):
    """Conjectured exact value in the gap (closed form; see NOTES.txt)."""
    s, k = sk(m, S)
    j1 = m - 1 - k
    j2 = S // (s + 1)
    if j1 >= j2:
        return S + j1 + 1, dict(case='A', J=j1, j1=j1, j2=j2)
    E = S - (s + 1) * j2
    u = m - 1 - j2
    Dstar = j2 * E + u * u * (E // u) + (E % u) ** 2
    if (S + j2) % 2 == 0 or ell <= Dstar:
        return S + j2 + 1, dict(case='B1', J=j2, j1=j1, j2=j2, E=E, u=u, Dstar=Dstar)
    return S + j2, dict(case='B2', J=j2 - 1, j1=j1, j2=j2, E=E, u=u, Dstar=Dstar)


def criterion(m, S, ell):
    """General 'clique criterion' (valid for every m>=5 where Dirac applies at J+1):
    J = max{ j : S+j has a partition into parts in [j, m-1] with (S+j even or maxD >= ell) }.
    Returns (S+J+1, J)."""
    J = None
    for j in range(1, m - 1):
        N = S + j
        best = max_deficiency(N, j, m - 1)
        if best is None:
            continue
        if N % 2 == 0 or best >= ell:
            J = j
    return S + J + 1, J


def upper_bound_certificate(m, S, ell, N):
    """Certificate that K_N has no good colouring, via Dirac + clique reduction + counting.
    Returns dict(ok=bool, reason=..., partitions=[(parts, D), ...])."""
    d = N - 1 - S
    if not (d >= 2 and 2 * d + 1 >= m):
        return dict(ok=False, reason=f'Dirac not applicable (d={d})')
    j = N - S
    parts = [(P, deficiency(P, j)) for P in bounded_partitions(N, j, m - 1)]
    if not parts:
        return dict(ok=True, reason=f'no partition of N={N} into parts in [{j},{m-1}]', partitions=[])
    if N % 2 == 1 and all(D < ell for P, D in parts):
        return dict(ok=True, reason=f'N={N} odd and every partition has D < ell={ell}',
                    partitions=[[list(P), D] for P, D in parts])
    return dict(ok=False, reason='a partition passes the counting test',
                partitions=[[list(P), D] for P, D in parts])


def choose_partition(m, S, N):
    """Partition of N into parts in [N-S, m-1] maximising the deficiency D (ties: fewest parts,
    then lexicographically largest)."""
    j = N - S
    best = None
    for P in bounded_partitions(N, max(j, 1), m - 1):
        key = (deficiency(P, j), -len(P), P)
        if best is None or key > best[0]:
            best = (key, P)
    return None if best is None else best[1]


# ---------------------------------------------------------------- graphs
def build_K(parts):
    """Vertices 0..N-1, consecutive blocks are the parts. Returns N, part_of, edge list (u<v)."""
    part_of = []
    for idx, q in enumerate(parts):
        part_of += [idx] * q
    N = len(part_of)
    edges = [(u, v) for u in range(N) for v in range(u + 1, N) if part_of[u] != part_of[v]]
    return N, part_of, edges


# ---------------------------------------------------------------- SAT: ell matchings
def find_matchings(N, edges, ex, ell, solver='cadical153', time_limit=None):
    """ell pairwise edge-disjoint matchings of the graph (N, edges) such that every vertex v is
    missed by at most ex[v] of them.  Returns (list of matchings or None, stats)."""
    t0 = time.time()
    stats = dict(ell=ell, vars=0, clauses=0)
    if ell == 0:
        stats['time'] = 0.0
        return [], stats
    pool = IDPool()
    inc = [[] for _ in range(N)]
    for ei, (u, v) in enumerate(edges):
        inc[u].append(ei); inc[v].append(ei)
    Y = lambda ei, r: pool.id(('y', ei, r))
    clauses = []
    enc = EncType.seqcounter
    # each edge in at most one matching
    for ei in range(len(edges)):
        lits = [Y(ei, r) for r in range(ell)]
        if len(lits) > 1:
            clauses += CardEnc.atmost(lits=lits, bound=1, vpool=pool, encoding=enc).clauses
    # each matching: at most one edge at each vertex
    for v in range(N):
        for r in range(ell):
            lits = [Y(ei, r) for ei in inc[v]]
            if len(lits) > 1:
                clauses += CardEnc.atmost(lits=lits, bound=1, vpool=pool, encoding=enc).clauses
    # coverage
    for v in range(N):
        if ex[v] <= 0:
            for r in range(ell):
                clauses.append([Y(ei, r) for ei in inc[v]])
        elif ex[v] < ell:
            cov = [pool.id(('c', v, r)) for r in range(ell)]
            for r in range(ell):
                clauses.append([-cov[r]] + [Y(ei, r) for ei in inc[v]])
            # at most ex[v] of the cov are false
            clauses += CardEnc.atmost(lits=[-c for c in cov], bound=ex[v], vpool=pool, encoding=enc).clauses
    # symmetry breaking: a vertex v0 covered by every matching.  The matchings are
    # interchangeable, so WLOG the index of v0's edge increases with r.  (Version 1 of this file
    # fixed matching r to contain the r-th edge at v0; that is only valid when deg(v0) = ell and
    # could give false UNSAT otherwise.  It never affected a SAT answer, and every SAT answer is
    # verified independently.)
    full = [v for v in range(N) if ex[v] <= 0]
    if full and len(inc[full[0]]) >= ell:
        v0 = full[0]
        d0 = len(inc[v0])
        if d0 == ell:
            for r in range(ell):
                clauses.append([Y(inc[v0][r], r)])
        else:
            for r in range(ell - 1):
                for i in range(d0):
                    clauses.append([-Y(inc[v0][i], r)] + [Y(inc[v0][i2], r + 1) for i2 in range(i + 1, d0)])
    s = Solver(name=solver, bootstrap_with=clauses)
    stats['vars'] = pool.top
    stats['clauses'] = len(clauses)
    if time_limit:
        import threading
        timer = threading.Timer(time_limit, s.interrupt)
        timer.start()
        ok = s.solve_limited(expect_interrupt=True)
        timer.cancel()
    else:
        ok = s.solve()
    if ok is None:
        s.delete()
        stats['time'] = round(time.time() - t0, 3)
        stats['result'] = 'UNKNOWN'
        return None, stats
    st = s.accum_stats() or {}
    stats.update({k: st.get(k) for k in ('conflicts', 'decisions', 'propagations') if k in st})
    res = None
    if ok:
        model = s.get_model()
        pos = set(l for l in model if l > 0)
        res = [[] for _ in range(ell)]
        for ei in range(len(edges)):
            for r in range(ell):
                if Y(ei, r) in pos:
                    res[r].append(edges[ei])
    s.delete()
    stats['time'] = round(time.time() - t0, 3)
    stats['result'] = 'SAT' if ok else 'UNSAT'
    return res, stats


# ---------------------------------------------------------------- splitting max-degree-2t graphs
def euler_orient(N, edges):
    """Orient edges so that every vertex has |in - out| <= 1 (Euler circuits after adding a
    dummy vertex joined to the odd-degree vertices). Returns list of arcs (u, v)."""
    adj = [[] for _ in range(N + 1)]
    E = list(edges)
    deg = [0] * N
    for (u, v) in edges:
        deg[u] += 1; deg[v] += 1
    dummy = N
    odd = [v for v in range(N) if deg[v] % 2]
    for v in odd:
        E.append((v, dummy))
    for ei, (u, v) in enumerate(E):
        adj[u].append((v, ei)); adj[v].append((u, ei))
    used = [False] * len(E)
    ptr = [0] * (N + 1)
    arcs = []
    for start in range(N + 1):
        # Hierholzer, iterative, records traversal direction of each edge
        stack = [start]
        while stack:
            x = stack[-1]
            while ptr[x] < len(adj[x]) and used[adj[x][ptr[x]][1]]:
                ptr[x] += 1
            if ptr[x] == len(adj[x]):
                stack.pop()
            else:
                y, ei = adj[x][ptr[x]]
                used[ei] = True
                if ei < len(edges):
                    arcs.append((x, y))
                stack.append(y)
    assert len(arcs) == len(edges)
    return arcs


def bipartite_edge_colour(nl, nr, bedges, ncol):
    """Proper edge colouring of a bipartite (multi)graph with max degree <= ncol using ncol
    colours (Konig, alternating-path recolouring). bedges: list of (l, r)."""
    atL = [dict() for _ in range(nl)]  # colour -> edge index
    atR = [dict() for _ in range(nr)]
    col = [None] * len(bedges)
    for ei, (l, r) in enumerate(bedges):
        a = next(c for c in range(ncol) if c not in atL[l])
        b = next(c for c in range(ncol) if c not in atR[r])
        if a not in atR[r]:
            col[ei] = a; atL[l][a] = ei; atR[r][a] = ei
            continue
        # swap a/b along the alternating path starting at r with colour a
        path = []
        side, x, c = 'R', r, a
        while True:
            at = atR if side == 'R' else atL
            if c not in at[x]:
                break
            e2 = at[x][c]
            path.append(e2)
            l2, r2 = bedges[e2]
            if side == 'R':
                side, x = 'L', l2
            else:
                side, x = 'R', r2
            c = b if c == a else a
        for e2 in path:
            l2, r2 = bedges[e2]
            del atL[l2][col[e2]]; del atR[r2][col[e2]]
        for e2 in path:
            l2, r2 = bedges[e2]
            nc = b if col[e2] == a else a
            col[e2] = nc
            atL[l2][nc] = e2; atR[r2][nc] = e2
        assert a not in atR[r] and a not in atL[l]
        col[ei] = a; atL[l][a] = ei; atR[r][a] = ei
    return col


def split_degree2(N, edges, t):
    """Split a graph with max degree <= 2t into t subgraphs of max degree <= 2."""
    if t == 0:
        assert not edges
        return []
    arcs = euler_orient(N, edges)
    col = bipartite_edge_colour(N, N, arcs, t)
    pieces = [[] for _ in range(t)]
    for (u, v), c in zip(arcs, col):
        pieces[c].append((min(u, v), max(u, v)))
    return pieces


# ---------------------------------------------------------------- full witness
def finest_decomposition(parts, S, ell, solver='cadical153'):
    """Decompose K = complement of the clique union `parts` (N - S = j) into ell matchings and
    t=(S-ell)/2 max-degree-2 pieces. Returns (matchings, pieces, stats) or (None, None, stats)."""
    N, part_of, edges = build_K(parts)
    j = N - S
    ex = [parts[part_of[v]] - j for v in range(N)]
    assert min(ex) >= 0 and (S - ell) % 2 == 0
    Ms, stats = find_matchings(N, edges, ex, ell, solver=solver)
    if Ms is None:
        return None, None, stats
    used = set(e for M in Ms for e in M)
    rest = [e for e in edges if e not in used]
    t = (S - ell) // 2
    pieces = split_degree2(N, rest, t)
    return Ms, pieces, stats


def assemble(ns, parts, Ms, pieces):
    """Colour K_N: colour 0 inside parts (the path colour), colours 1..c from matchings/pieces.
    Returns dict edge->colour with colours 0..c (0 = path colour)."""
    bs = [n - 1 for n in ns]
    N, part_of, edges = build_K(parts)
    col = {}
    for u in range(N):
        for v in range(u + 1, N):
            if part_of[u] == part_of[v]:
                col[(u, v)] = 0
    mi = iter(Ms); pi = iter(pieces)
    for i, b in enumerate(bs, start=1):
        if b % 2:
            for e in next(mi):
                col[e] = i
        for _ in range(b // 2):
            for e in next(pi):
                col[e] = i
    assert next(mi, None) is None and next(pi, None) is None
    assert len(col) == N * (N - 1) // 2
    return col


def verify_colouring(ns, m, N, col):
    """Independent check. col: dict (u,v)->colour, 0 = path colour, i>=1 star colour i
    (cap ns[i-1]-1). Checks completeness, star degrees, and that every colour-0 component has
    at most m-1 vertices (so colour 0 contains no P_m)."""
    c = len(ns)
    if len(col) != N * (N - 1) // 2:
        return False, 'incomplete'
    deg = [[0] * (c + 1) for _ in range(N)]
    parent = list(range(N))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for (u, v), i in col.items():
        if not (0 <= u < v < N) or not (0 <= i <= c):
            return False, f'bad entry {(u, v)}:{i}'
        deg[u][i] += 1; deg[v][i] += 1
        if i == 0:
            parent[find(u)] = find(v)
    for v in range(N):
        for i in range(1, c + 1):
            if deg[v][i] > ns[i - 1] - 1:
                return False, f'vertex {v} colour {i} degree {deg[v][i]} > {ns[i-1]-1}'
    sizes = {}
    for v in range(N):
        r = find(v); sizes[r] = sizes.get(r, 0) + 1
    if max(sizes.values()) > m - 1:
        return False, f'colour-0 component of size {max(sizes.values())} >= m'
    return True, f'ok (colour-0 components {sorted(sizes.values(), reverse=True)})'


def colouring_string(N, col):
    """Compact witness: colours of edges (0,1),(0,2),...,(N-2,N-1) in lexicographic order,
    as a base-36-ish list joined by ','."""
    return ','.join(str(col[(u, v)]) for u in range(N) for v in range(u + 1, N))


# ---------------------------------------------------------------- Vizing (Misra-Gries)
def misra_gries(N, edges):
    """Proper edge colouring with at most Delta+1 colours (Misra & Gries 1992).
    Returns list of colour classes (matchings)."""
    adj = [set() for _ in range(N)]
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    Delta = max((len(a) for a in adj), default=0)
    ncol = Delta + 1
    at = [dict() for _ in range(N)]   # colour -> neighbour
    col = {}

    def key(a, b):
        return (a, b) if a < b else (b, a)

    def free(x):
        for c in range(ncol):
            if c not in at[x]:
                return c
        raise RuntimeError('no free colour')

    def setc(a, b, c):
        old = col.get(key(a, b))
        if old is not None:
            del at[a][old]; del at[b][old]
        if c is not None:
            col[key(a, b)] = c; at[a][c] = b; at[b][c] = a
        else:
            col.pop(key(a, b), None)

    for (u0, v0) in edges:
        u, v = u0, v0
        # maximal fan at u starting with v
        F = [v]; inF = {v}
        while True:
            last = F[-1]
            nxt = None
            for x in adj[u]:
                if x in inF:
                    continue
                cx = col.get(key(u, x))
                if cx is not None and cx not in at[last]:
                    nxt = x; break
            if nxt is None:
                break
            F.append(nxt); inF.add(nxt)
        c = free(u); d = free(F[-1])
        # invert the cd-path from u (it starts with a d-edge, since c is free at u)
        path = []
        x, cur = u, d
        while cur in at[x]:
            y = at[x][cur]
            path.append((x, y, cur))
            x, cur = y, (c if cur == d else d)
        for (a, b, cc) in path:
            setc(a, b, None)
        for (a, b, cc) in path:
            setc(a, b, d if cc == c else c)
        # find w in F with d free on w and F[0..w] still a fan
        widx = None
        for i in range(len(F)):
            if i > 0:
                ci = col.get(key(u, F[i]))
                if ci is None or ci in at[F[i - 1]]:
                    break
            if d not in at[F[i]]:
                widx = i; break
        assert widx is not None
        # rotate
        for i in range(widx):
            ci1 = col[key(u, F[i + 1])]
            setc(u, F[i + 1], None)
            setc(u, F[i], ci1)
        setc(u, F[widx], d)
    classes = [[] for _ in range(ncol)]
    for e, c in col.items():
        classes[c].append(e)
    assert sum(len(cl) for cl in classes) == len(edges)
    return [cl for cl in classes if cl]


def vizing_decomposition(parts, S, ell):
    """Finest-format decomposition from a proper edge colouring with q <= S classes:
    first ell classes are the 'matchings' (padded with empty ones), the remaining classes are
    paired into max-degree-2 pieces.  Valid whenever Delta(K)+1 <= S (Vizing)."""
    N, part_of, edges = build_K(parts)
    classes = misra_gries(N, edges)
    if len(classes) > S:
        return None, None
    t = (S - ell) // 2
    classes = classes + [[] for _ in range(ell + 2 * t - len(classes))]
    Ms = classes[:ell]
    rest = classes[ell:]
    pieces = [rest[2 * i] + rest[2 * i + 1] for i in range(t)]
    return Ms, pieces
