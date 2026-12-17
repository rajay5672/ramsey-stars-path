"""Referee's own implementation of Theorem 5.2 (matching lemma) and Prop. lower1, written from
the text of main.tex only. Randomises every free choice the text allows ("choose any ...")."""
import random, sys, time
from collections import Counter, defaultdict

sys.setrecursionlimit(1000000)
INF = ('inf',)


def ekey(u, v):
    return frozenset((u, v))


# ---------- generic tools ----------
def bip_pm(left, adj):
    """perfect matching of left side; adj: left -> set(right). Kuhn's algorithm (iterative)."""
    mr = {}
    for u in left:
        # BFS-based augmenting path
        prev = {}
        frontier = [u]
        seenr = set()
        found = None
        while frontier and found is None:
            nxt = []
            for x in frontier:
                for y in adj[x]:
                    if y in seenr:
                        continue
                    seenr.add(y)
                    prev[y] = x
                    if y not in mr:
                        found = y
                        break
                    nxt.append(mr[y])
                if found is not None:
                    break
            frontier = nxt
        if found is None:
            raise RuntimeError('Hall fails')
        y = found
        while True:
            x = prev[y]
            oldy = next((yy for yy, xx in mr.items() if xx == x), None) if x != u else None
            mr[y] = x
            if x == u:
                break
            y = oldy
    return {x: y for y, x in mr.items()}


def lemma_K(left, adj, rng):
    adj = {u: set(v) for u, v in adj.items()}
    k = len(next(iter(adj.values())))
    assert all(len(v) == k for v in adj.values())
    rd = Counter(y for u in left for y in adj[u])
    assert all(c == k for c in rd.values())
    out = []
    for _ in range(k):
        order = list(left); rng.shuffle(order)
        pm = bip_pm(order, adj)
        out.append(pm)
        for u, y in pm.items():
            adj[u].discard(y)
    return out


def lemma_E(col, t_colours, q):
    """Kempe equalisation exactly as in the proof of Lemma E. col: edge(frozenset)->colour."""
    col = dict(col)
    assert len(col) == len(t_colours) * q
    at = {}
    for e, c in col.items():
        for v in e:
            assert (v, c) not in at
            at[(v, c)] = e
    size = Counter(col.values())
    while True:
        over = [c for c in t_colours if size[c] > q]
        if not over:
            break
        al = over[0]
        be = next(c for c in t_colours if size[c] < q)
        done = False
        seen = set()
        for e0, c0 in list(col.items()):
            if c0 not in (al, be) or e0 in seen:
                continue
            comp = {e0}
            stack = [e0]
            while stack:
                e = stack.pop()
                for v in e:
                    for c in (al, be):
                        f = at.get((v, c))
                        if f is not None and f not in comp:
                            comp.add(f); stack.append(f)
            seen |= comp
            na = sum(1 for f in comp if col[f] == al)
            nb = len(comp) - na
            if na == nb + 1:
                for f in comp:
                    for v in f:
                        del at[(v, col[f])]
                for f in comp:
                    col[f] = be if col[f] == al else al
                for f in comp:
                    for v in f:
                        assert (v, col[f]) not in at
                        at[(v, col[f])] = f
                size[al] -= 1; size[be] += 1
                done = True
                break
        assert done, 'no unbalanced Kempe path'
    return col


def konig(edges, colours):
    """proper edge colouring of a bipartite multigraph-free graph with max degree <= len(colours)."""
    at = {}
    colour = {}
    for idx, (u, v) in enumerate(edges):
        fu = next(c for c in colours if (u, c) not in at)
        fv = next(c for c in colours if (v, c) not in at)
        if (v, fu) in at:
            path = []
            x, c = v, fu
            while (x, c) in at:
                ei = at[(x, c)]
                path.append(ei)
                a_, b_ = edges[ei]
                x = b_ if a_ == x else a_
                c = fv if c == fu else fu
            for ei in path:
                for y in edges[ei]:
                    del at[(y, colour[ei])]
            for ei in path:
                colour[ei] = fv if colour[ei] == fu else fu
            for ei in path:
                for y in edges[ei]:
                    assert (y, colour[ei]) not in at
                    at[(y, colour[ei])] = ei
        assert (u, fu) not in at and (v, fu) not in at
        colour[idx] = fu
        at[(u, fu)] = idx; at[(v, fu)] = idx
    return colour


def ore_pm(verts, adj):
    """Perfect matching via the switching argument in the proof of Lemma lem:ore."""
    mate = {}
    for u in verts:
        if u in mate:
            continue
        for w in adj[u]:
            if w not in mate:
                mate[u] = w; mate[w] = u; break
    while True:
        un = [v for v in verts if v not in mate]
        if not un:
            return mate
        u, w = un[0], un[1]
        if w in adj[u]:
            mate[u] = w; mate[w] = u; continue
        z = next((z for z in adj[u] if z not in mate), None)
        if z is not None:
            mate[u] = z; mate[z] = u; continue
        z = next((z for z in adj[w] if z not in mate), None)
        if z is not None:
            mate[w] = z; mate[z] = w; continue
        assert len(adj[u]) + len(adj[w]) >= len(verts) - 1, 'Ore condition violated'
        done = False
        for p in list(mate):
            qq = mate[p]
            if p in adj[u] and qq in adj[w]:
                del mate[p]; del mate[qq]
                mate[u] = p; mate[p] = u; mate[w] = qq; mate[qq] = w
                done = True; break
        assert done, 'switch not found'


# ---------- the complete multipartite graph ----------
class KGraph:
    def __init__(self, a, b, L):
        self.a, self.b, self.L = a, b, L
        self.A = [('A', x, s) for x in range(a) for s in range(L + 1)]
        self.B = [('B', j, k) for j in range(b) for k in range(L)]
        self.V = self.A + self.B
        self.N = len(self.V)

    def part(self, v):
        return (v[0], v[1])

    def is_edge(self, u, v):
        if u == INF or v == INF:
            o = v if u == INF else u
            return o[0] == 'A'
        return self.part(u) != self.part(v)


def verify(Kg, P_or_M):
    """P_or_M: dict v -> set of edges (M_v). Checks the conclusion of the matching lemma."""
    used = {}
    assert set(P_or_M) == set(Kg.A)
    for v, M in P_or_M.items():
        cov = Counter()
        for e in M:
            x, y = tuple(e)
            assert INF not in e and Kg.is_edge(x, y), ('non-edge', e)
            assert e not in used, ('shared edge', e)
            used[e] = v
            cov[x] += 1; cov[y] += 1
        for x in Kg.V:
            assert cov[x] == (0 if x == v else 1), ('cover', v, x, cov[x])
    return True


def reform(Kg, Ps):
    """Lemma reform: perfect matchings of K^+ -> M_v."""
    M = {}
    for P in Ps:
        cov = Counter()
        for e in P:
            x, y = tuple(e)
            assert Kg.is_edge(x, y)
            cov[x] += 1; cov[y] += 1
        assert all(cov[x] == 1 for x in Kg.V + [INF]) and len(cov) == Kg.N + 1
        inf_e = [e for e in P if INF in e]
        assert len(inf_e) == 1
        v = next(x for x in inf_e[0] if x != INF)
        assert v not in M
        M[v] = set(e for e in P if INF not in e)
    return M


# ---------- L odd ----------
def holey(b, L):
    mu = {}
    for i in range(b):
        mi = [(j, jp) for j in range(b) for jp in range(j + 1, b) if (j + jp) % b == (2 * i) % b]
        for u in range(L):
            mu[(i, u)] = set(ekey(('B', j, k), ('B', jp, (k + u) % L)) for (j, jp) in mi for k in range(L))
    return mu


def L_odd(Kg, rng):
    a, b, L = Kg.a, Kg.b, Kg.L
    p = L + 1
    n = a * p
    if n < b * L:
        case = 'odd-1'
        Cset = [(c1, c2) for c1 in range(a) for c2 in range(p)]
        col = {}
        for x in range(a):
            for y in range(x + 1, a):
                for s in range(p):
                    for t in range(p):
                        col[ekey(('A', x, s), ('A', y, t))] = ((x + y) % a, (t - s) % p)
        # properness of the initial colouring
        seen = set()
        for e, c in col.items():
            for v in e:
                assert (v, c) not in seen, 'sum colouring not proper'
                seen.add((v, c))
        col = lemma_E(col, Cset, (n - p) // 2)
        F = defaultdict(set)
        for e, c in col.items():
            F[c].add(e)
        C = {}
        for c in Cset:
            cov = set(v for e in F[c] for v in e)
            C[c] = set(Kg.A) - cov
            assert len(C[c]) == p
        pis = lemma_K(Cset, C, rng)
        inj_targets = [(i, u) for i in range(b) for u in range(L)]
        rng.shuffle(inj_targets)
        mu = holey(b, L)
        Ps = []
        for idx, c in enumerate(Cset):
            f, u = inj_targets[idx]
            P = set(F[c])
            P.add(ekey(INF, pis[0][c]))
            for kap in range(1, L + 1):
                P.add(ekey(pis[kap][c], ('B', f, kap - 1)))
            P |= mu[(f, u)]
            Ps.append(P)
        return reform(Kg, Ps), case
    else:
        case = 'odd-2'
        w = b * L + 1
        d = n - w
        phi = lambda x: ('A', x % a, x // a)
        cand = [t for t in range(1, n // 2) if t % a != 0]
        assert len(cand) == (n - p) // 2
        ts = rng.sample(cand, d // 2)
        D = set()
        for t in ts:
            D.add(t % n); D.add((-t) % n)
        assert len(D) == d
        col = {}
        for x in range(n):
            for t in D:
                y = (x + t) % n
                assert x % a != y % a
                col[ekey(x, y)] = (x + y) % n
        Cset = list(range(n))
        col = lemma_E(col, Cset, d // 2)
        F = defaultdict(set)
        for e, c in col.items():
            F[c].add(e)
        C = {}
        for c in Cset:
            cov = set(v for e in F[c] for v in e)
            C[c] = set(range(n)) - cov
            assert len(C[c]) == w
        pis = lemma_K(Cset, C, rng)
        Bl = list(Kg.B); rng.shuffle(Bl)
        Ps = []
        for c in Cset:
            P = set(ekey(phi(x), phi(y)) for (x, y) in (tuple(e) for e in F[c]))
            P.add(ekey(INF, phi(pis[0][c])))
            for kap in range(1, b * L + 1):
                P.add(ekey(phi(pis[kap][c]), Bl[kap - 1]))
            Ps.append(P)
        return reform(Kg, Ps), case


# ---------- L even ----------
def L_even(Kg, rng, stats):
    a, b, L = Kg.a, Kg.b, Kg.L
    g = L + 1
    n = a * g
    assert a % 2 == 1

    def qv(y, i):  # Q-vertex -> K^+ vertex
        if y == 'p0':
            return INF if i == 0 else ('B', 0, i - 1)
        return ('A', y, i)

    def Phi(t):
        out = [('p0', t, 0)]
        for d in range(1, (a - 1) // 2 + 1):
            out.append(((t - d) % a, (t + d) % a, d))
        return out

    J = [(t, s) for t in range(a) for s in range(g)]

    def factor(t, s):
        return [((y, i), (yp, (i + s) % g), d) for (y, yp, d) in Phi(t) for i in range(g)]

    # sanity: lifted 1-factorisation partitions E(Q)
    if b == 1:
        Ps = [set(ekey(qv(*u), qv(*v)) for (u, v, d) in factor(t, s)) for (t, s) in J]
        stats['even-1'] += 1
        return reform(Kg, Ps), 'even-1'
    if b * L >= n + 2 * L:
        stats['even-2'] += 1
        M = {}
        used = set()
        order = list(Kg.A); rng.shuffle(order)
        for v in order:
            verts = [x for x in Kg.V if x != v]
            adj = {x: set() for x in verts}
            for i, x in enumerate(verts):
                for y in verts[i + 1:]:
                    if Kg.is_edge(x, y) and ekey(x, y) not in used:
                        adj[x].add(y); adj[y].add(x)
            assert min(len(s) for s in adj.values()) >= (b - 1) * L - 1
            mate = ore_pm(verts, adj)
            Mv = set(ekey(x, mate[x]) for x in verts)
            used |= Mv
            M[v] = Mv
        return M, 'even-2'
    # Case 3
    h = (b - 1) * L // 2
    assert 1 <= h <= (a + 1) * g // 2 - 1
    Y = [('B', j, k) for j in range(1, b) for k in range(L)]
    assert len(Y) == 2 * h
    nd = (a - 1) // 2
    if h <= (a - 1) * g // 2:
        sub = 'alpha'
        # random w_d in {0..g} with sum h
        wd = {d: 0 for d in range(1, nd + 1)}
        rem = h
        while rem:
            d = rng.randrange(1, nd + 1)
            if wd[d] < g:
                wd[d] += 1; rem -= 1
        r = 0
        W = {s: set() for s in range(g)}
    else:
        sub = 'beta'
        wd = {d: g for d in range(1, nd + 1)}
        r = h - (a - 1) * g // 2
        W = {}
        for s in range(g):
            lst = [(s + j) % g for j in range(1, r + 1)]
            if 0 in lst:
                lst = [(s + j) % g for j in range(1, r + 2)]
                lst.remove(0)
            W[s] = set(lst)
            assert len(W[s]) == r and 0 not in W[s]
    stats['even-3-' + sub] += 1
    E = {}
    for (t, s) in J:
        Ej = []
        for (u, v, d) in factor(t, s):
            i = u[1]
            if d == 0:
                if i in W[s]:
                    Ej.append((u, v))
            else:
                if (i - s) % g < wd[d]:
                    Ej.append((u, v))
        assert len(Ej) == h
        assert all(x != ('p0', 0) for e in Ej for x in e)
        E[(t, s)] = Ej
    load = Counter(x for Ej in E.values() for e in Ej for x in e)
    # check the paper's load formulas
    for (y, i), ld in load.items():
        if y == 'p0':
            gam = sum(1 for s in range(g) if i in W[s])
            assert ld == a * gam
        else:
            dl = sum(1 for s in range(g) if (i - s) % g in W[s])
            assert ld == 2 * (h - r) + dl
    assert max(load.values()) <= 2 * h, 'load too big'
    bedges = [(('j', j), ('z', x)) for j, Ej in E.items() for e in Ej for x in e]
    colouring = konig(bedges, list(range(2 * h)))
    f = {}
    for idx, (jn, zn) in enumerate(bedges):
        f[(jn[1], zn[1])] = Y[colouring[idx]]
    Ps = []
    for j in J:
        chosen = set(E[j])
        P = set()
        for (u, v, d) in factor(*j):
            if (u, v) in chosen:
                P.add(ekey(qv(*u), f[(j, u)]))
                P.add(ekey(qv(*v), f[(j, v)]))
            else:
                P.add(ekey(qv(*u), qv(*v)))
        Ps.append(P)
    return reform(Kg, Ps), 'even-3-' + sub


def matching_lemma(a, b, L, rng, stats):
    Kg = KGraph(a, b, L)
    if a == 0:
        return Kg, {}, 'a=0'
    if L % 2 == 1:
        M, case = L_odd(Kg, rng)
        stats[case] += 1
    else:
        M, case = L_even(Kg, rng, stats)
    verify(Kg, M)
    return Kg, M, case


if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    stats = Counter()
    t0 = time.time()
    # (1) the 1,617-triple even sweep from Section 8 (counts only), plus our own construction on a subset
    cnt = Counter()
    for L in range(2, 15, 2):
        for a in range(1, 22, 2):
            for b in range(1, 22):
                n = a * (L + 1)
                g = L + 1
                if b == 1:
                    cnt['1'] += 1
                elif b * L >= n + 2 * L:
                    cnt['2'] += 1
                else:
                    h = (b - 1) * L // 2
                    cnt['3a' if h <= (a - 1) * g // 2 else '3b'] += 1
    print('L even sweep counts (paper: 77/565/975 = 852 alpha + 123 beta):', dict(cnt), sum(cnt.values()))
    cnt = 0
    for L in range(1, 14, 2):
        for b in range(1, 16, 2):
            for a in range(1, 16):
                if (a * (L + 1) + b * L) % 2 == 1:
                    cnt += 1
    print('L odd sweep size (paper: 840):', cnt)
    # (2) run our implementation
    triples = []
    for L in range(1, 9):
        for a in range(1, 10):
            for b in range(1, 12):
                if (a * (L + 1) + b * L) % 2 == 1:
                    triples.append((a, b, L))
    extra = [(5, 3, 3), (15, 3, 3), (9, 9, 11), (11, 13, 3), (7, 17, 7), (13, 1, 13), (21, 2, 2), (3, 2, 14),
             (1, 2, 2), (1, 3, 2), (1, 5, 2), (3, 7, 4), (5, 9, 6), (9, 4, 10), (1, 1, 1), (1, 3, 1), (2, 1, 1),
             (11, 6, 12), (7, 2, 10), (19, 3, 4)]
    triples += extra
    fails = 0
    for (a, b, L) in triples:
        try:
            matching_lemma(a, b, L, rng, stats)
        except Exception as ex:
            fails += 1
            print('FAIL', (a, b, L), type(ex).__name__, ex)
    print('matching lemma: triples', len(triples), 'fails', fails, dict(stats), f'{time.time()-t0:.1f}s')
