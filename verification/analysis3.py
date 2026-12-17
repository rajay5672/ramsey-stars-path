"""Analysis 3 constructions: b = 1 (lifted 1-factorisation), greedy (Ore-type), and Case 3
(lifted factorisation + rerouting through R via a Konig edge colouring).
Option A (Gamma = K_{a+1}, g = L+1, needs a+1 even) and option B (Gamma = K_{2(a+1)} - P0,
g = (L+1)/2, needs L odd)."""
from common import E, mpart, bipartite_edge_colouring

INF = 'inf'


class Lifted:
    """Lifted 1-factorisation of Q = K_{(L+1) x (a+1)} on A u S_1 u {inf}."""

    def __init__(self, a, L, option):
        self.a, self.L, self.option = a, L, option
        n = a * (L + 1)
        self.n = n
        if option == 'A':
            assert (a + 1) % 2 == 0
            self.g = L + 1
            self.q = a  # Gamma = K_{a+1} on Z_a u {p0}
            self.tstar = None
            vmap = {}
            for x in range(a):
                for i in range(self.g):
                    vmap[(x, i)] = x * (L + 1) + i
            vmap[('p0', 0)] = INF
            for i in range(1, self.g):
                vmap[('p0', i)] = n + (i - 1)
        else:
            assert L % 2 == 1
            self.g = (L + 1) // 2
            g = self.g
            self.q = 2 * (a + 1) - 1  # Gamma vertices Z_q u {p0}
            q = self.q
            ts = 0
            self.tstar = ts
            vmap = {}
            # part S_1 u {inf} = blocks p0 and t*
            vmap[('p0', 0)] = INF
            for i in range(1, g):
                vmap[('p0', i)] = n + (i - 1)
            for i in range(g):
                vmap[(ts, i)] = n + (g - 1) + i
            # A-part d-1 = blocks t*-d, t*+d
            for d in range(1, (q - 1) // 2 + 1):
                lo, hi = (ts - d) % q, (ts + d) % q
                for i in range(g):
                    vmap[(lo, i)] = (d - 1) * (L + 1) + i
                    vmap[(hi, i)] = (d - 1) * (L + 1) + g + i
        self.vmap = vmap
        self.colours = [(t, s) for t in range(self.q) if t != self.tstar for s in range(self.g)]
        assert len(self.colours) == n

    def phi(self, t):
        """Oriented 1-factor Phi_t of K_{q+1}: list of (tail, head, length) with length 0 for p0-edge."""
        q = self.q
        out = [('p0', t, 0)]
        for d in range(1, (q - 1) // 2 + 1):
            out.append(((t - d) % q, (t + d) % q, d))
        return out

    def factor(self, t, s):
        g = self.g
        out = []
        for (x, y, d) in self.phi(t):
            for i in range(g):
                out.append(((x, i), (y, (i + s) % g), d))
        return out


def to_M(P):
    """Lemma R conversion from perfect matchings of G+inf."""
    M = {}
    for c, edges in P.items():
        infe = [e for e in edges if INF in e]
        assert len(infe) == 1
        v = infe[0][1] if infe[0][0] == INF else infe[0][0]
        assert v not in M
        M[v] = [E(*e) for e in edges if INF not in e]
    return M


def case_b1(a, L):
    """b = 1: 1-factorisation of K_{(L+1)x(a+1)}."""
    opt = 'A' if (a + 1) % 2 == 0 else 'B'
    Q = Lifted(a, L, opt)
    P = {}
    for (t, s) in Q.colours:
        P[(t, s)] = [(Q.vmap[u], Q.vmap[v]) for (u, v, d) in Q.factor(t, s)]
    return to_M(P)


def ore_perfect_matching(vertices, adj):
    """Constructive version of the Ore-type lemma in Analysis 3, Case 2."""
    mate = {}
    for u in vertices:
        if u in mate:
            continue
        for w in adj[u]:
            if w not in mate:
                mate[u] = w
                mate[w] = u
                break
    while True:
        un = [v for v in vertices if v not in mate]
        if not un:
            break
        assert len(un) >= 2
        u, w = un[0], un[1]
        if w in adj[u]:
            mate[u] = w
            mate[w] = u
            continue
        # some neighbour unmatched? (cannot be, else maximality) -- handle anyway
        done = False
        for z in adj[u]:
            if z not in mate:
                mate[u] = z; mate[z] = u; done = True; break
        if done:
            continue
        for z in adj[w]:
            if z not in mate:
                mate[w] = z; mate[z] = w; done = True; break
        if done:
            continue
        for p in list(mate):
            qq = mate[p]
            if p in adj[u] and qq in adj[w]:
                del mate[p]; del mate[qq]
                mate[u] = p; mate[p] = u; mate[w] = qq; mate[qq] = w
                done = True
                break
        if not done:
            raise RuntimeError("Ore switching failed: degree condition violated")
    return mate


def case_greedy(a, b, L):
    n = a * (L + 1)
    N = n + b * L
    assert b * L >= a * (L + 1) + 2 * L
    used = set()
    M = {}
    for v in range(n):
        verts = [x for x in range(N) if x != v]
        adj = {x: set() for x in verts}
        for x in verts:
            for y in verts:
                if x < y and mpart(a, L, x) != mpart(a, L, y) and (x, y) not in used:
                    adj[x].add(y); adj[y].add(x)
        # degree condition check (as in the proof)
        mind = min(len(adj[x]) for x in verts)
        assert 2 * mind >= len(verts) - 1, "Ore condition fails"
        mate = ore_perfect_matching(verts, adj)
        Mv = sorted(set(E(x, mate[x]) for x in verts))
        for e in Mv:
            used.add(e)
        M[v] = Mv
    return M


def choose_E(q, g, k, tstar=None):
    """Returns (w dict d->w_d, W function s->set) following the 'Choices that work' paragraph.
    Raises NotImplementedError in the residual case."""
    nd = (q - 1) // 2
    if k <= nd * g and (g % 2 == 1 or k % 2 == 0):
        w = {}
        rem = k
        for d in range(1, nd + 1):
            w[d] = min(g, rem)
            rem -= w[d]
        assert rem == 0
        return w, (lambda s: set())
    if k > nd * g:
        w = {d: g for d in range(1, nd + 1)}
        c2 = k - nd * g
        assert 1 <= c2 <= g - 1
        if 2 * c2 >= g:
            return w, (lambda s: set(range(1, c2 + 1)))
        if g % 2 == 1:
            def W(s):
                cand = [(s + j) % g for j in range(1, c2 + 1)]
                if 0 in cand:
                    cand = [(s + j) % g for j in range(1, c2 + 2)]
                    cand.remove(0)
                assert len(cand) == c2 and 0 not in cand
                return set(cand)
            return w, W
        raise NotImplementedError("g even, 2c2 < g: text underspecified")
    if g % 2 == 0 and k % 2 == 1 and k >= q:
        w = {}
        rem = k - 1
        for d in range(1, nd + 1):
            w[d] = min(g, rem)
            rem -= w[d]
        assert rem == 0 and all(x % 2 == 0 for x in w.values())
        return w, (lambda s: {s} if s != 0 else {1})
    raise NotImplementedError("residual case: g even, k odd, k < q")


def case3(a, b, L, option):
    n = a * (L + 1)
    N = n + b * L
    assert b >= 2 and b * L <= a * (L + 1) + 2 * L - 1
    assert ((b - 1) * L) % 2 == 0
    k = (b - 1) * L // 2
    Q = Lifted(a, L, option)
    q, g = Q.q, Q.g
    w, W = choose_E(q, g, k, Q.tstar)
    R = list(range(n + L, N))  # S_2 u ... u S_b
    assert len(R) == 2 * k
    Ej = {}
    Fj = {}
    for (t, s) in Q.colours:
        F = Q.factor(t, s)
        Fj[(t, s)] = F
        chosen = []
        for (u, v, d) in F:
            if d == 0:
                i = u[1]
                if i in W(s):
                    chosen.append((u, v))
            else:
                i = u[1]
                if (i - s) % g < w[d]:  # i in J_d + s
                    chosen.append((u, v))
        assert len(chosen) == k, (len(chosen), k)
        assert all(Q.vmap[x] != INF for e in chosen for x in e)
        Ej[(t, s)] = chosen
    # loads
    load = {}
    for c, ch in Ej.items():
        for e in ch:
            for x in e:
                load[x] = load.get(x, 0) + 1
    maxload = max(load.values()) if load else 0
    if maxload > 2 * k:
        raise RuntimeError(f"load {maxload} > 2k = {2*k}")
    # Konig colouring of (colours x vertices) with 2k labels
    bedges = []
    for c, ch in Ej.items():
        for e in ch:
            for x in e:
                bedges.append((('c', c), ('v', x)))
    lab = bipartite_edge_colouring(bedges, 2 * k)
    f = {}
    for idx, (cn, xn) in enumerate(bedges):
        f[(cn[1], xn[1])] = R[lab[idx]]
    P = {}
    for c in Q.colours:
        chosen = set(Ej[c])
        edges = []
        for (u, v, d) in Fj[c]:
            if (u, v) in chosen:
                edges.append(E(Q.vmap[u], f[(c, u)]))
                edges.append(E(Q.vmap[v], f[(c, v)]))
            else:
                x, y = Q.vmap[u], Q.vmap[v]
                edges.append((x, y) if INF in (x, y) else E(x, y))
        P[c] = edges
    return to_M(P), maxload


def construct(a, b, L):
    """Matching lemma via Analysis 3 only. Returns (M, method)."""
    if b == 1:
        return case_b1(a, L), 'b=1'
    if b * L >= a * (L + 1) + 2 * L:
        return case_greedy(a, b, L), 'greedy'
    if L % 2 == 0:
        return case3(a, b, L, 'A')[0], 'case3-A'
    if L % 4 == 1:
        return case3(a, b, L, 'B')[0], 'case3-B'
    # L = 3 mod 4: try option A (a odd) or B; may hit residual
    try:
        return case3(a, b, L, 'B')[0], 'case3-B(g even)'
    except NotImplementedError:
        if (a + 1) % 2 == 0:
            return case3(a, b, L, 'A')[0], 'case3-A(g even)'
        raise
