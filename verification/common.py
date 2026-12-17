"""Shared graph tools for the referee check (no networkx)."""
import sys
sys.setrecursionlimit(100000)


def mpart(a, L, x):
    """Part index, same convention as the Lean statement."""
    if x < a * (L + 1):
        return x // (L + 1)
    return a + (x - a * (L + 1)) // L


def E(u, v):
    return (u, v) if u < v else (v, u)


def verify_matchings(a, b, L, M):
    """M: dict v -> iterable of edges (pairs) for every v in A=[0,a(L+1)).
    Checks: edges are G-edges (different parts), M_v is a matching covering exactly V minus {v},
    pairwise edge-disjoint. Returns (ok, message)."""
    n = a * (L + 1)
    N = n + b * L
    if set(M.keys()) != set(range(n)):
        return False, "keys of M are not exactly A"
    used = {}
    for v in range(n):
        cov = [0] * N
        for (x, y) in M[v]:
            if not (0 <= x < N and 0 <= y < N) or x == y:
                return False, f"bad vertex in M_{v}: {(x, y)}"
            if mpart(a, L, x) == mpart(a, L, y):
                return False, f"M_{v} uses non-edge {(x, y)} inside a part"
            e = E(x, y)
            if e in used:
                return False, f"edge {e} in both M_{used[e]} and M_{v}"
            used[e] = v
            cov[x] += 1
            cov[y] += 1
        for x in range(N):
            want = 0 if x == v else 1
            if cov[x] != want:
                return False, f"M_{v} covers vertex {x} {cov[x]} times (want {want})"
    return True, "ok"


# ---------------- bipartite matching / Lemma K ----------------

def bip_perfect_matching(left, adj):
    """left: list of left nodes; adj: dict left -> set of right nodes.
    Returns dict left->right perfect matching of left side (Hopcroft-Karp style via BFS/DFS).
    Raises if none."""
    match_r = {}
    match_l = {}

    def try_aug(u, seen):
        # iterative DFS for augmenting path
        stack = [(u, iter(adj[u]))]
        parent = {}
        while stack:
            x, it = stack[-1]
            advanced = False
            for y in it:
                if y in seen:
                    continue
                seen.add(y)
                if y not in match_r:
                    # augment back along the stack
                    path_y = y
                    for (xx, _) in reversed(stack):
                        prev = match_l.get(xx)
                        match_l[xx] = path_y
                        match_r[path_y] = xx
                        path_y = prev
                    return True
                stack.append((match_r[y], iter(adj[match_r[y]])))
                advanced = True
                break
            if not advanced:
                stack.pop()
        return False

    for u in left:
        if not try_aug(u, set()):
            raise RuntimeError("no perfect matching (Hall fails)")
    return match_l


def lemma_K(left, adj):
    """Split a k-regular bipartite graph (simple) into k perfect matchings.
    adj: dict left -> set(right). Returns list of dicts left->right."""
    adj = {u: set(vs) for u, vs in adj.items()}
    degs = {len(vs) for vs in adj.values()}
    assert len(degs) == 1, "not regular on the left"
    k = degs.pop()
    # check right regularity
    rdeg = {}
    for u in left:
        for y in adj[u]:
            rdeg[y] = rdeg.get(y, 0) + 1
    assert set(rdeg.values()) <= {k}, "not regular on the right"
    out = []
    for _ in range(k):
        pm = bip_perfect_matching(left, adj)
        out.append(pm)
        for u, y in pm.items():
            adj[u].discard(y)
    return out


# ---------------- Lemma E (Kempe equalisation) ----------------

def lemma_E(colouring, t, q):
    """colouring: dict edge->colour in range(t), proper. Total edges must be t*q.
    Returns a proper colouring with every class of size exactly q (Kempe swaps)."""
    col = dict(colouring)
    assert len(col) == t * q
    at = {}  # at[(v,c)] = edge
    for e, c in col.items():
        for v in e:
            assert (v, c) not in at, "input colouring not proper"
            at[(v, c)] = e
    size = [0] * t
    for c in col.values():
        size[c] += 1
    steps = 0
    while True:
        big = [c for c in range(t) if size[c] > q]
        if not big:
            break
        i = big[0]
        j = next(c for c in range(t) if size[c] < q)
        # components of i/j subgraph: find a path with one more i-edge than j-edges.
        # Endpoints of such a path: vertices incident to an i-edge and no j-edge, at both ends.
        found = None
        seen_edges = set()
        for e, c in list(col.items()):
            if c != i or e in seen_edges:
                continue
            # walk the component containing e
            comp = [e]
            seen_edges.add(e)
            # extend from both ends
            for start in e:
                v = start
                cur = e
                while True:
                    other_c = j if col[cur] == i else i
                    nxt = at.get((v, other_c))
                    if nxt is None or nxt in seen_edges:
                        break
                    seen_edges.add(nxt)
                    comp.append(nxt)
                    v = nxt[0] if nxt[1] == v else nxt[1]
                    cur = nxt
            ni = sum(1 for f in comp if col[f] == i)
            nj = len(comp) - ni
            if ni == nj + 1:
                found = comp
                break
        assert found is not None, "Kempe: no unbalanced path found (contradicts Lemma E proof)"
        for f in found:
            for v in f:
                del at[(v, col[f])]
        for f in found:
            col[f] = j if col[f] == i else i
        for f in found:
            for v in f:
                assert (v, col[f]) not in at
                at[(v, col[f])] = f
        size[i] -= 1
        size[j] += 1
        steps += 1
    return col


# ---------------- Konig bipartite edge colouring ----------------

def bipartite_edge_colouring(edges, ncol):
    """edges: list of (u, v) with u in left (tagged), v in right (tagged); nodes must be hashable and
    left/right disjoint. Max degree <= ncol. Returns dict edge_index -> colour in range(ncol).
    Alternating-path algorithm (Konig)."""
    at = {}  # (node, colour) -> (edge index)
    colour = {}

    def free(x):
        for c in range(ncol):
            if (x, c) not in at:
                return c
        raise RuntimeError("degree exceeds ncol")

    for idx, (u, v) in enumerate(edges):
        al = free(u)
        be = free(v)
        if (v, al) in at:
            # swap al/be along the path starting at v with colour al
            path = []
            x = v
            c = al
            while (x, c) in at:
                ei = at[(x, c)]
                path.append(ei)
                a_, b_ = edges[ei]
                x = b_ if a_ == x else a_
                c = be if c == al else al
            for ei in path:
                for y in edges[ei]:
                    del at[(y, colour[ei])]
            for ei in path:
                colour[ei] = be if colour[ei] == al else al
            for ei in path:
                for y in edges[ei]:
                    assert (y, colour[ei]) not in at
                    at[(y, colour[ei])] = ei
            assert (u, al) not in at, "path reached u (impossible in bipartite graph)"
        colour[idx] = al
        at[(u, al)] = idx
        at[(v, al)] = idx
    return colour


# ---------------- Petersen 2-factorisation ----------------

def two_factorise(vertices, edges):
    """edges: list of pairs, graph 2t-regular simple. Returns list of t edge-lists, each a 2-factor.
    Euler orientation of each component + Lemma K on out/in bipartite graph."""
    adj = {v: [] for v in vertices}
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    degs = {len(adj[v]) for v in vertices}
    assert len(degs) == 1 and next(iter(degs)) % 2 == 0, f"not even-regular: {degs}"
    t = next(iter(degs)) // 2
    if t == 0:
        return []
    used = [False] * len(edges)
    ptr = {v: 0 for v in vertices}
    orient = []  # (tail, head)
    for s in vertices:
        if ptr[s] >= len(adj[s]):
            continue
        # Hierholzer
        stack = [(s, None)]
        circuit = []
        while stack:
            v, ein = stack[-1]
            while ptr[v] < len(adj[v]) and used[adj[v][ptr[v]][1]]:
                ptr[v] += 1
            if ptr[v] == len(adj[v]):
                stack.pop()
                circuit.append((v, ein))
            else:
                w, idx = adj[v][ptr[v]]
                used[idx] = True
                stack.append((w, idx))
        # circuit is reversed list of (vertex, edge used to arrive)
        circuit.reverse()
        for pos in range(1, len(circuit)):
            orient.append((circuit[pos - 1][0], circuit[pos][0]))
    assert len(orient) == len(edges)
    badj = {v: set() for v in vertices}
    for (x, y) in orient:
        assert y not in badj[x]
        badj[x].add(y)
    pms = lemma_K(list(vertices), badj)
    out = []
    for pm in pms:
        f = [E(x, y) for x, y in pm.items()]
        out.append(f)
    # check each is a 2-factor
    for f in out:
        d = {v: 0 for v in vertices}
        for (x, y) in f:
            d[x] += 1
            d[y] += 1
        assert all(d[v] == 2 for v in vertices)
        assert len(set(f)) == len(f)
    return out
