"""End-to-end check of Proposition prop:lower1 (good colouring of K_{S+m-2} when l <= T), following
the four steps of the proof literally, using the referee's own matching-lemma implementation."""
import random, sys, time
from collections import Counter, defaultdict
from matching_check import matching_lemma, ekey, lemma_K, INF


def petersen(V, edges, rng):
    adj = defaultdict(list)
    for idx, e in enumerate(edges):
        x, y = tuple(e)
        adj[x].append((y, idx)); adj[y].append((x, idx))
    degs = {len(adj[v]) for v in V}
    assert len(degs) == 1 and next(iter(degs)) % 2 == 0
    t = next(iter(degs)) // 2
    if t == 0:
        return []
    used = [False] * len(edges)
    ptr = Counter()
    arcs = []
    for s in V:
        stack = [s]
        path = []
        while stack:
            v = stack[-1]
            while ptr[v] < len(adj[v]) and used[adj[v][ptr[v]][1]]:
                ptr[v] += 1
            if ptr[v] == len(adj[v]):
                path.append(stack.pop())
            else:
                w, idx = adj[v][ptr[v]]
                used[idx] = True
                stack.append(w)
        path.reverse()
        for i in range(1, len(path)):
            arcs.append((path[i - 1], path[i]))
    assert len(arcs) == len(edges)
    out_adj = {v: set() for v in V}
    for x, y in arcs:
        assert y not in out_adj[x]
        out_adj[x].add(y)
    pms = lemma_K(list(V), out_adj, rng)
    facs = []
    for pm in pms:
        F = set(ekey(x, y) for x, y in pm.items())
        assert len(F) == len(V)  # 2-factor: |V| edges, each vertex degree 2
        deg = Counter(v for e in F for v in e)
        assert all(deg[v] == 2 for v in V)
        facs.append(F)
    return facs


def build(ns, m, rng, stats):
    S = sum(x - 1 for x in ns)
    s, k = divmod(S, m - 1)
    ell = sum(1 for x in ns if x % 2 == 0)
    T = (s + k + 2 - m) * (m - 1)
    assert m >= 5 and 2 <= k <= m - 2 and s + k >= m - 2 and (m + S) % 2 == 1 and ell <= T
    N = S + m - 2
    L, a, b = m - 2, s + k + 2 - m, m - k
    Kg, M, case = matching_lemma(a, b, L, rng, stats)
    assert Kg.N == N and len(Kg.A) == T
    # Step 1 budgets: random admissible choice
    d = [(x - 1) % 2 for x in ns]
    while sum(d) < T:
        i = rng.choice([i for i in range(len(ns)) if d[i] + 2 <= ns[i] - 1])
        d[i] += 2
    assert sum(d) == T
    t = [(ns[i] - 1 - d[i]) // 2 for i in range(len(ns))]
    colour = {}
    V = Kg.V
    for i, x in enumerate(V):
        for y in V[i + 1:]:
            if not Kg.is_edge(x, y):
                colour[ekey(x, y)] = 0
    Alist = list(Kg.A); rng.shuffle(Alist)
    pos = 0
    for i in range(len(ns)):
        for _ in range(d[i]):
            for e in M[Alist[pos]]:
                assert e not in colour
                colour[e] = i + 1
            pos += 1
    Zedges = [ekey(x, y) for i, x in enumerate(V) for y in V[i + 1:] if ekey(x, y) not in colour]
    facs = petersen(V, Zedges, rng)
    assert len(facs) == sum(t) == (S - T) // 2
    pos = 0
    for i in range(len(ns)):
        for _ in range(t[i]):
            for e in facs[pos]:
                assert e not in colour
                colour[e] = i + 1
            pos += 1
    # verify the good colouring directly
    assert len(colour) == N * (N - 1) // 2
    deg = Counter()
    adj0 = defaultdict(set)
    for e, c in colour.items():
        x, y = tuple(e)
        deg[(x, c)] += 1; deg[(y, c)] += 1
        if c == 0:
            adj0[x].add(y); adj0[y].add(x)
    for v in V:
        for i in range(len(ns)):
            assert deg[(v, i + 1)] <= ns[i] - 1
    seen = set()
    for v in V:
        if v in seen:
            continue
        comp = {v}; st = [v]
        while st:
            x = st.pop()
            for y in adj0[x]:
                if y not in comp:
                    comp.add(y); st.append(y)
        seen |= comp
        assert len(comp) <= m - 1
    return case


def rand_vec(S, ell, rng):
    # ell parts n_i - 1 odd, rest even >= 2
    if ell > S or (S - ell) % 2:
        return None
    odd = [1] * ell
    ev = []
    rem = S - ell
    while rem:
        r = rng.random()
        if odd and r < 0.4:
            odd[rng.randrange(len(odd))] += 2
        elif ev and r < 0.7:
            ev[rng.randrange(len(ev))] += 2
        else:
            ev.append(2)
        rem -= 2
    return [x + 1 for x in odd + ev]


if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
    stats = Counter(); cases = Counter(); n_ok = 0; fails = []
    t0 = time.time()
    for m in range(5, 12):
        for S in range(m, 75):
            s, k = divmod(S, m - 1)
            if not (2 <= k <= m - 2) or (m + S) % 2 == 0 or s + k < m - 2:
                continue
            T = (s + k + 2 - m) * (m - 1)
            ells = sorted(set([S % 2, T, max(S % 2, T - 2)] + [rng.randrange(S % 2, T + 1, 2) for _ in range(2)]))
            for ell in ells:
                if ell > T:
                    continue
                ns = rand_vec(S, ell, rng)
                if ns is None:
                    continue
                try:
                    cases[build(ns, m, rng, stats) + ('' if (m-3)**2 <= S+1 else ' [outside (m-3)^2 range]')] += 1
                    n_ok += 1
                except Exception as ex:
                    fails.append((ns, m, repr(ex)))
    print('prop lower1 colourings verified:', n_ok, 'fails:', len(fails), dict(cases), f'{time.time()-t0:.1f}s')
    for f in fails[:10]:
        print(f)
