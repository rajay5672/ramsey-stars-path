"""Explicit construction of Analysis 4 (L odd, b odd), implemented literally from the text."""
from common import E, lemma_E, lemma_K, mpart

INF = 'inf'


def holey_factors(a, b, L):
    """Lemma HF: returns dict (i,u) -> list of B-edges (vertex ids)."""
    n = a * (L + 1)
    vid = lambda j, s: n + j * L + (s % L)
    mu = {}
    for i in range(b):
        m_i = [(j, k) for j in range(b) for k in range(j + 1, b) if (j + k) % b == (2 * i) % b]
        for u in range(L):
            mu[(i, u)] = [E(vid(j, s), vid(k, s + u)) for (j, k) in m_i for s in range(L)]
    return mu


def construct(a, b, L):
    assert L % 2 == 1 and b % 2 == 1 and a >= 1
    p = L + 1
    n = a * p
    N = n + b * L
    assert N % 2 == 1
    Col = list(range(n))
    P = {}
    if n < b * L:
        # (a) colour K_A edges by (i+j mod a, t-s mod p)
        cid = {}
        colouring = {}
        for x in range(n):
            for y in range(x + 1, n):
                i, s = divmod(x, p)
                j, t = divmod(y, p)
                if i == j:
                    continue
                if i > j:
                    i, s, j, t = j, t, i, s
                c = ((i + j) % a, (t - s) % p)
                if c not in cid:
                    cid[c] = len(cid)
                colouring[(x, y)] = c
        # map colour pairs to 0..n-1 (all n pairs (Z_a x Z_p) are available as colour names)
        allc = [(u, v) for u in range(a) for v in range(p)]
        idx = {c: k for k, c in enumerate(allc)}
        colouring = {e: idx[c] for e, c in colouring.items()}
        q = (n - p) // 2
        col = lemma_E(colouring, n, q)
        F = {c: [] for c in Col}
        for e, c in col.items():
            F[c].append(e)
        # (b) missed sets
        C = {}
        for c in Col:
            cov = set(v for e in F[c] for v in e)
            C[c] = set(range(n)) - cov
            assert len(C[c]) == p
        # (c) Lambda p-regular, Lemma K
        pis = lemma_K(Col, C)  # list of p dicts colour -> A-vertex
        assert len(pis) == p
        # (d) injection c -> (f(c), u(c))
        inj = [(i, u) for i in range(b) for u in range(L)][:n]
        mu = holey_factors(a, b, L)
        for c in Col:
            f, u = inj[c]
            edges = list(F[c])
            edges.append((INF, pis[0][c]))
            for k in range(1, L + 1):
                edges.append(E(pis[k][c], n + f * L + (k - 1)))
            edges.extend(mu[(f, u)])
            P[c] = edges
    else:
        w = b * L + 1
        d = n - w
        assert d % 2 == 0 and 0 <= d <= n - p
        # (a) Z_n <-> A: x -> (x mod a) p + floor(x/a)
        phi = lambda x: (x % a) * p + (x // a)
        # (b) pick d/2 integers in [1, n/2-1] not divisible by a
        cand = [t for t in range(1, n // 2) if t % a != 0]
        assert len(cand) == (n - p) // 2, (len(cand), (n - p) // 2)
        T = cand[: d // 2]
        D = set()
        for t in T:
            D.add(t % n)
            D.add((-t) % n)
        assert len(D) == d
        # (c),(d) Cayley graph coloured by x+y
        colouring = {}
        for x in range(n):
            for t in D:
                y = (x + t) % n
                if x < y:
                    assert (x % a) != (y % a)
                    colouring[(x, y)] = (x + y) % n
        col = lemma_E(colouring, n, d // 2)
        F = {c: [] for c in Col}
        for (x, y), c in col.items():
            F[c].append(E(phi(x), phi(y)))
        C = {}
        for c in Col:
            cov = set(v for e in F[c] for v in e)
            C[c] = set(range(n)) - cov
            assert len(C[c]) == w
        pis = lemma_K(Col, C)
        assert len(pis) == w
        Bl = list(range(n, N))
        for c in Col:
            edges = list(F[c])
            edges.append((INF, pis[0][c]))
            for k in range(1, b * L + 1):
                edges.append(E(pis[k][c], Bl[k - 1]))
            P[c] = edges
    # Lemma R: convert perfect matchings of H=G+inf into M_v
    M = {}
    for c in Col:
        infe = [e for e in P[c] if INF in e]
        assert len(infe) == 1, "P_c must contain exactly one inf-edge"
        v = infe[0][1] if infe[0][0] == INF else infe[0][0]
        assert v not in M, "two colours use the same inf-edge"
        M[v] = [e for e in P[c] if INF not in e]
    return M
