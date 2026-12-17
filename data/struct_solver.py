"""Structural solver for R(K_{1,n_1},...,K_{1,n_c},P_m), m >= 5.

Level 1 (theory: Dirac 1952, every connected graph with min degree d has a path
on min(n, 2d+1) vertices): at N = Sigma+m-2 every admissible path-colour graph
G has min degree >= m-3, so every component is K_{m-2} or K_{m-1} minus a
matching.  We enumerate all such G up to isomorphism.
Level 2 (computation): for each G, SAT-decide whether the complement H splits
into c subgraphs with max degree <= n_i - 1.  Every SAT answer is turned into an
explicit colouring of K_N and checked by direct.verify (no theory).

Also: lower-bound witnesses at N = Sigma+m-3 using G = disjoint union of cliques.
"""
import itertools, sys, time, multiprocessing as mp
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153, Glucose4
from direct import verify


def comps_to_graph(comps):
    """comps: list of (size, removed_matching_size). Returns N, set of G-edges."""
    Gedges = set()
    start = 0
    for size, t in comps:
        vs = list(range(start, start + size))
        removed = set((vs[2 * r], vs[2 * r + 1]) for r in range(t))
        for a, b in itertools.combinations(vs, 2):
            if (a, b) not in removed:
                Gedges.add((a, b))
        start += size
    return start, Gedges


def decompose(ns, N, Gedges, conflict_budget=None):
    """SAT: colour edges of complement of G with c colours, colour i max degree ns[i]-1.
    Returns ('SAT', colouring) / ('UNSAT', None) / ('UNKNOWN', None)."""
    c = len(ns)
    Hedges = [(u, v) for u in range(N) for v in range(u + 1, N) if (u, v) not in Gedges]
    pool = IDPool()
    X = {(e, i): pool.id(('x', e, i)) for e in Hedges for i in range(c)}
    s = Cadical153()
    for e in Hedges:
        s.add_clause([X[(e, i)] for i in range(c)])
        for a in range(c):
            for b in range(a + 1, c):
                s.add_clause([-X[(e, a)], -X[(e, b)]])
    inc = [[] for _ in range(N)]
    for e in Hedges:
        inc[e[0]].append(e); inc[e[1]].append(e)
    for v in range(N):
        for i in range(c):
            lits = [X[(e, i)] for e in inc[v]]
            bd = ns[i] - 1
            if bd >= len(lits):
                continue
            enc = CardEnc.atmost(lits=lits, bound=bd, vpool=pool, encoding=EncType.seqcounter)
            for cl in enc.clauses:
                s.add_clause(cl)
    ok = s.solve()
    res = None
    if ok:
        model = set(l for l in s.get_model() if l > 0)
        col = {}
        for e in Hedges:
            col[e] = [i for i in range(c) if X[(e, i)] in model][0]
        for e in Gedges:
            col[e] = c
        res = ('SAT', col)
    else:
        res = ('UNSAT', None)
    s.delete()
    return res


def structures_at(m, N):
    """All G (up to iso) on N vertices whose components are K_{m-2} or K_{m-1}-M_t."""
    out = []
    tmax = (m - 1) // 2
    for b in range(N // (m - 1) + 1):
        rest = N - b * (m - 1)
        if rest % (m - 2):
            continue
        a = rest // (m - 2)
        for ts in itertools.combinations_with_replacement(range(tmax + 1), b):
            comps = [(m - 2, 0)] * a + [(m - 1, t) for t in ts]
            out.append((a, b, ts, comps))
    return out


def deficient_count(comps, m):
    return sum(size - 2 * t for size, t in comps if size == m - 1)


def parity_ok(ns, N, D):
    """Handshake: colour i degree sum = N(n_i-1) - |D_i| must be even, sum |D_i| = D,
    0 <= |D_i|.  Feasible count vector exists?"""
    req = [(N * (n - 1)) % 2 for n in ns]  # |D_i| must have this parity
    base = sum(req)
    return D >= base and (D - base) % 2 == 0


def clique_witness(ns, m, N):
    """Try G = disjoint union of cliques (sizes between N-Sigma and m-1) to find a colouring."""
    Sigma = sum(n - 1 for n in ns)
    lo = max(1, N - Sigma)
    sizes = list(range(lo, m))
    tried = 0
    def parts(n, mx):
        if n == 0:
            yield []
            return
        for p in range(min(n, mx), lo - 1, -1):
            for rest in parts(n - p, p):
                yield [p] + rest
    for P in parts(N, m - 1):
        tried += 1
        comps = [(p, 0) for p in P]
        _, Gedges = comps_to_graph(comps)
        st, col = decompose(ns, N, Gedges)
        if st == 'SAT':
            ok, msg = verify(ns, m, N, col)
            assert ok, msg
            return P, col
        if tried > 40:
            break
    return None, None


def analyse(ns, m):
    Sigma = sum(n - 1 for n in ns)
    N = Sigma + m - 2
    rec = {'ns': tuple(ns), 'm': m, 'Sigma': Sigma}
    # upper bound structures at Sigma+m-1: G must be union of K_{m-1}
    rec['ub_structs'] = ((Sigma + m - 1) % (m - 1) == 0)
    found = None
    details = []
    for a, b, ts, comps in structures_at(m, N):
        D = deficient_count(comps, m)
        pok = parity_ok(ns, N, D)
        _, Gedges = comps_to_graph(comps)
        if pok:
            st, col = decompose(ns, N, Gedges)
        else:
            st, col = 'PARITY-UNSAT', None
        if st == 'SAT':
            ok, msg = verify(ns, m, N, col)
            assert ok, msg
        details.append((a, b, ts, D, pok, st))
        if st == 'SAT' and found is None:
            found = (a, b, ts)
        if st == 'SAT' and not pok:
            raise RuntimeError('parity says impossible but SAT found?!')
    rec['details'] = details
    rec['parity_feasible_but_unsat'] = [d for d in details if d[4] and d[5] != 'SAT']
    if found is not None:
        rec['R'] = Sigma + m - 1
        rec['witness'] = found
    else:
        P, col = clique_witness(ns, m, N - 1)
        if P is None:
            rec['R'] = None
            rec['note'] = 'no witness at Sigma+m-3 from clique unions'
        else:
            rec['R'] = Sigma + m - 2
            rec['witness'] = ('cliques', tuple(P))
    return rec


if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]
    m = int(sys.argv[2])
    print(analyse(ns, m))
