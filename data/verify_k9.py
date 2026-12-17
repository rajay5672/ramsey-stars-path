"""Second, differently-structured check that K_9 has no (K_{1,4}, K_{1,4}, P_5)-good 3-colouring.
Step 1: enumerate ALL labelled graphs G on 9 vertices that are P_5-free with min degree >= 2
        (necessary for colour 3, since colours 1,2 have degree <= 3 each) -- SAT model enumeration.
Step 2: for every such G, exhaustive backtracking (no SAT) over 2-colourings of the complement
        with each colour class of max degree <= 3.
"""
import itertools
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

N, m = 9, 5
pool = IDPool()
E = [(u, v) for u in range(N) for v in range(u + 1, N)]
x = {e: pool.id(e) for e in E}
def ed(u, v):
    return (u, v) if u < v else (v, u)
s = Solver(name='glucose4')
for p in itertools.permutations(range(N), m):
    if p[0] < p[-1]:
        s.add_clause([-x[ed(p[i], p[i + 1])] for i in range(m - 1)])
for v in range(N):
    lits = [x[ed(u, v)] for u in range(N) if u != v]
    for cl in CardEnc.atleast(lits=lits, bound=2, vpool=pool, encoding=EncType.seqcounter).clauses:
        s.add_clause(cl)
Gs = []
while s.solve():
    mdl = set(l for l in s.get_model() if l > 0)
    G = frozenset(e for e in E if x[e] in mdl)
    Gs.append(G)
    s.add_clause([-x[e] for e in G] + [x[e] for e in E if e not in G])
print('labelled P5-free graphs on 9 vertices with min degree >= 2:', len(Gs))
degseqs = set(tuple(sorted(sum(1 for e in G if v in e) for v in range(N))) for G in Gs)
print('their degree sequences:', degseqs, 'edge counts:', set(len(G) for G in Gs))

def two_colour(H):
    """Backtracking: colour edges of H with colours 0/1, each colour max degree 3."""
    edges = sorted(H)
    deg = [[0, 0] for _ in range(N)]
    def bt(i):
        if i == len(edges):
            return True
        u, v = edges[i]
        for c in (0, 1):
            if deg[u][c] < 3 and deg[v][c] < 3:
                deg[u][c] += 1; deg[v][c] += 1
                if bt(i + 1):
                    return True
                deg[u][c] -= 1; deg[v][c] -= 1
        return False
    return bt(0)

found = 0
for G in Gs:
    H = [e for e in E if e not in G]
    if two_colour(H):
        found += 1
print('graphs G whose complement splits into two max-degree-3 graphs:', found)
print('=> K_9 colouring exists' if found else '=> no valid colouring of K_9, so R(K_{1,4},K_{1,4},P_5) <= 9')
