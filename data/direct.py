"""Direct SAT check for R(K_{1,n_1},...,K_{1,n_c},P_m).

colorable(ns, m, N) decides whether K_N has an edge colouring with colours
0..c-1 (star colours, colour i has max degree <= ns[i]-1) and colour c (path
colour) containing no path on m vertices. All paths on m vertices are
forbidden explicitly (no theory used). Returns (True, colouring) or (False, None).
"""
import itertools, sys, time
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153, Solver
import os
SOLVER = os.environ.get('RSOLVER', 'cadical153')
ENC = {'seq': EncType.seqcounter, 'tot': EncType.totalizer, 'card': EncType.cardnetwrk}[os.environ.get('RENC', 'seq')]


def colorable(ns, m, N, time_report=False, solver_name=None):
    c = len(ns)
    pool = IDPool()
    edges = [(u, v) for u in range(N) for v in range(u + 1, N)]
    X = {}  # X[(e, j)] colour j on edge e (j == c is path colour)
    for e in edges:
        for j in range(c + 1):
            X[(e, j)] = pool.id(('x', e, j))
    s = Solver(name=SOLVER)
    nclauses = 0
    for e in edges:
        s.add_clause([X[(e, j)] for j in range(c + 1)])
        for a in range(c + 1):
            for b in range(a + 1, c + 1):
                s.add_clause([-X[(e, a)], -X[(e, b)]])
    def E(u, v):
        return (u, v) if u < v else (v, u)
    # star colours: degree bound
    for v in range(N):
        inc = [E(u, v) for u in range(N) if u != v]
        for i in range(c):
            lits = [X[(e, i)] for e in inc]
            bound = ns[i] - 1
            if bound >= len(lits):
                continue
            if bound == 0:
                for l in lits:
                    s.add_clause([-l])
                continue
            enc = CardEnc.atmost(lits=lits, bound=bound, vpool=pool, encoding=ENC)
            for cl in enc.clauses:
                s.add_clause(cl)
    # path colour: forbid every path on m vertices (count each path once)
    if m <= N:
        for p in itertools.permutations(range(N), m):
            if p[0] > p[-1]:
                continue
            s.add_clause([-X[(E(p[t], p[t + 1]), c)] for t in range(m - 1)])
            nclauses += 1
    t0 = time.time()
    ok = s.solve()
    dt = time.time() - t0
    col = None
    if ok:
        model = set(l for l in s.get_model() if l > 0)
        col = {}
        for e in edges:
            js = [j for j in range(c + 1) if X[(e, j)] in model]
            assert len(js) == 1
            col[e] = js[0]
    s.delete()
    if time_report:
        print(f"  [direct {SOLVER}/{os.environ.get('RENC','seq')} ns={ns} m={m} N={N}: {'SAT' if ok else 'UNSAT'} in {dt:.1f}s, path clauses {nclauses}]", file=sys.stderr)
    return ok, col


def verify(ns, m, N, col):
    """Independent check of a colouring: star degrees and no path P_m in colour c."""
    c = len(ns)
    assert len(col) == N * (N - 1) // 2
    deg = [[0] * (c + 1) for _ in range(N)]
    adj = [set() for _ in range(N)]
    for (u, v), j in col.items():
        deg[u][j] += 1
        deg[v][j] += 1
        if j == c:
            adj[u].add(v); adj[v].add(u)
    for v in range(N):
        for i in range(c):
            if deg[v][i] > ns[i] - 1:
                return False, f"vertex {v} has colour-{i} degree {deg[v][i]} >= n_i={ns[i]}"
    # longest path by DFS
    best = [0]
    def dfs(v, seen, length):
        if length > best[0]:
            best[0] = length
        if best[0] >= m:
            return
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                dfs(w, seen, length + 1)
                seen.remove(w)
    for v in range(N):
        dfs(v, {v}, 1)
        if best[0] >= m:
            return False, f"path colour contains P_{best[0]}"
    return True, f"ok (longest path-colour path has {best[0]} vertices)"


if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]
    m = int(sys.argv[2]); N = int(sys.argv[3])
    ok, col = colorable(ns, m, N, time_report=True)
    print('SAT' if ok else 'UNSAT')
    if ok:
        print(verify(ns, m, N, col))
        for (u, v), j in sorted(col.items()):
            pass
        c = len(ns)
        for j in range(c + 1):
            print(f"colour {j} ({'P_%d-free' % m if j == c else 'max deg %d' % (ns[j]-1)}):",
                  sorted(e for e, jj in col.items() if jj == j))
