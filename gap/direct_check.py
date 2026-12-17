"""Theory-free check with data/direct.py: every copy of P_m in colour 0 is forbidden explicitly,
star colours by cardinality constraints. No Dirac, no clique reduction, no counting.
Usage: direct_check.py m N n1,n2,...;n1,...  (semicolon-separated vectors)"""
import sys, os, time, json
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'data'))
from direct import colorable, verify

m = int(sys.argv[1]); N = int(sys.argv[2])
for vec in sys.argv[3].split(';'):
    ns = [int(x) for x in vec.split(',')]
    t0 = time.time()
    ok, col = colorable(ns, m, N)
    dt = time.time() - t0
    msg = ''
    if ok:
        msg = verify(ns, m, N, col)[1]
    print(json.dumps(dict(ns=ns, m=m, N=N, result='SAT' if ok else 'UNSAT', time=round(dt, 1), check=msg)), flush=True)
