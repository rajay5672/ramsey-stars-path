"""Theory-free cross-check: for cases in a struct results file, run direct SAT at N = R (expect UNSAT)
and N = R-1 (expect SAT, witness verified), each in a subprocess with a timeout."""
import sys, json, subprocess, time
from concurrent.futures import ThreadPoolExecutor

PY = sys.executable
files = sys.argv[1].split(',')
maxN = int(sys.argv[2])
timeout = int(sys.argv[3])
out = sys.argv[4]
recs = [json.loads(l) for f in files for l in open(f)]
tasks = []
for r in recs:
    if r['R'] is None or r['R'] > maxN:
        continue
    ns = ','.join(map(str, r['ns']))
    tasks.append((r['ns'], r['m'], r['R'], 'UNSAT'))
    tasks.append((r['ns'], r['m'], r['R'] - 1, 'SAT'))

def run(t):
    ns, m, N, expect = t
    t0 = time.time()
    try:
        p = subprocess.run([PY, 'direct.py', ','.join(map(str, ns)), str(m), str(N)], capture_output=True,
                           text=True, timeout=timeout)
        lines = p.stdout.strip().splitlines()
        got = lines[0] if lines else 'ERR ' + p.stderr[-300:]
        ver = lines[1] if len(lines) > 1 else ''
    except subprocess.TimeoutExpired:
        got, ver = 'TIMEOUT', ''
    return dict(ns=ns, m=m, N=N, expect=expect, got=got, verify=ver, secs=round(time.time() - t0, 1))

print(len(tasks), 'direct runs', file=sys.stderr)
with ThreadPoolExecutor(6) as ex, open(out, 'w') as f:
    for res in ex.map(run, tasks):
        f.write(json.dumps(res) + '\n'); f.flush()
        flag = '' if res['got'] == res['expect'] else '  <-- MISMATCH/UNKNOWN'
        print(res['m'], res['ns'], 'N=%d' % res['N'], res['got'], res['secs'], 's', flag, file=sys.stderr)
