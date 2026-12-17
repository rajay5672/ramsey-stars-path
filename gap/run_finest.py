"""For every gap triple (m, Sigma, ell) with m in [mmin, mmax]:
  * R from the closed form, cross-checked against the general clique criterion (DP);
  * upper-bound certificate at N = R (Dirac + clique reduction + partition/parity counting);
  * lower-bound witness at N = R-1 for the FINEST vector (2^ell, 3^t): colour 0 = disjoint
    cliques (max-deficiency partition), ell matchings found by SAT, the rest split into t
    max-degree-2 pieces (Euler/Konig).  Merging pieces gives a witness for every vector with the
    same (Sigma, ell).  The witness is verified.
Writes one JSON line per triple to finest.jsonl (or the file given)."""
import sys, os, json, time, ctypes, threading
from multiprocessing import Pool
from common import (gap_pairs, formula, criterion, upper_bound_certificate, choose_partition,
                    build_K, find_matchings, split_degree2, assemble, verify_colouring, sk,
                    vizing_decomposition)

SAT_TIME_LIMIT = 3600


def free_ram_gb():
    class MS(ctypes.Structure):
        _fields_ = [('dwLength', ctypes.c_ulong), ('dwMemoryLoad', ctypes.c_ulong),
                    ('ullTotalPhys', ctypes.c_ulonglong), ('ullAvailPhys', ctypes.c_ulonglong),
                    ('ullTotalPageFile', ctypes.c_ulonglong), ('ullAvailPageFile', ctypes.c_ulonglong),
                    ('ullTotalVirtual', ctypes.c_ulonglong), ('ullAvailVirtual', ctypes.c_ulonglong),
                    ('sullAvailExtendedVirtual', ctypes.c_ulonglong)]
    st = MS(); st.dwLength = ctypes.sizeof(MS)
    ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st))
    return st.ullAvailPhys / 2 ** 30


def job(task):
    m, S, ell = task
    t0 = time.time()
    while free_ram_gb() < 4.0:
        time.sleep(30)
    s, k = sk(m, S)
    R, info = formula(m, S, ell)
    Rc, J = criterion(m, S, ell)
    rec = dict(m=m, Sigma=S, s=s, k=k, ell=ell, parity=(m + S) % 2, R=R, R_criterion=Rc,
               case=info['case'], info=info)
    cert = upper_bound_certificate(m, S, ell, R)
    rec['ub'] = dict(ok=cert['ok'], reason=cert['reason'], partitions=cert.get('partitions'))
    N = R - 1
    P = choose_partition(m, S, N)
    rec['N_witness'] = N
    rec['partition'] = list(P)
    Nk, part_of, edges = build_K(P)
    j = N - S
    ex = [P[part_of[v]] - j for v in range(N)]
    rec['D'] = sum(ex)
    t = (S - ell) // 2
    DeltaK = N - min(P)
    if DeltaK + 1 <= S:
        # Vizing: a proper (Delta+1)-edge-colouring (Misra-Gries) already has <= S classes
        t1 = time.time()
        Ms, pieces = vizing_decomposition(P, S, ell)
        rec['method'] = 'vizing-misra-gries (Delta(K)+1 <= Sigma)'
        rec['sat'] = dict(time=round(time.time() - t1, 3), result='no SAT needed')
    else:
        Ms, st = find_matchings(N, edges, ex, ell, time_limit=SAT_TIME_LIMIT)
        rec['sat'] = st
        rec['method'] = 'sat-matchings + euler/konig split'
        if Ms is None:
            rec['witness_ok'] = False
            rec['time'] = round(time.time() - t0, 2)
            return rec
        used = set(e for M in Ms for e in M)
        rest = [e for e in edges if e not in used]
        pieces = split_degree2(N, rest, t)
    ns = (2,) * ell + (3,) * t
    col = assemble(ns, P, Ms, pieces)
    ok, msg = verify_colouring(ns, m, N, col)
    rec['witness_ok'] = ok
    rec['verify'] = msg
    # label per edge of K_N in lex order: 0 = colour 0, 1..ell = matching r, ell+1..ell+t = piece
    lab = {}
    for r, M in enumerate(Ms):
        for e in M:
            lab[e] = 1 + r
    for q, Pc in enumerate(pieces):
        for e in Pc:
            lab[e] = 1 + ell + q
    rec['labels'] = ','.join(str(lab.get((u, v), 0)) for u in range(N) for v in range(u + 1, N))
    rec['time'] = round(time.time() - t0, 2)
    return rec


if __name__ == '__main__':
    mmin, mmax = int(sys.argv[1]), int(sys.argv[2])
    out = sys.argv[3]
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    only_window = len(sys.argv) > 5 and sys.argv[5] == 'window'
    smin = int(sys.argv[6]) if len(sys.argv) > 6 else 0   # optional: only Sigma >= smin
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if r.get('witness_ok'):
                done.add((r['m'], r['Sigma'], r['ell']))
    tasks = []
    for m, S in gap_pairs(mmax, mmin):
        for ell in range(S % 2, S + 1, 2):
            if (m, S, ell) in done or S < smin:
                continue
            if only_window:
                R, info = formula(m, S, ell)
                if not (info['case'] == 'B1' and (S + info['j2']) % 2 == 1 and info['Dstar'] < S
                        and ell > info['E'] * (info['j2'] + 1)):
                    continue
            tasks.append((m, S, ell))
    # cheap first: by N then ell
    tasks.sort(key=lambda x: (x[1] + x[0], x[2]))
    print(f'{len(tasks)} triples to do ({len(done)} already done)', flush=True)
    t0 = time.time()
    with Pool(workers) as pool, open(out, 'a') as f:
        for i, rec in enumerate(pool.imap_unordered(job, tasks, chunksize=1)):
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(f"[{time.time()-t0:7.0f}s] {i+1}/{len(tasks)} m={rec['m']} S={rec['Sigma']} ell={rec['ell']} "
                  f"R={rec['R']} case={rec['case']} ub={rec['ub']['ok']} wit={rec['witness_ok']} "
                  f"sat={rec['sat'].get('time')}s free={free_ram_gb():.1f}GB", flush=True)
    print('done', round(time.time() - t0, 1), 's', flush=True)
