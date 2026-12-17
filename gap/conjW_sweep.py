"""Evidence for Conjecture W (the general near-perfect-matching statement behind the lower bound):
  K complete multipartite of odd order N, parts of sizes L+e_r (e_r >= 0, some e_r = 0),
  D = sum_r (L+e_r) e_r, Sigma := N - L = Delta(K).  For ell = min(D, Sigma) there are ell
  pairwise edge-disjoint matchings of K such that every vertex v is missed by at most e_v of them.
(Monotone in ell: dropping a matching never increases a miss count, so ell = min(D,Sigma) is the
hardest case.)  Sweeps all excess multisets with the given bounds."""
import sys, json, time, itertools
from multiprocessing import Pool
from common import build_K, find_matchings

def job(args):
    L, es = args
    parts = tuple(sorted((L + e for e in es), reverse=True))
    N, part_of, edges = build_K(parts)
    ex = [parts[part_of[v]] - L for v in range(N)]
    D = sum(ex); S = N - L
    ell = min(D, S)
    Ms, st = find_matchings(N, edges, ex, ell, time_limit=TL)
    ok = None
    if Ms is not None:
        # independent check
        seen = set(); ok = True
        miss = [0] * N
        for M in Ms:
            cov = set()
            for (u, v) in M:
                if part_of[u] == part_of[v] or (u, v) in seen or u in cov or v in cov:
                    ok = False
                seen.add((u, v)); cov.add(u); cov.add(v)
            for v in range(N):
                if v not in cov:
                    miss[v] += 1
        ok = ok and all(miss[v] <= ex[v] for v in range(N))
    return dict(L=L, parts=parts, N=N, D=D, Sigma=S, ell=ell, result=st['result'], ok=ok,
                time=st['time'], conflicts=st.get('conflicts'))

TL = 300
if __name__ == '__main__':
    Lmax, pmax, emax, Nmax = map(int, sys.argv[1:5])
    out = sys.argv[5]
    tasks = []
    for L in range(1, Lmax + 1):
        for p in range(2, pmax + 1):
            for es in itertools.combinations_with_replacement(range(emax + 1), p):
                if 0 not in es or max(es) == 0:
                    continue
                N = p * L + sum(es)
                if N % 2 == 0 or N > Nmax:
                    continue
                tasks.append((L, es))
    tasks.sort(key=lambda t: t[0] * len(t[1]) + sum(t[1]))
    print(len(tasks), 'configurations', flush=True)
    t0 = time.time(); cnt = {}
    with Pool(int(sys.argv[6]) if len(sys.argv) > 6 else 3) as pool, open(out, 'w') as f:
        for i, r in enumerate(pool.imap_unordered(job, tasks)):
            f.write(json.dumps(r) + '\n'); f.flush()
            key = (r['result'], r['ok'])
            cnt[key] = cnt.get(key, 0) + 1
            if r['result'] != 'SAT' or not r['ok']:
                print('NOT CONFIRMED', r, flush=True)
            if (i + 1) % 200 == 0:
                print(f'[{time.time()-t0:6.0f}s] {i+1}/{len(tasks)} {cnt}', flush=True)
    print('done', round(time.time() - t0), 's', cnt, flush=True)
