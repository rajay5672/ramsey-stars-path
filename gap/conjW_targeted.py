"""Conjecture W on the configurations that matter beyond Thm 4.3 / Hoffman-Rodger:
some part has excess >= 2 (so some vertex must be missed at least twice), some part has excess 0,
N odd and D < Sigma (K overfull), ell = D (tight: every vertex v missed exactly e_v times).
Usage: conjW_targeted.py Lmax pmax emax Nmax out.jsonl workers"""
import sys, json, time, itertools
from multiprocessing import Pool
import conjW_sweep
from conjW_sweep import job

if __name__ == '__main__':
    Lmax, pmax, emax, Nmax = map(int, sys.argv[1:5])
    out = sys.argv[5]
    conjW_sweep.TL = 1800
    tasks = []
    for L in range(1, Lmax + 1):
        for p in range(2, pmax + 1):
            for es in itertools.combinations_with_replacement(range(emax + 1), p):
                if 0 not in es or max(es) < 2:
                    continue
                N = p * L + sum(es)
                if N % 2 == 0 or N > Nmax:
                    continue
                D = sum((L + e) * e for e in es)
                if D >= N - L:
                    continue
                tasks.append((L, es))
    tasks.sort(key=lambda t: t[0] * len(t[1]) + sum(t[1]))
    print(len(tasks), 'configurations', flush=True)
    t0 = time.time(); cnt = {}
    with Pool(int(sys.argv[6])) as pool, open(out, 'w') as f:
        for i, r in enumerate(pool.imap_unordered(job, tasks)):
            f.write(json.dumps(r) + '\n'); f.flush()
            key = (r['result'], r['ok']); cnt[key] = cnt.get(key, 0) + 1
            if r['result'] != 'SAT' or not r['ok']:
                print('NOT CONFIRMED', r, flush=True)
            print(f'[{time.time()-t0:6.0f}s] {i+1}/{len(tasks)} L={r["L"]} parts={r["parts"]} D={r["D"]} Sigma={r["Sigma"]} {r["result"]} {r["time"]}s', flush=True)
    print('done', round(time.time() - t0), 's', cnt, flush=True)
