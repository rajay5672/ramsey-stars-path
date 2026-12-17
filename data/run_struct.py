"""Run structural solver over all n-vectors (n_i >= 2, as multisets) for given m and Sigma list,
compare with Wang's conjecture and the candidate correction."""
import sys, json, time
from multiprocessing import Pool
from struct_solver import analyse


def partitions(n, mx=None):
    if mx is None:
        mx = n
    if n == 0:
        yield []
        return
    for p in range(min(n, mx), 0, -1):
        for rest in partitions(n - p, p):
            yield [p] + rest


def predictions(ns, m):
    Sigma = sum(n - 1 for n in ns)
    s, k = divmod(Sigma, m - 1)
    ell = sum(1 for n in ns if n % 2 == 0)
    conj = Sigma + m - 1 if (Sigma % (m - 1) != 0 and Sigma + 1 >= (m - 3) ** 2) else None
    cand = None
    if m >= 5 and 2 <= k <= m - 2 and Sigma + 1 >= (m - 3) ** 2:
        if (m + Sigma) % 2 == 0:
            cand = Sigma + m - 1
        else:
            cand = Sigma + m - 1 if ell <= (s + k - m + 2) * (m - 1) else Sigma + m - 2
    return dict(Sigma=Sigma, s=s, k=k, ell=ell, conj=conj, cand=cand)


def job(args):
    ns, m = args
    t0 = time.time()
    rec = analyse(list(ns), m)
    rec['time'] = round(time.time() - t0, 2)
    rec.update(predictions(ns, m))
    return rec


if __name__ == '__main__':
    m = int(sys.argv[1])
    sigmas = [int(x) for x in sys.argv[2].split(',')]
    out = sys.argv[3]
    tasks = []
    for S in sigmas:
        for part in partitions(S):
            ns = tuple(p + 1 for p in part)  # n_i - 1 = part
            tasks.append((ns, m))
    print(f"{len(tasks)} cases", file=sys.stderr)
    with Pool(6) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(job, tasks):
            rec['details'] = [list(map(lambda x: list(x) if isinstance(x, tuple) else x, d)) for d in rec['details']]
            f.write(json.dumps(rec, default=list) + '\n'); f.flush()
    print('done', file=sys.stderr)
