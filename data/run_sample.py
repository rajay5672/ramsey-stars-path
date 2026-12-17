"""Sampled cases for larger m: for each (m, Sigma) and each feasible ell near the predicted threshold,
build a few n-vectors with exactly ell even n_i and run the structural solver."""
import sys, json, time, random
from multiprocessing import Pool
from run_struct import job

def vectors(Sigma, ell, rng, k=1):
    """n-vectors (as n_i) with sum(n_i-1)=Sigma and exactly ell even n_i (n_i-1 odd)."""
    out = set()
    rest = Sigma - ell  # distribute: ell odd parts (n_i-1 odd), others even parts
    if rest < 0 or rest % 2:
        return []
    # variant A: ell ones, rest as single even part (if rest>0)
    A = [1] * ell + ([rest] if rest else [])
    out.add(tuple(sorted(A, reverse=True)))
    # variant B: ell ones, rest as 2's
    B = [1] * ell + [2] * (rest // 2)
    out.add(tuple(sorted(B, reverse=True)))
    # random variants: odd parts 1/3/5, even parts 2/4/6
    for _ in range(k):
        odd = [1] * ell
        r = rest
        # randomly bump odd parts by 2
        while r >= 2 and rng.random() < 0.5:
            i = rng.randrange(ell) if ell else None
            if i is None:
                break
            odd[i] += 2; r -= 2
        ev = []
        while r > 0:
            p = min(r, rng.choice([2, 4, 6]))
            ev.append(p); r -= p
        out.add(tuple(sorted(odd + ev, reverse=True)))
    return [tuple(p + 1 for p in v) for v in out]

if __name__ == '__main__':
    rng = random.Random(1)
    spec = json.loads(sys.argv[1])  # {"8":[25,27,24,26], ...}
    out = sys.argv[2]
    tasks = []
    for m_s, sigmas in spec.items():
        m = int(m_s)
        for S in sigmas:
            for ell in range(S % 2, S + 1, 2):
                for ns in vectors(S, ell, rng):
                    tasks.append((ns, m))
    # dedupe
    tasks = sorted(set(tasks), key=lambda t: (t[1], sum(n - 1 for n in t[0]), len(t[0])))
    print(len(tasks), 'cases', file=sys.stderr)
    with Pool(8) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(job, tasks):
            rec['details'] = [list(map(lambda x: list(x) if isinstance(x, tuple) else x, d)) for d in rec['details']]
            f.write(json.dumps(rec, default=list) + '\n'); f.flush()
    print('done', file=sys.stderr)
