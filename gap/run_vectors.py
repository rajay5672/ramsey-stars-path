"""Per-vector records for results.jsonl.

For each (m, Sigma) and each vector n (multiset of n_i >= 2 with sum(n_i-1) = Sigma), in 'all'
mode, or a principled sample in 'sample' mode:
  * R and the upper-bound certificate come from the triple (m, Sigma, ell) in finest.jsonl
    (the certificate depends only on m, Sigma, ell);
  * the witness colouring of K_{R-1} for n is assembled from the finest decomposition of the
    triple (colour i with b_i = n_i - 1 gets (b_i mod 2) matchings and floor(b_i/2) degree-2
    pieces) and verified independently (common.verify_colouring);
  * optional cross-check ('xcheck'): an independent per-vector SAT decomposition of the same
    complement graph with the encoding of data/struct_solver.decompose (one variable per
    edge-colour pair, cardinality caps), verified with data/direct.verify (exhaustive path search).
Usage: run_vectors.py finest.jsonl out.jsonl 'm:S1,S2,...;m:...' all|sample [xcheck] [workers]
"""
import sys, os, json, time, random
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data'))
from common import int_partitions, build_K, verify_colouring, sk

ALPH = '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'

TRIPLES = {}


def load_triples(path):
    for line in open(path):
        r = json.loads(line)
        if r.get('witness_ok'):
            TRIPLES[(r['m'], r['Sigma'], r['ell'])] = r


def encode(N, col):
    out = []
    for u in range(N):
        for v in range(u + 1, N):
            x = col[(u, v)]
            out.append(ALPH[x] if x < len(ALPH) else '(' + str(x) + ')')
    return ''.join(out)


def vectors_all(S):
    for part in int_partitions(S):
        yield tuple(p + 1 for p in part)


def vectors_sample(S, rng, per_ell=3):
    out = set()
    out.add((S + 1,))                      # single colour
    out.add((2,) * S)                      # all n_i = 2
    for ell in range(S % 2, S + 1, 2):
        t = (S - ell) // 2
        out.add((2,) * ell + (3,) * t)     # finest vector for this ell
        if ell >= 1:                       # coarsest: one big even n, the rest n=2
            out.add((S - ell + 2,) + (2,) * (ell - 1))
        else:
            out.add((S + 1,))
        if t >= 1:                         # ell twos and one big odd n
            out.add((2 * t + 1,) + (2,) * ell)
        for _ in range(per_ell):           # random mixed-parity vectors with this ell
            odd = [1] * ell                # b_i odd parts
            rest = S - ell
            while rest >= 2 and ell and rng.random() < 0.4:
                odd[rng.randrange(ell)] += 2; rest -= 2
            ev = []
            while rest > 0:
                p = min(rest, rng.choice([2, 2, 4, 6, 8]))
                ev.append(p); rest -= p
            out.add(tuple(sorted((b + 1 for b in odd + ev), reverse=True)))
    return sorted(out, key=lambda v: (len(v), v))


def xcheck_decompose(ns, parts, m):
    from struct_solver import decompose
    from direct import verify as dverify
    N, part_of, edges = build_K(parts)
    G = set((u, v) for u in range(N) for v in range(u + 1, N) if part_of[u] == part_of[v])
    t0 = time.time()
    st, col = decompose(list(ns), N, G)
    dt = time.time() - t0
    if st != 'SAT':
        return dict(result=st, time=round(dt, 2))
    ok, msg = dverify(list(ns), m, N, col)
    return dict(result=st, time=round(dt, 2), verified=ok)


def job(args):
    m, S, ns, xcheck = args
    t0 = time.time()
    bs = [n - 1 for n in ns]
    ell = sum(1 for b in bs if b % 2)
    s, k = sk(m, S)
    T = TRIPLES[(m, S, ell)]
    N = T['N_witness']
    parts = T['partition']
    labels = [int(x) for x in T['labels'].split(',')]
    # assemble
    ms = iter(range(1, ell + 1)); ps = iter(range(ell + 1, ell + 1 + (S - ell) // 2))
    lab2col = {0: 0}
    for i, b in enumerate(bs, start=1):
        if b % 2:
            lab2col[next(ms)] = i
        for _ in range(b // 2):
            lab2col[next(ps)] = i
    col = {}
    idx = 0
    for u in range(N):
        for v in range(u + 1, N):
            col[(u, v)] = lab2col[labels[idx]]; idx += 1
    ok, msg = verify_colouring(list(ns), m, N, col)
    rec = dict(m=m, n=list(ns), Sigma=S, s=s, k=k, ell=ell, parity=(m + S) % 2,
               parity_name='m+Sigma odd' if (m + S) % 2 else 'm+Sigma even',
               R=T['R'], case=T['case'],
               method=dict(
                   upper=('N=R: Dirac (min colour-0 degree R-1-Sigma >= (m-1)/2) => colour-0 components '
                          'have <= m-1 vertices; completing them to cliques reduces to clique unions; '
                          + T['ub']['reason']),
                   upper_partitions=T['ub']['partitions'],
                   lower=('K_{R-1}: colour 0 = disjoint cliques ' + str(parts) +
                          '; star colours from the finest decomposition of (m,Sigma,ell) '
                          '(ell SAT matchings + Euler/Konig degree-2 pieces), merged for n')),
               witness_N=N, witness_parts=parts,
               witness=encode(N, col),
               witness_format='colour of edge (u,v), u<v, lexicographic; char i = colour i in 0-9a-zA-Z; colour 0 = path colour, colour i = star K_{1,n_i}',
               verified=ok, verify_msg=msg,
               stats=dict(finest_sat=T['sat'], assemble_verify_time=round(time.time() - t0, 3)))
    if xcheck:
        rec['xcheck'] = xcheck_decompose(ns, parts, m)
    return rec


if __name__ == '__main__':
    finest, out, spec, mode = sys.argv[1:5]
    xcheck = len(sys.argv) > 5 and sys.argv[5] == 'xcheck'
    workers = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    load_triples(finest)
    rng = random.Random(20261216)
    have = set()
    if os.path.exists(out):  # resume: skip vectors already recorded in the output file
        for line in open(out):
            try:
                r = json.loads(line)
            except ValueError:
                continue
            have.add((r['m'], tuple(r['n'])))
    tasks = []
    for item in spec.split(';'):
        m_s, Ss = item.split(':')
        m = int(m_s)
        for S in [int(x) for x in Ss.split(',')]:
            vecs = list(vectors_all(S)) if mode == 'all' else vectors_sample(S, rng)
            for ns in vecs:
                ell = sum(1 for n in ns if n % 2 == 0)
                if (m, S, ell) not in TRIPLES:
                    print('skipping (triple not in finest file yet):', m, S, ns, flush=True)
                    continue
                if (m, tuple(ns)) in have:
                    continue
                tasks.append((m, S, ns, xcheck))
    print(f'{len(tasks)} vectors', flush=True)
    t0 = time.time()
    nok = nx = nxok = 0
    with Pool(workers, initializer=load_triples, initargs=(finest,)) as pool, open(out, 'a') as f:
        for i, rec in enumerate(pool.imap_unordered(job, tasks, chunksize=8)):
            f.write(json.dumps(rec) + '\n')
            nok += rec['verified']
            if 'xcheck' in rec:
                nx += 1
                nxok += (rec['xcheck']['result'] == 'SAT' and rec['xcheck'].get('verified', False))
            if (i + 1) % 100 == 0 or i + 1 == len(tasks):
                f.flush()
                print(f'[{time.time()-t0:7.0f}s] {i+1}/{len(tasks)} verified={nok} xcheck_ok={nxok}/{nx}', flush=True)
    print('done', round(time.time() - t0, 1), 's', flush=True)
