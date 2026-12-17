"""Conjecture M for the graphs K* of Proposition prop:Mreduce, for every pair (m, Sigma) with m <= MW
that meets the set W of Section "The remaining range" (Remark rem:Mevidence(ii) of the paper).

For each such pair, K* is the complete multipartite graph with part sizes P* (f parts m-1, one part
j2+r, s+1-f parts j2), of odd order N = Sigma+j2, and D = D*.  We look for D* pairwise edge-disjoint
near-perfect matchings of K* with vertex v missed exactly e_v = |P_v| - j2 times.

Method.  The list w_1, ..., w_D of missed vertices is fixed in advance (v occurs e_v times; the
matchings may be permuted, so this loses nothing), interleaved over the vertices by a seeded random
order.  The matchings are then found in chunks of at most CHUNK consecutive indices: for each chunk a
SAT instance (the encoding of conjM_instance() in gap_formula_check.py, Part G, restricted to the
edges not used by earlier chunks) asks for perfect matchings of K* - w_r, pairwise edge-disjoint.
Chunking is only a search strategy: a chunk without solution would prove nothing (the script would
then report a failure, and one could retry with another seed).  At the end, the D* matchings are
checked from scratch, independently of the encoding: every edge joins different parts and is used at
most once, every matching misses exactly one vertex, and v is missed exactly e_v times.  A verified
instance gives, by Proposition prop:Mreduce, R = F for every triple of W with these m and Sigma.
Needs PySAT (python-sat); solver CaDiCaL 1.5.3.  This script shares no code with gap/.
One JSON line per pair is printed; Part H of gap_formula_check.py reads these lines from
conjM_window.log.

Usage: python -X utf8 conjM_window.py [MW CHUNK SEED]   (defaults 13 20 1)"""
import json
import random
import sys
import time
from collections import Counter

import gap_formula_check as g


def solve_chunked(parts, chunk, seed):
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver
    N = sum(parts)
    L = min(parts)
    part_of = [i for i, x in enumerate(parts) for _ in range(x)]
    e = [parts[part_of[v]] - L for v in range(N)]
    D = sum(e)
    assert N % 2 == 1 and D <= N - L
    rng = random.Random(seed)
    rem = e[:]
    w = []
    while len(w) < D:
        rnd = [v for v in range(N) if rem[v] > 0]
        rng.shuffle(rnd)
        for v in rnd:
            w.append(v)
            rem[v] -= 1
    free = set((x, y) for x in range(N) for y in range(x + 1, N) if part_of[x] != part_of[y])
    found = []
    chunks = []
    r0 = 0
    while r0 < D:
        r1 = min(D, r0 + chunk)
        if D - r1 < chunk // 2:
            r1 = D
        edges = sorted(free)
        inc = [[] for _ in range(N)]
        for i, (x, y) in enumerate(edges):
            inc[x].append(i)
            inc[y].append(i)
        pool = IDPool()
        X = lambda r, i: pool.id(('x', r, i))
        R = list(range(r0, r1))
        cl = []
        if len(R) > 1:
            for i in range(len(edges)):
                cl += CardEnc.atmost([X(r, i) for r in R], 1, vpool=pool, encoding=EncType.seqcounter).clauses
        for r in R:
            for v in range(N):
                lits = [X(r, i) for i in inc[v]]
                if v == w[r]:
                    cl += [[-x] for x in lits]
                else:
                    cl.append(lits)
                    cl += CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.seqcounter).clauses
        ts = time.time()
        with Solver(name='cadical153', bootstrap_with=cl) as s:
            ok = s.solve()
            model = set(l for l in s.get_model() if l > 0) if ok else None
        chunks.append((r0, r1, 'SAT' if ok else 'UNSAT', round(time.time() - ts, 1)))
        if not ok:
            return 'chunk without solution', chunks
        for r in R:
            M = [edges[i] for i in range(len(edges)) if X(r, i) in model]
            found.append(M)
            for ed in M:
                free.discard(ed)
        r0 = r1
    # check from scratch
    used = set()
    miss = Counter()
    for M in found:
        cov = Counter()
        for (x, y) in M:
            if part_of[x] == part_of[y] or (x, y) in used:
                return 'BAD', chunks
            used.add((x, y))
            cov[x] += 1
            cov[y] += 1
        if any(cov[v] > 1 for v in range(N)):
            return 'BAD', chunks
        ms = [v for v in range(N) if cov[v] == 0]
        if len(ms) != 1:
            return 'BAD', chunks
        miss[ms[0]] += 1
    if len(found) != D or any(miss[v] != e[v] for v in range(N)):
        return 'BAD', chunks
    return 'SAT-verified', chunks


def main(MW, CHUNK, SEED):
    import pysat
    print('PySAT version', pysat.__version__, '; solver CaDiCaL 1.5.3 (cadical153)', flush=True)
    print(f'parameters: MW={MW} CHUNK={CHUNK} SEED={SEED}', flush=True)
    t0 = time.time()
    pairs = [(m, S) for m, S in g.gap_pairs(MW) if any(g.in_window(m, S, ell) for ell in g.ells(S))]
    print(f'pairs (m,Sigma) with m <= {MW} meeting W: {len(pairs)} {pairs}', flush=True)
    bad = 0
    covered = []
    for m, S in pairs:
        p = g.q(m, S)
        parts = [m - 1] * p['f'] + [p['j2'] + p['r']] + [p['j2']] * (p['s'] + 1 - p['f'])
        assert sum(parts) == S + p['j2'] and sum(x * (x - p['j2']) for x in parts) == p['Dst'] < S
        wl = [ell for ell in g.ells(S) if g.in_window(m, S, ell)]
        assert max(wl) <= p['Dst']
        ts = time.time()
        res, chunks = solve_chunked(parts, CHUNK, SEED)
        print(json.dumps(dict(m=m, Sigma=S, N=S + p['j2'], parts=parts, Dstar=p['Dst'], window_ell=wl,
                              result=res, seconds=round(time.time() - ts, 1), chunks=chunks)), flush=True)
        if res == 'SAT-verified':
            covered += [(m, S, ell) for ell in wl]
        else:
            bad += 1
    nW = sum(1 for m, S in g.gap_pairs(MW) for ell in g.ells(S) if g.in_window(m, S, ell))
    print(f'window triples with m <= {MW}: {nW}; covered by a verified instance: {len(covered)}')
    print(f'failures: {bad}')
    print(f'total time {time.time() - t0:.1f}s')


if __name__ == '__main__':
    a = sys.argv[1:]
    main(int(a[0]) if len(a) > 0 else 13, int(a[1]) if len(a) > 1 else 20, int(a[2]) if len(a) > 2 else 1)
