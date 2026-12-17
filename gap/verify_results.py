"""Stand-alone re-check of every witness stored in a results file (does not import common.py).
For each record: decode the witness string into a colouring of K_{R-1} (one symbol per edge
(u,v), u<v, lexicographic; '0'-'9','a'-'z','A'-'Z' = colours 0..61, '(x)' = colour x), then check
  - every edge has a colour in 0..c,
  - colour i (1..c) has maximum degree <= n_i - 1,
  - colour 0 has no path on m vertices: every component of colour 0 has <= m-1 vertices
    (breadth-first search),
  - R agrees with the closed form recomputed here from (m, Sigma, ell).
Usage: verify_results.py results.jsonl"""
import sys, json
from collections import deque

ALPH = '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'


def decode(w):
    out = []
    i = 0
    while i < len(w):
        if w[i] == '(':
            j = w.index(')', i)
            out.append(int(w[i + 1:j])); i = j + 1
        else:
            out.append(ALPH.index(w[i])); i += 1
    return out


def closed_form(m, S, ell):
    s, k = divmod(S, m - 1)
    j1 = m - 1 - k
    j2 = S // (s + 1)
    if j1 >= j2:
        return S + m - k
    E = S - (s + 1) * j2
    u = m - 1 - j2
    Dst = j2 * E + u * u * (E // u) + (E % u) ** 2
    return S + j2 + 1 if ((S + j2) % 2 == 0 or ell <= Dst) else S + j2


def check(r):
    m, ns, N = r['m'], r['n'], r['witness_N']
    S = sum(n - 1 for n in ns)
    ell = sum(1 for n in ns if n % 2 == 0)
    if S != r['Sigma'] or ell != r['ell']:
        return 'Sigma/ell mismatch'
    if r['R'] != closed_form(m, S, ell) or N != r['R'] - 1:
        return 'R mismatch'
    cols = decode(r['witness'])
    if len(cols) != N * (N - 1) // 2:
        return 'wrong number of edges'
    c = len(ns)
    deg = [[0] * (c + 1) for _ in range(N)]
    adj0 = [[] for _ in range(N)]
    idx = 0
    for u in range(N):
        for v in range(u + 1, N):
            x = cols[idx]; idx += 1
            if not 0 <= x <= c:
                return 'bad colour'
            deg[u][x] += 1; deg[v][x] += 1
            if x == 0:
                adj0[u].append(v); adj0[v].append(u)
    for v in range(N):
        for i in range(1, c + 1):
            if deg[v][i] > ns[i - 1] - 1:
                return f'star colour {i} too large at {v}'
    seen = [False] * N
    for v in range(N):
        if not seen[v]:
            seen[v] = True
            q = deque([v]); size = 0
            while q:
                x = q.popleft(); size += 1
                for y in adj0[x]:
                    if not seen[y]:
                        seen[y] = True; q.append(y)
            if size > m - 1:
                return f'colour-0 component of size {size}'
    return 'ok'


if __name__ == '__main__':
    n = bad = 0
    for line in open(sys.argv[1]):
        r = json.loads(line)
        res = check(r)
        n += 1
        if res != 'ok':
            bad += 1
            print('FAIL', r['m'], r['n'], res, flush=True)
    print(f'{n} records re-checked, {n - bad} ok, {bad} failed')
