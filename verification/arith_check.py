"""Independent numerical checks of the arithmetic in main.tex (referee)."""
from itertools import combinations
from functools import lru_cache

bad = []

def chk(cond, msg):
    if not cond:
        bad.append(msg)

# Lemma arith (a)-(d), eq:Ndecomp, Remark (b), Theorem side claims
for m in range(5, 80):
    for S in range(1, 3000):
        s, k = divmod(S, m - 1)
        T = (s + k + 2 - m) * (m - 1)
        # Ndecomp for all
        chk((s + k + 2 - m) * (m - 1) + (m - k) * (m - 2) == S + m - 2, ('Ndecomp', m, S))
        if not (2 <= k <= m - 2):
            continue
        # (b)
        chk(S - T == (m - 2) * (m - 1 - k) and S - T > 0, ('b', m, S))
        if (m - 3) ** 2 <= S + 1:
            chk(s + k >= m - 2, ('a', m, S))
        if (m + S) % 2 == 1:
            chk((S - T) % 2 == 0, ('c', m, S))
            if (m - 3) ** 2 <= S + 1:
                chk(S >= m, ('d', m, S))
        # Remark (b): T == 0 iff S = 0 mod (m-2) and S < (m-2)^2  (within s+k>=m-2)
        if s + k >= m - 2:
            chk((T == 0) == (S % (m - 2) == 0 and S < (m - 2) ** 2), ('remb', m, S))
        # generalisation remark: s+k>=m-2 and m+S odd implies m<=S
        if s + k >= m - 2 and (m + S) % 2 == 1:
            chk(S >= m, ('gen m<=S', m, S))

# Matching-lemma side arithmetic
for L in range(1, 40):
    for a in range(0, 40):
        for b in range(1, 40):
            N = a * (L + 1) + b * L
            if N % 2 == 0:
                continue
            n = a * (L + 1)
            if L % 2 == 1:
                chk(n % 2 == 0 and b % 2 == 1, ('parity odd', a, b, L))
            else:
                chk(a % 2 == 1, ('parity even', a, b, L))
            if a >= 1:
                # Case 2 equivalence (L even case 2): 2((b-1)L-1) >= N-2  <=> bL >= n+2L
                chk((2 * ((b - 1) * L - 1) >= N - 2) == (b * L >= n + 2 * L), ('case2eq', a, b, L))
                chk(N - L - 1 - n == (b - 1) * L - 1, ('case2deg', a, b, L))
                if L % 2 == 0 and b >= 2:
                    g = L + 1
                    h = (b - 1) * L // 2
                    chk(((b * L) <= n + 2 * L - 1) == (2 * h <= (a + 1) * g - 2), ('hbound', a, b, L))
                    if b * L <= n + 2 * L - 1 and h > (a - 1) * g // 2:
                        r = h - (a - 1) * g // 2
                        chk(1 <= r <= g - 1, ('r range', a, b, L))
                        chk((a - 1) * g + 2 * r - a * (r + 1) == (a - 1) * (g - 1 - r) + (r - 1), ('beta id', a, b, L))
                        chk(a * (r + 1) <= 2 * h and r + 1 <= 2 * r, ('beta ineq', a, b, L))
                if L % 2 == 1 and n > b * L:
                    p = L + 1
                    w = b * L + 1
                    d = n - w
                    chk(d % 2 == 0 and 0 <= d <= n - p, ('L odd c2', a, b, L))
                    nonmult = [t for t in range(1, n // 2) if t % a != 0]
                    chk(len(nonmult) == (n - p) // 2, ('nonmult count', a, b, L))

# ZH Theorem 1.2(4) decomposition used in their proof, and Prop lower2 decomposition
for m in range(4, 60):
    for S in range(1, 1500):
        s, k = divmod(S, m - 1)
        a = s + k + 2 - m
        if a >= 0:
            chk(a * (m - 1) + (m - k - 1) * (m - 2) + (m - 3) == S + m - 3, ('lower2 decomp', m, S))

print('arith failures:', len(bad), bad[:10])

# Partition counts for Section 8, and l<=T counts
@lru_cache(None)
def parts(nn, mx):
    if nn == 0:
        return [()]
    out = []
    for x in range(min(nn, mx), 0, -1):
        for rest in parts(nn - x, x):
            out.append((x,) + rest)
    return out

tot = 0; le = 0; gt = 0
for (m, S) in [(5, 6), (5, 10), (5, 14), (6, 9), (6, 13), (7, 16)]:
    s, k = divmod(S, m - 1)
    T = (s + k + 2 - m) * (m - 1)
    P = parts(S, S)  # parts = n_i - 1 >= 1
    cle = sum(1 for p in P if sum(1 for x in p if x % 2 == 1) <= T)
    print(f'(m,S)=({m},{S}) s={s} k={k} T={T} #vectors={len(P)} l<=T:{cle} l>T:{len(P)-cle}')
    tot += len(P); le += cle; gt += len(P) - cle
m, S = 8, 25
s, k = divmod(S, m - 1)
print('(8,25): s,k,T =', s, k, (s + k + 2 - m) * (m - 1), ' p(25)=', len(parts(25, 25)))
print('550-set total', tot, 'l<=T', le, 'l>T', gt, '-> implied (8,25) sample split: l<=T', 476 - le, 'l>T', 105 - gt)

# smallest failing cases
fails = []
for m in range(5, 30):
    for S in range(m, 400):
        s, k = divmod(S, m - 1)
        if not (2 <= k <= m - 2) or (m + S) % 2 == 0 or (m - 3) ** 2 > S + 1:
            continue
        T = (s + k + 2 - m) * (m - 1)
        if S > T:  # some vector with l > T exists (all n_i = 2)
            fails.append((S + m - 2, m, S, T))
fails.sort()
print('smallest failing (R, m, S, T):', fails[:6])

# m = 4 colouring in Remark rem:m4
V = ['x1', 'x2', 'x3', 'y', 'z1', 'z2', 'z3']
col0 = [('x1', 'x2'), ('x1', 'x3'), ('x2', 'x3'), ('y', 'z1'), ('y', 'z2'), ('y', 'z3')]
Ms = [[('x1', 'z2'), ('x2', 'z3'), ('x3', 'z1')], [('x1', 'z3'), ('x2', 'z1'), ('x3', 'z2')],
      [('y', 'x2'), ('x3', 'z3'), ('z1', 'z2')], [('y', 'x3'), ('x1', 'z1'), ('z2', 'z3')],
      [('y', 'x1'), ('x2', 'z2'), ('z1', 'z3')]]
allE = set(frozenset(e) for e in combinations(V, 2))
used = [frozenset(e) for e in col0] + [frozenset(e) for M in Ms for e in M]
ok = len(used) == 21 and set(used) == allE
for M in Ms:
    vs = [v for e in M for v in e]
    ok &= len(vs) == len(set(vs))
# colour 0 P4-free: brute force
adj0 = {v: set() for v in V}
for (u, w) in col0:
    adj0[u].add(w); adj0[w].add(u)
from itertools import permutations
p4 = any(all(q[i + 1] in adj0[q[i]] for i in range(3)) for q in permutations(V, 4))
print('m=4 colouring: partition+matchings ok:', ok, ' colour-0 has P4:', p4)

# Cube colouring of K8 and the Lean matrix
cube = [[0, 0, 0, 1, 0, 1, 1, 2], [0, 0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 0, 1, 2, 0, 1], [1, 0, 0, 0, 2, 1, 1, 0],
        [0, 1, 1, 2, 0, 0, 0, 1], [1, 0, 2, 1, 0, 0, 1, 0], [1, 2, 0, 1, 0, 1, 0, 0], [2, 1, 1, 0, 1, 0, 0, 0]]
okc = all(cube[i][j] == ({1: 0, 2: 1, 3: 2}[bin(i ^ j).count('1')]) for i in range(8) for j in range(8) if i != j)
print('Lean cubeCol == Hamming colouring (1->0, 2->1, 3->2):', okc)
