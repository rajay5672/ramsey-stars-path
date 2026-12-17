import sys, time
from collections import Counter
from common import verify_matchings
import analysis3

Ls = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [1, 2, 3, 4, 5, 6, 7, 8, 9]
amax = int(sys.argv[2]) if len(sys.argv) > 2 else 8
bmax = int(sys.argv[3]) if len(sys.argv) > 3 else 8
stats = Counter()
fails = []
t0 = time.time()
for L in Ls:
    for b in range(1, bmax + 1):
        for a in range(1, amax + 1):
            if (a * (L + 1) + b * L) % 2 == 0:
                continue
            try:
                M, how = analysis3.construct(a, b, L)
                good, msg = verify_matchings(a, b, L, M)
            except NotImplementedError as ex:
                stats[('residual', L % 4 if L % 2 else 'even')] += 1
                fails.append(((a, b, L), 'NotImplemented: ' + str(ex)))
                continue
            except Exception as ex:
                how, good, msg = '?', False, f"{type(ex).__name__}: {ex}"
            stats[(how, good)] += 1
            if not good:
                fails.append(((a, b, L), how + ': ' + msg))
for k, v in sorted(stats.items(), key=str):
    print(k, v)
for f in fails[:40]:
    print('FAIL/RESIDUAL', f)
print(f"{len(fails)} failures/residual, {time.time()-t0:.1f}s")
