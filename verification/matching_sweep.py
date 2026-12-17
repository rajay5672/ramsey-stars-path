"""Run the referee's from-the-text implementation of the matching lemma (matching_check.py) on every
triple (a, b, L) in a box, and verify each output with matching_check.verify.

Usage: python -X utf8 matching_sweep.py SEED L_LIST A_LIST B_LIST
  L_LIST, A_LIST, B_LIST are Python range specs "start:stop:step" (stop exclusive) or comma lists.
Only triples with N = a(L+1) + bL odd are run (the hypothesis of the matching lemma).
Every free choice the text allows is randomised with the given seed (see matching_check.py)."""
import random
import sys
import time
from collections import Counter

from matching_check import matching_lemma


def parse(spec):
    if ':' in spec:
        parts = [int(x) for x in spec.split(':')]
        return list(range(*parts))
    return [int(x) for x in spec.split(',')]


def main():
    seed = int(sys.argv[1])
    Ls, As, Bs = parse(sys.argv[2]), parse(sys.argv[3]), parse(sys.argv[4])
    rng = random.Random(seed)
    print(f'seed {seed}; L in {Ls}; a in {As}; b in {Bs}; only N = a(L+1)+bL odd')
    stats = Counter()
    per_L = Counter()
    fails = []
    t0 = time.time()
    total = 0
    for L in Ls:
        tL = time.time()
        for a in As:
            for b in Bs:
                if (a * (L + 1) + b * L) % 2 == 0:
                    continue
                total += 1
                try:
                    _, _, case = matching_lemma(a, b, L, rng, stats)
                    per_L[(L, case)] += 1
                except Exception as ex:  # any failure of construction or verification
                    fails.append(((a, b, L), f'{type(ex).__name__}: {ex}'))
        print(f'  L={L}: done in {time.time() - tL:.1f}s', flush=True)
    print('triples run:', total)
    print('verified outputs by case:', dict(sorted(stats.items())))
    print('by (L, case):', dict(sorted(per_L.items(), key=str)))
    print('failures:', len(fails))
    for f in fails[:40]:
        print('FAIL', f)
    print(f'time {time.time() - t0:.1f}s')


if __name__ == '__main__':
    main()
