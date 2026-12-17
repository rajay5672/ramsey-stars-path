"""Retry of the Part C cases of extended_range.py that exceeded the SAT conflict budget.

In the run logged in extended_range.log, Part C (colourings of K_(Sigma+m-3) for ell > T, built as in
Proposition 5.1 with the Hoffman--Rodger edge-colouring step done by a SAT solver) stopped on three
vectors with (m, Sigma) = (13, 34), N = 44, because the solver exceeded its budget of 2,000,000
conflicts. These are not failures of the construction: the edge colouring exists by the
Hoffman--Rodger theorem; the solver just did not find it within the budget. This script retries the
same three vectors with a larger budget (first argument) and checks any colouring found directly.

Usage: python -X utf8 extended_range_retry.py BUDGET"""
import sys
import time

from extended_range import build_lower2, params_new
from e2e import check_colouring

VECTORS = [
    [2, 2, 3, 2, 5, 6, 9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4],
    [2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 5, 2, 2, 2, 2, 3, 4, 4, 6, 2],
    [2] * 34,
]


def main():
    budget = int(sys.argv[1])
    m = 13
    res = []
    for ns in VECTORS:
        t0 = time.time()
        S, s, k, ell, T, inr = params_new(ns, m)
        assert (S, s, k, T) == (34, 2, 10, 12) and inr and ell > T, (S, s, k, ell, T, inr)
        out, how = build_lower2(ns, m, budget)
        if out is None:
            print(f'm={m} Sigma={S} ell={ell} c={len(ns)}: {how} (budget {budget}) {time.time() - t0:.1f}s',
                  flush=True)
            res.append(how)
            continue
        N, col = out
        ok, msg = check_colouring(N, col, ns, m)
        print(f'm={m} Sigma={S} ell={ell} c={len(ns)}: K_{N} colouring built, check: '
              f'{"ok" if ok else "FAIL " + str(msg)} {time.time() - t0:.1f}s', flush=True)
        res.append('ok' if ok else 'FAIL')
    print('summary:', {r: res.count(r) for r in set(res)})


if __name__ == '__main__':
    main()
