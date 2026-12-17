"""Driver for the per-vector records (results_*.jsonl), run after finest.jsonl is complete for m <= 11.
run_vectors.py resumes: vectors already present in an output file are skipped.
Usage: run_all_vectors.py workers"""
import sys, os, subprocess

here = os.path.dirname(os.path.abspath(__file__))
W = sys.argv[1] if len(sys.argv) > 1 else '2'
RUNS = [
    # all vectors, with the independent per-vector SAT cross-check (data/struct_solver.decompose)
    ('results_m9.jsonl', '9:10,11,12,13,18', 'all', 'xcheck', 'run_vectors_m9.log'),
    ('results_m10.jsonl', '10:11,12,13', 'all', 'xcheck', 'run_vectors_m10a.log'),
    # all vectors, without the cross-check (it costs 3-10 s per vector at these sizes)
    ('results_m9.jsonl', '9:19,20,26,27,34', 'all', 'noxcheck', 'run_vectors_m9.log'),
    ('results_m10.jsonl', '10:14,15,20,21,22,23', 'all', 'noxcheck', 'run_vectors_m10b.log'),
    ('results_m11.jsonl', '11:12,13,14,15,16,17', 'all', 'noxcheck', 'run_vectors_m11a.log'),
    # principled samples for the remaining (larger) Sigma: single colour, all n_i = 2, and per ell the
    # finest, the coarsest, (2^ell, one large odd entry) and 3 random vectors
    ('results_sample.jsonl', '10:29,30,31,38,39,47;'
     '11:22,23,24,25,26,32,33,34,35,42,43,44,52,53,62', 'sample', 'noxcheck', 'run_vectors_sample.log'),
]
for out, spec, mode, xc, log in RUNS:
    with open(os.path.join(here, 'logs', log), 'a') as f:
        subprocess.run([sys.executable, 'run_vectors.py', 'finest.jsonl', out, spec, mode, xc, W],
                       cwd=here, stdout=f, stderr=subprocess.STDOUT, check=False)
with open(os.path.join(here, 'logs', 'run_vectors_sample.log'), 'a') as f:
    f.write('ALLDONE\n')
