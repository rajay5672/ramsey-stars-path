# Multicolour Ramsey numbers of stars versus a path

Rahul Iyengar, December 2026. *Draft, not peer reviewed. No human expert has yet verified the proofs (see [Use of AI](#use-of-ai)).*

The paper is [`paper/main.pdf`](paper/main.pdf) (28 pages; source [`paper/main.tex`](paper/main.tex)).

## The question

For positive integers n_1, …, n_c and m, the Ramsey number R(K_{1,n_1}, …, K_{1,n_c}, P_m) is the
smallest N such that every colouring of the edges of the complete graph K_N with colours 1, …, c, c+1
contains a star K_{1,n_i} in some colour i ≤ c, or a path on m vertices in colour c+1.

Write Σ = (n_1 − 1) + … + (n_c − 1) = s(m−1) + k with 0 ≤ k ≤ m−2, and let ℓ be the number of even n_i.
The cases k ∈ {0, 1} were settled by Zhang–Zhang and by Wang. For 2 ≤ k ≤ m−2, Zhang and Hou
(arXiv:2308.09950) settled the case where m+Σ is even and s+k ≥ m−2. With one star (c = 1) the
number is classical (Parsons, 1974); the results below are new only for c ≥ 2, and for c = 1 they
agree with Parsons' theorem (`verification/parsons_c1/`).

## Results

All results are for m ≥ 5, m ≤ Σ and 2 ≤ k ≤ m−2.

1. **The case largely left open by Zhang and Hou (Theorem 1.2).** If m+Σ is odd and s+k ≥ m−2, then

   ```
   R = Σ + m − 1   if ℓ ≤ (s+k+2−m)(m−1),
   R = Σ + m − 2   otherwise.
   ```

   Together with Zhang and Hou's theorem, this determines R whenever s+k ≥ m−2. The main tool is a
   theorem on edge-disjoint near-perfect matchings in complete multipartite graphs whose parts have
   two consecutive sizes (Theorem 5.2).

2. **The remaining range s+k < m−2 (Theorem 8.2), for either parity of m+Σ.**
   - The paper gives an explicit formula in m, Σ and ℓ. It is always an upper bound for R.
   - It is the exact value except on a small explicit set W of parameters (about 1% of the parameter
     triples with m ≤ 40), where R is one of two consecutive integers.
   - The larger value on W would follow from a conjecture on near-perfect matchings (Conjecture M) that
     generalises Theorem 5.2. Conjecture M has been checked by computer in many cases, and the formula
     has been checked by computer on all 77 triples of W with m ≤ 16. In general it is not proved.
   - W contains no case with m ≤ 8. So, together with earlier results, **R is determined for 5 ≤ m ≤ 8
     and all n_1, …, n_c.**
   - In this range the value can lie well below Σ+m−2, down to Σ+⌊2m/3⌋. For example, for m = 7 and
     Σ = 9, R = 13 if ℓ ∈ {7, 9} and R = 14 if ℓ ≤ 5.

3. **A conjecture of L. Wang.** Take the conjecture in the form restated by Zhang and Hou. Within its
   range (m ≥ 5, m ≤ Σ, k ≥ 2, m+Σ odd), its predicted value Σ+m−1 is correct exactly when
   ℓ ≤ (s+k+2−m)(m−1). The smallest case where it is not correct is R(K_{1,4}, K_{1,4}, P_5) = 9. That
   value already follows from a theorem of Zhang and Hou (their Theorem 1.2(3)), and it has been
   verified in Lean 4 (see below).

## What is proved, what is computed, what is formally verified

- **Proved on paper** (the proofs are written out in the paper but have not yet been checked by a human expert):
  - Theorem 1.2 and Theorem 5.2.
  - Every upper bound in Theorem 8.2, and every lower bound in Theorem 8.2 outside W.
  - The consequences above for 5 ≤ m ≤ 8.
- **Computed, not proved:**
  - the value on W for m ≤ 16;
  - the computational evidence for Conjecture M;
  - the tables of exact values. These were checked against the theorems, and they agree.
- **Formally verified in Lean 4:**
  - Only R(K_{1,4}, K_{1,4}, P_5) = 9 is formally verified, in `lean/ramsey_K14_K14_P5.lean`.
  - Theorem 1.2 (only) is *stated* in Lean in `lean/ramsey_stars_path_main_statement.lean`. That is a
    statement only; its proof is `sorry`. Theorem 8.2 is not stated in Lean.
  - A Lean formalization of Theorem 5.2 is in progress and will be added here.

## Repository layout

```
paper/main.tex, paper/main.pdf   the paper, compiled with Tectonic 0.17.0 (XeLaTeX)
data/                            SAT computations of exact values for m = 5..8 (in the range of
                                 Theorem 1.2), the programs that produced them, logs, SHA256SUMS.txt
gap/                             computations for the remaining range s+k < m-2: NOTES.txt (working
                                 notes), finest.jsonl (702 exact values), results.jsonl.gz (29,833
                                 per-vector records; gunzip before use), scripts and logs
verification/                    checking scripts for the paper's computational claims, with their logs
lean/
  ramsey_K14_K14_P5.lean                 Lean 4 proof that R(K_{1,4}, K_{1,4}, P_5) = 9
  VERIFICATION.txt                       Lean/Mathlib versions, #print axioms output, SHA-256
  ramsey_stars_path_main_statement.lean  Lean statement of the main theorem (statement only)
  lean-toolchain, lakefile.toml, lake-manifest.json   pinned toolchain (v4.33.1) and Mathlib
```

## Checking the Lean proof

Install [elan](https://github.com/leanprover/elan). Then, in `lean/`, run:

```
lake exe cache get
lake env lean ramsey_K14_K14_P5.lean
```

The check takes about 20 seconds once Mathlib is downloaded. To see the axioms, append
`#print axioms ramsey_K14_K14_P5` to a copy of the file. The expected output is
`[propext, Classical.choice, Quot.sound]`, the standard axioms of Lean and Mathlib.

## Rerunning the computations

The scripts need Python 3.12. Some need python-sat (`pip install python-sat`; the logged runs used
PySAT 1.9.dev27 with CaDiCaL 1.5.3). Table 1 of the paper lists the logs in `verification/`, and
those logs record the command that produced them; `gap/NOTES.txt` describes the runs whose logs are in
`gap/logs/`. Before running the scripts in `gap/`, unpack `gap/results.jsonl.gz` there.
`gap/run_finest.py` reads the free memory with a Windows-only call (`ctypes.windll`); replace `free_ram_gb()` to
run the script elsewhere.

## Use of AI

The results were found with an AI-assisted research pipeline run by the author (Claude models via the
Anthropic API). The Lean proof was found by the pipeline and checked by the Lean kernel. The paper was
drafted largely by an AI model (Claude) from the pipeline's output, and the check scripts and this
README were written by Claude. **No human expert
has yet verified the proofs, and the author's own review is in progress.** Section 11 of the paper
describes the use of AI in detail.

## References

- X. Zhang and X. Hou, *Multicolor Ramsey number of stars versus a path*, arXiv:2308.09950;
  J. Math. Res. Appl. 44 (2024).
- L. Wang, Graphs Combin. 36 (2020) 515–524.
- T. D. Parsons, *Path-star Ramsey numbers*, J. Combin. Theory Ser. B 17 (1974) 51–58.
- B. Li and B. Ning, *On path-quasar Ramsey numbers*, arXiv:1401.3545.

## Citing this work

R. Iyengar, *Multicolour Ramsey numbers of stars versus a path*, draft, December 2026,
https://github.com/rajay5672/ramsey-stars-path.

## License

- Code (Python and shell scripts, Lean files and the Lean project files): [MIT](LICENSE).
- Paper, PDFs, text, data and logs: [CC BY 4.0](LICENSE-CC-BY-4.0.txt).
