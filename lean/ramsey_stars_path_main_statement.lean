import Mathlib

/-!
Multicolour Ramsey numbers `R(K_{1,n₁}, …, K_{1,n_c}, P_m)` of stars versus a path.

Notation: `S = Σᵢ (nᵢ - 1)`, `S = s(m-1) + k` with `0 ≤ k ≤ m-2`, `ℓ = #{i : nᵢ even}` and
`T = (s + k + 2 - m)(m - 1)`.

X. Zhang and X. Hou (arXiv:2308.09950; J. Math. Res. Appl. 44 (2024) 465–469, Theorem 1.2(1)) proved
`R = S + m - 1` when `m ≤ S`, `2 ≤ k ≤ m - 2`, `s + k ≥ m - 2` and `m + S` is even. This file states the
exact value in the case they left open, `m + S` odd:

  if `m ≥ 5`, `2 ≤ k ≤ m - 2`, `s + k ≥ m - 2` and `m + S` is odd, then
  `R = S + m - 1` if `ℓ ≤ T`, and `R = S + m - 2` if `ℓ > T`.

The condition `m ≤ S` is not assumed: it follows from the other hypotheses (if `s = 0` then
`k = m - 2`, so `S = m - 2` and `m + S` is even). The hypothesis `s + k ≥ m - 2` makes the
natural-number subtraction `s + k + 2 - m` exact. Colours with `nᵢ = 1` cannot be used at all, so
the statement assumes `nᵢ ≥ 2`.

This is Theorem 1.2 of the accompanying paper (`paper/main.tex`), where it is proved
on paper. The proof is not yet formalised: the theorem below ends in `sorry`.

Encoding. A colouring of `K_N` is a symmetric `col : Fin N → Fin N → Fin (c+1)`; colours
`i.castSucc` (`i : Fin c`) are the star colours and `Fin.last c` is the path colour. The diagonal is
never used. `Arrows N c n m` says every such colouring has a star `K_{1,nᵢ}` in some colour `i` or a
path on `m` vertices in the last colour. Since `Arrows` is monotone in `N` (restrict a colouring), the
pair `Arrows R ∧ ¬ Arrows (R-1)` says exactly that the Ramsey number is `R`.
-/

open Finset

/-- Some vertex has at least `k` neighbours `u ≠ v` joined to it in colour `i` (a star `K_{1,k}`). -/
def HasStarC {N c : ℕ} (col : Fin N → Fin N → Fin (c + 1)) (i : Fin (c + 1)) (k : ℕ) : Prop :=
  ∃ v : Fin N, k ≤ (univ.filter (fun u => u ≠ v ∧ col v u = i)).card

/-- `m` distinct vertices `v 0, …, v (m-1)` with every consecutive pair joined in colour `i`
(a path `P_m`). -/
def HasPathC {N c : ℕ} (col : Fin N → Fin N → Fin (c + 1)) (i : Fin (c + 1)) (m : ℕ) : Prop :=
  ∃ v : Fin m → Fin N, Function.Injective v ∧
    ∀ j : ℕ, ∀ h : j + 1 < m, col (v ⟨j, by omega⟩) (v ⟨j + 1, h⟩) = i

/-- `K_N → (K_{1,n₀}, …, K_{1,n_{c-1}}, P_m)`. -/
def Arrows (N c : ℕ) (n : Fin c → ℕ) (m : ℕ) : Prop :=
  ∀ col : Fin N → Fin N → Fin (c + 1), (∀ x y, col x y = col y x) →
    (∃ i : Fin c, HasStarC col i.castSucc (n i)) ∨ HasPathC col (Fin.last c) m

/-- The exact value of `R(K_{1,n₁}, …, K_{1,n_c}, P_m)` in the case left open by Zhang and Hou:
`m + S` odd and `s + k ≥ m - 2` (Theorem 1.2 of the paper). The value is `S + m - 1` if
`ℓ ≤ (s + k + 2 - m)(m - 1)` and `S + m - 2` otherwise. Not yet formalised. -/
theorem ramsey_stars_path_odd (c m s k : ℕ) (n : Fin c → ℕ) (hn : ∀ i, 2 ≤ n i) (hm : 5 ≤ m)
    (hS : ∑ i, (n i - 1) = s * (m - 1) + k) (hk : 2 ≤ k) (hkm : k ≤ m - 2)
    (hsk : m - 2 ≤ s + k)
    (hodd : (m + ∑ i, (n i - 1)) % 2 = 1) :
    Arrows (if (univ.filter (fun i => n i % 2 = 0)).card ≤ (s + k + 2 - m) * (m - 1)
        then ∑ i, (n i - 1) + m - 1 else ∑ i, (n i - 1) + m - 2) c n m ∧
    ¬ Arrows ((if (univ.filter (fun i => n i % 2 = 0)).card ≤ (s + k + 2 - m) * (m - 1)
        then ∑ i, (n i - 1) + m - 1 else ∑ i, (n i - 1) + m - 2) - 1) c n m := by
  sorry
