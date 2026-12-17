-- Proof found by an AI-assisted proving pipeline (Claude models) and checked by the Lean kernel.
import Mathlib

/-!
Multicolour Ramsey numbers of stars versus a path: the smallest case of the paper's Theorem 1.2
with `ℓ > T`.

This file proves `R(K_{1,4}, K_{1,4}, P_5) = 9`: every 3-colouring of the edges of `K_9` has a vertex
with 4 edges of colour 0, or a vertex with 4 edges of colour 1, or a path on 5 vertices in colour 2;
and some 3-colouring of `K_8` has none of these.

The value 9 already follows from Theorem 1.2(3) of X. Zhang and X. Hou (arXiv:2308.09950). It is the
smallest case in which the value `Σ + m - 1` (here 10) predicted by the conjecture of L. Wang, in the
form restated by Zhang and Hou, does not hold.

A colouring of `K_n` is a symmetric function `c : Fin n → Fin n → Fin 3`; its value on the diagonal is
never used (stars count only `u ≠ v`, and the 5 path vertices are distinct).
-/

/-- Some vertex has at least `k` neighbours `u ≠ v` joined to it in colour `col` (a star `K_{1,k}`). -/
def HasStar {n : ℕ} (c : Fin n → Fin n → Fin 3) (col : Fin 3) (k : ℕ) : Prop :=
  ∃ v : Fin n, k ≤ (Finset.univ.filter (fun u => u ≠ v ∧ c v u = col)).card

/-- Five distinct vertices `v 0, …, v 4` with every consecutive pair joined in colour `col`
(a path `P_5`). -/
def HasPath5 {n : ℕ} (c : Fin n → Fin n → Fin 3) (col : Fin 3) : Prop :=
  ∃ v : Fin 5 → Fin n, Function.Injective v ∧ ∀ i : Fin 4, c (v i.castSucc) (v i.succ) = col

section
def cubeCol : Fin 8 → Fin 8 → Fin 3 :=
  ![![0,0,0,1,0,1,1,2], ![0,0,1,0,1,0,2,1], ![0,1,0,0,1,2,0,1], ![1,0,0,0,2,1,1,0],
    ![0,1,1,2,0,0,0,1], ![1,0,2,1,0,0,1,0], ![1,2,0,1,0,1,0,0], ![2,1,1,0,1,0,0,0]]

theorem ramsey_K14_K14_P5_part_b : ∃ c : Fin 8 → Fin 8 → Fin 3, (∀ x y, c x y = c y x) ∧ ¬ HasStar c 0 4 ∧ ¬ HasStar c 1 4 ∧ ¬ HasPath5 c 2 := by
  refine ⟨cubeCol, ?_, ?_, ?_, ?_⟩
  · decide
  · simp only [HasStar, not_exists, not_le]
    decide
  · simp only [HasStar, not_exists, not_le]
    decide
  · have key : ∀ a b d : Fin 8, cubeCol a b = 2 → cubeCol b d = 2 → a = d := by decide
    unfold HasPath5
    rintro ⟨v, hv, hp⟩
    have h := key _ _ _ (hp 0) (hp 1)
    exact absurd (hv h) (by decide)
end

section
theorem ramsey_K14_K14_P5_P4_end (G : SimpleGraph (Fin 9)) (hP : ∀ a b d e f : Fin 9, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → a ≠ d → a ≠ e → a ≠ f → b ≠ e → b ≠ f → d ≠ f → False) (p0 p1 p2 p3 x : Fin 9) (h01 : G.Adj p0 p1) (h12 : G.Adj p1 p2) (h23 : G.Adj p2 p3) (n02 : p0 ≠ p2) (n03 : p0 ≠ p3) (n13 : p1 ≠ p3) (hx : G.Adj p0 x) : x = p1 ∨ x = p2 ∨ x = p3 := by
  by_contra h
  exact hP x p0 p1 p2 p3 hx.symm h01 h12 h23
    (fun e => h (Or.inl e)) (fun e => h (Or.inr (Or.inl e))) (fun e => h (Or.inr (Or.inr e)))
    n02 n03 n13
end

section
theorem ramsey_K14_K14_P5_P4_int (G : SimpleGraph (Fin 9)) (hP : ∀ a b d e f : Fin 9, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → a ≠ d → a ≠ e → a ≠ f → b ≠ e → b ≠ f → d ≠ f → False) (hdeg : ∀ v : Fin 9, ∃ b b' : Fin 9, b ≠ b' ∧ G.Adj v b ∧ G.Adj v b') (p0 p1 p2 p3 x : Fin 9) (h01 : G.Adj p0 p1) (h12 : G.Adj p1 p2) (h23 : G.Adj p2 p3) (n02 : p0 ≠ p2) (n03 : p0 ≠ p3) (n13 : p1 ≠ p3) (hx : G.Adj p1 x) : x = p0 ∨ x = p2 ∨ x = p3 := by
  by_contra h
  push_neg at h
  obtain ⟨hx0, hx2, hx3⟩ := h
  obtain ⟨b, b', hbb, hb, hb'⟩ := hdeg p0
  have e1 := ramsey_K14_K14_P5_P4_end G hP p0 p1 p2 p3 b h01 h12 h23 n02 n03 n13 hb
  have e2 := ramsey_K14_K14_P5_P4_end G hP p0 p1 p2 p3 b' h01 h12 h23 n02 n03 n13 hb'
  have key : G.Adj p0 p2 ∨ G.Adj p0 p3 := by
    rcases e1 with e | e | e
    · rcases e2 with e' | e' | e'
      · exact absurd (e.trans e'.symm) hbb
      · rw [e'] at hb'; exact Or.inl hb'
      · rw [e'] at hb'; exact Or.inr hb'
    · rw [e] at hb; exact Or.inl hb
    · rw [e] at hb; exact Or.inr hb
  rcases key with k | k
  · exact hP x p1 p0 p2 p3 hx.symm h01.symm k h23 hx0 hx2 hx3 (G.ne_of_adj h12) n13 n03
  · exact hP x p1 p0 p3 p2 hx.symm h01.symm k h23.symm hx0 hx3 hx2 n13 (G.ne_of_adj h12) n02
end

section
theorem ramsey_K14_K14_P5_K_P4 (G : SimpleGraph (Fin 9)) (hP : ∀ a b d e f : Fin 9, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → a ≠ d → a ≠ e → a ≠ f → b ≠ e → b ≠ f → d ≠ f → False) (hdeg : ∀ v : Fin 9, ∃ b b' : Fin 9, b ≠ b' ∧ G.Adj v b ∧ G.Adj v b') (a p0 p2 p3 : Fin 9) (h0 : G.Adj p0 a) (h2 : G.Adj a p2) (h3 : G.Adj p2 p3) (n02 : p0 ≠ p2) (n03 : p0 ≠ p3) (na3 : a ≠ p3) : ∃ S : Finset (Fin 9), a ∈ S ∧ 3 ≤ S.card ∧ S.card ≤ 4 ∧ (∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) ∧ (∀ C : Finset (Fin 9), (∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C) → (∃ u ∈ S, u ∈ C) → S ⊆ C) := by
  have hp0a : p0 ≠ a := G.ne_of_adj h0
  have ha2 : a ≠ p2 := G.ne_of_adj h2
  have h23' : p2 ≠ p3 := G.ne_of_adj h3
  have hcard : ({p0, a, p2, p3} : Finset (Fin 9)).card = 4 := by
    simp [Finset.card_insert_eq_ite, hp0a, n02, n03, ha2, na3, h23']
  refine ⟨{p0, a, p2, p3}, by simp, by omega, by omega, ?_, ?_⟩
  · intro u hu w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with h | h | h | h <;> rw [h] at hw
    · have := ramsey_K14_K14_P5_P4_end G hP p0 a p2 p3 w h0 h2 h3 n02 n03 na3 hw
      tauto
    · have := ramsey_K14_K14_P5_P4_int G hP hdeg p0 a p2 p3 w h0 h2 h3 n02 n03 na3 hw
      tauto
    · have := ramsey_K14_K14_P5_P4_int G hP hdeg p3 p2 a p0 w h3.symm h2.symm h0.symm
        na3.symm n03.symm n02.symm hw
      tauto
    · have := ramsey_K14_K14_P5_P4_end G hP p3 p2 a p0 w h3.symm h2.symm h0.symm
        na3.symm n03.symm n02.symm hw
      tauto
  · rintro C hC ⟨u, hu, huC⟩
    have A : p0 ∈ C → a ∈ C := fun h => hC _ h _ h0
    have A' : a ∈ C → p0 ∈ C := fun h => hC _ h _ h0.symm
    have B : p2 ∈ C → a ∈ C := fun h => hC _ h _ h2.symm
    have B' : a ∈ C → p2 ∈ C := fun h => hC _ h _ h2
    have D : p3 ∈ C → p2 ∈ C := fun h => hC _ h _ h3.symm
    have D' : p2 ∈ C → p3 ∈ C := fun h => hC _ h _ h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    have ha : a ∈ C := by
      rcases hu with h | h | h | h <;> rw [h] at huC
      · exact A huC
      · exact huC
      · exact B huC
      · exact B (D huC)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨A' ha, ha, B' ha, D' (B' ha)⟩
end

section
theorem ramsey_K14_K14_P5_K_tri (G : SimpleGraph (Fin 9)) (hdeg : ∀ v : Fin 9, ∃ b b' : Fin 9, b ≠ b' ∧ G.Adj v b ∧ G.Adj v b') (a : Fin 9) (hno : ∀ p0 p2 p3 : Fin 9, G.Adj p0 a → G.Adj a p2 → G.Adj p2 p3 → p0 ≠ p2 → p0 ≠ p3 → a ≠ p3 → False) : ∃ S : Finset (Fin 9), a ∈ S ∧ 3 ≤ S.card ∧ S.card ≤ 4 ∧ (∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) ∧ (∀ C : Finset (Fin 9), (∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C) → (∃ u ∈ S, u ∈ C) → S ⊆ C) := by
  obtain ⟨b, b', hbb, hb, hb'⟩ := hdeg a
  have hab : a ≠ b := G.ne_of_adj hb
  have hab' : a ≠ b' := G.ne_of_adj hb'
  have i1 : ∀ w, G.Adj b w → w = a ∨ w = b' := by
    intro w hw; by_contra h; push_neg at h
    exact hno b' b w hb'.symm hb hw hbb.symm (Ne.symm h.2) (Ne.symm h.1)
  have i2 : ∀ w, G.Adj b' w → w = a ∨ w = b := by
    intro w hw; by_contra h; push_neg at h
    exact hno b b' w hb.symm hb' hw hbb (Ne.symm h.2) (Ne.symm h.1)
  obtain ⟨c, c', hcc, hc, hc'⟩ := hdeg b
  have hbb' : G.Adj b b' := by
    rcases i1 c hc with e | e
    · rcases i1 c' hc' with e' | e'
      · exact absurd (e.trans e'.symm) hcc
      · rw [e'] at hc'; exact hc'
    · rw [e] at hc; exact hc
  have i3 : ∀ w, G.Adj a w → w = b ∨ w = b' := by
    intro w hw; by_contra h; push_neg at h
    exact hno w b b' hw.symm hb hbb' h.1 h.2 hab'
  have hcard : ({a, b, b'} : Finset (Fin 9)).card = 3 := by
    simp [Finset.card_insert_eq_ite, hab, hab', hbb]
  refine ⟨{a, b, b'}, by simp, by omega, by omega, ?_, ?_⟩
  · intro u hu w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with h | h | h <;> rw [h] at hw
    · have := i3 w hw; tauto
    · have := i1 w hw; tauto
    · have := i2 w hw; tauto
  · rintro C hC ⟨u, hu, huC⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    have ha : a ∈ C := by
      rcases hu with h | h | h <;> rw [h] at huC
      · exact huC
      · exact hC _ huC _ hb.symm
      · exact hC _ huC _ hb'.symm
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨ha, hC _ ha _ hb, hC _ ha _ hb'⟩
end

section
theorem ramsey_K14_K14_P5_K (G : SimpleGraph (Fin 9)) (hP : ∀ a b d e f : Fin 9, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → a ≠ d → a ≠ e → a ≠ f → b ≠ e → b ≠ f → d ≠ f → False) (hdeg : ∀ v : Fin 9, ∃ b b' : Fin 9, b ≠ b' ∧ G.Adj v b ∧ G.Adj v b') (a : Fin 9) : ∃ S : Finset (Fin 9), a ∈ S ∧ 3 ≤ S.card ∧ S.card ≤ 4 ∧ (∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) ∧ (∀ C : Finset (Fin 9), (∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C) → (∃ u ∈ S, u ∈ C) → S ⊆ C) := by
  by_cases h : ∃ p0 p2 p3 : Fin 9, G.Adj p0 a ∧ G.Adj a p2 ∧ G.Adj p2 p3 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ a ≠ p3
  · obtain ⟨p0, p2, p3, h1, h2, h3, h4, h5, h6⟩ := h
    exact ramsey_K14_K14_P5_K_P4 G hP hdeg a p0 p2 p3 h1 h2 h3 h4 h5 h6
  · exact ramsey_K14_K14_P5_K_tri G hdeg a
      (fun p0 p2 p3 h1 h2 h3 h4 h5 h6 => h ⟨p0, p2, p3, h1, h2, h3, h4, h5, h6⟩)
end

section
theorem ramsey_K14_K14_P5_count_aux (S0 S1 S2 : Finset (Fin 9)) (h0 : 3 ≤ S0.card) (h1 : 3 ≤ S1.card) (h2 : 3 ≤ S2.card) (d01 : Disjoint S0 S1) (d2 : Disjoint (S0 ∪ S1) S2) : S0.card = 3 ∧ S1.card = 3 ∧ S2.card = 3 ∧ S0 ∪ S1 ∪ S2 = Finset.univ := by
  have e1 : (S0 ∪ S1).card = S0.card + S1.card := Finset.card_union_of_disjoint d01
  have e2 : (S0 ∪ S1 ∪ S2).card = (S0 ∪ S1).card + S2.card := Finset.card_union_of_disjoint d2
  have hle : (S0 ∪ S1 ∪ S2).card ≤ 9 := by
    have := Finset.card_le_univ (S0 ∪ S1 ∪ S2)
    rw [Fintype.card_fin] at this
    exact this
  refine ⟨by omega, by omega, by omega, ?_⟩
  apply Finset.eq_univ_of_card
  rw [Fintype.card_fin]
  omega
end

section
theorem ramsey_K14_K14_P5_core (G : SimpleGraph (Fin 9)) (hP : ∀ a b d e f : Fin 9, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → a ≠ d → a ≠ e → a ≠ f → b ≠ e → b ≠ f → d ≠ f → False) (hdeg : ∀ v : Fin 9, ∃ b b' : Fin 9, b ≠ b' ∧ G.Adj v b ∧ G.Adj v b') : ∀ v : Fin 9, ∃ S : Finset (Fin 9), v ∈ S ∧ S.card = 3 ∧ (∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) := by
  obtain ⟨S0, h0a, h0c3, h0c4, h0cl, h0con⟩ := ramsey_K14_K14_P5_K G hP hdeg 0
  have hex : ∃ x, x ∉ S0 := by
    by_contra h
    push_neg at h
    have e : S0 = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    rw [e] at h0c4
    simp at h0c4
  obtain ⟨x, hx⟩ := hex
  obtain ⟨Sx, hxa, hxc3, hxc4, hxcl, hxcon⟩ := ramsey_K14_K14_P5_K G hP hdeg x
  have d01 : Disjoint S0 Sx := by
    rw [Finset.disjoint_left]
    intro u hu0 hux
    exact hx (hxcon S0 h0cl ⟨u, hux, hu0⟩ hxa)
  have hey : ∃ y, y ∉ S0 ∪ Sx := by
    by_contra h
    push_neg at h
    have e : S0 ∪ Sx = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    have := Finset.card_union_le S0 Sx
    rw [e] at this
    simp at this
    omega
  obtain ⟨y, hy⟩ := hey
  have hcl : ∀ u ∈ S0 ∪ Sx, ∀ w, G.Adj u w → w ∈ S0 ∪ Sx := by
    intro u hu w hw
    rw [Finset.mem_union] at hu ⊢
    rcases hu with h | h
    · exact Or.inl (h0cl u h w hw)
    · exact Or.inr (hxcl u h w hw)
  obtain ⟨Sy, hya, hyc3, hyc4, hycl, hycon⟩ := ramsey_K14_K14_P5_K G hP hdeg y
  have d2 : Disjoint (S0 ∪ Sx) Sy := by
    rw [Finset.disjoint_left]
    intro u hu huy
    exact hy (hycon _ hcl ⟨u, huy, hu⟩ hya)
  obtain ⟨c0, cx, cy, hu⟩ := ramsey_K14_K14_P5_count_aux S0 Sx Sy h0c3 hxc3 hyc3 d01 d2
  intro v
  have hv : v ∈ S0 ∪ Sx ∪ Sy := by rw [hu]; exact Finset.mem_univ v
  rw [Finset.mem_union, Finset.mem_union] at hv
  rcases hv with (h | h) | h
  · exact ⟨S0, h, c0, h0cl⟩
  · exact ⟨Sx, h, cx, hxcl⟩
  · exact ⟨Sy, h, cy, hycl⟩
end

section
theorem ramsey_K14_K14_P5_hasPath5_of (c : Fin 9 → Fin 9 → Fin 3) (a b d e f : Fin 9) (nab : a ≠ b) (nad : a ≠ d) (nae : a ≠ e) (naf : a ≠ f) (nbd : b ≠ d) (nbe : b ≠ e) (nbf : b ≠ f) (nde : d ≠ e) (ndf : d ≠ f) (nef : e ≠ f) (h1 : c a b = 2) (h2 : c b d = 2) (h3 : c d e = 2) (h4 : c e f = 2) : HasPath5 c 2 := by
  unfold HasPath5
  refine ⟨![a, b, d, e, f], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij nab | exact absurd hij.symm nab
      | exact absurd hij nad | exact absurd hij.symm nad
      | exact absurd hij nae | exact absurd hij.symm nae
      | exact absurd hij naf | exact absurd hij.symm naf
      | exact absurd hij nbd | exact absurd hij.symm nbd
      | exact absurd hij nbe | exact absurd hij.symm nbe
      | exact absurd hij nbf | exact absurd hij.symm nbf
      | exact absurd hij nde | exact absurd hij.symm nde
      | exact absurd hij ndf | exact absurd hij.symm ndf
      | exact absurd hij nef | exact absurd hij.symm nef
  · intro i
    fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4
end

section
theorem ramsey_K14_K14_P5_deg_sum (c : Fin 9 → Fin 9 → Fin 3) (v : Fin 9) : (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 0)).card + (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 1)).card + (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 2)).card = 8 := by
  have d1 : Disjoint (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 0))
      (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 1)) := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2
    have := h1.2.symm.trans h2.2
    exact absurd this (by decide)
  have d2a : Disjoint (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 0))
      (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 2)) := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2
    have := h1.2.symm.trans h2.2
    exact absurd this (by decide)
  have d2b : Disjoint (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 1))
      (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 2)) := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2
    have := h1.2.symm.trans h2.2
    exact absurd this (by decide)
  have d2 : Disjoint (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 0) ∪
      Finset.univ.filter (fun u => u ≠ v ∧ c v u = 1))
      (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 2)) := by
    rw [Finset.disjoint_union_left]
    exact ⟨d2a, d2b⟩
  rw [← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint d2]
  have e : Finset.univ.filter (fun u => u ≠ v ∧ c v u = 0) ∪
      Finset.univ.filter (fun u => u ≠ v ∧ c v u = 1) ∪
      Finset.univ.filter (fun u => u ≠ v ∧ c v u = 2) = Finset.univ.erase v := by
    ext u
    have hc : c v u = 0 ∨ c v u = 1 ∨ c v u = 2 := by
      generalize c v u = x
      fin_cases x <;> simp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro h
      tauto
  rw [e, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp
end

section
theorem ramsey_K14_K14_P5_parity (c : Fin 9 → Fin 9 → Fin 3) (hc : ∀ x y, c x y = c y x) (h : ∀ v : Fin 9, (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 0)).card = 3) : False := by
  classical
  let G := SimpleGraph.fromRel (fun u w : Fin 9 => c u w = 0)
  have hn : ∀ v, G.neighborFinset v = Finset.univ.filter (fun u => u ≠ v ∧ c v u = 0) := by
    intro v
    ext u
    simp [G, SimpleGraph.mem_neighborFinset, SimpleGraph.fromRel_adj, hc u v]
    first
      | tauto
      | (constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨fun e => h1 e.symm, h2⟩)
      | (constructor <;> intro h1 <;> exact fun e => h1 e.symm)
  have hd : ∀ v, G.degree v = 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn v]
    convert h v
  have := G.sum_degrees_eq_twice_card_edges
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega
end

section
theorem ramsey_K14_K14_P5_part_a : ∀ c : Fin 9 → Fin 9 → Fin 3, (∀ x y, c x y = c y x) → HasStar c 0 4 ∨ HasStar c 1 4 ∨ HasPath5 c 2 := by
  intro c hc
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  unfold HasStar at h0 h1
  push_neg at h0 h1
  have hadj : ∀ u w, (SimpleGraph.fromRel (fun u w : Fin 9 => c u w = 2)).Adj u w ↔ u ≠ w ∧ c u w = 2 := by
    intro u w
    simp only [SimpleGraph.fromRel_adj, hc w u, or_self]
  generalize SimpleGraph.fromRel (fun u w : Fin 9 => c u w = 2) = G at hadj
  have hP : ∀ a b d e f : Fin 9, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → a ≠ d → a ≠ e → a ≠ f → b ≠ e → b ≠ f → d ≠ f → False := by
    intro a b d e f hab hbd hde hef n1 n2 n3 n4 n5 n6
    rw [hadj] at hab hbd hde hef
    exact h2 (ramsey_K14_K14_P5_hasPath5_of c a b d e f hab.1 n1 n2 n3 hbd.1 n4 n5 hde.1 n6 hef.1 hab.2 hbd.2 hde.2 hef.2)
  have hdeg : ∀ v : Fin 9, ∃ b b' : Fin 9, b ≠ b' ∧ G.Adj v b ∧ G.Adj v b' := by
    intro v
    have := ramsey_K14_K14_P5_deg_sum c v
    have a := h0 v
    have b := h1 v
    have hlt : 1 < (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 2)).card := by omega
    obtain ⟨b, hb, b', hb', hne⟩ := Finset.one_lt_card.mp hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
    exact ⟨b, b', hne, (hadj v b).2 ⟨Ne.symm hb.1, hb.2⟩, (hadj v b').2 ⟨Ne.symm hb'.1, hb'.2⟩⟩
  have hd : ∀ v : Fin 9, (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 0)).card = 3 := by
    intro v
    obtain ⟨S, hvS, hS3, hcl⟩ := ramsey_K14_K14_P5_core G hP hdeg v
    have hsub : (Finset.univ.filter (fun u => u ≠ v ∧ c v u = 2)) ⊆ S.erase v := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_erase.mpr ⟨hu.1, hcl v hvS u ((hadj v u).2 ⟨Ne.symm hu.1, hu.2⟩)⟩
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvS] at h3
    have := ramsey_K14_K14_P5_deg_sum c v
    have := h0 v
    have := h1 v
    omega
  exact ramsey_K14_K14_P5_parity c hc hd
end

section
theorem ramsey_K14_K14_P5 :
    (∀ c : Fin 9 → Fin 9 → Fin 3, (∀ x y, c x y = c y x) →
        HasStar c 0 4 ∨ HasStar c 1 4 ∨ HasPath5 c 2) ∧
    (∃ c : Fin 8 → Fin 8 → Fin 3, (∀ x y, c x y = c y x) ∧
        ¬ HasStar c 0 4 ∧ ¬ HasStar c 1 4 ∧ ¬ HasPath5 c 2) := by
  exact ⟨ramsey_K14_K14_P5_part_a, ramsey_K14_K14_P5_part_b⟩
end

#print axioms ramsey_K14_K14_P5
