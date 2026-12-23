/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.Mixing
import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.Multigraph
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-! # Expanders given by permutations

A family of permutations describes a regular graph with an edge from `v` to each `π i v`. This is
the form in which
expanders are constructed, raised to powers and used in algorithms.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



open _root_.Finset _root_.Matrix _root_.Equiv Cslib.CryptoNotes.Matrix

variable {ι κ V W : Type*} [Fintype ι] [Fintype κ] [Fintype V] [Fintype W] {π : ι
    → Perm V} {ε δ : ℝ}

/-- Averaging over the permutations multiplies the norm of every function with mean zero by at most
`|ε|`. The empty family
satisfies this for every `ε`, and the sign of `ε` is ignored, so a statement should also ask for
`Nonempty ι` and `0 ≤ ε`. -/
def IsExpandingFamily (π : ι → Perm V) (ε : ℝ) : Prop :=
  ∀ x : V → ℝ, ∑ v, x v = 0 → ∑ v, (∑ i, x (π i v)) ^ 2 ≤ (ε * Fintype.card ι) ^ 2 * ∑ v, x v ^ 2

/-- The graph of degree `2 |ι|` with an edge from `v` to `π i v` for each `i` and `v`. -/
def Multigraph.ofPerms (π : ι → Perm V) : Multigraph V (ι × V) := ⟨fun e => e.2, fun e => π e.1 e.2⟩

/-- The bipartite graph of degree `|ι|` with an edge from `v` on the left to `π i v` on the right
for each `i` and `v`. -/
def Multigraph.bipartiteOfPerms (π : ι → Perm V) : Multigraph (V ⊕ V) (ι × V) :=
  ⟨fun e => .inl e.2, fun e => .inr (π e.1 e.2)⟩

theorem Multigraph.ofPerms_regular (π : ι → Perm V) : (ofPerms π).IsRegularOfDegree (2
    * Fintype.card ι) := fun v => by
  classical
  rw [degree_eq, card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h₁ (i w) : (ofPerms π).tail (i, w) = v ↔ w = v := Iff.rfl
  have h₂ (i w) : (ofPerms π).head (i, w) = v ↔ w = (π i).symm v := (π i).eq_symm_apply.symm
  simp only [h₁, h₂]
  rw [sum_congr rfl fun _ _ => Fintype.sum_eq_single v fun _ h => ite_eq_right h]
  simp [two_mul]

theorem Multigraph.bipartiteOfPerms_regular (π : ι → Perm V) :
    (bipartiteOfPerms π).IsRegularOfDegree (Fintype.card ι) := fun v => by
  classical
  rw [degree_eq, card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  cases v <;>
      simp only [bipartiteOfPerms, Sum.inl.injEq, Sum.inr.injEq, ← Equiv.eq_symm_apply,
      sum_ite_eq'] <;> simp

open _root_.Matrix Cslib.CryptoNotes.Matrix in
/-- The number of permutations in the family that take `v` to `w`. -/
def Matrix.ofPerms [DecidableEq V] (π : ι → Perm V) : Matrix V V ℝ := of fun v w =>
    ∑ i, if π i v = w then 1 else 0

open _root_.Matrix Cslib.CryptoNotes.Matrix in
theorem Matrix.ofPerms_mulVec [DecidableEq V] (π : ι → Perm V) (x : V → ℝ) (v : V) :
    (ofPerms π *ᵥ x) v = ∑ i, x (π i v) := by
  simp only [mulVec, dotProduct, ofPerms, of_apply, Finset.sum_mul]
  rw [sum_comm]; simp

open _root_.Matrix Cslib.CryptoNotes.Matrix in
theorem Matrix.sum_ofPerms [DecidableEq V] (π : ι → Perm V) (v : V) : ∑ w,
    ofPerms π v w = Fintype.card ι := by
  simpa [mulVec, dotProduct] using ofPerms_mulVec π (fun _ => 1) v

omit [Fintype V] in
open _root_.Matrix Cslib.CryptoNotes.Matrix in
theorem Matrix.transpose_ofPerms [DecidableEq V] (π : ι → Perm V) : (ofPerms π)ᵀ = ofPerms fun i =>
    (π i).symm := by
  ext v w; simp only [ofPerms, transpose_apply, of_apply, Equiv.symm_apply_eq, eq_comm (a := v)]

namespace IsExpandingFamily

theorem iff_isExpander [DecidableEq V] :
    IsExpandingFamily π ε ↔ Matrix.IsExpander (ofPerms π) (Fintype.card ι) (ε * Fintype.card ι) :=
        by
  refine ⟨fun h =>
      ⟨sum_ofPerms π, fun w => ?_, fun x hx => by simpa only [ofPerms_mulVec] using h x hx⟩,
    fun h x hx => by simpa only [ofPerms_mulVec] using h.bound x hx⟩
  rw [← sum_ofPerms (fun i => (π i).symm) w, ← transpose_ofPerms]; rfl

theorem mono (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) (hδ : ε ≤ δ) : IsExpandingFamily π δ :=
    fun x hx =>
  (h x hx).trans (mul_le_mul_of_nonneg_right (by gcongr) (sum_nonneg fun _ _ => sq_nonneg _))

/-- Renaming the permutations and the points. -/
theorem congr (h : IsExpandingFamily π ε) (e : κ ≃ ι) (f : V ≃ W) :
    IsExpandingFamily (fun k => (f.symm.trans (π (e k))).trans f) ε := fun x hx => by
  rw [← f.sum_comp] at hx
  rw [← f.sum_comp, ← f.sum_comp, Fintype.card_congr e]
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (h _ hx)
  rw [← e.sum_comp]; simp

/-- The products of `k` of the permutations have the bound `ε ^ k`. -/
theorem words (h : IsExpandingFamily π ε) :
    ∀ k : ℕ, IsExpandingFamily (fun w : Fin k → ι => (List.ofFn fun j => π (w j)).prod) (ε ^ k)
  | 0 => fun x _ => by simp
  | k + 1 => fun x hx => by
    have ih := h.words k (fun v => ∑ i, x (π i v)) (by rw [sum_comm]; simp [Equiv.sum_comp, hx])
    refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (ih.trans
      ((mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)).trans_eq (by simp; ring)))
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp [List.ofFn_succ, Fin.consEquiv]

/-- The mixing lemma for functions. -/
theorem sq_sub_le (h : IsExpandingFamily π ε) (x y : V → ℝ) :
    (∑ i, ∑ v, x v * y (π i v) - Fintype.card ι * (∑ v, x v) * (∑ v, y v) / Fintype.card V) ^ 2 ≤
      (ε * Fintype.card ι) ^ 2 * ((∑ v, x v ^ 2) * ∑ v, y v ^ 2) := by
  classical
  rw [sum_comm]
  simpa only [dotProduct, ofPerms_mulVec, ← Finset.mul_sum] using (iff_isExpander.1 h).sq_sub_le x y

theorem abs_sub_le (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) (x y : V → ℝ) :
    |∑ i, ∑ v, x v * y (π i v) - Fintype.card ι * (∑ v, x v) * (∑ v, y v) / Fintype.card V| ≤
      ε * Fintype.card ι * ((∑ v, x v ^ 2 + ∑ v, y v ^ 2) / 2) := by
  have : 0 ≤ ∑ v, x v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have : 0 ≤ ∑ v, y v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le.2 (abs_le_of_sq_le_sq' ((h.sq_sub_le x y).trans ?_) (by positivity))
  rw [mul_pow (ε * _)]
  exact mul_le_mul_of_nonneg_left (by
      linarith [sq_nonneg (∑ v, x v ^ 2 - ∑ v, y v ^ 2)]) (sq_nonneg _)

/-- The mixing lemma for sets. -/
theorem mixing [DecidableEq V] (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) (S T : Finset V) :
    |∑ i, (#{v ∈ S |
        π i v ∈ T} : ℝ) - Fintype.card ι * #S * #T / Fintype.card V| ≤ ε * Fintype.card ι * √(#S
        * #T) := by
  have := (iff_isExpander.1 h).mixing (by positivity) S T
  rwa [sum_congr rfl (g := fun v => ∑ i, if π i v ∈ T then (1 : ℝ) else 0) fun v _ => by
    simp only [ofPerms, of_apply]; rw [sum_comm]; simp only [sum_ite_eq], sum_comm,
    sum_congr rfl fun i _ => sum_boole ..] at this

/-- Every two large sets are joined by an edge. -/
theorem exists_edge [Nonempty ι] (h : IsExpandingFamily π ε) {S T : Finset V} (hST : (ε
    * Fintype.card V) ^ 2 < #S * #T) :
    ∃ i, ∃ v ∈ S, π i v ∈ T := by
  classical
  by_contra! no
  have := h.sq_sub_le (fun v => if v ∈ S then 1 else 0) fun v => if v ∈ T then 1 else 0
  rw [sum_eq_zero (s := univ (α := ι)) fun i _ =>
      sum_eq_zero fun v _ => by by_cases hv : v ∈ S <;> simp [hv, no i v]] at this
  replace this : (Fintype.card ι * #S * #T / Fintype.card V : ℝ) ^ 2 ≤ (ε * Fintype.card ι) ^ 2
      * (#S * #T) := by simpa using this
  have pos : (0 : ℝ) < #S * #T := (sq_nonneg _).trans_lt hST
  have hV : (0 : ℝ) < Fintype.card V :=
    (pos_of_mul_pos_left pos (Nat.cast_nonneg _)).trans_le (by exact_mod_cast card_le_univ S)
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_pow, div_le_iff₀ (by positivity)] at this
  linarith [mul_lt_mul_of_pos_left hST (mul_pos pos (pow_pos hι 2))]

/-- The inverses expand equally well. -/
protected theorem symm (h : IsExpandingFamily π ε) : IsExpandingFamily (fun i =>
    (π i).symm) ε := fun x hx => by
  have := h.sq_sub_le x fun v => ∑ i, x ((π i).symm v)
  rw [hx, sum_congr rfl fun i _ => ((π i).symm.sum_comp _).symm, sum_comm] at this
  simp only [apply_symm_apply, ← Finset.sum_mul, ← pow_two, mul_zero, zero_mul, zero_div,
      sub_zero] at this
  obtain le | lt := le_or_gt (∑ v, (∑ i, x ((π i).symm v)) ^ 2) 0
  · exact le.trans (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  · exact le_of_mul_le_mul_right (by linarith) lt

/-- Tanner's bound on the size of a set `N` that contains all the images of `T`. -/
theorem tanner [Nonempty ι] (h : IsExpandingFamily π ε) {T N : Finset V} (hN : ∀ i, ∀ v ∈ T,
    π i v ∈ N) :
    #T ≤ #N * (ε ^ 2 + (1 - ε ^ 2) * #T / Fintype.card V) := by
  classical
  obtain rfl | hT := T.eq_empty_or_nonempty
  · simp only [card_empty, Nat.cast_zero, mul_zero, zero_div, add_zero]; positivity
  have := (iff_isExpander.1 h.symm).tanner (N := N) hT fun v hv w hw =>
    sum_eq_zero fun i _ => ite_eq_right fun e => hv (by simpa [← e] using hN i w hw)
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (pow_pos hι 2)

theorem isSpectralExpander (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) :
    (Multigraph.ofPerms π).IsSpectralExpander (2 * Fintype.card ι) (2 * ε * Fintype.card ι) := by
  refine ⟨Multigraph.ofPerms_regular π, fun x hx => ?_⟩
  have := abs_le.1 (h.abs_sub_le h₀ x x)
  rw [Multigraph.dotProduct_adjMatrix_mulVec, sum_congr rfl (g := fun e =>
      2 * (x e.2 * x (π e.1 e.2))) fun e _ => by
    simp only [Multigraph.ofPerms]; ring, ← Finset.mul_sum, Fintype.sum_prod_type, abs_le]
  simp only [hx, mul_zero, zero_div, pow_two, dotProduct] at this ⊢
  constructor <;> linarith [this.1, this.2]

theorem hasSpectralGap_bipartite (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) :
    (Multigraph.bipartiteOfPerms π).HasSpectralGap (Fintype.card ι - ε * Fintype.card ι) := by
  refine (Multigraph.bipartiteOfPerms_regular π).hasSpectralGap_iff.2 fun x hx => ?_
  have := (abs_le.1 (h.abs_sub_le h₀ (fun v => x (.inl v)) fun v => x (.inr v))).2
  rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg] at hx
  have neg : Fintype.card ι * (∑ v, x (.inl v)) * (∑ v, x (.inr v)) / Fintype.card V ≤ 0 := by
    rw [hx, mul_neg, neg_mul, neg_div, neg_nonpos, mul_assoc, ← pow_two]; positivity
  rw [Multigraph.dotProduct_adjMatrix_mulVec, sum_congr rfl (g := fun e =>
      2 * (x (.inl e.2) * x (.inr (π e.1 e.2))))
    fun e _ =>
        by simp only [Multigraph.bipartiteOfPerms]; ring, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [pow_two, dotProduct, Fintype.sum_sum_type] at this ⊢
  linarith

/-- The Poincaré inequality: a function that changes little along the edges is near a constant. -/
theorem exists_sum_sq_sub_le (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) (x : V → ℝ) :
    ∃ m, 2 * (1 - ε) * Fintype.card ι * ∑ v, (x v - m) ^ 2 ≤ ∑ i, ∑ v, (x v - x (π i v)) ^ 2 := by
  have := (h.isSpectralExpander h₀).hasSpectralGap.variance_le x
  rw [← Fintype.sum_sq_sub_average, Fintype.sum_prod_type] at this
  exact ⟨(∑ w, x w) / Fintype.card V, le_trans (le_of_eq (by congr 1; push_cast; ring)) this⟩

/-- For a family taken together with its inverses, it is enough to bound the quadratic form. -/
theorem of_quadratic (h : ∀ x : V → ℝ, ∑ v, x v = 0 → |∑ i, ∑ v,
    x v * x (π i v)| ≤ ε * Fintype.card ι * ∑ v, x v ^ 2) :
    IsExpandingFamily (Sum.elim π fun i => (π i).symm) ε := by
  classical
  refine iff_isExpander.2 (.of_symm ?_ (sum_ofPerms _) fun x hx => ?_)
  · rw [transpose_ofPerms]; ext v w
    simp only [ofPerms, of_apply, Fintype.sum_sum_type]
    exact add_comm _ _
  have back (i) : ∑ v, x v * x ((π i).symm v) = ∑ v, x v * x (π i v) := by
    rw [← Equiv.sum_comp (π i)]; simp only [symm_apply_apply, mul_comm]
  have := abs_le.1 (h x hx)
  rw [dotProduct, sum_congr rfl fun v _ => by rw [ofPerms_mulVec, Finset.mul_sum], sum_comm, abs_le]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, back, Fintype.card_sum, Nat.cast_add,
      dotProduct, pow_two] at this ⊢
  constructor <;> linarith [this.1, this.2]

/-- A family that contains the identity and satisfies a Poincaré inequality is expanding. -/
theorem of_poincare {γ : ℝ} {i₀ : ι} (h₁ : ∀ v,
    π i₀ v = v) (hε : Fintype.card ι ^ 2 - γ / 2 ≤ (ε * Fintype.card ι) ^ 2)
    (h : ∀ x : V → ℝ, ∑ v, x v = 0 → γ * ∑ v, x v ^ 2 ≤ ∑ i, ∑ v,
        (x v - x (π i v)) ^ 2) : IsExpandingFamily π ε := by
  intro x hx
  have point (v) : ∑ i, (x v - x (π i v)) ^ 2 ≤ 2 * Fintype.card ι * ∑ i, x (π i v) ^ 2 - 2 * (∑ i,
      x (π i v)) ^ 2 := by
    have := single_le_sum (f := fun j =>
        ∑ i, (x (π j v) - x (π i v)) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (mem_univ i₀)
    simp only [h₁] at this
    refine this.trans_eq ?_
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_const, nsmul_eq_mul, card_univ]
    ring
  have total := sum_le_sum (s := univ) fun v _ => point v
  rw [sum_comm, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_comm (f := fun v i =>
      x (π i v) ^ 2),
    sum_congr rfl fun i _ =>
        Equiv.sum_comp (π i) (x · ^ 2), sum_const, nsmul_eq_mul, card_univ] at total
  linarith [h x hx, mul_le_mul_of_nonneg_right hε (sum_nonneg (s := univ) fun v _ =>
      sq_nonneg (x v))]

end IsExpandingFamily

end Cslib.CryptoNotes
