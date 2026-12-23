/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.Mixing
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Algebra.Group.End
public import CslibFrontier.Init -- shake: keep
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init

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

end IsExpandingFamily

end Cslib.CryptoNotes
