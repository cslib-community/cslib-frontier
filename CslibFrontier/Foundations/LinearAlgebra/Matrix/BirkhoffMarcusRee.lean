/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Birkhoff–von Neumann Carathéodory–Marcus–Ree Bound

Refines Mathlib's `exists_eq_sum_perm_of_mem_doublyStochastic` and
`doublyStochastic_eq_convexHull_permMatrix` (`Mathlib.Analysis.Convex.Birkhoff`) over every
linearly ordered field `F` to a strictly positive convex combination of `k` distinct permutation
matrices with the sharp Carathéodory–Marcus–Ree cardinality bound `1 ≤ k ≤ (n - 1) ^ 2 + 1`.

The proof composes `doublyStochastic_eq_convexHull_permMatrix`,
`eq_pos_convex_span_of_mem_convexHull` (`Mathlib.Analysis.Convex.Caratheodory`), and
`AffineIndependent.card_le_finrank_succ` on the `(n - 1) ^ 2`-dimensional subspace of matrices
with vanishing row and column sums.

## Main results

* `Cslib.LinearAlgebra.BirkhoffMarcusRee.birkhoff_von_neumann_iff`: characterization of
  `M ∈ doublyStochastic F (Fin n)` as a strictly positive convex combination of `k` distinct
  permutation matrices with `1 ≤ k ≤ (n - 1) ^ 2 + 1`.
-/

public section

namespace Cslib.LinearAlgebra.BirkhoffMarcusRee

open scoped BigOperators Matrix

universe u

private theorem zeroRowCol_finrank_le {F : Type u} [Field F] {m : ℕ}
    (W : Submodule F (Matrix (Fin (m + 1)) (Fin (m + 1)) F))
    (hW : ∀ D ∈ W, (∀ i, ∑ j, D i j = 0) ∧ (∀ j, ∑ i, D i j = 0)) :
    Module.finrank F W ≤ m ^ 2 := by
  let proj : W →ₗ[F] (Fin m × Fin m → F) :=
    { toFun := fun D p => D.val p.1.castSucc p.2.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective proj := by
    rw [injective_iff_map_eq_zero]
    intro D hD
    have h0 : ∀ a b : Fin m, D.val a.castSucc b.castSucc = 0 := fun a b => congrFun hD (a, b)
    have htop : ∀ (a : Fin m) (b : Fin (m + 1)), D.val a.castSucc b = 0 := fun a =>
      Fin.lastCases
        (by
          have hrow := (hW D.val D.property).1 a.castSucc
          rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun b _ => h0 a b, zero_add] at hrow
          exact hrow)
        (h0 a)
    ext i j
    refine Fin.lastCases ?_ (fun a => htop a j) i
    have hcol := (hW D.val D.property).2 j
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun a _ => htop a j, zero_add] at hcol
    exact hcol
  calc Module.finrank F W
      ≤ Module.finrank F (Fin m × Fin m → F) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = m ^ 2 := by rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]

/-- **Birkhoff–von Neumann Carathéodory–Marcus–Ree Theorem (1946/1953/1959, All Ordered Fields):**
over every linearly ordered field `F` and for every `n : ℕ`, `M ∈ doublyStochastic F (Fin n)` iff
`M` is a strictly positive convex combination of `k` distinct permutation matrices with the sharp
Carathéodory–Marcus–Ree bound `1 ≤ k ≤ (n - 1) ^ 2 + 1`. -/
theorem birkhoff_von_neumann_iff {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    M ∈ doublyStochastic F (Fin n) ↔
      ∃ (k : ℕ) (c : Fin k → F) (σ : Fin k → Equiv.Perm (Fin n)),
        1 ≤ k ∧ k ≤ (n - 1) ^ 2 + 1 ∧
        Function.Injective σ ∧
        (∀ r : Fin k, 0 < c r) ∧
        (∑ r : Fin k, c r = 1) ∧
        M = ∑ r : Fin k, c r • (σ r).permMatrix F := by
  constructor
  · intro hM
    rcases n with _ | m
    · refine ⟨1, fun _ => 1, fun _ => 1, le_rfl, by decide,
        fun i j _ => Subsingleton.elim i j, fun _ => zero_lt_one,
        by simp only [Finset.sum_const, Finset.card_fin, one_smul], ?_⟩
      ext i
      exact Fin.elim0 i
    · rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hM
      obtain ⟨ι, _, z, w, hrange, hind, hwpos, hwsum, hwM⟩ :=
        eq_pos_convex_span_of_mem_convexHull hM
      choose σ₀ hσ₀ using fun r : ι => hrange ⟨r, rfl⟩
      have : Nonempty ι := by
        by_contra h
        rw [not_nonempty_iff] at h
        rw [Finset.univ_eq_empty, Finset.sum_empty] at hwsum
        exact zero_ne_one hwsum
      let W : Submodule F (Matrix (Fin (m + 1)) (Fin (m + 1)) F) :=
        { carrier := {D | (∀ i, ∑ j, D i j = 0) ∧ (∀ j, ∑ i, D i j = 0)}
          zero_mem' := ⟨fun _ => Finset.sum_const_zero, fun _ => Finset.sum_const_zero⟩
          add_mem' := fun hA hB =>
            ⟨fun i => by simp only [Matrix.add_apply, Finset.sum_add_distrib, hA.1 i, hB.1 i,
                add_zero],
             fun j => by simp only [Matrix.add_apply, Finset.sum_add_distrib, hA.2 j, hB.2 j,
                add_zero]⟩
          smul_mem' := fun a _ hA =>
            ⟨fun i => by simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA.1 i,
                mul_zero],
             fun j => by simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA.2 j,
                mul_zero]⟩ }
      have hspan_le : vectorSpan F (Set.range z) ≤ W := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
        have ha : z a ∈ doublyStochastic F (Fin (m + 1)) := hσ₀ a ▸ permMatrix_mem_doublyStochastic
        have hb : z b ∈ doublyStochastic F (Fin (m + 1)) := hσ₀ b ▸ permMatrix_mem_doublyStochastic
        exact ⟨fun i => by
            simp only [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib,
              sum_row_of_mem_doublyStochastic ha, sum_row_of_mem_doublyStochastic hb, sub_self],
          fun j => by
            simp only [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib,
              sum_col_of_mem_doublyStochastic ha, sum_col_of_mem_doublyStochastic hb, sub_self]⟩
      have hcard_le : Fintype.card ι ≤ m ^ 2 + 1 :=
        hind.card_le_finrank_succ.trans
          (Nat.add_le_add_right
            ((Submodule.finrank_mono hspan_le).trans (zeroRowCol_finrank_le W fun _ h => h)) 1)
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, w ∘ e, σ₀ ∘ e, Fintype.card_pos, hcard_le,
        fun a b hab => e.injective (hind.injective (by
          rw [← hσ₀ (e a), ← hσ₀ (e b)]
          exact congrArg (fun τ => τ.permMatrix F) hab)),
        fun r => hwpos (e r),
        by simpa only [Function.comp_apply] using (Equiv.sum_comp e w).trans hwsum,
        by
          rw [← hwM]
          symm
          simpa only [Function.comp_apply, hσ₀] using Equiv.sum_comp e (fun r => w r • z r)⟩
  · rintro ⟨k, c, σ, _, _, _, hcpos, hcsum, rfl⟩
    exact convex_doublyStochastic.sum_mem (fun r _ => (hcpos r).le) hcsum
      (fun r _ => permMatrix_mem_doublyStochastic)

end Cslib.LinearAlgebra.BirkhoffMarcusRee
