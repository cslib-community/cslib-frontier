/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.QueryComplexity.DirectSum
import CslibFrontier.Computability.QueryComplexity.Yao

/-! # Tests for deterministic and randomized decision tree direct sum theorems -/

set_option linter.privateModule false

open scoped NNReal
open Convexity Cslib Cslib.DecisionTree Cslib.QueryComplexity

namespace CslibFrontierTests.Computability.QueryComplexity.DirectSum

/-- Evaluating a single queried bit has deterministic complexity `1`, so evaluating `k` independent
copies has exact deterministic complexity `k`. -/
example (k : ℕ) :
    DecisionTree.complexity (fun (x : Fin k × Unit → Bool) (j : Fin k) => x (j, ())) = k := by
  have h1 : DecisionTree.complexity (fun x : Unit → Bool => x ()) = 1 := by
    refine le_antisymm
      (DecisionTree.complexity_le_depth (t := .node () (.leaf false) (.leaf true)) fun x => by
        cases h : x () <;> simp [h]) ?_
    by_contra hlt
    have hconst := DecisionTree.complexity_eq_zero_iff.mp (Nat.lt_one_iff.mp (not_le.mp hlt))
    exact Bool.false_ne_true (hconst (fun _ => false) (fun _ => true))
  simpa [h1] using DecisionTree.complexity_tensor (J := Fin k) fun x : Unit → Bool => x ()

/-- Partial search relation on two bits: empty on `00`, accepting any true coordinate index on
nonzero inputs. Its complexity is `1`, and `3` independent copies have complexity `3`. -/
example :
    let R : (Fin 2 → Bool) → Fin 2 → Prop := fun x i => x i = true
    DecisionTree.relComplexity (totalizeRel (tensorRel R (Fin 3))) = 3 := by
  intro R
  have h1 : DecisionTree.relComplexity (totalizeRel R) = 1 := by
    refine le_antisymm ?_ ?_
    · refine DecisionTree.relComplexity_le_of_solves (t := .node 0 (.leaf 1) (.leaf 0)) ?_
      intro x ⟨i, hi⟩
      cases h0 : x 0 <;> simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, h0,
        Bool.cond_false, Bool.cond_true]
      · fin_cases i
        · simp [R, h0] at hi
        · exact hi
      · exact h0
    · refine DecisionTree.le_relComplexity fun t ht => ?_
      by_contra hlt
      cases t with
      | leaf i =>
        let x : Fin 2 → Bool := fun j => j != i
        have hdom : ∃ j, R x j := ⟨1 - i, by fin_cases i <;> decide⟩
        have hbad : (i != i) = true := ht x hdom
        simp at hbad
      | node _ _ _ => simp [DecisionTree.depth_node] at hlt
  simpa [h1] using relComplexity_tensorRel (J := Fin 3) R

/-- Concrete randomized direct sum lower bound: on `32` independent single-bit copies with error
`1 / 16` and trade-off parameter `δ = 1 / 4`, the single-copy complexity at error
`(1 / 16) / (3 / 4) + 1 / 4 = 1 / 3 < 1 / 2` is `1`, yielding a strictly positive lower bound
`R_{1/16}(id^{⊗ 32}) ≥ 2`. -/
example :
    2 ≤ randomizedComplexity (1 / 16 : ℝ≥0)
      (fun (x : Fin 32 × Unit → Bool) (j : Fin 32) => x (j, ())) := by
  have h1 : 1 ≤ randomizedComplexity (1 / 3 : ℝ≥0) (fun x : Unit → Bool => x ()) := by
    let ν : StdSimplex ℝ (Unit → Bool) :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ => (1 / 2 : ℝ)
        nonneg := fun _ => by norm_num
        total := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          change ∑ _ : Unit → Bool, (1 / 2 : ℝ) = 1
          have hcard : Fintype.card (Unit → Bool) = 2 := by decide
          simp [hcard] }
    refine le_trans ?_ (distributionalComplexity_le_randomizedComplexity (1 / 3 : ℝ≥0) ν _)
    obtain ⟨t, hterr, htd⟩ := exists_distributionalError_le_depth_eq_distributionalComplexity
      (ε := (1 / 3 : ℝ≥0)) ν (fun x : Unit → Bool => x ())
    rw [← htd]
    cases t with
    | node _ _ _ => simp
    | leaf b =>
      exfalso
      have herr : (DecisionTree.leaf b).distributionalError ν (fun x : Unit → Bool => x ()) =
          1 / 2 := by
        rw [DecisionTree.distributionalError_eq_sum,
          Finsupp.sum_fintype _ _ fun _ => zero_mul _]
        have heq : (Finset.univ : Finset (Unit → Bool)) = {fun _ => false, fun _ => true} := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          cases h : x () <;> [left; right] <;> funext u <;> exact h
        have hne : (fun _ : Unit => false) ≠ fun _ : Unit => true := fun h =>
          Bool.false_ne_true (congrFun h ())
        rw [heq, Finset.sum_pair hne]
        cases b <;> norm_num [ν]
      rw [herr] at hterr
      norm_num at hterr
  have hds := le_randomizedComplexity_tensor (J := Fin 32) (fun x : Unit → Bool => x ())
    (1 / 16 : ℝ≥0) (δ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hε : (⟨((1 / 16 : ℝ≥0) : ℝ) / (1 - 1 / 4) + 1 / 4, by norm_num⟩ : ℝ≥0) = 1 / 3 := by
    ext; change ((1 / 16 : ℝ) / (1 - 1 / 4) + 1 / 4) = 1 / 3; norm_num
  rw [hε] at hds
  have hcast : (1 : ℝ) ≤ (randomizedComplexity (1 / 3 : ℝ≥0) (fun x : Unit → Bool => x ()) : ℝ) :=
    Nat.one_le_cast.mpr h1
  have hge : (2 : ℝ) ≤ (randomizedComplexity (1 / 16 : ℝ≥0)
      (fun (x : Fin 32 × Unit → Bool) (j : Fin 32) => x (j, ())) : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hds
    norm_num at hds
    exact (le_mul_of_one_le_right zero_le_two hcast).trans hds
  exact_mod_cast hge

end CslibFrontierTests.Computability.QueryComplexity.DirectSum
