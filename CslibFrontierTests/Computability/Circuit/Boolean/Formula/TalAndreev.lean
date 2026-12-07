/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalAndreev
import Mathlib.Tactic.NormNum

/-!
# Client tests and boundary witnesses for `TalAndreev`

Strict-module concrete and boundary witnesses exercising
`CslibFrontier.Computability.Circuit.Boolean.Formula.TalAndreev`:

* `witness_rpProb_zero`: `p = 0` boundary of `rpProb_totalDegree_eq_le_formulaSize`;
* `witness_mem_prodGraph`: concrete membership/non-membership, cardinality, and intersection count
  for `Fin.prodGraph` on `2` blocks of size `3`;
* `witness_readOnce_macroTree`: concrete read-once macro-tree decomposition of a 3-leaf `DMFormula`
  at `s = 1`;
* `witness_card_macroTree`: non-trivial cardinality witness for `card_filter_macroTree_degree_le_lt`
  on `BooleanFunction 3` (total cardinality `256 > 128`) with a 2-input conjunction combiner and
  budget `R = 2`;
* `witness_andreev_finite`: concrete finite instantiation of `andreev_mul_le_formulaSize` at
  `b = 4, s = 1, m = 12800`, yielding `1 ≤ formulaSize (andreev 4 12800)`.
-/

public section

namespace CslibFrontierTests.TalAndreev

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Formula.Hastad
open Finset
open scoped BigOperators

/-- Boundary witness at `p = 0`: every `d ≥ 1` degree event has `R_0`-probability `≤ 0`. -/
theorem witness_rpProb_zero {n : ℕ} (f : BooleanFunction n) :
    rpProb 0 (univ.filter fun ρ : PartialAssignment (Fin n) =>
      totalDegree (fun x => bitVal ℝ (f (ρ.fill x))) = 1) ≤ 0 := by
  have h := rpProb_totalDegree_eq_le_formulaSize f (p := 0) le_rfl zero_le_one (d := 1)
  simpa using h

/-- Concrete membership, cardinality, and intersection check for `Fin.prodGraph` on `2` blocks
of size `3`. -/
theorem witness_mem_prodGraph :
    let t : Fin 2 → Fin 3 := ![1, 2]
    let u : Fin 2 → Fin 3 := ![1, 0]
    finProdFinEquiv ((0 : Fin 2), (1 : Fin 3)) ∈ Fin.prodGraph t ∧
      finProdFinEquiv ((0 : Fin 2), (0 : Fin 3)) ∉ Fin.prodGraph t ∧
      #(Fin.prodGraph t) = 2 ∧
      #(Fin.prodGraph t ∩ Fin.prodGraph u) = 1 := by
  intro t u
  refine ⟨?_, ?_, Fin.card_prodGraph t, ?_⟩
  · rw [Fin.mem_prodGraph_iff]
    simp [t]
  · rw [Fin.mem_prodGraph_iff]
    simp [t]
  · rw [Fin.card_inter_prodGraph]
    decide

/-- Concrete read-once macro-tree decomposition at `s = 1` on a 3-leaf `DMFormula`. -/
theorem witness_readOnce_macroTree :
    let F : DMFormula 3 := .and (.lit 0 false) (.or (.lit 1 false) (.lit 2 true))
    ∃ (K : ℕ) (T : PosFormula K) (comp : Fin K → DMFormula 3),
      T.IsReadOnce ∧
      (∀ i : Fin K, (comp i).leafSize ≤ 2) ∧
      (∀ x : BitString 3, T.eval (fun i => (comp i).eval x) = F.eval x) ∧
      K ≤ 10 := by
  intro F
  obtain ⟨K, T, comp, hro, hsz, hev, hK⟩ := exists_readOnce_macroTree_of_leafSize (s := 1) le_rfl F
  refine ⟨K, T, comp, hro, hsz, hev, ?_⟩
  simp only [F, DMFormula.leafSize_and, DMFormula.leafSize_or, DMFormula.leafSize_lit] at hK
  omega

/-- Non-trivial cardinality witness on `BooleanFunction 3` (which has `256 > 128` functions) with
combiner `v 0 && v 1` and degree budget `R = 2`. -/
theorem witness_card_macroTree :
    #{f : BooleanFunction 3 | ∃ g : Fin 2 → BooleanFunction 3,
        (∀ x : BitString 3, (g 0 x && g 1 x) = f x) ∧
        ∑ i : Fin 2, (3 + 1) ^ totalDegree (fun x => bitVal ℝ (g i x)) ≤ 2} < 128 := by
  simpa using card_filter_macroTree_degree_le_lt (b := 3) (K := 2) (R := 2)
    (fun v : BitString 2 => v 0 && v 1)

/-- Concrete finite `(b, m, s)` Tal–Andreev bound instantiation at `b = 4`, `s = 1`, `m = 12800`,
forcing `formulaSize (andreev 4 12800) ≥ 1`. -/
theorem witness_andreev_finite :
    1 ≤ formulaSize (andreev 4 12800) := by
  have h := andreev_mul_le_formulaSize (b := 4) (m := 12800) (s := 1) (by decide)
    (by
      have hsq : Nat.sqrt 2 = 1 :=
        le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.2 (by decide))) (Nat.le_sqrt.2 (by decide))
      rw [show 2 * 1 = 2 by rfl, hsq]
      norm_num)
  norm_num at h
  omega

end CslibFrontierTests.TalAndreev
