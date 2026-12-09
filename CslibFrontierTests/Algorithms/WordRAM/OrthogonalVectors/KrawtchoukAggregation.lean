/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.KrawtchoukAggregation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.KrawtchoukAggregation`

Concrete non-vacuous witnesses exercising every headline theorem of
`CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.KrawtchoukAggregation`:

* exact `2`-adic single-mask parity evaluation (`evenMaskPolyEval_eq_sum_choose`,
  `evenMaskPolyEval_modEq`, `evenMaskPolyEval_zmod`) including active degree truncation at `y > ℓ`;
* graded union truncation (`prod_krawtchoukWeight_eq_zero_of_le_card_biUnion`) and sharp
  degree-`(t + ℓ - 1)` parity-conjunction evaluation (`krawtchoukConjunction_eval`), paired with
  a concrete counterexample proving degree `t + ℓ - 2` fails at `d = 4, t = 2, ℓ = 2`;
* AGHP small-bias aggregation and exact single-matrix `#OV` block count recovery on non-trivial
  blocks with interior orthogonal pair count (`1` of `4`) via
  `aggregatedBlockEval_div_eq_orthCount_of_params`, `sum_sharpOV_eq_aggregatedBlockEval_div`,
  and `ov_orthogonal_iff_fin`;
* direct dimension-`d` `BatchPartialMatch` shift (`partialMatchShiftCoeff_eval`) and exact
  batch recovery (`aggregatedPartialMatchEval_div_eq_matchCount_of_params`,
  `sharpPartialMatch_eq_map_aggregatedEval`) on canonical `PartialMatchInstance`
  ternary queries with interior match counts (`2` of `3` and `1` of `3`);
* `#guard_msgs in #print axioms` guards on every headline theorem.
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.OrthogonalVectors.KrawtchoukAggregation

open Finset Cslib.BitString Cslib.Algorithms.WordRAM.OrthogonalVectors
open scoped BigOperators

/-! ### 1. Single-mask `2`-adic parity evaluation with active truncation -/

/-- Concrete mask `Z = {0, 1, 2}` in `Fin 4` and degree `ℓ = 2`: both an even-weight vector
(`y = 2`) and an odd-weight vector (`y = 3 > ℓ`, exercising truncation) satisfy the exact
`mod 4` congruence. -/
theorem test_evenMaskPolyEval_concrete :
    let Z : Finset (Fin 4) := {0, 1, 2}
    let wEven : Fin 4 → Bool := ![true, false, true, true]
    let wOdd : Fin 4 → Bool := ![true, true, true, false]
    evenMaskPolyEval 2 Z wEven ≡ (1 : ℤ) [ZMOD 4] ∧
    evenMaskPolyEval 2 Z wOdd ≡ (0 : ℤ) [ZMOD 4] ∧
    (evenMaskPolyEval 2 Z wOdd : ZMod (2 ^ 2)) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h := evenMaskPolyEval_modEq 2 ({0, 1, 2} : Finset (Fin 4)) ![true, false, true, true]
    have heven : Even #{r ∈ ({0, 1, 2} : Finset (Fin 4)) |
        (![true, false, true, true] : Fin 4 → Bool) r = true} := by decide
    have h4 : (2 : ℤ) ^ 2 = 4 := by norm_num
    rw [h4] at h
    simpa only [ite_eq_left_of_eq_true _ _ (eq_true heven)] using h
  · have h := evenMaskPolyEval_modEq 2 ({0, 1, 2} : Finset (Fin 4)) ![true, true, true, false]
    have hodd : ¬Even #{r ∈ ({0, 1, 2} : Finset (Fin 4)) |
        (![true, true, true, false] : Fin 4 → Bool) r = true} := by decide
    have h4 : (2 : ℤ) ^ 2 = 4 := by norm_num
    rw [h4] at h
    simpa only [ite_eq_right_of_eq_false _ _ (eq_false hodd)] using h
  · have h := evenMaskPolyEval_zmod 2 ({0, 1, 2} : Finset (Fin 4)) ![true, true, true, false]
    have hodd : ¬Even #{r ∈ ({0, 1, 2} : Finset (Fin 4)) |
        (![true, true, true, false] : Fin 4 → Bool) r = true} := by decide
    simpa only [ite_eq_right_of_eq_false _ _ (eq_false hodd)] using h

/-- Concrete check of `evenMaskPolyEval_eq_sum_choose` at `y = 3, ℓ = 2` where the truncated sum
equals `1 - 3 + 6 = 4 ≡ 0 (mod 4)`. -/
theorem test_evenMaskPolyEval_value_at_three :
    evenMaskPolyEval 2 ({0, 1, 2} : Finset (Fin 4)) ![true, true, true, false] = 4 := by
  rw [evenMaskPolyEval_eq_sum_choose]
  have hcard : #{r ∈ ({0, 1, 2} : Finset (Fin 4)) |
      (![true, true, true, false] : Fin 4 → Bool) r = true} = 3 := by decide
  rw [hcard]
  decide

/-! ### 2. Graded union truncation, parity conjunction, and degree sharpness -/

/-- Concrete graded union truncation witness: `t = 2, ℓ = 2`, disjoint pairs `{0, 1}` and `{2, 3}`
have union size `4 = t + ℓ`, so their Krawtchouk weight product vanishes in `ZMod 4`. -/
theorem test_graded_union_truncation :
    let Js : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    (∏ h : Fin 2, (krawtchoukWeight #(Js h) : ZMod (2 ^ 2))) = 0 := by
  dsimp only
  refine prod_krawtchoukWeight_eq_zero_of_le_card_biUnion
    (Js := (![{0, 1}, {2, 3}] : Fin 2 → Finset (Fin 4))) ?_
  decide

/-- Concrete `krawtchoukConjunction_eval` witness at `d = 4, t = 2, ℓ = 2` (degree `3`) on both
an accepting and a rejecting Boolean vector. -/
theorem test_krawtchoukConjunction_eval_concrete :
    let z : Fin 2 → Finset (Fin 4) := ![{0, 1, 2}, {1, 2, 3}]
    let wAcc : Fin 4 → Bool := ![false, true, true, false]
    let wRej : Fin 4 → Bool := ![true, true, true, false]
    (∑ I ∈ (univ : Finset (Fin 4)).powerset.filter (fun I => #I ≤ 3),
      krawtchoukConjunctionCoeff 2 z I *
        (∏ r ∈ I, if wAcc r then (1 : ZMod (2 ^ 2)) else 0)) = 1 ∧
    (∑ I ∈ (univ : Finset (Fin 4)).powerset.filter (fun I => #I ≤ 3),
      krawtchoukConjunctionCoeff 2 z I *
        (∏ r ∈ I, if wRej r then (1 : ZMod (2 ^ 2)) else 0)) = 0 := by
  dsimp only
  constructor
  · have h := krawtchoukConjunction_eval (ℓ := 2)
      (![{0, 1, 2}, {1, 2, 3}] : Fin 2 → Finset (Fin 4)) ![false, true, true, false]
    have hall : ∀ h : Fin 2, Even #{r ∈ (![{0, 1, 2}, {1, 2, 3}] : Fin 2 → Finset (Fin 4)) h |
        (![false, true, true, false] : Fin 4 → Bool) r = true} := by decide
    simpa only [ite_eq_left_of_eq_true _ _ (eq_true hall)] using h
  · have h := krawtchoukConjunction_eval (ℓ := 2)
      (![{0, 1, 2}, {1, 2, 3}] : Fin 2 → Finset (Fin 4)) ![true, true, true, false]
    have hnot : ¬∀ h : Fin 2, Even #{r ∈ (![{0, 1, 2}, {1, 2, 3}] : Fin 2 → Finset (Fin 4)) h |
        (![true, true, true, false] : Fin 4 → Bool) r = true} := by decide
    simpa only [ite_eq_right_of_eq_false _ _ (eq_false hnot)] using h

/-- **Sharpness counterexample**: dropping one degree from `t + ℓ - 1 = 3` to `t + ℓ - 2 = 2` at
`d = 4, t = 2, ℓ = 2` fails on `z = ![{0, 1}, {2}]`, `w = ![true, true, true, false]` (the
truncated degree-`2` sum evaluates to `2 ≠ 0` in `ZMod 4`, whereas the true conjunction is `0`). -/
theorem test_degree_sharpness_counterexample :
    let z : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2}]
    let w : Fin 4 → Bool := ![true, true, true, false]
    (∑ I ∈ (univ : Finset (Fin 4)).powerset.filter (fun I => #I ≤ 2),
      krawtchoukConjunctionCoeff 2 z I *
        (∏ r ∈ I, if w r then (1 : ZMod (2 ^ 2)) else 0)) = 2 := by
  dsimp only
  let z : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2}]
  let w : Fin 4 → Bool := ![true, true, true, false]
  have hfull : (∑ I ∈ (univ : Finset (Fin 4)).powerset.filter (fun I => #I ≤ 3),
      krawtchoukConjunctionCoeff 2 z I *
        (∏ r ∈ I, if w r then (1 : ZMod (2 ^ 2)) else 0)) = 0 := by
    have h := krawtchoukConjunction_eval (ℓ := 2) z w
    have hnot : ¬∀ h : Fin 2, Even #{r ∈ z h | w r = true} := by decide
    simpa only [ite_eq_right_of_eq_false _ _ (eq_false hnot)] using h
  have hsub : (univ : Finset (Fin 4)).powerset.filter (fun I => #I ≤ 2) ⊆
      (univ : Finset (Fin 4)).powerset.filter (fun I => #I ≤ 3) := by
    intro I hI
    exact mem_filter.mpr ⟨(mem_filter.mp hI).1, Nat.le_succ_of_le (mem_filter.mp hI).2⟩
  have hsplit := sum_sdiff hsub (f := fun I =>
    krawtchoukConjunctionCoeff 2 z I * (∏ r ∈ I, if w r then (1 : ZMod (2 ^ 2)) else 0))
  have hsdiff : ((univ : Finset (Fin 4)).powerset.filter (fun I => #I ≤ 3)) \
      ((univ : Finset (Fin 4)).powerset.filter (fun I => #I ≤ 2)) =
      (univ : Finset (Fin 4)).powersetCard 3 := by
    ext I
    simp only [mem_sdiff, mem_filter, mem_powerset, mem_powersetCard, subset_univ, true_and]
    omega
  rw [hsdiff, hfull] at hsplit
  have h3 : (∑ I ∈ (univ : Finset (Fin 4)).powersetCard 3,
      krawtchoukConjunctionCoeff 2 z I *
        (∏ r ∈ I, if w r then (1 : ZMod (2 ^ 2)) else 0)) =
      krawtchoukConjunctionCoeff 2 z {0, 1, 2} := by
    rw [sum_eq_single ({0, 1, 2} : Finset (Fin 4))]
    · have hprod : (∏ r ∈ ({0, 1, 2} : Finset (Fin 4)), if w r then (1 : ZMod (2 ^ 2)) else 0) =
          1 := by decide
      rw [hprod, mul_one]
    · intro I hI hne
      have hcard : #I = 3 := (mem_powersetCard.mp hI).2
      have h3mem : (3 : Fin 4) ∈ I := by
        by_contra h3not
        have hIsub : I ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
          intro r hr
          fin_cases r
          · exact by decide
          · exact by decide
          · exact by decide
          · exact absurd hr h3not
        have heq := eq_of_subset_of_card_le hIsub (by rw [hcard]; decide)
        exact hne heq
      have hprod0 : (∏ r ∈ I, if w r then (1 : ZMod (2 ^ 2)) else 0) = 0 :=
        prod_eq_zero h3mem (by decide)
      rw [hprod0, mul_zero]
    · intro hnot
      exact absurd (by decide : ({0, 1, 2} : Finset (Fin 4)) ∈
        (univ : Finset (Fin 4)).powersetCard 3) hnot
  have hcoeff : krawtchoukConjunctionCoeff 2 z {0, 1, 2} = 2 := by
    unfold krawtchoukConjunctionCoeff
    have hle : #({0, 1, 2} : Finset (Fin 4)) ≤ 2 + 2 - 1 := by decide
    rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
    have huniq : ((Fintype.piFinset fun h : Fin 2 =>
        (z h).powerset.filter (fun J => #J ≤ 2)).filter
        (fun Js => univ.biUnion Js = ({0, 1, 2} : Finset (Fin 4)))) = {z} := by
      ext Js
      simp only [mem_filter, Fintype.mem_piFinset, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨hJs, hbi⟩
        funext h
        fin_cases h
        · have hsub0 : Js 0 ⊆ ({0, 1} : Finset (Fin 4)) := (hJs 0).1
          have hsub1 : Js 1 ⊆ ({2} : Finset (Fin 4)) := (hJs 1).1
          refine Subset.antisymm hsub0 fun r hr => ?_
          have hrmem : r ∈ univ.biUnion Js := by
            rw [hbi]
            exact (by decide : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 2}) hr
          obtain ⟨h', _, hr'⟩ := mem_biUnion.mp hrmem
          fin_cases h'
          · exact hr'
          · have h2 : r ∈ ({2} : Finset (Fin 4)) := hsub1 hr'
            have hdisj : Disjoint ({0, 1} : Finset (Fin 4)) {2} := by decide
            exact absurd h2 (disjoint_left.mp hdisj hr)
        · have hsub0 : Js 0 ⊆ ({0, 1} : Finset (Fin 4)) := (hJs 0).1
          have hsub1 : Js 1 ⊆ ({2} : Finset (Fin 4)) := (hJs 1).1
          refine Subset.antisymm hsub1 fun r hr => ?_
          have hr2 : r = 2 := mem_singleton.mp hr
          subst hr2
          have hrmem : (2 : Fin 4) ∈ univ.biUnion Js := by rw [hbi]; decide
          obtain ⟨h', _, hr'⟩ := mem_biUnion.mp hrmem
          fin_cases h'
          · exact absurd (hsub0 hr') (by decide)
          · exact hr'
      · rintro rfl
        refine ⟨fun h => ?_, ?_⟩
        · fin_cases h <;> decide
        · decide
    rw [huniq, sum_singleton]
    decide
  rw [h3, hcoeff] at hsplit
  calc (∑ I ∈ (univ : Finset (Fin 4)).powerset.filter (fun I => #I ≤ 2),
        krawtchoukConjunctionCoeff 2 z I *
          (∏ r ∈ I, if w r then (1 : ZMod (2 ^ 2)) else 0))
      = 0 - 2 := eq_sub_of_add_eq' hsplit
    _ = 2 := by decide

/-! ### 3. Single-matrix AGHP `#OV` block count recovery -/

private theorem poweringMasks_len_12_16 :
    (poweringMasks (4 * 3) 16).length = 2 ^ 16 := by
  rw [(poweringMasks_size (4 * 3) 16).1]
  have hdeg : smallBiasDegree (4 * 3) 16 = 8 := by
    unfold smallBiasDegree
    have hlog : Nat.log 2 (max 1 (4 * 3 * 16)) = 7 := by
      rw [Nat.log_eq_iff (by norm_num)]
      norm_num
    omega
  rw [hdeg]
  norm_num

/-- Non-vacuous concrete `#OV` block recovery witness: on `A, B` of size `2` in dimension `3`
with `1` orthogonal pair out of `4` total pairs, `t = 4, k = 16, ℓ = 19` satisfies all
hypotheses and recovers the exact orthogonal count `1`. -/
theorem test_aggregatedBlockEval_recovery_concrete :
    let A : List (Fin 3 → Bool) := [![true, false, false], ![true, true, false]]
    let B : List (Fin 3 → Bool) := [![false, true, true], ![true, false, true]]
    (aggregatedBlockEval 4 19 (aggregatedKrawtchoukCoeff 3 4 16 19) A B).val /
        (poweringMasks (4 * 3) 16).length = 1 := by
  intro A B
  have hmod : (poweringMasks (4 * 3) 16).length * A.length * B.length < 2 ^ 19 := by
    rw [poweringMasks_len_12_16]
    norm_num [A, B]
  have ht : 2 * (A.length * B.length) < 2 ^ 4 := by norm_num [A, B]
  have hk2 : (A.length * B.length) ^ 2 * 2 ^ 4 ≤ 16 ^ 2 := by norm_num [A, B]
  have hrec := aggregatedBlockEval_div_eq_orthCount_of_params (d := 3) (t := 4) (k := 16) (ℓ := 19)
    (by norm_num) A B hmod ht hk2
  have hcnt :
      (A.map fun a =>
        (B.filter fun b => ∀ r : Fin 3, ¬(a r = true ∧ b r = true)).length).sum = 1 := by
    decide
  exact hrec.trans hcnt

/-- Concrete bridge witness for `ov_orthogonal_iff_fin` and `sum_sharpOV_eq_aggregatedBlockEval_div`
on both orthogonal and non-orthogonal `List Bool` vectors. -/
theorem test_ov_orthogonal_and_sharpOV_concrete :
    let A : List (List Bool) := [[true, false, false], [true, true, false]]
    let B : List (List Bool) := [[false, true, true], [true, false, true]]
    Cslib.Complexity.OV.Orthogonal [true, false, false] [false, true, true] ∧
    ¬Cslib.Complexity.OV.Orthogonal [true, true, false] [true, false, true] ∧
    (aggregatedBlockEval 4 19 (aggregatedKrawtchoukCoeff 3 4 16 19)
        (A.map fun a => fun r : Fin 3 => a.getD r.val false)
        (B.map fun b => fun r : Fin 3 => b.getD r.val false)).val /
      (poweringMasks (4 * 3) 16).length = 1 := by
  intro A B
  refine ⟨(ov_orthogonal_iff_fin (d := 3) (by decide)).mpr (by decide), ?_, ?_⟩
  · intro h
    have hfin := (ov_orthogonal_iff_fin (d := 3) (by decide)).mp h
    exact hfin 0 ⟨rfl, rfl⟩
  · have hmod : (poweringMasks (4 * 3) 16).length * A.length * B.length < 2 ^ 19 := by
      rw [poweringMasks_len_12_16]
      norm_num [A, B]
    have hbound : (1 / (2 ^ 4 : ℝ) + Real.sqrt ((2 ^ 4 : ℝ) - 1) / (2 * (16 : ℝ))) *
        ((A.length * B.length : ℕ) : ℝ) < 1 :=
      errorBound_mul_lt_one (t := 4) (k := 16) (M := A.length * B.length) (by norm_num)
        (by norm_num [A, B]) (by norm_num [A, B])
    have hrec := sum_sharpOV_eq_aggregatedBlockEval_div (d := 3) (t := 4) (k := 16) (ℓ := 19)
      (by norm_num) A B (by decide) hmod hbound
    have hcnt : (sharpOV (A, B)).sum = 1 := by decide
    exact hrec.trans hcnt

/-! ### 4. Direct dimension-`d` `BatchPartialMatch` shift and exact recovery -/

/-- Concrete check of `partialMatchShiftCoeff_eval` at `d = 3, ℓ = 3, D = 2` on a non-constant
coefficient table and ternary query `![.zero, .one, .star]`. -/
theorem test_partialMatchShiftCoeff_eval_concrete :
    let cAgg : Finset (Fin 3) → ZMod (2 ^ 3) := fun I => ((#I + 1 : ℕ) : ZMod (2 ^ 3))
    let q : Fin 3 → WildcardSym := ![.zero, .one, .star]
    let xMatch : Fin 3 → Bool := ![false, true, true]
    let xMis : Fin 3 → Bool := ![true, false, true]
    (∑ J ∈ (univ : Finset (Fin 3)).powerset.filter (fun J => #J ≤ 2),
      partialMatchShiftCoeff 3 2 cAgg q J *
        (∏ r ∈ J, if xMatch r then (1 : ZMod (2 ^ 3)) else 0)) = 1 ∧
    (∑ J ∈ (univ : Finset (Fin 3)).powerset.filter (fun J => #J ≤ 2),
      partialMatchShiftCoeff 3 2 cAgg q J *
        (∏ r ∈ J, if xMis r then (1 : ZMod (2 ^ 3)) else 0)) = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [partialMatchShiftCoeff_eval]
    decide
  · rw [partialMatchShiftCoeff_eval]
    decide

private theorem poweringMasks_len_9_9 :
    (poweringMasks (3 * 3) 9).length = 2 ^ 14 := by
  rw [(poweringMasks_size (3 * 3) 9).1]
  have hdeg : smallBiasDegree (3 * 3) 9 = 7 := by
    unfold smallBiasDegree
    have hlog : Nat.log 2 (max 1 (3 * 3 * 9)) = 6 := by
      rw [Nat.log_eq_iff (by norm_num)]
      norm_num
    omega
  rw [hdeg]
  norm_num

/-- Non-vacuous concrete `PartialMatchInstance` batch recovery witness: `dim = 3`, database of `3`
vectors, two ternary queries matching `2` and `1` database vectors respectively, recovered
simultaneously via `sharpPartialMatch_eq_map_aggregatedEval` at `t = 3, k = 9, ℓ = 16`. -/
theorem test_sharpPartialMatch_recovery_concrete :
    let inst : PartialMatchInstance :=
      { dim := 3
        db := [[false, true, false], [false, true, true], [true, true, false]]
        queries := [[.zero, .one, .star], [.one, .one, .zero]] }
    inst.queries.map (fun u =>
      (aggregatedPartialMatchEval 3 16 (aggregatedKrawtchoukCoeff 3 3 9 16)
          (fun r : Fin 3 => u.getD r.val .star)
          (inst.db.map fun x => fun r : Fin 3 => x.getD r.val false)).val /
        (poweringMasks (3 * 3) 9).length) = [2, 1] := by
  intro inst
  have hmod : (poweringMasks (3 * 3) 9).length * inst.db.length < 2 ^ 16 := by
    rw [poweringMasks_len_9_9]
    norm_num [inst]
  have hbound : (1 / (2 ^ 3 : ℝ) + Real.sqrt ((2 ^ 3 : ℝ) - 1) / (2 * (9 : ℝ))) *
      (inst.db.length : ℝ) < 1 :=
    errorBound_mul_lt_one (t := 3) (k := 9) (M := inst.db.length) (by norm_num)
      (by norm_num [inst]) (by norm_num [inst])
  have hrec := sharpPartialMatch_eq_map_aggregatedEval (d := 3) (t := 3) (k := 9)
    (ℓ := 16) inst (by decide) (by norm_num) hmod hbound
  have hcnt : sharpPartialMatch inst = [2, 1] := by decide
  exact hrec.symm.trans hcnt

/-! ### 5. Axiom guards for all headline theorems -/

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.evenMaskPolyEval_modEq' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.WordRAM.OrthogonalVectors.evenMaskPolyEval_modEq

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.evenMaskPolyEval_zmod' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.WordRAM.OrthogonalVectors.evenMaskPolyEval_zmod

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.prod_krawtchoukWeight_eq_zero_of_le_card_biUnion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Algorithms.WordRAM.OrthogonalVectors.prod_krawtchoukWeight_eq_zero_of_le_card_biUnion

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.krawtchoukConjunction_eval' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.WordRAM.OrthogonalVectors.krawtchoukConjunction_eval

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.aggregatedKrawtchoukCoeff_eval' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.WordRAM.OrthogonalVectors.aggregatedKrawtchoukCoeff_eval

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.seedAcceptCount_nonzero_le' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.WordRAM.OrthogonalVectors.seedAcceptCount_nonzero_le

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.errorBound_mul_lt_one' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.WordRAM.OrthogonalVectors.errorBound_mul_lt_one

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.aggregatedBlockEval_div_eq_orthCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.WordRAM.OrthogonalVectors.aggregatedBlockEval_div_eq_orthCount

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.aggregatedBlockEval_div_eq_orthCount_of_params'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Algorithms.WordRAM.OrthogonalVectors.aggregatedBlockEval_div_eq_orthCount_of_params

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.sum_sharpOV_eq_aggregatedBlockEval_div'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Algorithms.WordRAM.OrthogonalVectors.sum_sharpOV_eq_aggregatedBlockEval_div

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.partialMatchShiftCoeff_eval' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.WordRAM.OrthogonalVectors.partialMatchShiftCoeff_eval

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.aggregatedPartialMatchEval_div_eq_matchCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Algorithms.WordRAM.OrthogonalVectors.aggregatedPartialMatchEval_div_eq_matchCount

/--
info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.sharpPartialMatch_eq_map_aggregatedEval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Algorithms.WordRAM.OrthogonalVectors.sharpPartialMatch_eq_map_aggregatedEval

end CslibFrontierTests.Algorithms.WordRAM.OrthogonalVectors.KrawtchoukAggregation
