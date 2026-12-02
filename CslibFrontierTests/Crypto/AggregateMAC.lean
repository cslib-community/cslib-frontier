/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.AggregateMAC
public import Mathlib.Data.ZMod.Basic

/-!
# Tests for Aggregate MACs

Executable `decide` checks, exact `PMF` unforgeability instantiations over `ZMod 7`, `ZMod 11`,
and `ZMod 2`, and negative multiplicity/cancellation boundary witnesses for
`CslibFrontier.Crypto.Primitives.AggregateMAC`.
-/

public section

namespace CslibFrontierTests.Crypto.AggregateMAC

open scoped ENNReal
open Cslib.Crypto.Primitives.AggregateMAC
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset)

/-! ### Hoisted Fixtures -/

/-- Sample entry `A` for `Fin 2 × Fin 3` tables. -/
@[expose] def entryA : Entry (Fin 2) (Fin 3) := ⟨0, 0⟩

/-- Sample entry `B` for `Fin 2 × Fin 3` tables. -/
@[expose] def entryB : Entry (Fin 2) (Fin 3) := ⟨1, 1⟩

/-- Unqueried challenge entry for `Fin 2 × Fin 3` tables. -/
@[expose] def entryStar : Entry (Fin 2) (Fin 3) := ⟨1, 2⟩

/-- Evaluation function over `ZMod 7`. -/
@[expose] def evalSeven : Entry (Fin 2) (Fin 3) → ZMod 7 :=
  fun e => (((e.key : ℕ) * 3 + (e.msg : ℕ) + 1 : ℕ) : ZMod 7)

/-- Evaluation function over `ZMod 11`. -/
@[expose] def evalEleven : Entry (Fin 2) (Fin 3) → ZMod 11 :=
  fun e => (((e.key : ℕ) * 4 + (e.msg : ℕ) * 2 + 1 : ℕ) : ZMod 11)

/-- Evaluation function over `ZMod 6`. -/
@[expose] def evalSix : Entry (Fin 2) (Fin 3) → ZMod 6 :=
  fun e => (((e.key : ℕ) + (e.msg : ℕ) : ℕ) : ZMod 6)

/-- Three-element batch `[entryA, entryStar, entryB]`. -/
@[expose] def batchThree : Fin 3 → Entry (Fin 2) (Fin 3) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => entryA
    | ⟨1, _⟩ => entryStar
    | ⟨2, _⟩ => entryB

/-- Individual valid tags for `batchThree` under `evalSeven`. -/
@[expose] def tagsValidSeven : Fin 3 → ZMod 7 :=
  fun i => evalSeven (batchThree i)

/-- Left two-entry sub-batch `[entryA, entryStar]`. -/
@[expose] def batchLeft : Fin 2 → Entry (Fin 2) (Fin 3) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => entryA
    | ⟨1, _⟩ => entryStar

/-- Right single-entry sub-batch `[entryB]`. -/
@[expose] def batchRight : Fin 1 → Entry (Fin 2) (Fin 3) :=
  fun _ => entryB

/-- Permutation swapping positions `0` and `2` in a 3-entry batch. -/
@[expose] def permSwapEnds : Fin 3 ≃ Fin 3 :=
  Equiv.swap ⟨0, by decide⟩ ⟨2, by decide⟩

/-- Four-entry batch giving `entryStar` multiplicity `3` alongside `entryA`. -/
@[expose] def batchMulThree : Fin 4 → Entry (Fin 2) (Fin 3) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => entryA
    | ⟨1, _⟩ => entryStar
    | ⟨2, _⟩ => entryStar
    | ⟨3, _⟩ => entryStar

/-- Five-entry batch giving `entryStar` multiplicity `4` alongside `entryA`. -/
@[expose] def batchMulFour : Fin 5 → Entry (Fin 2) (Fin 3) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => entryA
    | _ => entryStar

/-- Queried set `{entryA, entryB}` leaving `entryStar` unqueried. -/
@[expose] def querySetSeven : Finset (Entry (Fin 2) (Fin 3)) :=
  {entryA, entryB}

/-- Fixed oracle view on `querySetSeven` agreeing with `evalSeven`. -/
@[expose] def queryViewSeven : (q : querySetSeven) → ZMod 7 :=
  querySetSeven.restrict evalSeven

/-- Adaptive forgery strategy over `ZMod 7` querying `querySetSeven` and targeting `batchThree`. -/
@[expose] def advSeven : ((q : querySetSeven) → ZMod 7) → Forgery (Fin 2) (Fin 3) (ZMod 7) :=
  fun v =>
    { size := 3
      entries := batchThree
      tag :=
        v ⟨entryA, by simp [querySetSeven]⟩ +
          v ⟨entryB, by simp [querySetSeven]⟩ + 2 }

/-- Constant fresh-entry selector returning `entryStar ∉ querySetSeven`. -/
@[expose] def pickFreshSeven : ((q : querySetSeven) → ZMod 7) → Entry (Fin 2) (Fin 3) :=
  fun _ => entryStar

/-- Fixed post-transcript forgery attempt using `batchMulThree` over `ZMod 7`. -/
@[expose] def attemptCondSeven : Forgery (Fin 2) (Fin 3) (ZMod 7) :=
  { size := 4
    entries := batchMulThree
    tag := 4 }

/-- Binary-table queried entry `⟨0, 0⟩`. -/
@[expose] def entryTwoA : Entry (Fin 2) (Fin 2) := ⟨0, 0⟩

/-- Binary-table queried/shared entry `⟨0, 1⟩`. -/
@[expose] def entryTwoB : Entry (Fin 2) (Fin 2) := ⟨0, 1⟩

/-- Binary-table unqueried entry `⟨1, 1⟩`. -/
@[expose] def entryTwoStar : Entry (Fin 2) (Fin 2) := ⟨1, 1⟩

/-- Evaluation function over `ZMod 2`. -/
@[expose] def evalTwo : Entry (Fin 2) (Fin 2) → ZMod 2 :=
  fun e => (((e.key : ℕ) + (e.msg : ℕ) : ℕ) : ZMod 2)

/-- Binary-table query set `{entryTwoA}`. -/
@[expose] def querySetTwo : Finset (Entry (Fin 2) (Fin 2)) :=
  {entryTwoA}

/-- Batch in which `entryTwoStar` occurs `3` times (odd, coprime to `2`). -/
@[expose] def batchTwoOdd : Fin 4 → Entry (Fin 2) (Fin 2) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => entryTwoA
    | _ => entryTwoStar

/-- Adaptive `ZMod 2` adversary outputting `batchTwoOdd` where `entryTwoStar` occurs `3` times. -/
@[expose] def advTwoOdd : ((q : querySetTwo) → ZMod 2) → Forgery (Fin 2) (Fin 2) (ZMod 2) :=
  fun v =>
    { size := 4
      entries := batchTwoOdd
      tag := v ⟨entryTwoA, by simp [querySetTwo]⟩ + 1 }

/-- Constant fresh-entry selector returning `entryTwoStar ∉ querySetTwo`. -/
@[expose] def pickFreshTwo : ((q : querySetTwo) → ZMod 2) → Entry (Fin 2) (Fin 2) :=
  fun _ => entryTwoStar

/-- Left prefix batch `[entryTwoA]`. -/
@[expose] def lhsTwo : Fin 1 → Entry (Fin 2) (Fin 2) :=
  fun _ => entryTwoA

/-- Shared middle batch `[entryTwoB, entryTwoStar]`. -/
@[expose] def sharedTwo : Fin 2 → Entry (Fin 2) (Fin 2) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => entryTwoB
    | ⟨1, _⟩ => entryTwoStar

/-- Right suffix batch `[entryTwoStar]`. -/
@[expose] def rhsTwo : Fin 1 → Entry (Fin 2) (Fin 2) :=
  fun _ => entryTwoStar

/-! ### Algebraic Completeness, Permutation Invariance, and Concrete Arithmetic -/

/-- Positive acceptance, tampered rejection, append additivity, permutation invariance, and update
shift verified concretely over `ZMod 7` and `ZMod 11`. -/
theorem zmod7_and_zmod11_algebraic_decide :
    aggVerify evalSeven batchThree (∑ i, tagsValidSeven i) ∧
      aggVerify evalSeven batchThree 5 ∧
      ¬ aggVerify evalSeven batchThree 4 ∧
      aggMac evalSeven (Fin.addCases batchLeft batchRight) =
        aggMac evalSeven batchLeft + aggMac evalSeven batchRight ∧
      aggVerify evalSeven (batchThree ∘ permSwapEnds) 5 ∧
      aggMac (Function.update evalSeven entryB 5) batchThree =
        entryCount batchThree entryB • (5 : ZMod 7) +
          ∑ i ∈ Finset.univ.filter (fun i => batchThree i ≠ entryB),
            evalSeven (batchThree i) ∧
      aggVerify evalEleven batchThree 6 ∧
      ¬ aggVerify evalEleven batchThree 0 := by
  refine ⟨aggVerify_sum_of_valid evalSeven batchThree tagsValidSeven fun _ => rfl, ?_, ?_,
    aggMac_append evalSeven batchLeft batchRight,
    (aggVerify_comp_equiv evalSeven permSwapEnds batchThree 5).mpr (by decide),
    aggMac_update evalSeven entryB 5 batchThree, ?_, ?_⟩ <;> decide

/-! ### Exact PMF Random-Function Unforgeability -/

/-- Exact `(Fintype.card T)⁻¹` forgery probabilities over `ZMod 7` and `ZMod 11` for
single-entry resampling, adaptive multi-query adversaries, and transcript conditioning. -/
theorem exact_pmf_unforgeability_zmod7_and_zmod11 :
    (uniformOfFintype (ZMod 7)).toOuterMeasure
        {t | aggVerify (Function.update evalSeven entryStar t) batchMulThree 4} =
        (7 : ℝ≥0∞)⁻¹ ∧
      (uniformOfFintype (ZMod 11)).toOuterMeasure
        {t | aggVerify (Function.update evalEleven entryStar t) batchMulFour 9} =
        (11 : ℝ≥0∞)⁻¹ ∧
      (uniformOfFintype (Entry (Fin 2) (Fin 3) → ZMod 7)).toOuterMeasure
        {f | aggVerify f (advSeven (querySetSeven.restrict f)).entries
          (advSeven (querySetSeven.restrict f)).tag} =
        (7 : ℝ≥0∞)⁻¹ ∧
      (uniformOfFinset (consistentFuns querySetSeven queryViewSeven)
          (consistentFuns_nonempty querySetSeven queryViewSeven)).toOuterMeasure
        {f | aggVerify f attemptCondSeven.entries attemptCondSeven.tag} =
        (7 : ℝ≥0∞)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using eval_aggVerify_update_uniform evalSeven entryStar batchMulThree 4 (by decide)
  · simpa using eval_aggVerify_update_uniform evalEleven entryStar batchMulFour 9 (by decide)
  · simpa using eval_aggVerify_randomOracle_unique_eq querySetSeven advSeven pickFreshSeven
      (fun _ => by dsimp [pickFreshSeven]; decide)
      (fun _ => by dsimp [advSeven, pickFreshSeven]; decide)
  · simpa using eval_aggVerify_cond_randomOracle_eq querySetSeven queryViewSeven
      attemptCondSeven entryStar (by decide) (by decide)

/-! ### Characteristic-Two Duplication and Cancellation Boundaries -/

/-- Sharp boundary in `ZMod 2`: odd multiplicity `3` bounds forgery to `2⁻¹`, whereas even
multiplicity `2` makes `[e, e]` forge tag `0` with probability `1` and lets overlapping batches
cancel their shared sub-batch. -/
theorem odd_vs_even_multiplicity_and_xor_cancel_zmod2 :
    (uniformOfFintype (Entry (Fin 2) (Fin 2) → ZMod 2)).toOuterMeasure
        {f | aggVerify f (advTwoOdd (querySetTwo.restrict f)).entries
          (advTwoOdd (querySetTwo.restrict f)).tag} =
        (2 : ℝ≥0∞)⁻¹ ∧
      aggMac evalTwo (fun _ : Fin 2 => entryTwoStar) = 0 ∧
      (uniformOfFintype (Entry (Fin 2) (Fin 2) → ZMod 2)).toOuterMeasure
        {f | aggVerify f (fun _ : Fin 2 => entryTwoStar) 0} = 1 ∧
      aggVerify evalTwo (Fin.addCases lhsTwo sharedTwo) 1 ∧
      aggVerify evalTwo (Fin.addCases sharedTwo rhsTwo) 1 ∧
      aggVerify evalTwo (Fin.addCases lhsTwo rhsTwo) (1 + 1) := by
  have htwo : ∀ x : ZMod 2, x + x = 0 := by decide
  have hleft : aggVerify evalTwo (Fin.addCases lhsTwo sharedTwo) 1 := by decide
  have hright : aggVerify evalTwo (Fin.addCases sharedTwo rhsTwo) 1 := by decide
  refine ⟨?_, aggMac_dup_eq_zero htwo evalTwo entryTwoStar,
    eval_aggVerify_dup_eq_one htwo entryTwoStar, hleft, hright,
    aggVerify_cancel_middle htwo evalTwo lhsTwo sharedTwo rhsTwo hleft hright⟩
  simpa using eval_aggVerify_randomOracle_eq querySetTwo advTwoOdd pickFreshTwo
    (fun _ => by dsimp [pickFreshTwo]; decide)
    (fun _ => by dsimp [advTwoOdd, pickFreshTwo]; decide)

/-- Non-coprime boundary in `ZMod 6`: when `entryCount` is `2` (`gcd 2 6 = 2 ≠ 1`), distinct
oracle values `0` and `3` collapse to identical aggregate tags (`0`). -/
theorem coprime_boundary_zmod6_decide :
    aggMac (Function.update evalSix entryStar 0) (fun _ : Fin 2 => entryStar) = 0 ∧
      aggMac (Function.update evalSix entryStar 3) (fun _ : Fin 2 => entryStar) = 0 ∧
      ¬ Nat.Coprime (entryCount (fun _ : Fin 2 => entryStar) entryStar)
        (Fintype.card (ZMod 6)) := by
  decide

end CslibFrontierTests.Crypto.AggregateMAC
