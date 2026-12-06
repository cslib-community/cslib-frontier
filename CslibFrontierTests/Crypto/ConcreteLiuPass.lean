/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.OneWay.LiuPass.Concrete
import Mathlib.Tactic.NormNum

/-!
# Tests for concrete Liu–Pass bounds and boundary breaks

Non-trivial behavioral `Within` witnesses, `n = 2` prediction monotonicity, approximation-window
(`maxComplexity n ≤ g n`) and degenerate-clock (`t n = 0` on `liuPassCore`) probability-`1`
breaks, and resource-dependent `n = 0`-permissive recovery instantiations, with zero exported user
test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLiuPass

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def WithinConstZero (n r : ℕ) (H : List Bool → ProbComp ℕ) : Prop :=
  (∀ x : List Bool, x.length = n → ProbComp.eval (H x) = PMF.pure 0) ∧ 1 ≤ r

private def WithinZeroDecoder (n r : ℕ) (A : Inverter) : Prop :=
  (∀ w : List Bool, ProbComp.eval (A n w) =
    PMF.pure (BitString.binaryWord (LiuPassConverse.lenWidth n)
      (Cslib.Encoding.undelimit w).length)) ∧
  1 ≤ r

private theorem kolmogorov_largeWindow_behavioral_break_test :
    WithinConstZero 2 1 constZeroHeuristic ∧
    ¬ WithinConstZero 2 1 (fun _ => pure 1) ∧
    (Game.succProbability (kolmogorovExactGame (fun m => m + 1) constZeroHeuristic 2) ≤
      Game.succProbability (kolmogorovOneSidedGame (fun m => m + 1) (fun _ => 1)
        constZeroHeuristic 2)) ∧
    (Game.succProbability (kolmogorovOneSidedGame (fun m => m + 1) (fun _ => 1)
        constZeroHeuristic 2) ≤
      Game.succProbability (kolmogorovApproxGame (fun m => m + 1) (fun _ => 1)
        constZeroHeuristic 2)) ∧
    (Game.succProbability (kolmogorovOneSidedGame (fun m => m + 1)
      LiuPassConverse.maxComplexity constZeroHeuristic 2) = 1) ∧
    (Game.succProbability (kolmogorovApproxGame (fun m => m + 1)
      LiuPassConverse.maxComplexity constZeroHeuristic 2) = 1) ∧
    (¬ Game.SuccWithin (kolmogorovOneSidedGame (fun m => m + 1) LiuPassConverse.maxComplexity)
      WithinConstZero (fun _ _ => (3 / 4 : ℝ≥0))) ∧
    (¬ Game.SuccWithin (kolmogorovApproxGame (fun m => m + 1) LiuPassConverse.maxComplexity)
      WithinConstZero (fun _ _ => (3 / 4 : ℝ≥0))) := by
  have hadm : WithinConstZero 2 1 constZeroHeuristic :=
    ⟨fun _ _ => by simp [constZeroHeuristic], le_rfl⟩
  have hrej : ¬ WithinConstZero 2 1 (fun _ => pure 1) := by
    rintro ⟨h, -⟩
    have h0 := congrFun (congrArg DFunLike.coe (h [false, false] rfl)) 1
    simp at h0
  refine ⟨hadm, hrej,
    kolmogorovExact_succ_le_oneSided _ _ _ _,
    kolmogorovOneSided_succ_le_approx _ _ _ _,
    succProbability_kolmogorovOneSided_largeWindow_eq_one (by omega) le_rfl,
    succProbability_kolmogorovApprox_largeWindow_eq_one (by omega) le_rfl,
    not_kolmogorovOneSided_largeWindow_succWithin (by omega) le_rfl hadm (by norm_num),
    not_kolmogorovApprox_largeWindow_succWithin (by omega) le_rfl hadm (by norm_num)⟩

private theorem liuPassCore_zeroTime_behavioral_break_test :
    WithinZeroDecoder 2 1 liuPassZeroTimeInverter ∧
    ¬ WithinZeroDecoder 2 1 (fun _ _ => pure []) ∧
    (Game.succProbability (ProbComp.eval (OneWayReindex.familyInversionGame
      LiuPassConverse.inputSchedule (LiuPassConverse.liuPassCore fun _ => 0)
      liuPassZeroTimeInverter 2)) = 1) ∧
    (¬ Game.SuccWithin
      (fun A m => ProbComp.eval (OneWayReindex.familyInversionGame
        LiuPassConverse.inputSchedule (LiuPassConverse.liuPassCore fun _ => 0) A m))
      WithinZeroDecoder (fun _ _ => (1 / 2 : ℝ≥0))) := by
  have hadm : WithinZeroDecoder 2 1 liuPassZeroTimeInverter :=
    ⟨fun _ => by simp [liuPassZeroTimeInverter], le_rfl⟩
  have hrej : ¬ WithinZeroDecoder 2 1 (fun _ _ => pure []) := by
    rintro ⟨h, -⟩
    have h0 : BitString.binaryWord (LiuPassConverse.lenWidth 2) 0 = [] := by
      simpa using congrFun (congrArg DFunLike.coe (h [])) []
    have hlen := congrArg List.length h0
    rw [BitString.length_binaryWord (pow_pos (by norm_num) _), List.length_nil] at hlen
    dsimp [LiuPassConverse.lenWidth] at hlen
    omega
  refine ⟨hadm, hrej,
    succProbability_familyInversionGame_liuPassCore_zeroTime_eq_one (n := 2) rfl,
    not_familyInversion_liuPassCore_zeroTime_succWithin (n := 2) rfl hadm (by norm_num)⟩

private theorem resource_dependent_n_zero_permissive_recovery_test {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) (ht : ∀ n, n + 1 ≤ t n)
    {WithinK : ℕ → ℕ → (List Bool → ProbComp ℕ) → Prop}
    (hK : Game.SuccWithin (kolmogorovExactGame t) WithinK
      (fun n _ => if n = 0 then 1 else 1 - 1 / ((n + 2 : ℕ) : ℝ≥0)))
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → ℕ, (∀ n, r n ≤ n + 1) ∧ ∀ᶠ n in Filter.atTop, WithinK n (r n) H) :
    Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t) ∧
      WeakOneWay (OneWayReindex.reindex LiuPassConverse.inputSchedule
        (LiuPassConverse.liuPassCore t)) := by
  let p : Polynomial ℕ := Polynomial.X + Polynomial.C 2
  have hp_pos : ∀ n, 0 < p.eval n := fun n => by simp [p]
  have hbound : ∀ r : ℕ → ℕ, (∀ n, r n ≤ n + 1) → ∀ᶠ n in Filter.atTop,
      ((if n = 0 then (1 : ℝ≥0) else 1 - 1 / ((n + 2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤
        1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ) := fun _ _ =>
    Filter.eventually_atTop.mpr ⟨1, fun n hn => by
      have hn0 : n ≠ 0 := by omega
      have h1 : (1 : ℝ≥0) ≤ ((n + 2 : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have hle : (1 : ℝ≥0) / ((n + 2 : ℕ) : ℝ≥0) ≤ 1 := div_le_self zero_le_one h1
      simp only [hn0, ↓reduceIte, NNReal.coe_sub hle, NNReal.coe_one, NNReal.coe_div,
        NNReal.coe_natCast, p, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, le_rfl]⟩
  have hmild : Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t) :=
    mildlyHardOnAverage_of_kolmogorovExact_succWithin (fun r => ∀ n, r n ≤ n + 1) hK hp_pos
      hsched hbound
  let δ : ℕ → ℕ → ℝ≥0 := fun n _ => if n = 0 then 0 else 1 / ((n + 2 : ℕ) : ℝ≥0)
  have hδ_le : ∀ n s, δ n s ≤ 1 := fun n _ => by
    by_cases hn0 : n = 0
    · simp [δ, hn0]
    · have h1 : (1 : ℝ≥0) ≤ ((n + 2 : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      simp only [δ, hn0, ↓reduceIte]
      exact div_le_self zero_le_one h1
  have hKδ : Game.SuccWithin (kolmogorovExactGame t) WithinK (fun n s => 1 - δ n s) := by
    intro n r H hw
    have hs := hK n r H hw
    by_cases hn0 : n = 0 <;> simpa [δ, hn0] using hs
  have hweak := weakOneWay_reindex_liuPassCore_of_within ht_comp ht (fun r => ∀ n, r n ≤ n + 1)
    hp_pos hKδ hδ_le hsched fun _ _ => Filter.eventually_atTop.mpr ⟨1, fun n hn => by
      have hn0 : n ≠ 0 := by omega
      simp [δ, hn0, p]⟩
  exact ⟨hmild, hweak⟩

end CslibFrontierTests.Crypto.ConcreteLiuPass
