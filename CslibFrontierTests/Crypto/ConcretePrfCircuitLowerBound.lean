/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound.Concrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Circuit.Basic
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for the Boolean-PRF `2n - 2` circuit lower bound

Substantive finite instantiations of concrete `Game.IndistinguishableWithin` / `Game.SuccWithin`
transfers, `5 ≤ n` complexity slack inequalities, and explicit `1`-query / `= 1` attacks from
`CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound.Concrete`.
All helper fixtures are `private` or theorem-local, and no test theorem assumes a refutable
hypothesis.
-/

public section

namespace CslibFrontierTests.Crypto.ConcretePrfCircuitLowerBound

open Cslib Cslib.Crypto Cslib.Circuits Cslib.Probability
open scoped NNReal

private def proj0Circuit2 : Circuit (fullSignature 2 Bool) 2 1 :=
  ⟨Program.empty, fun _ => Wire.input 0⟩

private theorem proj0Circuit2_computes :
    proj0Circuit2.Computes fullInterpretation
      (single (fun x : BitString 2 => x ⟨0, by decide⟩)) := by
  intro x
  funext j
  fin_cases j
  simp only [Circuit.eval, proj0Circuit2, Program.trace, Function.comp_apply, Wire.elim_input,
    single]
  rfl

private theorem proj0Circuit2_hasIsolatedVar : proj0Circuit2.HasIsolatedVar := by
  refine ⟨1, ?_, ?_⟩
  · rfl
  · intro h
    rw [Circuit.outputsFinset] at h
    rw [Finset.mem_image] at h
    obtain ⟨j, -, hj⟩ := h
    exact absurd (congrArg Fin.val (Wire.input.inj hj)) (by decide)

/-- Concrete `1`-query ideal probability (`1 / 2`) and distinguishing break against the constant
`false` ensemble using `zeroInputDistinguisher`. -/
theorem test_zeroInputDistinguisher_constFalse :
    let d : ∀ n, PMF (BitString n → Bool) := fun _ => PMF.pure (fun _ => false)
    let within (k q : ℕ) (adv : OracleDistinguisher) : Prop :=
      IsOraclePPT Turing.MultiTapeTM.encBool adv ∧ ∀ aux, (adv k aux).IsQueryBounded q
    Game.succProbability (booleanPRFIdealGame (zeroInputDistinguisher false) 2) = 1 / 2 ∧
      Game.advantage (booleanPRFRealGame d (zeroInputDistinguisher false) 2)
          (booleanPRFIdealGame (zeroInputDistinguisher false) 2) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin (booleanPRFRealGame d) booleanPRFIdealGame
          within (fun _ _ => 1 / 4) := by
  intro d within
  have hconst : ∀ f ∈ (d 2).support,
      f (Cslib.BitString.ofList 2 (List.replicate 2 false)) = false := by
    intro f hf
    dsimp only [d] at hf
    rw [PMF.support_pure, Set.mem_singleton_iff] at hf
    rw [hf]
  refine ⟨succProbability_booleanPRFIdealGame_zeroInputDistinguisher false 2, ?_, ?_⟩
  · exact advantage_booleanPRFRealGame_zeroInputDistinguisher_eq_half false hconst
  · refine not_indistinguishableWithin_booleanPRF_zeroInput false (r := 1) ?_ hconst
      (by norm_num)
    exact ⟨isOraclePPT_zeroInputDistinguisher false,
      fun aux => isQueryBounded_zeroInputDistinguisher false 2 aux⟩

/-- Concrete `= 1` `evalBooleanOracle` break and `Game.IndistinguishableWithin` refutation at
`n = 2` for the first-coordinate projection via `isolatedVarDistinguisher`. -/
theorem test_isolatedVarDistinguisher_proj0 :
    let proj0 : ∀ n, BitString n → Bool :=
      fun n => if h : 0 < n then fun x => x ⟨0, h⟩ else fun _ => false
    ¬ Game.SuccWithin (fun adv k => evalBooleanOracle adv k (proj0 k))
        (fun _ (_ : Unit) adv => IsOraclePPT Turing.MultiTapeTM.encBool adv)
        (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin (booleanPRFRealGame fun k => PMF.pure (proj0 k))
        booleanPRFIdealGame
        (fun _ (_ : Unit) adv => IsOraclePPT Turing.MultiTapeTM.encBool adv)
        (fun _ _ => 1 / 4) := by
  intro proj0
  have hcomp : proj0Circuit2.Computes fullInterpretation (single (proj0 2)) := by
    have heq : proj0 2 = fun x : BitString 2 => x ⟨0, by decide⟩ := by
      funext x
      simp only [proj0, Nat.ofNat_pos, ↓reduceDIte]
    rw [heq]
    exact proj0Circuit2_computes
  refine ⟨?_, ?_⟩
  · exact not_succWithin_evalBooleanOracle_of_hasIsolatedVar (n := 2) (by decide) (r := ())
      hcomp proj0Circuit2_hasIsolatedVar isOraclePPT_isolatedVarDistinguisher (by norm_num)
  · refine not_indistinguishableWithin_booleanPRF_of_hasIsolatedVar (n := 2) (by decide) (r := ())
      isOraclePPT_isolatedVarDistinguisher ?_ ?_
    · intro f hf
      rw [PMF.support_pure, Set.mem_singleton_iff] at hf
      rw [hf]
      exact ⟨proj0Circuit2, hcomp, proj0Circuit2_hasIsolatedVar⟩
    · rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]
      norm_num

/-- Concrete finite-`n` `B₂` complexity slack inequality at `n = 5` from
`prob_complexity_lt_two_mul_sub_two_le_advantage`. -/
theorem test_complexity_advantage_n5 :
    let d : ∀ n, PMF (BitString n → Bool) := fun _ => PMF.pure (fun _ => false)
    ((PMF.map
          (fun f => decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * 5 - 2))
          (d 5))
        true).toNNReal ≤
      Game.advantage (booleanPRFRealGame d isolatedVarDistinguisher 5)
          (booleanPRFIdealGame isolatedVarDistinguisher 5) +
        Game.advantage (booleanPRFRealGame d criticalPathDistinguisher 5)
          (booleanPRFIdealGame criticalPathDistinguisher 5) +
        ((5 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ 5 +
          (5 : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ 5 + (7 / 8 : ℝ≥0) ^ 5)) := by
  intro d
  exact prob_complexity_lt_two_mul_sub_two_le_advantage d (n := 5) (by decide)

end CslibFrontierTests.Crypto.ConcretePrfCircuitLowerBound
