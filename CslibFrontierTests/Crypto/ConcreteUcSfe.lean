/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.SFEConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Tests for `fsfe`, `otSFE`, and `otInSFEHybrid`

Checked finite instantiations exercising every theorem family in
`CslibFrontier/Crypto/Protocols/UC/SFEConcrete.lean`:
1. `0`-error concrete SFE honest-input privacy on 2-party XOR (`xorFn`) when corrupted outputs
   agree (`fsfe_corrupt_inputs_indistinguishableWithin`) vs. the `2`-query output-distinguishing
   break (`not_fsfe_corrupt_inputs_withinQueries`) when they differ.
2. `0`-error concrete state monotonicity (`fsfe_monotone_succWithin`), honest/abort correctness
   (`succProbability_exec_honestSFEEnv`, `succProbability_exec_abortSFEEnv`), observable
   output/abort safety (`fsfe_outputSafety_succWithin`), and the `6`-query
   `abortOverridesDeliveredSFE` safety break
   (`not_abortOverridesDeliveredSFE_outputSafety_succWithin`).
3. Concrete `otInSFEHybrid Bool` realization (`otInSFEHybrid_emulatesDummyWithin`,
   `otInSFEHybrid_realizesWithin`) and vertical composition
   (`realizesWithin_fot_of_realizesWithin_otSFE`,
   `emulatesDummyWithin_fot_of_emulatesDummyWithin_otSFE`).
4. Concrete `otSFE Bool` vs. `fot Bool` separations (`not_realizesWithin_naiveOTHybrid_fot`,
   `not_realizes_naiveOTHybrid_fot`, `not_realizes_selectiveDeliverHybrid_fot`,
   `otSFE_protocol_level_concrete_diff`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteUcSfe

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- 2-party Boolean equality-test / parity function returning `x 0 != x 1` to both parties. -/
@[expose] def xorFn (x : Fin 2 → Bool) : Fin 2 → Bool := fun _ => xor (x 0) (x 1)

/-- Concrete `0`-error SFE privacy on `xorFn` when party `0` is corrupted and corrupted outputs
agree (here `C = ∅`, so `hxC` and `hfC` hold vacuously) vs. `2`-query distinguishing break when
`C = {0}` and `xorFn x₁ 0 ≠ xorFn x₂ 0`. -/
theorem fsfe_xor_privacy_and_break_test (z : ℕ → List Bool) (κ : ℕ) :
    Game.IndistinguishableWithin
        (fun P κ' => sfeNetworkGame ∅ xorFn
          { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
            aborted := false } z P κ')
        (fun P κ' => sfeNetworkGame ∅ xorFn
          { inputs := fun i => some (![true, true] i), delivered := fun _ => false,
            aborted := false } z P κ')
        Game.WithinQueries (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (fun P κ' => sfeNetworkGame {0} xorFn
          { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
            aborted := false } z P κ')
        (fun P κ' => sfeNetworkGame {0} xorFn
          { inputs := fun i => some (![true, true] i), delivered := fun _ => false,
            aborted := false } z P κ')
        Game.WithinQueries (fun _ _ => (2⁻¹ : ℝ≥0)) := by
  refine ⟨fsfe_corrupt_inputs_indistinguishableWithin ∅ xorFn (fun _ hi => by cases hi)
    (fun _ hi => by cases hi) (fun _ => false) false z Game.WithinQueries, ?_⟩
  exact not_fsfe_corrupt_inputs_withinQueries (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))
    (by decide : xorFn ![true, false] 0 ≠ xorFn ![true, true] 0) (fun _ => false) z κ
    (by norm_num)

/-- Pre-delivery SFE privacy on `xorFn` even with `C = {0}` and differing outputs `true ≠ false`,
provided `.deliver 0` is forbidden (`WithinPreDeliver`). -/
theorem fsfe_xor_predeliver_privacy_test (z : ℕ → List Bool) :
    Game.IndistinguishableWithin
      (fun P κ => sfeNetworkGame {0} xorFn
        { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
          aborted := false } z P κ)
      (fun P κ => sfeNetworkGame {0} xorFn
        { inputs := fun i => some (![true, true] i), delivered := fun _ => false,
          aborted := false } z P κ)
      (WithinPreDeliver {0} z Game.WithinQueries) (fun _ _ => 0) := by
  let s₁ : SFEState 2 Bool :=
    { inputs := fun i => some (![true, false] i), delivered := fun _ => false, aborted := false }
  let s₂ : SFEState 2 Bool :=
    { inputs := fun i => some (![true, true] i), delivered := fun _ => false, aborted := false }
  exact fsfe_preDeliver_indistinguishableWithin {0} xorFn (s₁ := s₁) (s₂ := s₂)
    ⟨fun i hi => by
      fin_cases i
      · rfl
      · simp at hi,
     fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩ z Game.WithinQueries

/-- Concrete `0`-error monotonicity, honest/abort correctness (`= 1`), output/abort safety, and the
`6`-query `abortOverridesDeliveredSFE` counterexample on `xorFn`. -/
theorem fsfe_safety_and_abort_override_test {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool)
      (SFEBackdoor 2) (SFEBackdoorReply 2) AdvQ AdvR)
    (z : ℕ → List Bool) (κ : ℕ) :
    Game.SuccWithin (fun P κ' => sfeMonotoneViolationGame {0} xorFn {} z P κ')
        Game.WithinQueries (fun _ _ => 0) ∧
      Game.succProbability
        (exec (fsfe xorFn).toProtocol (dummyAdversary 2 _ _) ∅
          (honestSFEEnv xorFn ![true, false] 1) κ (z κ)).eval = 1 ∧
      Game.succProbability
        (exec (fsfe xorFn).toProtocol (dummyAdversary 2 _ _) ∅
          (abortSFEEnv ![true, false] 1) κ (z κ)).eval = 1 ∧
      Game.SuccWithin (fun Z κ' => sfeOutputSafetyGame (fsfe xorFn).toProtocol A {0} z Z κ')
        Game.WithinQueries (fun _ _ => 0) ∧
      (sfeOutputSafetyBreakEnv (Out := Bool) (by decide : 0 < 2) ![true, false] κ []).IsQueryBounded
        6 ∧
      ¬ Game.SuccWithin (fun Z κ' => sfeOutputSafetyGame
          (abortOverridesDeliveredSFE xorFn).toProtocol (dummyAdversary 2 _ _) ∅ z Z κ')
        Game.WithinQueries (fun _ _ => (2⁻¹ : ℝ≥0)) := by
  refine ⟨fsfe_monotone_succWithin {0} xorFn {} z Game.WithinQueries,
    succProbability_exec_honestSFEEnv xorFn ![true, false] 1 κ (z κ),
    succProbability_exec_abortSFEEnv xorFn ![true, false] 1 κ (z κ),
    fsfe_outputSafety_succWithin xorFn A {0} z Game.WithinQueries,
    sfeOutputSafetyBreakEnv_isQueryBounded (by decide : 0 < 2) ![true, false] κ [], ?_⟩
  exact not_abortOverridesDeliveredSFE_outputSafety_succWithin xorFn (by decide : 0 < 2)
    ![true, false] z Game.WithinQueries κ 6
    (sfeOutputSafetyBreakEnv_isQueryBounded (by decide : 0 < 2) ![true, false] κ []) (by norm_num)

/-- Concrete `otInSFEHybrid Bool` UC realization and vertical composition checks. -/
theorem otInSFEHybrid_concrete_realization_and_compose_test :
    EmulatesDummyWithin (compose (otInSFEHybrid Bool) (otSFE Bool).toProtocol) (fot Bool).toProtocol
        2 (fun _ _ => 0) ∧
      RealizesWithin (compose (otInSFEHybrid Bool) (otSFE Bool).toProtocol) (fot Bool)
        (compSimPoly 2) (fun _ _ _ => 0) ∧
      RealizesWithin (compose (otInSFEHybrid Bool) (otSFE Bool).toProtocol) (fot Bool)
        ((compSimPoly 2).comp (Polynomial.X + compSimPoly ((Polynomial.X : Polynomial ℕ).comp
          (Polynomial.X + 1) + 1))) (fun _ _ _ => 0) ∧
      EmulatesDummyWithin (compose (otInSFEHybrid Bool) (otSFE Bool).toProtocol)
        (fot Bool).toProtocol ((1 + 1) * (2 + 1) + 2) (fun _ _ => 0) :=
  ⟨otInSFEHybrid_emulatesDummyWithin Bool,
   otInSFEHybrid_realizesWithin Bool,
   realizesWithin_fot_of_realizesWithin_otSFE (EmulatesWithin.refl (otSFE Bool).toProtocol),
   emulatesDummyWithin_fot_of_emulatesDummyWithin_otSFE (ε := fun _ _ => 0)
     ⟨dummyAdversary 2 _ _, dummyAdversary_polyBounded 2 _ _, fun C Z _ _ κ z => by
       dsimp only [advantage]; exact le_of_eq (Game.advantage_self _)⟩⟩

/-- Concrete `otSFE Bool` vs. `fot Bool` separations (`naiveOTHybrid`, `selectiveDeliverHybrid`,
and protocol-level abort/deliver differences). -/
theorem otSFE_vs_fot_concrete_separations_test (κ : ℕ) :
    ¬ RealizesWithin (compose (naiveOTHybrid Bool) (otSFE Bool).toProtocol) (fot Bool) 2
        (fun _ _ _ => (2⁻¹ : ℝ≥0)) ∧
      ¬ Realizes (compose (naiveOTHybrid Bool) (otSFE Bool).toProtocol) (fot Bool) ∧
      ¬ Realizes (compose (selectiveDeliverHybrid Bool false) (otSFE Bool).toProtocol) (fot Bool) ∧
      Game.succProbability
        ((fun o : Option (SFEOutput (Unit ⊕ Bool)) => decide (o = some .aborted)) <$>
          (((otSFE Bool).toProtocol κ ∅).run do
            let _ ← ProbOracleComp.query (Sum.inr SFEBackdoor.abort)
            ProbOracleComp.query (Sum.inl ((0 : Fin 2), .query)))).eval = 1 := by
  refine ⟨not_realizesWithin_naiveOTHybrid_fot Bool 2 κ (by norm_num),
    not_realizes_naiveOTHybrid_fot Bool,
    not_realizes_selectiveDeliverHybrid_fot ⟨true, false⟩ true false, ?_⟩
  exact (otSFE_protocol_level_concrete_diff ⟨true, false⟩ true κ ∅).1

end CslibFrontierTests.Crypto.ConcreteUcSfe
