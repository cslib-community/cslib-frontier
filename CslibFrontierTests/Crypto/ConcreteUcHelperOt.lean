/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT.Concrete
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Bounds and Separation Tests for Helper-Assisted OT

Checked finite instantiations exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Concrete.lean` over `ZMod 2` and `ZMod 5`:
- Constant call budgets `0`, `3`, and `4` (`fot_isBounded`, `helperOTProtocol_isBounded`,
  `helperOTSim_isBounded`).
- Honest-helper `0`-error `Game.IndistinguishableWithin` realization, black-box `compSim` budget
  `ucCompSimBound 4 1`, `ucAbsorbBound` budget preservation, and single-session `UC.compose`
  at corruption sets avoiding `2` (`∅`, `{0}`, `{1}`, `{0, 1}`), together with a concrete `5`-query
  honest-helper test witness and non-admission of `C = {2}` under `ucHelperHonestWithinCalls`.
- Corrupted-helper `C = {2}` quantitative `1 / 2` separation (`5`-query `corruptHelperEnv`) for an
  explicit concrete simulator witness and arbitrary simulators, refuting
  `Game.IndistinguishableWithin` at error `1 / 3` as well as `EmulatesDummyWithin`,
  `EmulatesBlackBoxWithin`, and `RealizesWithin`.
All declarations are `private` with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcHelperOt

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.HelperOT
open scoped NNReal

/-! ### Constant call budgets (`ZMod 2`, `ZMod 5`) -/

private theorem budgets_zmod2_zmod5 (κ : ℕ) (C : Finset (Fin 3)) :
    ((HelperOT.fot (ZMod 2)).toProtocol κ C).IsBounded 0 ∧
      (helperOTProtocol (ZMod 2) κ C).IsBounded 3 ∧
      (helperOTSim (ZMod 2) κ C).IsBounded 4 ∧
      (helperOTProtocol (ZMod 5) κ C).IsBounded 3 ∧
      (helperOTSim (ZMod 5) κ C).IsBounded 4 :=
  ⟨fot_isBounded (ZMod 2) κ C, helperOTProtocol_isBounded (ZMod 2) κ C,
    helperOTSim_isBounded (ZMod 2) κ C, helperOTProtocol_isBounded (ZMod 5) κ C,
    helperOTSim_isBounded (ZMod 5) κ C⟩

/-! ### Honest-helper concrete realization, black-box simulation, and single-session composition -/

private noncomputable def wrapperHybrid (M : Type) :
    HybridProtocol 3 (OTInput M) (OTOutput M) Unit Unit (OTInput M) (OTOutput M) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, inp) => StateT.lift (ProbOracleComp.query (i, inp))
      | .inr () => StateT.lift (pure ()) }

private theorem wrapperHybrid_isBounded (M : Type) (κ : ℕ) (C : Finset (Fin 3)) :
    (wrapperHybrid M κ C).IsBounded 1 := by
  unfold Machine.IsBounded OracleComp.IsQueryBounded
  refine ⟨OracleComp.IsCostBounded.pure () 1, fun q s => ?_⟩
  dsimp only [wrapperHybrid, ProbOracleComp.query] at s ⊢
  rcases q with ⟨i, inp⟩ | ⟨⟩ <;> rw [StateT.run_lift]
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (i, inp)))
  · rw [pure_bind]
    exact OracleComp.IsCostBounded.pure ((), s) 1

private theorem dummyAdversary_isBounded_one {n : ℕ} {NetQ NetR : Type}
    (κ : ℕ) (C : Finset (Fin n)) :
    (dummyAdversary n NetQ NetR κ C).IsBounded 1 := by
  simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded n NetQ NetR κ C

private theorem honest_helper_realization_test (κ : ℕ) :
    let test5 : UCTest 3 (OTInput (ZMod 5)) (OTOutput (ZMod 5))
        (RoutedNetQ 3 (OTInput (ZMod 5)) (HelperOTNetQ (ZMod 5)))
        (RoutedNetR (OTOutput (ZMod 5)) (HelperOTNetR (ZMod 5))) :=
      ⟨{0, 1}, corruptHelperEnv (ZMod 5) false, []⟩
    ucHelperHonestWithinCalls (M := ZMod 5) κ 5 test5 ∧
      ucHelperHonestWithinCalls (M := ZMod 5) κ (ucAbsorbBound 5 1)
        ⟨test5.corrupted, absorbAdversary test5.corrupted (dummyAdversary 3 _ _) test5.env,
          test5.aux⟩ ∧
      ¬ ucHelperHonestWithinCalls (M := ZMod 5) κ 5
          ⟨{2}, corruptHelperEnv (ZMod 5) false, []⟩ ∧
      Game.IndistinguishableWithin
        (ucDummyGame (helperOTProtocol (ZMod 2)))
        (ucGame (HelperOT.fot (ZMod 2)).toProtocol (helperOTSim (ZMod 2)))
        (ucHelperHonestWithinCalls (M := ZMod 2)) (fun _ _ => 0) ∧
      ((∀ C, ((compSim (helperOTSim (ZMod 5))
          (dummyAdversary 3 _ _)) κ C).IsBounded (ucCompSimBound 4 1)) ∧
        Game.IndistinguishableWithin
          (ucGame (helperOTProtocol (ZMod 5)) (dummyAdversary 3 _ _))
          (ucGame (HelperOT.fot (ZMod 5)).toProtocol
            (compSim (helperOTSim (ZMod 5)) (dummyAdversary 3 _ _)))
          (fun _ (_ : ℕ) test =>
            test.corrupted ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 3))))
          (fun _ _ => 0)) := by
  intro test5
  have h5 : ucHelperHonestWithinCalls (M := ZMod 5) κ 5 test5 :=
    ⟨corruptHelperEnv_ucWithinCalls (ZMod 5) {0, 1} false [] le_rfl, by decide⟩
  refine ⟨h5,
    ucHelperHonestWithinCalls.absorbAdversary (dummyAdversary_isBounded_one κ test5.corrupted) h5,
    fun h => h.2 (by decide), helperOT_dummy_indistinguishableWithin (ZMod 2), ?_⟩
  have hcomp := helperOT_compSim_indistinguishableWithin_of_honest (ZMod 5)
    (Resource := ℕ)
    (Within := fun _ _ test =>
      test.corrupted ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 3))))
    (fun _ _ test hmem => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h <;> simp [h])
    (dummyAdversary 3 _ _) (fun κ' C' => dummyAdversary_isBounded_one κ' C')
  exact ⟨hcomp.1 κ, hcomp.2⟩

private theorem honest_helper_compose_test (κ : ℕ) :
    let envH : Environment 3 (OTInput (ZMod 2)) (OTOutput (ZMod 2))
        (RoutedNetQ 3 (OTInput (ZMod 2)) (Unit ⊕ RoutedNetQ 3 (OTInput (ZMod 2)) Unit))
        (RoutedNetR (OTOutput (ZMod 2)) (Unit ⊕ RoutedNetR (OTOutput (ZMod 2)) Unit)) :=
      fun _ _ => pure false
    ucHelperHonestWithinCalls (M := ZMod 2) κ (ucAbsorbBound 5 1)
        ⟨{0, 1}, absorbHybrid {0, 1} (wrapperHybrid (ZMod 2)) envH, []⟩ ∧
      (∀ C, (compose (wrapperHybrid (ZMod 2)) (helperOTProtocol (ZMod 2)) κ C).IsBounded 11) ∧
      ((∀ C, (hybridSim (In := OTInput (ZMod 2)) (Out := OTOutput (ZMod 2))
          (NetQ := Unit) (NetR := Unit) (helperOTSim (ZMod 2)) κ C).IsBounded 5) ∧
        Game.IndistinguishableWithin
          (ucDummyGame (compose (wrapperHybrid (ZMod 2)) (helperOTProtocol (ZMod 2))))
          (ucGame (compose (wrapperHybrid (ZMod 2)) (HelperOT.fot (ZMod 2)).toProtocol)
            (hybridSim (In := OTInput (ZMod 2)) (Out := OTOutput (ZMod 2))
              (NetQ := Unit) (NetR := Unit) (helperOTSim (ZMod 2))))
          (ucHelperHonestWithinCalls (M := ZMod 2)) (fun _ _ => 0)) ∧
      ((∀ C, ((compSim (hybridSim (In := OTInput (ZMod 2)) (Out := OTOutput (ZMod 2))
          (NetQ := Unit) (NetR := Unit) (helperOTSim (ZMod 2)))
          (dummyAdversary 3 _ _)) κ C).IsBounded (ucCompSimBound 5 1)) ∧
        Game.IndistinguishableWithin
          (ucGame (compose (wrapperHybrid (ZMod 2)) (helperOTProtocol (ZMod 2)))
            (dummyAdversary 3 _ _))
          (ucGame (compose (wrapperHybrid (ZMod 2)) (HelperOT.fot (ZMod 2)).toProtocol)
            (compSim (hybridSim (In := OTInput (ZMod 2)) (Out := OTOutput (ZMod 2))
              (NetQ := Unit) (NetR := Unit) (helperOTSim (ZMod 2)))
              (dummyAdversary 3 _ _)))
          (ucHelperHonestWithinCalls (M := ZMod 2)) (fun _ _ => 0)) := by
  intro envH
  have hH : ucWithinCalls κ 5 ⟨{0, 1}, envH, []⟩ := OracleComp.IsCostBounded.pure false 5
  have hdum := helperOT_compose_dummy_indistinguishableWithin (ZMod 2)
    (wrapperHybrid (ZMod 2)) (Within := ucHelperHonestWithinCalls (M := ZMod 2))
    (fun _ _ _ h => h.2)
  have hcomp := helperOT_compose_indistinguishableWithin (ZMod 2)
    (wrapperHybrid (ZMod 2)) (Within := ucHelperHonestWithinCalls (M := ZMod 2))
    (fun _ _ _ h => h.2) (dummyAdversary 3 _ _)
    (fun κ' C' => dummyAdversary_isBounded_one κ' C')
  exact ⟨ucHelperHonestWithinCalls.absorbHybrid (wrapperHybrid_isBounded (ZMod 2) κ {0, 1})
      hH (by decide),
    fun C => (helperOT_compose_isBounded (ZMod 2) (wrapperHybrid (ZMod 2))
      (wrapperHybrid_isBounded (ZMod 2)) κ C).mono (by decide),
    ⟨hdum.1 κ, hdum.2⟩, ⟨hcomp.1 κ, hcomp.2⟩⟩

/-! ### Corrupted-helper `C = {2}` quantitative `1 / 2` separation tests (`ZMod 2`, `ZMod 5`) -/

private def constFalseSim (M : Type) :
    Adversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))
      (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle q := StateT.lift (pure (match q with
      | .inl _ => .inl none
      | .inr _ => .inr (.bitMsg (some false)))) }

private theorem corrupt_helper_separation_zmod2_zmod5 (κ : ℕ) :
    ucWithinCalls κ 5 ⟨{2}, corruptHelperEnv (ZMod 2) false, []⟩ ∧
      ucWithinCalls κ 5 ⟨{2}, corruptHelperEnv (ZMod 5) true, []⟩ ∧
      (1 / 2 : ℝ≥0) ≤
        max (advantage (helperOTProtocol (ZMod 2)) (HelperOT.fot (ZMod 2)).toProtocol
              (dummyAdversary 3 _ _) (constFalseSim (ZMod 2)) {2}
              (corruptHelperEnv (ZMod 2) false) κ [])
            (advantage (helperOTProtocol (ZMod 2)) (HelperOT.fot (ZMod 2)).toProtocol
              (dummyAdversary 3 _ _) (constFalseSim (ZMod 2)) {2}
              (corruptHelperEnv (ZMod 2) true) κ []) ∧
      ¬ Game.IndistinguishableWithin
          (ucDummyGame (helperOTProtocol (ZMod 2)))
          (ucGame (HelperOT.fot (ZMod 2)).toProtocol (constFalseSim (ZMod 2)))
          ucWithinCalls (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
          (ucDummyGame (helperOTProtocol (ZMod 2)))
          (ucGame (HelperOT.fot (ZMod 2)).toProtocol (constFalseSim (ZMod 2)))
          (fun κ' q test => ucWithinCalls κ' q test ∧ test.corrupted = {2})
          (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (helperOTProtocol (ZMod 5)) (HelperOT.fot (ZMod 5)).toProtocol 4
          (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ EmulatesBlackBoxWithin (helperOTProtocol (ZMod 5)) (HelperOT.fot (ZMod 5)).toProtocol 4
          (fun _ _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ RealizesWithin (helperOTProtocol (ZMod 5)) (HelperOT.fot (ZMod 5)) (Polynomial.X + 4)
          (fun _ _ _ => (1 / 3 : ℝ≥0)) := by
  have hlt : (1 / 3 : ℝ≥0) < 1 / 2 := by norm_num
  have hq : ∀ κ' : ℕ, 5 ≤ (Polynomial.X + 5 : Polynomial ℕ).eval κ' := fun κ' => by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  refine ⟨corruptHelperEnv_ucWithinCalls (ZMod 2) {2} false [] le_rfl,
    corruptHelperEnv_ucWithinCalls (ZMod 5) {2} true [] le_rfl,
    helperOT_corruptHelper_advantage_ge_half (ZMod 2) (constFalseSim (ZMod 2)) κ [],
    not_indistinguishableWithin_corruptHelper (ZMod 2) (constFalseSim (ZMod 2)) κ 5 le_rfl hlt,
    not_indistinguishableWithin_corruptHelper_of_within (ZMod 2) (constFalseSim (ZMod 2)) κ 5
      (fun _ hC hU => ⟨hU, hC⟩) hlt,
    not_emulatesDummyWithin_helperOT (ZMod 5) 4 (Polynomial.X + 5) hq κ hlt,
    not_emulatesBlackBoxWithin_helperOT (ZMod 5) 4 (Polynomial.X + 5) hq κ hlt,
    not_realizesWithin_helperOT (ZMod 5) (Polynomial.X + 4) (Polynomial.X + 5) hq κ hlt⟩

end CslibFrontierTests.Crypto.ConcreteUcHelperOt
