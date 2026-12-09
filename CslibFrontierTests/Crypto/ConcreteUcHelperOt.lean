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
# Concrete UC Separation and Boundary Tests for Helper-Assisted OT

Non-vacuous parameter-regime (`1 / 3 < 1 / 2`, `q = Polynomial.X` at `κ = 5`), honest-helper
transfers, and explicit restricted `Within` witness (`ucWithinCalls κ q test ∧ test.aux = []`)
checks exercising `CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Concrete.lean` over
`ZMod 5`. All declarations are `private` with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcHelperOt

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.HelperOT
open scoped NNReal

private theorem honest_helper_within_test
    (ρ : HybridProtocol 3 (OTInput (ZMod 5)) (OTOutput (ZMod 5)) Empty Empty
      (OTInput (ZMod 5)) (OTOutput (ZMod 5)))
    (A : ExecAdversary 3 (OTInput (ZMod 5)) (OTOutput (ZMod 5))
      (Empty ⊕ RoutedNetQ 3 (OTInput (ZMod 5)) (HelperOTNetQ (ZMod 5)))
      (Empty ⊕ RoutedNetR (OTOutput (ZMod 5)) (HelperOTNetR (ZMod 5)))
      (RoutedNetQ 3 (OTInput (ZMod 5)) (HelperOTNetQ (ZMod 5)))
      (RoutedNetR (OTOutput (ZMod 5)) (HelperOTNetR (ZMod 5)))) :
    Game.IndistinguishableWithin
        (ucDummyGame (helperOTProtocol (ZMod 5)))
        (ucGame (HelperOT.fot (ZMod 5)).toProtocol (helperOTSim (ZMod 5)))
        (fun _ (_ : Unit) test => (2 : Fin 3) ∉ test.corrupted) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (ucGame (helperOTProtocol (ZMod 5)) (dummyAdversary 3 _ _))
        (ucGame (HelperOT.fot (ZMod 5)).toProtocol
          (compSim (helperOTSim (ZMod 5)) (dummyAdversary 3 _ _)))
        (fun _ (_ : Unit) test => (2 : Fin 3) ∉ test.corrupted) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (compose ρ (helperOTProtocol (ZMod 5))))
        (ucGame (compose ρ (HelperOT.fot (ZMod 5)).toProtocol)
          (hybridSim (In := OTInput (ZMod 5)) (Out := OTOutput (ZMod 5))
            (NetQ := Empty) (NetR := Empty) (helperOTSim (ZMod 5))))
        (fun _ (_ : Unit) test => (2 : Fin 3) ∉ test.corrupted) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (ucGame (compose ρ (helperOTProtocol (ZMod 5))) A)
        (ucGame (compose ρ (HelperOT.fot (ZMod 5)).toProtocol)
          (compSim (hybridSim (In := OTInput (ZMod 5)) (Out := OTOutput (ZMod 5))
            (NetQ := Empty) (NetR := Empty) (helperOTSim (ZMod 5))) A))
        (fun _ (_ : Unit) test => (2 : Fin 3) ∉ test.corrupted) (fun _ _ => 0) :=
  ⟨helperOT_dummy_indistinguishableWithin_of_honest (ZMod 5) fun _ _ _ h => h,
    helperOT_compSim_indistinguishableWithin_of_honest (ZMod 5) (fun _ _ _ h => h) _,
    helperOT_compose_dummy_indistinguishableWithin_of_honest (ZMod 5) ρ fun _ _ _ h => h,
    helperOT_compose_indistinguishableWithin_of_honest (ZMod 5) ρ (fun _ _ _ h => h) A⟩

private theorem corrupt_helper_within_and_regime_test (κ : ℕ) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (helperOTProtocol (ZMod 5)))
        (ucGame (HelperOT.fot (ZMod 5)).toProtocol (helperOTSim (ZMod 5)))
        (fun κ' q test => ucWithinCalls κ' q test ∧ test.aux = [])
        (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
          (ucDummyGame (helperOTProtocol (ZMod 5)))
          (ucGame (HelperOT.fot (ZMod 5)).toProtocol (helperOTSim (ZMod 5)))
          ucWithinCalls (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (helperOTProtocol (ZMod 5)) (HelperOT.fot (ZMod 5)).toProtocol 4
          (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ RealizesWithin (helperOTProtocol (ZMod 5)) (HelperOT.fot (ZMod 5)) (Polynomial.X + 4)
          (fun _ _ _ => (1 / 3 : ℝ≥0)) := by
  have hlt : (1 / 3 : ℝ≥0) < 1 / 2 := by norm_num
  have hq : 5 ≤ (Polynomial.X : Polynomial ℕ).eval 5 := by simp
  refine ⟨not_indistinguishableWithin_corruptHelper_of_within (ZMod 5) (helperOTSim (ZMod 5))
      κ 5 [] (fun b => ⟨corruptHelperEnv_isQueryBounded (ZMod 5) b κ [], rfl⟩) hlt,
    not_indistinguishableWithin_corruptHelper (ZMod 5) (helperOTSim (ZMod 5)) κ 5 le_rfl hlt,
    not_emulatesDummyWithin_helperOT (ZMod 5) 4 Polynomial.X 5 hq hlt,
    not_realizesWithin_helperOT (ZMod 5) (Polynomial.X + 4) Polynomial.X 5 hq hlt⟩

end CslibFrontierTests.Crypto.ConcreteUcHelperOt
