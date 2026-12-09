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

Non-vacuous parameter-regime (`1 / 3 < 1 / 2`, `q = Polynomial.X + 5`) and explicit restricted
`Within` witness (`ucWithinCalls κ q test ∧ test.aux = []`) checks exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Concrete.lean` over `ZMod 5`. All
declarations are `private` with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcHelperOt

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.HelperOT
open scoped NNReal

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

private theorem corrupt_helper_within_and_regime_test (κ : ℕ) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (helperOTProtocol (ZMod 5)))
        (ucGame (HelperOT.fot (ZMod 5)).toProtocol (constFalseSim (ZMod 5)))
        (fun κ' q test => ucWithinCalls κ' q test ∧ test.aux = [])
        (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
          (ucDummyGame (helperOTProtocol (ZMod 5)))
          (ucGame (HelperOT.fot (ZMod 5)).toProtocol (constFalseSim (ZMod 5)))
          ucWithinCalls (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (helperOTProtocol (ZMod 5)) (HelperOT.fot (ZMod 5)).toProtocol 4
          (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ RealizesWithin (helperOTProtocol (ZMod 5)) (HelperOT.fot (ZMod 5)) (Polynomial.X + 4)
          (fun _ _ _ => (1 / 3 : ℝ≥0)) := by
  have hlt : (1 / 3 : ℝ≥0) < 1 / 2 := by norm_num
  have hq : ∀ κ' : ℕ, 5 ≤ (Polynomial.X + 5 : Polynomial ℕ).eval κ' := fun κ' => by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  refine ⟨not_indistinguishableWithin_corruptHelper_of_within (ZMod 5) (constFalseSim (ZMod 5))
      κ 5 [] (fun b => ⟨corruptHelperEnv_isQueryBounded (ZMod 5) b κ [], rfl⟩) hlt,
    not_indistinguishableWithin_corruptHelper (ZMod 5) (constFalseSim (ZMod 5)) κ 5 le_rfl hlt,
    not_emulatesDummyWithin_helperOT (ZMod 5) 4 (Polynomial.X + 5) hq κ hlt,
    not_realizesWithin_helperOT (ZMod 5) (Polynomial.X + 4) (Polynomial.X + 5) hq κ hlt⟩

end CslibFrontierTests.Crypto.ConcreteUcHelperOt
