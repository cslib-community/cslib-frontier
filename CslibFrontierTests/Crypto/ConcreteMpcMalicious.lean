/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Protocols.MPC.Malicious.Concrete

/-!
# Concrete tests for Malicious MPC security and cheating witnesses
-/

namespace Cslib.Crypto.Protocols.ConcreteMpcMaliciousTests

open Cslib.Crypto
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious
open scoped NNReal

/-- Constant two-party `Bool` `OptFunctionality` outputting `false` on every input profile. -/
private noncomputable def constFalseOptFunc :
    OptFunctionality (Fin 2) (fun _ => Bool) (fun _ => Bool) :=
  fun _ => PMF.pure (fun _ => false)

theorem malicious_unauthenticated_mac_broken :
    ∀ S : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool,
      ¬ Game.IndistinguishableWithin
          (maliciousRealGame (fun _ => unauthenticatedMacRealModel constFalseOptFunc) {0}
            (wireFlipAdversary (f := constFalseOptFunc)) (fun _ => false))
          (maliciousIdealGame .delivery constFalseOptFunc {0} (fun _ => Bool) S
            (fun _ => false))
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  fun S => not_unauthenticatedMac_indistinguishableWithin_lt constFalseOptFunc .delivery
    (fun _ => false) (fun _ => rfl) S (fun (_ : ℕ) (_ : Unit) _ => True) 0 () trivial
    (by norm_num)

theorem malicious_selectiveAbort_abort_and_unfair_broken :
    ¬ Game.SuccWithin
        (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (maliciousUnfairGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨not_selectiveAbort_abort_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num),
   not_selectiveAbort_unfair_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num)⟩

theorem malicious_falseBlame_broken :
    ¬ Game.SuccWithin
        (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_falseBlame_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num)

end Cslib.Crypto.Protocols.ConcreteMpcMaliciousTests
