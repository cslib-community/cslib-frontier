/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Protocols.PIR.SelectiveFailure.Concrete

/-!
# Concrete tests for PIR selective-failure immunity and `= 1` breaks
-/

namespace Cslib.Crypto.Protocols.ConcretePirSelectiveFailureTests

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open Cslib.Crypto
open Cslib.Crypto.Protocols.PIR
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-- Valid two-server `t = 1` Shamir parameters over `ZMod 5` (`points 0 ↦ 1`, `1 ↦ 2`). -/
private def zmod5ShamirParams : Shamir.Params (ZMod 5) (Fin 2) where
  threshold := 1
  threshold_lt_card := by decide
  point i := if i = 0 then 1 else 2
  point_injective := by decide
  point_nonzero := by decide

theorem pir_selectiveFailure_twoServer_immune_fin3 (x : Fin 3 → Bool) (s₀ : Bool)
    (malAns : (Fin 3 → Bool) → Bool) (i₀ i₁ : Fin 3) :
    Game.IndistinguishableWithin (Scheme.pirSelectiveFailureDistGame (twoServer (Fin 3)) x s₀
      malAns i₀) (Scheme.pirSelectiveFailureDistGame (twoServer (Fin 3)) x s₀ malAns i₁)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.SuccWithin (Scheme.pirSelectiveFailureGuessGame (twoServer (Fin 3)) x s₀ malAns i₀ i₁)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨Scheme.indistinguishableWithin_selectiveFailure_twoServer (Fin 3) x s₀ malAns i₀ i₁ _,
   Scheme.pirSelectiveFailureGuess_succWithin_twoServer (Fin 3) x s₀ malAns i₀ i₁ _⟩

theorem pir_selectiveFailure_rows_and_shamir_broken :
    ¬ Game.IndistinguishableWithin
        (Scheme.pirSelectiveFailureDistGame ((twoServer (Fin 2)).rows (Fin 2))
          (fun _ => false) false ((twoServer (Fin 2)).rowsFlipAttack (fun _ => false) false 0)
          (0, 0))
        (Scheme.pirSelectiveFailureDistGame ((twoServer (Fin 2)).rows (Fin 2))
          (fun _ => false) false ((twoServer (Fin 2)).rowsFlipAttack (fun _ => false) false 0)
          (1, 0))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (Scheme.pirSelectiveFailureDistGame (shamir (Fin 2) zmod5ShamirParams)
          (fun i => decide (i = 0)) 0
          ((shamir (Fin 2) zmod5ShamirParams).lagrangeShiftAttack zmod5ShamirParams
            (fun i => decide (i = 0)) 0 (2 : ZMod 5)) 0)
        (Scheme.pirSelectiveFailureDistGame (shamir (Fin 2) zmod5ShamirParams)
          (fun i => decide (i = 0)) 0
          ((shamir (Fin 2) zmod5ShamirParams).lagrangeShiftAttack zmod5ShamirParams
            (fun i => decide (i = 0)) 0 (2 : ZMod 5)) 1)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨Scheme.not_rows_selectiveFailure_indistinguishableWithin_lt isCorrect_twoServer
      (Scheme.hasXorReconstruct_twoServer (Fin 2)) (fun _ => false) false (by decide) 0 0
      (fun _ _ _ => True) 0 () trivial (by norm_num),
   Scheme.not_shamir_selectiveFailure_indistinguishableWithin_lt zmod5ShamirParams
      (fun i => decide (i = 0)) 0 (by decide) (by decide) (by decide)
      (fun _ _ _ => True) 0 () trivial (by norm_num)⟩

end Cslib.Crypto.Protocols.ConcretePirSelectiveFailureTests
