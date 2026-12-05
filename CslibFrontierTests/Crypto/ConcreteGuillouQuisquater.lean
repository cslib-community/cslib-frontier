/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.SigmaProtocol.GuillouQuisquater.Concrete
import Mathlib.Data.ZMod.Units

/-!
# Concrete instantiation checks for Guillou–Quisquater Sigma protocols

Non-vacuous finite-parameter instantiations on `(ZMod 5)ˣ` of soundness, guessing-prover
sharpness, non-coprime cheating, and zero-error HVZK in
`CslibFrontier/Crypto/Protocols/SigmaProtocol/GuillouQuisquater/Concrete.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteGuillouQuisquater

open Cslib.Crypto
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

private def gqBase : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

theorem gq_fin2_fiatShamir_sound :
    Game.SuccWithin (gqSoundGame (ZMod 5)ˣ 2 Bool.toNat gqBase)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine succWithin_fiatShamirIdSoundGame (G := (ZMod 5)ˣ) ?_
  rintro ⟨x, hx⟩
  have hno : ¬ ∃ z : ZMod 5, z ^ 2 = 2 := by decide
  exact hno ⟨(x : ZMod 5), by
    simpa only [gqBase, Units.val_pow_eq_pow_val] using congrArg Units.val hx⟩

theorem gq_guessProver_refutes_strict :
    ¬ Game.SuccWithin (gqSoundGame (ZMod 5)ˣ 2 Bool.toNat gqBase)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_succWithin_gqSoundGame_guess (ZMod 5)ˣ 2 Bool.toNat gqBase false
    (n := 1) (r := ()) trivial (by norm_num)

theorem gq_constIdx_refutes_one :
    ¬ Game.SuccWithin (gqSoundGame (ZMod 5)ˣ 2 (fun _ : Fin 2 => 0) gqBase)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_gqSoundGame_constIdx (ZMod 5)ˣ 2 (fun _ : Fin 2 => 0)
    (fun _ => rfl) gqBase (n := 1) (r := ()) trivial (by norm_num)

theorem gq_hvzk_zero_error :
    Game.IndistinguishableWithin
      (fun D n => gqHVZKGame (ZMod 5)ˣ 2 Bool.toNat gqBase (gqBase ^ 2) D false n)
      (fun D n => gqHVZKGame (ZMod 5)ˣ 2 Bool.toNat gqBase (gqBase ^ 2) D true n)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_gqHVZK (ZMod 5)ˣ 2 Bool.toNat rfl

end CslibFrontierTests.Crypto.ConcreteGuillouQuisquater
