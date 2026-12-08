/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.SigmaProtocol.GuillouQuisquater.Concrete
import Mathlib.Data.ZMod.Units

/-!
# Concrete instantiation checks for Guillou–Quisquater Sigma protocols

Non-vacuous finite-parameter instantiations on `(ZMod 5)ˣ` and `(ZMod 5)ˣ × (ZMod 5)ˣ` of
soundness (including two-bit Feige–Fiat–Shamir), guessing-prover sharpness, collapsed-challenge
cheating, and zero-error HVZK in
`CslibFrontier/Crypto/Protocols/SigmaProtocol/GuillouQuisquater/Concrete.lean`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteGuillouQuisquater

open Cslib.Crypto
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

private def gqBase : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

private theorem gq_fin2_fiatShamir_sound :
    Game.SuccWithin ((fiatShamirId (ZMod 5)ˣ).soundGame gqBase)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine succWithin_fiatShamirIdSoundGame (G := (ZMod 5)ˣ) ?_
  rintro ⟨x, hx⟩
  have hno : ¬ ∃ z : ZMod 5, z ^ 2 = 2 := by decide
  exact hno ⟨(x : ZMod 5), by
    simpa only [gqBase, Units.val_pow_eq_pow_val] using congrArg Units.val hx⟩

private theorem gq_guessProver_refutes_strict :
    ¬ Game.SuccWithin ((guillouQuisquater (ZMod 5)ˣ 2 Bool.toNat).soundGame gqBase)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro hbound
  have h := (inv_card_le_succProbability_gqGuessProver (ZMod 5)ˣ 2 Bool.toNat gqBase false 1).trans
    (hbound 1 () _ trivial)
  exact (not_le_of_gt (show (1 / 4 : ℝ≥0) < (Fintype.card Bool : ℝ≥0)⁻¹ by norm_num)) h

private theorem gq_constIdx_refutes_one :
    ¬ Game.SuccWithin ((guillouQuisquater (ZMod 5)ˣ 2 (fun _ : Fin 2 => 0)).soundGame gqBase)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro hbound
  have h := hbound 1 () (gqZeroExpCheatingProver (ZMod 5)ˣ 2 (fun _ : Fin 2 => 0)) trivial
  rw [succProbability_gqZeroExpCheatingProver_eq_one _ _ _ (fun _ => rfl)] at h
  exact (not_le_of_gt (show (1 / 2 : ℝ≥0) < 1 by norm_num)) h

private theorem gq_hvzk_zero_error :
    Game.IndistinguishableWithin
      (fun D n => gqHVZKGame (ZMod 5)ˣ 2 Bool.toNat gqBase (gqBase ^ 2) D false n)
      (fun D n => gqHVZKGame (ZMod 5)ˣ 2 Bool.toNat gqBase (gqBase ^ 2) D true n)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_gqHVZK (ZMod 5)ˣ 2 Bool.toNat rfl

private def ffsBasePair : Fin 2 → (ZMod 5)ˣ × (ZMod 5)ˣ := ![(gqBase, 1), (1, gqBase)]

private theorem ffs_fin2_sound :
    Game.SuccWithin ((feigeFiatShamir ((ZMod 5)ˣ × (ZMod 5)ˣ) 2).soundGame ffsBasePair)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have h :
      Game.SuccWithin ((feigeFiatShamir ((ZMod 5)ˣ × (ZMod 5)ˣ) 2).soundGame ffsBasePair)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 2) := by
    refine succWithin_ffsSoundGame (G := (ZMod 5)ˣ × (ZMod 5)ˣ) (k := 2) ?_
    rintro ⟨⟨S, z⟩, hne, hsq⟩
    have hno : ¬ ∃ (S : Finset (Fin 2)) (z : (ZMod 5)ˣ × (ZMod 5)ˣ),
        S ≠ ∅ ∧ z ^ 2 = ∏ i ∈ S, ffsBasePair i := by decide
    exact hno ⟨S, z, hne.ne_empty, hsq⟩
  simpa only [show (2 : ℝ≥0)⁻¹ ^ 2 = (1 / 4 : ℝ≥0) by norm_num] using h

end CslibFrontierTests.Crypto.ConcreteGuillouQuisquater
