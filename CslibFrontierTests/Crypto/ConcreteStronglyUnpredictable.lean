/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Encryption.StronglyUnpredictable.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontierTests.Crypto.StronglyUnpredictable

/-!
# Concrete tests for StronglyUnpredictable

Private tests (0 exported user declarations) exercising:
* finite `Game.SuccWithin` and `Game.IndistinguishableWithin` bounds via the generic API
  (`Game.indistinguishableWithin_pure_false_iff`, `Game.SuccWithin.indistinguishable_pure_false`);
* the concrete-to-asymptotic schedule bridge `stronglyUnpredictable_of_ciphertextHit_succWithin` on
  the shared growing-ciphertext fixture `uniformBitStringEncrypt` with negligible `1 / 2 ^ (n + 1)`;
* non-collision of `none` error outputs on the shared rejecting-key fixture
  `rejectEmptyKeyEncrypt`;
* exact `= 1` attacks on a non-pure sampler drawing and discarding randomness
  (`noisyConstTrueEncrypt`), and asymptotic refutation via
  `not_stronglyUnpredictable_of_frequently_pointMass` on an even-parameter point-mass encryption
  family (`evenDetEncrypt`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteStronglyUnpredictable

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability
open CslibFrontierTests.Crypto.StronglyUnpredictable
open scoped NNReal

/-- Uniform single-bit fallible encryption scheme for finite-parameter concrete bounds. -/
private noncomputable def uniformBitOptEncrypt :
    ∀ _ : ℕ, Unit → Unit → ProbComp (Option Bool) :=
  fun _ _ _ => some <$> ProbComp.uniform Bool

/-- Non-pure sampler drawing a fair bit and discarding it to return `some true`. -/
private noncomputable def noisyConstTrueEncrypt :
    ∀ _ : ℕ, Unit → Unit → ProbComp (Option Bool) :=
  fun _ _ _ => do
    let _ ← ProbComp.uniform Bool
    return some true

/-- Encryption that returns a point mass at even parameters and a fresh random bit at odd
parameters, witnessing `not_stronglyUnpredictable_of_frequently_pointMass`. -/
private noncomputable def evenDetEncrypt :
    ℕ → Unit → Unit → ProbComp (Option Bool) :=
  fun n _ _ => if n % 2 = 0 then noisyConstTrueEncrypt n () () else uniformBitOptEncrypt n () ()

private theorem eval_noisyConstTrueEncrypt (n : ℕ) :
    ProbComp.eval (noisyConstTrueEncrypt n () ()) = PMF.pure (some true) := by
  rw [noisyConstTrueEncrypt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

private theorem hitBound_uniformBitOptEncrypt (n : ℕ) :
    CiphertextHitBound (uniformBitOptEncrypt n) (1 / 2 : ℝ≥0) := by
  intro _ _ c
  have h : ProbComp.eval (uniformBitOptEncrypt n () ()) (some c) = ((2 : ℕ) : ENNReal)⁻¹ := by
    rw [uniformBitOptEncrypt, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply]
    have hcard : (Fintype.card Bool : ENNReal) = 2 := by simp
    simp only [PMF.uniformOfFintype_apply, hcard]
    simp
  rw [h, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  norm_num

private theorem uniformBitOptEncrypt_concrete_bounds :
    Game.SuccWithin (ciphertextHitGame uniformBitOptEncrypt)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.SuccWithin (ciphertextCollisionGame uniformBitOptEncrypt)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.IndistinguishableWithin (ciphertextCollisionGame uniformBitOptEncrypt)
        (fun _ _ => PMF.pure false) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨by simpa [show min (1 : ℝ≥0) (1 / 2) = 1 / 2 by norm_num] using
      ciphertextHit_succWithin_of_bound _ hitBound_uniformBitOptEncrypt,
   by simpa [show min (1 : ℝ≥0) (1 / 2) = 1 / 2 by norm_num] using
      ciphertextCollision_succWithin_of_bound _ hitBound_uniformBitOptEncrypt,
   (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
     (by simpa [show min (1 : ℝ≥0) (1 / 2) = 1 / 2 by norm_num] using
       ciphertextCollision_succWithin_of_bound _ hitBound_uniformBitOptEncrypt)⟩

private theorem uniformBitStringEncrypt_schedule_bridge :
    StronglyUnpredictable uniformBitStringEncrypt ∧
      Game.Indistinguishable (ciphertextCollisionGame uniformBitStringEncrypt)
        (fun _ _ => PMF.pure false) (fun _ => True) := by
  classical
  have hhit : Game.SuccWithin (ciphertextHitGame uniformBitStringEncrypt)
      (fun _ (_ : Unit) _ => True) (fun n _ => min 1 (1 / 2 ^ (n + 1))) :=
    ciphertextHit_succWithin_of_bound _ ciphertextHitBound_uniformBitStringEncrypt
  have hcol : Game.SuccWithin (ciphertextCollisionGame uniformBitStringEncrypt)
      (fun _ (_ : Unit) _ => True) (fun n _ => min 1 (1 / 2 ^ (n + 1))) :=
    ciphertextCollision_succWithin_of_bound _ ciphertextHitBound_uniformBitStringEncrypt
  have hneg : Negligible (fun n => min (1 : ℝ≥0) (1 / 2 ^ (n + 1))) :=
    negligible_of_le (negligible_one_div_two_pow.shift 1) (fun _ => min_le_right _ _)
  exact ⟨stronglyUnpredictable_of_ciphertextHit_succWithin hhit
      ⟨fun _ => (), hneg,
        fun n pk m c => ⟨fun k => if h : k = n then h.symm ▸ pure (pk, m, c)
          else pure (Classical.arbitrary _), trivial, by simp⟩⟩,
    hcol.indistinguishable_pure_false (fun _ => True)
      (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩) (fun _ _ => hneg)⟩

private theorem rejectEmptyKeyEncrypt_none_no_collision (m₁ m₂ : ℕ → List Bool) :
    (∀ n, Game.succProbability (ciphertextCollisionGame rejectEmptyKeyEncrypt
        (fun k => pure (([], m₁ k), ([], m₂ k))) n) = 0) ∧
      Game.SuccWithin (ciphertextCollisionGame rejectEmptyKeyEncrypt)
        (fun _ (_ : Unit) _ => True) (fun n _ => min 1 (1 / 2 ^ n)) ∧
      Game.Indistinguishable (ciphertextCollisionGame rejectEmptyKeyEncrypt)
        (fun _ _ => PMF.pure false) (fun _ => True) := by
  have hcol : Game.SuccWithin (ciphertextCollisionGame rejectEmptyKeyEncrypt)
      (fun _ (_ : Unit) _ => True) (fun n _ => min 1 (1 / 2 ^ n)) :=
    ciphertextCollision_succWithin_of_bound _ ciphertextHitBound_rejectEmptyKeyEncrypt
  refine ⟨fun n => ?_, hcol, stronglyUnpredictable_indistinguishable_collision
    stronglyUnpredictable_rejectEmptyKeyEncrypt (fun _ => True)⟩
  unfold ciphertextCollisionGame Game.succProbability
  simp [rejectEmptyKeyEncrypt_empty, ProbComp.eval_pure]

private theorem noisyAndEvenPointMass_breaks :
    Game.succProbability
        (ciphertextHitGame noisyConstTrueEncrypt (deterministicHitAttack (fun _ => ())
          (fun _ => ()) (fun _ => true)) 0) = 1 ∧
      Game.succProbability
        (ciphertextCollisionGame noisyConstTrueEncrypt
          (deterministicCollisionAttack (fun _ => ()) (fun _ => ())) 0) = 1 ∧
      ¬ Game.SuccWithin (ciphertextHitGame noisyConstTrueEncrypt)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (ciphertextCollisionGame noisyConstTrueEncrypt)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ StronglyUnpredictable evenDetEncrypt :=
  ⟨succProbability_deterministicHitAttack (encrypt := noisyConstTrueEncrypt)
      (fun _ => ()) (fun _ => ()) (fun _ => true) (eval_noisyConstTrueEncrypt 0),
   succProbability_deterministicCollisionAttack (encrypt := noisyConstTrueEncrypt)
      (fun _ => ()) (fun _ => ()) (eval_noisyConstTrueEncrypt 0),
   not_ciphertextHit_succWithin_of_deterministic (encrypt := noisyConstTrueEncrypt)
      (fun _ => ()) (fun _ => ()) (fun _ => true)
      ⟨0, (), eval_noisyConstTrueEncrypt 0, trivial, by norm_num⟩,
   not_ciphertextCollision_succWithin_of_deterministic (encrypt := noisyConstTrueEncrypt)
      (fun _ => ()) (fun _ => ())
      ⟨0, (), true, eval_noisyConstTrueEncrypt 0, trivial, by norm_num⟩,
   not_stronglyUnpredictable_of_frequently_pointMass (encrypt := evenDetEncrypt)
      (Filter.frequently_atTop.mpr fun N =>
        ⟨2 * N, Nat.le_mul_of_pos_left N (by decide), (), (), true, by
          simp [evenDetEncrypt, eval_noisyConstTrueEncrypt]⟩)⟩

end CslibFrontierTests.Crypto.ConcreteStronglyUnpredictable
