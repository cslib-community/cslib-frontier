/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Encryption.StronglyUnpredictable.Concrete

/-!
# Concrete tests for StronglyUnpredictable

Finite-parameter instantiations checking `CiphertextHitBound`, `Game.SuccWithin` and
`Game.IndistinguishableWithin` bounds (`uniformBitOptEncrypt`), exact `= 1` deterministic target-hit
and collision attacks (`constSomeTrueEncrypt`), and asymptotic `StronglyUnpredictable` recovery in
`CslibFrontier.Crypto.Computational.Encryption.StronglyUnpredictable.Concrete` without `False` or
refutable premises.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteStronglyUnpredictable

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability
open scoped NNReal

/-- Uniform single-bit fallible encryption scheme for `StronglyUnpredictable` tests. -/
@[expose] noncomputable def uniformBitOptEncrypt :
    ∀ _ : ℕ, Unit → Unit → ProbComp (Option Bool) :=
  fun _ _ _ => some <$> ProbComp.uniform Bool

/-- Constant `some true` encryption scheme witnessing deterministic-ciphertext attacks. -/
@[expose] def constSomeTrueEncrypt : ∀ _ : ℕ, Unit → Unit → ProbComp (Option Bool) :=
  fun _ _ _ => pure (some true)

theorem hitBound_uniformBitOptEncrypt (n : ℕ) :
    CiphertextHitBound (uniformBitOptEncrypt n) (1 / 2 : ℝ≥0) := by
  intro _ _ c
  have h : ProbComp.eval (uniformBitOptEncrypt n () ()) (some c) = ((2 : ℕ) : ENNReal)⁻¹ := by
    rw [uniformBitOptEncrypt, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply]
    have hcard : (Fintype.card Bool : ENNReal) = 2 := by simp
    simp only [PMF.uniformOfFintype_apply, hcard]
    simp
  rw [h, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  norm_num

theorem uniformBitOptEncrypt_concrete_bounds :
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
   by simpa [show min (1 : ℝ≥0) (1 / 2) = 1 / 2 by norm_num] using
      ciphertextCollision_indistinguishableWithin_of_bound _ hitBound_uniformBitOptEncrypt⟩

theorem constSomeTrueEncrypt_exact_breaks :
    Game.succProbability
        (ciphertextHitGame constSomeTrueEncrypt (deterministicHitAttack (fun _ => ())
          (fun _ => ()) (fun _ => true)) 0) = 1 ∧
      Game.succProbability
        (ciphertextCollisionGame constSomeTrueEncrypt
          (deterministicCollisionAttack (fun _ => ()) (fun _ => ())) 0) = 1 ∧
      ¬ Game.SuccWithin (ciphertextHitGame constSomeTrueEncrypt)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (ciphertextCollisionGame constSomeTrueEncrypt)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ StronglyUnpredictable constSomeTrueEncrypt :=
  ⟨succProbability_deterministicHitAttack (encrypt := constSomeTrueEncrypt)
      (fun _ => ()) (fun _ => ()) (fun _ => true) (n := 0) rfl,
   succProbability_deterministicCollisionAttack (encrypt := constSomeTrueEncrypt)
      (fun _ => ()) (fun _ => ()) (n := 0) (c₀ := true) rfl,
   not_ciphertextHit_succWithin_of_deterministic (encrypt := constSomeTrueEncrypt)
      (fun _ => ()) (fun _ => ()) (fun _ => true) ⟨0, (), rfl, trivial, by norm_num⟩,
   not_ciphertextCollision_succWithin_of_deterministic (encrypt := constSomeTrueEncrypt)
      (fun _ => ()) (fun _ => ()) ⟨0, (), true, rfl, trivial, by norm_num⟩,
   not_stronglyUnpredictable_of_deterministic (encrypt := constSomeTrueEncrypt)
      (fun _ => ()) (fun _ => ()) (fun _ => true) (fun _ => rfl)⟩

theorem stronglyUnpredictable_bridge_from_hitBound {PK Msg C : ℕ → Type}
    [∀ n, Nonempty (PK n)] [∀ n, Nonempty (Msg n)] [∀ n, Nonempty (C n)]
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {ε : ℕ → ℝ≥0} (hbound : ∀ n, CiphertextHitBound (encrypt n) (ε n))
    (hneg : Negligible ε) : StronglyUnpredictable encrypt := by
  classical
  refine stronglyUnpredictable_of_ciphertextHit_succWithin
    (ciphertextHit_succWithin_of_bound (fun _ (_ : Unit) _ => True) hbound)
    ⟨fun _ => (), negligible_of_le hneg (fun _ => min_le_right _ _),
      fun n pk m c => ⟨fun k => if h : k = n then h.symm ▸ pure (pk, m, c)
        else pure (Classical.arbitrary (PK k × Msg k × C k)), trivial, by simp⟩⟩

end CslibFrontierTests.Crypto.ConcreteStronglyUnpredictable
