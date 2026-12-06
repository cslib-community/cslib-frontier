/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.SchnorrEavesdrop.Concrete
public import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Concrete tests for SchnorrEavesdrop

Concrete `ZMod 7` finite instantiations covering `SchnorrEavesdrop/Concrete.lean` with zero `False`
or refutable premises:

* transcript HVZK (`2 * Q n / 2 ^ n = 1 / 2`) and eavesdropping-to-direct simulation/key-gen
  (`(2 * Q n + 1) / 2 ^ n = 5 / 8`) bounds at `Q = 2, n = 3`;
* ideal-sampling reused-nonce games (`α, r ← PMF.uniformOfFintype`) achieving exact `= 1` key
  recovery and eavesdropping impersonation with declared `2`-bit challenge words
  (`[false, false]`, `[true, false]`), admitted below-`1` `Game.SuccWithin` refutations, and the
  `1 - 2 ^ (-2) = 3 / 4` uniform-challenge lower bound.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSchnorrEavesdrop

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.PrimeOrderGroupFamily CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal

/-- Concrete Schnorr `ZMod 7` checks: transcript HVZK (`≤ 1 / 2`) and eavesdropping-to-direct
(`≤ 5 / 8`) advantages at `Q = 2, n = 3`, ideal-sampling `= 1` nonce-reuse key recovery and
eavesdropping impersonation with declared `2`-bit challenge words (`[false, false]`,
`[true, false]`), below-`1` `Game.SuccWithin` refutations, and uniform `2`-bit challenge nonce
reuse (`3 / 4 ≤ succProbability`). -/
private theorem schnorr_zmod7_concrete_and_nonce_reuse_test :
    let zmod7Desc : PrimeDesc := ⟨7, by decide⟩
    let zmod7Setup : ℕ → PMF PrimeDesc := fun _ => PMF.pure zmod7Desc
    let c₁ : ℕ → List Bool := fun _ => [false, false]
    let c₂ : ℕ → List Bool := fun _ => [true, false]
    (∀ D, Game.advantage
      (primeFields.schnorrTranscriptDistGame zmod7Setup (fun _ => 2) (fun _ => 2) false D 3)
      (primeFields.schnorrTranscriptDistGame zmod7Setup (fun _ => 2) (fun _ => 2) true D 3) ≤
        (1 / 2 : ℝ≥0)) ∧
    (∀ A, Game.advantage
      (primeFields.schnorrEavesdropProbGame zmod7Setup (fun _ => 2) (fun _ => 2) A 3)
      (primeFields.schnorrDirectGame zmod7Setup (fun _ => 2) (A.toDirect (fun _ => 2) (fun _ => 2))
        3) ≤ (5 / 8 : ℝ≥0)) ∧
    (Game.succProbability (primeFields.schnorrNonceReuseKeyGame zmod7Setup c₁ c₂
      (schnorrNonceReuseKeyRecover (F := primeFields)) 3) = 1) ∧
    (¬ Game.SuccWithin (primeFields.schnorrNonceReuseKeyGame zmod7Setup c₁ c₂)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (Game.succProbability (primeFields.schnorrNonceReuseEavesdropGame zmod7Setup c₁ c₂
      (fun _ => 2) (schnorrNonceReuseEavesdropAdversary (F := primeFields)) 3) = 1) ∧
    (¬ Game.SuccWithin (primeFields.schnorrNonceReuseEavesdropGame zmod7Setup c₁ c₂ (fun _ => 2))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    ((3 / 4 : ℝ≥0) ≤ Game.succProbability (primeFields.schnorrNonceReuseUniformEavesdropGame
      zmod7Setup (fun _ => 2) (schnorrNonceReuseEavesdropAdversary (F := primeFields)) 3)) := by
  dsimp only
  have hne : ∀ d ∈ (PMF.pure (⟨7, by decide⟩ : PrimeDesc)).support,
      (Turing.MultiTapeTM.ofBits ([false, false] : List Bool) : ZMod (primeFields.order d)) ≠
        Turing.MultiTapeTM.ofBits [true, false] := by
    intro d hd
    simp only [PMF.mem_support_pure_iff] at hd
    subst hd
    decide
  have hkq : ∀ d ∈ (PMF.pure (⟨7, by decide⟩ : PrimeDesc)).support,
      2 ^ 2 ≤ primeFields.order d := by
    intro d hd
    simp only [PMF.mem_support_pure_iff] at hd
    subst hd
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D
    have h := schnorrTranscriptDist_indistinguishableWithin (F := primeFields)
      (fun _ => PMF.pure ⟨7, by decide⟩) (fun _ => 2) (fun _ => 2)
      (fun _ (_ : Unit) _ => True) 3 () D trivial
    norm_num at h
    exact h
  · intro A
    have h := schnorrEavesdrop_direct_indistinguishableWithin (F := primeFields)
      (fun _ => PMF.pure ⟨7, by decide⟩) (fun _ => 2) (fun _ => 2)
      (fun _ (_ : Unit) _ => True) 3 () A trivial
    norm_num at h
    exact h
  · exact succProbability_schnorrNonceReuseKeyGame_eq_one (F := primeFields)
      (fun _ => PMF.pure ⟨7, by decide⟩)
      (c₁ := fun _ => [false, false]) (c₂ := fun _ => [true, false]) hne
  · exact not_schnorrNonceReuseKeyGame_succWithin (F := primeFields)
      (fun _ => PMF.pure ⟨7, by decide⟩) (fun _ => [false, false]) (fun _ => [true, false])
      (n := 3) (r := ()) hne trivial (by norm_num)
  · exact succProbability_schnorrNonceReuseEavesdropGame_eq_one (F := primeFields)
      (fun _ => PMF.pure ⟨7, by decide⟩)
      (c₁ := fun _ => [false, false]) (c₂ := fun _ => [true, false]) (fun _ => 2) hne
  · exact not_schnorrNonceReuseEavesdropGame_succWithin (F := primeFields)
      (fun _ => PMF.pure ⟨7, by decide⟩) (fun _ => [false, false]) (fun _ => [true, false])
      (fun _ => 2) (n := 3) (r := ()) hne trivial (by norm_num)
  · rw [show (3 / 4 : ℝ≥0) = 1 - 1 / 2 ^ 2 by
      rw [← NNReal.coe_inj, NNReal.coe_sub (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))]
      push_cast
      norm_num]
    exact one_sub_le_succProbability_schnorrNonceReuseUniformEavesdropGame (F := primeFields)
      (fun _ => PMF.pure ⟨7, by decide⟩) (fun _ => 2) hkq

end CslibFrontierTests.Crypto.ConcreteSchnorrEavesdrop
