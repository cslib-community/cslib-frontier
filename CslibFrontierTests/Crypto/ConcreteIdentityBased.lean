/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Encryption.IdentityBased.Concrete

/-!
# Concrete tests for IdentityBased.Concrete

Private finite-parameter and `n`-dependent witnesses exercising
`CslibFrontier.Crypto.Computational.Encryption.IdentityBased.Concrete`:
`IBE.decryptionErrorGame` (both `IBE.Correct` `0`-error and `¬ IBE.Correct` converse with an
`mpk`-aware selector), pointwise `IsQueryBounded` preservation (`toPrivate`, `toAdaptive`) for
input-length-dependent budgets, and `n`-dependent certified PPT / query-bounded attacks
(`plaintextRevealSelectiveAdv`, `idRevealPrivateAdv` on an `IBE.Correct` one-message scheme, and
`keyQuerySemanticAdv` on an `IBE.Correct` alias-key scheme). All declarations are `private` (`0`
exported user declarations).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteIdentityBased

open Filter Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

private def allValid {Msg : Type} (_ : ℕ) (_ : List Bool) (_ _ : List Bool × Msg) : Bool := true

/-- Test-only `IBE.Correct` scheme exposing `m` directly in `[m]`. -/
private def cleartextFixture : WordIBE Bool := fun _ =>
  { setup := pure ([], [])
    keyGen := fun _ id => pure id
    encrypt := fun _ _ m => pure [m]
    decrypt := fun _ ct => ct.head? }

private theorem cleartextFixture_correct (n : ℕ) : (cleartextFixture n).Correct := by
  intro keys _ id m sk _ ct hct
  simp only [cleartextFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct; rfl

/-- Test-only intentionally broken scheme (`decrypt := none`) witnessing the `¬ Correct` converse of
`IBE.correct_iff_forall_succProbability_decryptionErrorGame_zero`. -/
private def brokenDecryptFixture : IBE (List Bool) (List Bool) (List Bool) (List Bool) Bool
    (List Bool) where
  setup := pure ([true], [])
  keyGen := fun _ _ => pure []
  encrypt := fun _ _ m => pure [m]
  decrypt := fun _ _ => none

/-- Test-only `IBE.Correct` one-message scheme whose ciphertext reveals `id` (semantically secure
yet non-private). -/
private def revealIdCorrectFixture : WordIBE Unit := fun _ =>
  { setup := pure ([], [])
    keyGen := fun _ _ => pure []
    encrypt := fun _ id _ => pure id
    decrypt := fun _ _ => some () }

private theorem revealIdCorrectFixture_correct (n : ℕ) : (revealIdCorrectFixture n).Correct := by
  intro keys _ id m sk _ ct _
  cases m
  rfl

/-- Test-only `IBE.Correct` scheme whose `keyGen` ignores the queried identity and returns an
`(n + 1)`-bit pad, illustrating both the log guard (`0` advantage on self-query) and alias-key
recovery (`1` advantage on distinct `aliasId ≠ targetId`). -/
private def aliasPadFixture : WordIBE Bool := fun n =>
  { setup := pure (List.replicate (n + 1) true, List.replicate (n + 1) true)
    keyGen := fun msk _ => pure msk
    encrypt := fun mpk _ m => pure [xor (mpk.headD false) m]
    decrypt := fun sk ct => some (xor (sk.headD false) (ct.headD false)) }

private theorem aliasPadFixture_correct (n : ℕ) : (aliasPadFixture n).Correct := by
  intro keys hkeys id m sk hsk ct hct
  simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
  subst hkeys hsk hct
  cases m <;> rfl

/-- Exercises `IBE.decryptionErrorGame` on both `IBE.Correct` families (`0`-error `SuccWithin`) and
an intentionally broken scheme (`¬ Correct` converse with an `mpk`-aware selector). -/
private theorem ibe_decryptionError_correct_and_converse :
    Game.SuccWithin
        (fun (A : ℕ → List Bool → ProbComp (List Bool × Bool)) n =>
          (cleartextFixture n).decryptionErrorGame (A n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (A : ℕ → List Bool → ProbComp (List Bool × Bool)) n =>
          (aliasPadFixture n).decryptionErrorGame (A n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ¬ brokenDecryptFixture.Correct ∧
      Game.succProbability
        (brokenDecryptFixture.decryptionErrorGame (fun mpk => pure (mpk, true))) = 1 := by
  have h1 : Game.succProbability
      (brokenDecryptFixture.decryptionErrorGame (fun mpk => pure (mpk, true))) = 1 := by
    have heq : brokenDecryptFixture.decryptionErrorGame (fun mpk => pure (mpk, true)) =
        PMF.pure true := by
      simp [IBE.decryptionErrorGame, brokenDecryptFixture]
    rw [heq]
    simp [Game.succProbability]
  refine ⟨IBE.succWithin_decryptionErrorGame_of_correct cleartextFixture_correct _,
    IBE.succWithin_decryptionErrorGame_of_correct aliasPadFixture_correct _,
    fun hcorr => ?_, h1⟩
  have h0 := (IBE.correct_iff_forall_succProbability_decryptionErrorGame_zero _).mp hcorr
    (fun mpk => pure (mpk, true))
  rw [h1] at h0
  exact one_ne_zero h0

/-- Exercises `n`-dependent selective plaintext-reveal attack (`targetId n := [true]`, `m₀ = false`,
`m₁ = true`), module unfolding of `@[expose] plaintextRevealSelectiveAdv`, `IsQueryBounded`,
`IsPPT`, exact `= 1` advantage, and `¬ IBESelectiveOn` / `¬ IBESemanticOn`. -/
private theorem cleartextFixture_breaks_selective_and_semantic :
    let adv := plaintextRevealSelectiveAdv (fun _ => [true]) (fun _ => false) (fun _ => true)
      (fun _ _ ct => ct.headD false)
    (adv.choose 2 [] []).IsQueryBounded 0 ∧
      (adv.toAdaptive.toPrivate.choose 2 []).IsQueryBounded 0 ∧
      adv.IsPPT encBool ∧
      adv.target 2 = pure ([true], []) ∧
      Game.advantage
        (ProbComp.eval
          (privateIBEGameOn allValid cleartextFixture adv.toAdaptive.toPrivate false 2))
        (ProbComp.eval
          (privateIBEGameOn allValid cleartextFixture adv.toAdaptive.toPrivate true 2)) = 1 ∧
      ¬ IBESelectiveOn allValid encBool cleartextFixture ∧
      ¬ IBESemanticOn allValid encBool cleartextFixture := by
  intro adv
  have hsel : ¬ IBESelectiveOn allValid encBool cleartextFixture := by
    refine not_ibeSelectiveOn_plaintextReveal (targetId := fun _ => [true])
      (m₀ := fun _ => false) (m₁ := fun _ => true) (pred := fun _ _ ct => ct.headD false)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    refine Filter.Frequently.of_forall fun n => ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro _ _ ct hct
      simp only [cleartextFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
    · intro _ _ ct hct
      simp only [cleartextFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
  refine ⟨(isQueryBounded_plaintextRevealSelectiveAdv _ _ _ _ 2 [] [] [] []).1,
    adv.toAdaptive.isQueryBounded_toPrivate_choose
      (adv.isQueryBounded_toAdaptive_choose fun ts =>
        (isQueryBounded_plaintextRevealSelectiveAdv _ _ _ _ 2 ts [] [] []).1),
    isPPT_plaintextRevealSelectiveAdv encBool (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop), rfl, ?_, hsel, fun hsem => hsel hsem.ibeSelectiveOn⟩
  refine advantage_plaintextRevealSelectiveAdv allValid cleartextFixture _ _ _ _ 2
    (fun _ _ => rfl) ?_ ?_
  · intro _ _ ct hct
    simp only [cleartextFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct; rfl
  · intro _ _ ct hct
    simp only [cleartextFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct; rfl

/-- Exercises `idRevealPrivateAdv` on the `IBE.Correct` one-message scheme `revealIdCorrectFixture`:
semantically secure with `0` advantage, yet `idRevealPrivateAdv` breaks `IBEPrivateOn` with exact
advantage `1` and `0` queries. -/
private theorem revealIdCorrectFixture_separates_semantic_from_private :
    let adv := idRevealPrivateAdv (fun _ => [false]) (fun _ => [true]) (fun _ => ()) (fun _ => ())
      (fun _ _ ct => ct.headD false)
    IBESemanticOn allValid encUnit revealIdCorrectFixture ∧
      (adv.choose 3 []).IsQueryBounded 0 ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid revealIdCorrectFixture adv false 3))
        (ProbComp.eval (privateIBEGameOn allValid revealIdCorrectFixture adv true 3)) = 1 ∧
      ¬ IBEPrivateOn allValid encUnit revealIdCorrectFixture := by
  intro adv
  have hsem : IBESemanticOn allValid encUnit revealIdCorrectFixture := by
    intro A _
    have h (n : ℕ) : ProbComp.eval (privateIBEGameOn allValid revealIdCorrectFixture A.toPrivate
        false n) =
        ProbComp.eval (privateIBEGameOn allValid revealIdCorrectFixture A.toPrivate true n) := by
      simp [privateIBEGameOn, revealIdCorrectFixture, IBEAdversaryOf.toPrivate]
    simp only [h, Game.advantage_self]
    exact negligible_zero
  refine ⟨hsem, (isQueryBounded_idRevealPrivateAdv _ _ _ _ _ 3 [] [] []).1, ?_, ?_⟩
  · refine advantage_idRevealPrivateAdv allValid revealIdCorrectFixture _ _ _ _ _ 3
      (fun _ _ => rfl) ?_ ?_
    · intro _ _ ct hct
      simp only [revealIdCorrectFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
    · intro _ _ ct hct
      simp only [revealIdCorrectFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
  · refine not_ibePrivateOn_idReveal (id₀ := fun _ => [false]) (id₁ := fun _ => [true])
      (m₀ := fun _ => ()) (m₁ := fun _ => ()) (pred := fun _ _ ct => ct.headD false)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    refine Filter.Frequently.of_forall fun n => ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro _ _ ct hct
      simp only [revealIdCorrectFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
    · intro _ _ ct hct
      simp only [revealIdCorrectFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl

/-- Exercises `keyQuerySemanticAdv` with `n`-dependent `keyLen n := n + 1` on `IBE.Correct`
`aliasPadFixture`: `(1, 0)` queries (preserved by `toPrivate`), `IsPPT`, exact `0` advantage on
self-query (`queryId = targetId`), exact `1` advantage on distinct alias query, and
`¬ IBESemanticOn`. -/
private theorem aliasPadFixture_selfQuery_zero_and_aliasQuery_breaks :
    let selfAdv := keyQuerySemanticAdv (fun _ => [false]) (fun _ => [false]) (fun _ => false)
      (fun _ => true) (fun n => n + 1) (fun _ sk ct => xor (sk.headD false) (ct.headD false))
    let aliasAdv := keyQuerySemanticAdv (fun _ => [false]) (fun _ => [true]) (fun _ => false)
      (fun _ => true) (fun n => n + 1) (fun _ sk ct => xor (sk.headD false) (ct.headD false))
    (aliasAdv.toPrivate.choose 2 []).IsQueryBounded 1 ∧
      aliasAdv.IsPPT encBool ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture selfAdv.toPrivate false 2))
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture selfAdv.toPrivate true 2)) = 0 ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate false 2))
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate true 2)) = 1 ∧
      ¬ IBESemanticOn allValid encBool aliasPadFixture := by
  intro selfAdv aliasAdv
  refine ⟨aliasAdv.isQueryBounded_toPrivate_choose
      (isQueryBounded_keyQuerySemanticAdv _ _ _ _ _ _ 2 [] [] []).1,
    isPPT_keyQuerySemanticAdv encBool (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop),
    advantage_privateIBEGameOn_challengeKeyQuery_zero allValid aliasPadFixture _ _ _ _ _ _ 2 rfl,
    ?_, ?_⟩
  · refine advantage_privateIBEGameOn_aliasKeyQuery_eq_one allValid aliasPadFixture _ _ _ _ _ _ 2
      (by decide) (fun _ _ => rfl) ?_ ?_
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; rfl
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; rfl
  · refine not_ibeSemanticOn_aliasKey (targetId := fun _ => [false]) (queryId := fun _ => [true])
      (m₀ := fun _ => false) (m₁ := fun _ => true) (keyLen := fun n => n + 1)
      (pred := fun _ sk ct => xor (sk.headD false) (ct.headD false))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    refine Filter.Frequently.of_forall fun n => ⟨by decide, fun _ _ => rfl, ?_, ?_⟩
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; rfl
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; rfl

end CslibFrontierTests.Crypto.ConcreteIdentityBased
