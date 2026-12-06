/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Encryption.IdentityBased.Concrete
import CslibFrontierTests.Crypto.IdentityBased

/-!
# Concrete tests for IdentityBased.Concrete

Private finite-parameter and `n`-dependent witnesses exercising the new API from
`CslibFrontier.Crypto.Computational.Encryption.IdentityBased.Concrete` without duplicating
`IdentityBased.lean`'s `cleartext` or `revealId` fixtures:
* `IBE.decryptionErrorGame` (`IBE.Correct` `0`-error `Game.SuccWithin` on `IdentityBased.cleartext`
  and `aliasPadFixture`, plus the `¬ IBE.Correct` converse with an `mpk`-aware selector);
* pointwise `IsQueryBounded` preservation through `toAdaptive` and `toPrivate` on
  `IdentityBased.copyBit` and `aliasAdv`;
* `keyQuerySemanticAdv` with `n`-dependent `keyLen n := n + 1` on `aliasPadFixture` (where `mpk`
  and `msk` differ and `aliasPadPred` consumes the `(n + 1)`-bit prefix length at distinct `n`),
  separately verifying `privateIBEGameOn`'s key-oracle log guard on a challenge-identity self-query
  (Boneh–Shoup Attack Games 15.5–15.7 forbid querying the challenge identity before and after the
  encryption query).

All declarations are `private` (`0` exported user declarations).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteIdentityBased

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability
open Turing.MultiTapeTM

private def allValid {Msg : Type} (_ : ℕ) (_ : List Bool) (_ _ : List Bool × Msg) : Bool := true

/-- Test-only intentionally broken scheme (`decrypt := none`) witnessing the `¬ Correct` converse of
`IBE.correct_iff_forall_succProbability_decryptionErrorGame_zero`. -/
private def brokenDecryptFixture : IBE (List Bool) (List Bool) (List Bool) (List Bool) Bool
    (List Bool) where
  setup := pure ([true], [])
  keyGen := fun _ _ => pure []
  encrypt := fun _ _ m => pure [m]
  decrypt := fun _ _ => none

/-- Test-only `IBE.Correct` scheme with distinct `mpk = [false]` and `(n + 1)`-bit
`msk = List.replicate (n + 1) true`: `keyGen` emits `msk`, `encrypt` masks with `true`, and
`decrypt` checks both the key length `n + 1` and leading bit. -/
private def aliasPadFixture : WordIBE Bool := fun n =>
  { setup := pure ([false], List.replicate (n + 1) true)
    keyGen := fun msk _ => pure msk
    encrypt := fun _ _ m => pure [xor true m]
    decrypt := fun sk ct =>
      if sk.length = n + 1 then some (xor (sk.headD false) (ct.headD false)) else none }

private theorem aliasPadFixture_correct (n : ℕ) : (aliasPadFixture n).Correct := by
  intro keys hkeys id m sk hsk ct hct
  simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
  subst hkeys hsk hct
  cases m <;> simp [aliasPadFixture, List.replicate_succ]

/-- Exercises `IBE.decryptionErrorGame` on `IdentityBased.cleartext` and `aliasPadFixture`
(`0`-error `SuccWithin`) together with `brokenDecryptFixture` (`¬ Correct` converse with an
`mpk`-aware selector). -/
private theorem ibe_decryptionError_correct_and_converse :
    Game.SuccWithin
        (fun (A : ℕ → List Bool → ProbComp (List Bool × Bool)) n =>
          (CslibFrontierTests.Crypto.IdentityBased.cleartext n).decryptionErrorGame (A n))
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
  refine ⟨IBE.succWithin_decryptionErrorGame_of_correct
      CslibFrontierTests.Crypto.IdentityBased.cleartext_correct _,
    IBE.succWithin_decryptionErrorGame_of_correct aliasPadFixture_correct _,
    fun hcorr => ?_, h1⟩
  have h0 := (IBE.correct_iff_forall_succProbability_decryptionErrorGame_zero _).mp hcorr
    (fun mpk => pure (mpk, true))
  rw [h1] at h0
  exact one_ne_zero h0

/-- Prefix-sensitive predicate requiring the full `(n + 1)`-bit key length (catching a regression
that keeps only `1` bit) and XORing its head bit with the ciphertext bit. -/
private def aliasPadPred (n : ℕ) (sk ct : List Bool) : Bool :=
  xor ((sk.length == n + 1) && sk.headD false) (ct.headD false)

private theorem aliasPadPred_polyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => aliasPadPred x.1 x.2.1 x.2.2)
      encGuessInput encBool := by
  have hlen : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1.length)
      encGuessInput encUnary :=
    ComputableInPolyTime.length_bits.comp (by fun_prop)
  have hsucc : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.1 + 1)
      encGuessInput encUnary := by
    fun_prop
  have heq : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1.length == x.1 + 1)
      encGuessInput encBool :=
    ComputableInPolyTime.beq (encB := encUnary) hlen hsucc
  have hhead : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1.headD false)
      encGuessInput encBool := by
    fun_prop
  have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2.headD false)
      encGuessInput encBool := by
    fun_prop
  have hxor : ComputableInPolyTime (fun p : Bool × Bool => xor p.1 p.2)
      (encProd encBool encBool) encBool := by
    fun_prop
  exact hxor.comp ((heq.bool_and' hhead).prod hct)

/-- Exercises `keyQuerySemanticAdv` with `n`-dependent `keyLen n := n + 1` on `aliasPadFixture`:
* `(1, 0)` queries (preserved by `toPrivate`) and `IsPPT`;
* direct prefix-length regression checks (`n = 0` vs `n = 2`, plus `1`-bit truncation fails);
* log-guard `0`-advantage check on a self-query (`queryId = targetId` in `privateIBEGameOn`);
* exact `1` alias-query advantage at `n = 0` and `n = 2` and `¬ IBESemanticOn`. -/
private theorem aliasPadFixture_selfQuery_zero_and_aliasQuery_breaks :
    let selfAdv := keyQuerySemanticAdv (fun _ => [false]) (fun _ => [false]) (fun _ => false)
      (fun _ => true) (fun n => n + 1) aliasPadPred
    let aliasAdv := keyQuerySemanticAdv (fun _ => [false]) (fun _ => [true]) (fun _ => false)
      (fun _ => true) (fun n => n + 1) aliasPadPred
    (aliasAdv.toPrivate.choose 2 []).IsQueryBounded 1 ∧
      aliasAdv.IsPPT encBool ∧
      aliasPadPred 2 [true] [true] ≠ aliasPadPred 2 [true, true, true] [true] ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture selfAdv.toPrivate false 2))
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture selfAdv.toPrivate true 2)) = 0 ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate false 0))
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate true 0)) = 1 ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate false 2))
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate true 2)) = 1 ∧
      ¬ IBESemanticOn allValid encBool aliasPadFixture := by
  intro selfAdv aliasAdv
  have h0_one : Game.advantage
      (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate false 0))
      (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate true 0)) =
      1 := by
    refine advantage_privateIBEGameOn_aliasKeyQuery_eq_one allValid aliasPadFixture _ _ _ _ _ _ 0
      (by decide) (fun _ _ => rfl) ?_ ?_
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; decide
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; decide
  have h2_one : Game.advantage
      (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate false 2))
      (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate true 2)) =
      1 := by
    refine advantage_privateIBEGameOn_aliasKeyQuery_eq_one allValid aliasPadFixture _ _ _ _ _ _ 2
      (by decide) (fun _ _ => rfl) ?_ ?_
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; decide
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; decide
  refine ⟨aliasAdv.isQueryBounded_toPrivate_choose_iff.mpr
      (isQueryBounded_keyQuerySemanticAdv _ _ _ _ _ _ 2 [] [] []).1,
    isPPT_keyQuerySemanticAdv encBool (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) aliasPadPred_polyTime,
    by decide,
    advantage_privateIBEGameOn_challengeKeyQuery_zero allValid aliasPadFixture _ _ _ _ _ _ 2 rfl,
    h0_one, h2_one, ?_⟩
  refine not_ibeSemanticOn_aliasKey (targetId := fun _ => [false]) (queryId := fun _ => [true])
    (m₀ := fun _ => false) (m₁ := fun _ => true) (keyLen := fun n => n + 1)
    (pred := aliasPadPred)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    aliasPadPred_polyTime ?_
  refine Filter.Frequently.of_forall fun n => ⟨by decide, fun _ _ => rfl, ?_, ?_⟩
  · intro keys hkeys sk hsk ct hct
    simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
    subst hkeys hsk hct
    simp [aliasPadPred, List.replicate_succ]
  · intro keys hkeys sk hsk ct hct
    simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
    subst hkeys hsk hct
    simp [aliasPadPred, List.replicate_succ]

/-- Selective adversary whose stage-1 query count depends on the passed target state `tState`:
`0` queries when `tState = []`, and `1` query otherwise. Because `target n` emits `([], [])`,
`isQueryBounded_toAdaptive_choose` establishes a `0`-query bound for `toAdaptive.choose` even
though `choose n [true] []` makes `1` query. -/
private def stateDepSelectiveAdv : SelectiveIBEAdversaryOf Bool where
  target _ := pure ([], [])
  choose _ tState _ :=
    if tState.isEmpty then pure ((false, true), [])
    else do
      let _ ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
      pure ((false, true), [])
  guess _ _ ct := pure (ct.headD false)

private theorem stateDepSelectiveAdv_toAdaptive_zero_queries :
    (stateDepSelectiveAdv.toAdaptive.choose 0 []).IsQueryBounded 0 ∧
      ¬ (stateDepSelectiveAdv.choose 0 [true] []).IsQueryBounded 0 := by
  refine ⟨stateDepSelectiveAdv.isQueryBounded_toAdaptive_choose fun t ht => ?_, ?_⟩
  · simp only [stateDepSelectiveAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ht
    subst ht
    simpa [stateDepSelectiveAdv] using OracleComp.IsCostBounded.pure _ 0
  · intro h
    simp only [stateDepSelectiveAdv, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    simp at hle

end CslibFrontierTests.Crypto.ConcreteIdentityBased
