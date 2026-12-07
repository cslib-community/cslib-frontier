/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Concrete
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Tactic.PPT

/-!
# Checks for `constForgeExtension` and the `ccaGame` Mauling Bridge

Standalone private test module exercising
`CslibFrontier/Crypto/Computational/Encryption/Authenticated/Concrete.lean` on the concrete
unauthenticated cipher `tagEchoCipher`:
* `@[simp]` decryption interface for opaque `constForgeExtension`.
* Probability-`1` `ciGame` forgery against `constForgeExtension tagEchoCipher` at `n = 0` and
  `n = 2`, refuting `Game.SuccWithin` under `Game.WithinQueries` (`1` query) via
  `isQueryBounded_maulCIAdversary`, plus unconditional
  `not_oneTimeCiphertextIntegrity_constForgeExtension tagEchoCipher`.
* Exact `eval_ccaGame_constForgeExtension` and `eval_ccaOneTimeGame_constForgeExtension`
  identities at `n = 2`, query-budget preservation (`isEncryptionQueryBounded_simConstForgeCCA`,
  `isDecryptionQueryBounded_simConstForgeCCA`, `isQueryBounded_simConstForgeCCA`), and standalone
  `isOraclePPT_simConstForgeCCA` certification on the non-trivial 2-query `maulCCAAdversary`.
* Multi-query `eval_ccaGame_maulCCAAdversary_eq_oneTime` composed with
  `eval_ccaOneTimeGame_maulCCAAdversary_eq_pure` to refute `Game.IndistinguishableWithin` at
  `n = 2` under `Game.WithinQueries` (`isQueryBounded_maulCCAAdversary`), and
  `advantage_ccaGame_constMaul_eq_zero` on a fixed ciphertext-independent plaintext `[true, false]`.
* Combined asymptotic `INDCCA` / `OneTimeINDCCA` preservation alongside `OneTimeCiphertextIntegrity`
  failure.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteConstForgeExtension

open Cslib Cslib.Crypto Cslib.Crypto.SymmetricCipher Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private noncomputable def tagEchoCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure (false :: msg)
  decrypt _ _ ct := if ct.isEmpty then none else some ct.tail
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt _ _ _ _ _ _ hct := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

private def flipHeadMaul (_ : ℕ) (ct : List Bool) : List Bool :=
  (ct.take 1).map not ++ ct.drop 1

private theorem tagEchoCipher_ctLen (n : ℕ) : tagEchoCipher.CiphertextLengthLE n (n + 1) := by
  intro _ _ msg hlen ct hct
  rw [tagEchoCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  simp [hlen]

private theorem tagEchoCipher_decLen (n : ℕ) :
    ∀ k ∈ (ProbComp.eval (tagEchoCipher.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (tagEchoCipher.decrypt n k ct)).length ≤ ct.length + 1 := by
  intro _ _ ct
  cases ct <;> simp [tagEchoCipher, encSilentOption]

private theorem constForgeExtension_decrypt_interface :
    (constForgeExtension tagEchoCipher).decrypt 2 [] [true] = some [false, false] ∧
    (constForgeExtension tagEchoCipher).decrypt 2 [] [false, false, true] = some [true] ∧
    (constForgeExtension tagEchoCipher).decrypt 2 [] [] = none ∧
    (constForgeExtension tagEchoCipher).decrypt 2 [] [true, false] = none := by
  simp [tagEchoCipher]

private theorem constForgeExtension_ci_breaks :
    ProbComp.eval ((constForgeExtension tagEchoCipher).ciGame
        (maulCIAdversary (fun _ _ => [true]) false (fun m => m + 2)) 0) = PMF.pure true ∧
    ¬ Game.SuccWithin (fun A n => ProbComp.eval ((constForgeExtension tagEchoCipher).ciGame A n))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ (constForgeExtension tagEchoCipher).OneTimeCiphertextIntegrity := by
  have h0 := tagEchoCipher.eval_ciGame_constForgeExtension_eq_pure_true
    (fun m => m + 1) false 0 (tagEchoCipher_ctLen 0)
  have h2 := tagEchoCipher.eval_ciGame_constForgeExtension_eq_pure_true
    (fun m => m + 1) false 2 (tagEchoCipher_ctLen 2)
  refine ⟨h0, fun h => ?_, not_oneTimeCiphertextIntegrity_constForgeExtension tagEchoCipher⟩
  have hb := h 2 1 (maulCIAdversary (fun _ _ => [true]) false (fun m => m + 1 + 1))
    (isQueryBounded_maulCIAdversary (fun _ _ => [true]) false (fun m => m + 1 + 1) 2 [])
  dsimp only at hb
  rw [h2] at hb
  simp [Game.succProbability] at hb

private theorem simConstForgeCCA_eval_and_bounds (bit : Bool) :
    let adv := maulCCAAdversary flipHeadMaul true (fun n => n + 1)
    let sim := fun oneTime => simConstForgeCCA oneTime (fun n => n + 1) (fun _ ct => ct.length + 1)
      adv
    ProbComp.eval ((constForgeExtension tagEchoCipher).ccaGame adv bit 2) =
      ProbComp.eval (tagEchoCipher.ccaGame (sim false) bit 2) ∧
    ProbComp.eval ((constForgeExtension tagEchoCipher).ccaOneTimeGame adv bit 2) =
      ProbComp.eval (tagEchoCipher.ccaOneTimeGame (sim true) bit 2) ∧
    IsEncryptionQueryBounded (sim false 2 []) 1 ∧
    IsDecryptionQueryBounded (sim false 2 []) 1 ∧
    (sim true 2 []).IsQueryBounded 2 ∧
    IsOraclePPT encBool (sim false) := by
  intro adv sim
  have hmaul : ComputableInPolyTime (fun p : ℕ × List Bool => flipHeadMaul p.1 p.2)
      (encProd encUnary encBits) encBits := by polytime [flipHeadMaul]
  have hadvPPT : IsOraclePPT encBool adv :=
    isOraclePPT_maulCCAAdversary hmaul true (by polytime)
  exact ⟨tagEchoCipher.eval_ccaGame_constForgeExtension _ _ adv bit 2
      (tagEchoCipher_ctLen 2) (tagEchoCipher_decLen 2),
    tagEchoCipher.eval_ccaOneTimeGame_constForgeExtension _ _ adv bit 2
      (tagEchoCipher_ctLen 2) (tagEchoCipher_decLen 2),
    isEncryptionQueryBounded_simConstForgeCCA
      (isEncryptionQueryBounded_maulCCAAdversary flipHeadMaul true _ 2 []),
    isDecryptionQueryBounded_simConstForgeCCA
      (isDecryptionQueryBounded_maulCCAAdversary flipHeadMaul true _ 2 []),
    isQueryBounded_simConstForgeCCA
      (isQueryBounded_maulCCAAdversary flipHeadMaul true _ 2 []),
    isOraclePPT_simConstForgeCCA false (by polytime) (by polytime) hadvPPT⟩

private theorem ccaGame_maul_bridge_and_constMaul :
    ¬ Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (tagEchoCipher.ccaGame A false n))
        (fun A n => ProbComp.eval (tagEchoCipher.ccaGame A true n))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    Game.advantage
        (ProbComp.eval (tagEchoCipher.ccaGame
          (maulCCAAdversary (fun _ _ => [true, true, false]) false (fun n => n + 1)) false 2))
        (ProbComp.eval (tagEchoCipher.ccaGame
          (maulCCAAdversary (fun _ _ => [true, true, false]) false (fun n => n + 1)) true 2)) =
      0 := by
  have hmaul : ∀ bit, ∀ k ∈ (ProbComp.eval (tagEchoCipher.keyGen 2)).support,
      ∀ ct ∈ (ProbComp.eval (tagEchoCipher.encrypt 2 k (List.replicate 2 bit))).support,
        flipHeadMaul 2 ct ≠ ct ∧
          tagEchoCipher.decrypt 2 k (flipHeadMaul 2 ct) = some (List.replicate 2 bit) := by
    intro bit k _ ct hct
    rw [tagEchoCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    simp [flipHeadMaul, tagEchoCipher]
  refine ⟨fun h => ?_,
    tagEchoCipher.advantage_ccaGame_constMaul_eq_zero false (fun n => n + 1) 2
      (tagEchoCipher_ctLen 2) [true, false] fun _ _ _ ct hct => by
        rw [tagEchoCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
        subst hct
        simp [tagEchoCipher]⟩
  have hb := h 2 2 (maulCCAAdversary flipHeadMaul true (fun n => n + 1))
    (isQueryBounded_maulCCAAdversary flipHeadMaul true (fun n => n + 1) 2 [])
  dsimp only at hb
  rw [tagEchoCipher.eval_ccaGame_maulCCAAdversary_eq_oneTime,
    tagEchoCipher.eval_ccaGame_maulCCAAdversary_eq_oneTime,
    tagEchoCipher.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure true false _ (Or.inr (by decide))
      (tagEchoCipher_ctLen 2) (hmaul false),
    tagEchoCipher.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure true true _ (Or.inl rfl)
      (tagEchoCipher_ctLen 2) (hmaul true),
    Game.advantage_comm, Game.advantage_pure_false] at hb
  simp [Game.succProbability] at hb

private theorem constForgeExtension_separation_signature {E : SymmetricCipher}
    (hCCA : E.INDCCA) (h1CCA : E.OneTimeINDCCA) :
    (constForgeExtension E).INDCCA ∧
    (constForgeExtension E).OneTimeINDCCA ∧
    ¬ (constForgeExtension E).OneTimeCiphertextIntegrity :=
  ⟨hCCA.constForgeExtension, h1CCA.constForgeExtension,
    not_oneTimeCiphertextIntegrity_constForgeExtension E⟩

end CslibFrontierTests.Crypto.ConcreteConstForgeExtension
