/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.Authenticated.ConstForgeExtension
import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Malleability
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Tactic.PPT

/-!
# Checks for `constForgeExtension`

Standalone private test module exercising
`CslibFrontier/Crypto/Computational/Encryption/Authenticated/ConstForgeExtension.lean` on the
concrete unauthenticated cipher `tagEchoCipher`:
* `@[simp]` `decrypt` and `ctSpace` interface for opaque `constForgeExtension`.
* Unconditional zero-query `ciGame` forgery against `constForgeExtension tagEchoCipher` at `n = 0`
  and `n = 2`, refuting `Game.SuccWithin` under `Game.WithinQueries` (`0` queries), plus
  unconditional `not_oneTimeCiphertextIntegrity_constForgeExtension tagEchoCipher`.
* Exact `eval_ccaGame_constForgeExtension` and `eval_ccaOneTimeGame_constForgeExtension`
  identities at `n = 2`, query-budget preservation (`isEncryptionQueryBounded_simConstForgeCCA`,
  `isDecryptionQueryBounded_simConstForgeCCA`, `isQueryBounded_simConstForgeCCA`), and standalone
  `isOraclePPT_simConstForgeCCA` certification on the non-trivial 2-query `maulCCAAdversary`.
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

private theorem constForgeExtension_interface :
    (constForgeExtension tagEchoCipher).decrypt 2 [] [true] = some [false, false] ∧
    (constForgeExtension tagEchoCipher).decrypt 2 [] [false, false, true] = some [true] ∧
    (constForgeExtension tagEchoCipher).decrypt 2 [] [] = none ∧
    (constForgeExtension tagEchoCipher).decrypt 2 [] [true, false] = none ∧
    (constForgeExtension tagEchoCipher).ctSpace 2 [] = false ∧
    (constForgeExtension tagEchoCipher).ctSpace 2 [true] = true ∧
    (constForgeExtension tagEchoCipher).ctSpace 2 [false, true] = tagEchoCipher.ctSpace 2 [true] ∧
    (constForgeExtension tagEchoCipher).ctSpace 2 [true, false] = false := by
  simp [tagEchoCipher]

private theorem constForgeExtension_ci_breaks :
    ProbComp.eval ((constForgeExtension tagEchoCipher).ciGame (fun _ _ => pure [true]) 0) =
      PMF.pure true ∧
    ¬ Game.SuccWithin (fun A n => ProbComp.eval ((constForgeExtension tagEchoCipher).ciGame A n))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ (constForgeExtension tagEchoCipher).OneTimeCiphertextIntegrity := by
  have h0 := tagEchoCipher.eval_ciGame_constForgeExtension_eq_pure_true 0
  have h2 := tagEchoCipher.eval_ciGame_constForgeExtension_eq_pure_true 2
  refine ⟨h0, fun h => ?_, not_oneTimeCiphertextIntegrity_constForgeExtension tagEchoCipher⟩
  have hb := h 2 0 (fun _ _ => pure [true]) (OracleComp.IsCostBounded.pure _ 0)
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
  have hCost : ∀ cost : Bool × List Bool → ℕ, ∀ qEnc qDec,
      (∀ w, cost (false, w) ≤ qEnc) → (∀ w, cost (true, w) ≤ qDec) →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (adv 2 []) (qEnc + (qDec + 0)) := by
    intro cost qEnc qDec hE hD
    refine OracleComp.IsCostBounded.bind ?_ fun _ =>
      OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
    · rw [OracleComp.isCostBounded_map_iff]
      exact (OracleComp.IsCostBounded.query (Sum.inr _)).mono (hE _)
    · rw [OracleComp.isCostBounded_map_iff]
      exact (OracleComp.IsCostBounded.query (Sum.inr _)).mono (hD _)
  exact ⟨tagEchoCipher.eval_ccaGame_constForgeExtension _ _ adv bit 2
      (tagEchoCipher_ctLen 2) (tagEchoCipher_decLen 2),
    tagEchoCipher.eval_ccaOneTimeGame_constForgeExtension _ _ adv bit 2
      (tagEchoCipher_ctLen 2) (tagEchoCipher_decLen 2),
    isEncryptionQueryBounded_simConstForgeCCA (hCost _ 1 0 (fun _ => le_rfl) (fun _ => le_rfl)),
    isDecryptionQueryBounded_simConstForgeCCA (hCost _ 0 1 (fun _ => le_rfl) (fun _ => le_rfl)),
    isQueryBounded_simConstForgeCCA (hCost _ 1 1 (fun _ => le_rfl) (fun _ => le_rfl)),
    isOraclePPT_simConstForgeCCA false (by polytime) (by polytime) hadvPPT⟩

end CslibFrontierTests.Crypto.ConcreteConstForgeExtension
