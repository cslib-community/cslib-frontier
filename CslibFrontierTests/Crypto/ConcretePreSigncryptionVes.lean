/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.ProxyReEncryption.Concrete
import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Concrete
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Protocols.Signcryption.Concrete
import Mathlib.Tactic.NormNum

/-!
# Concrete boundary tests for PRE, Signcryption, and VES

Standalone private test module for `ProxyReEncryption/Concrete`, `Signcryption/Concrete`, and
`VerifiablyEncryptedSig/Concrete` on prime-order (`ZMod 7`) and non-cyclic (`ZMod 7 × ZMod 7`)
instances:

* `test_bbsSingleMsg_concrete_bound_z7`: the unit-key BBS hiding bound at `q = 7`, whose
  unit-sampling loss `2 * ((7 - φ 7) / 7) = 2 * 7⁻¹` is below `1`.
* `test_sdss2CompleteFail_hash_zero_at_zero`: the SDSS2 failure bound for a hash vanishing at the
  zero point, which needs the hypothesis only at nonzero `k`.
* `test_sdss1Fork_zero_xB_breaks` / `test_sdss1Fork_zero_g_safe`: the `xB = 0` collapse and the
  `g = 0` guard of the two-fork experiment.
* `test_ves_z7` / `test_ves_non_subgroup_advantage_one`: `0`-error rerandomization hiding with the
  tight `7⁻¹` key-guessing witness, and the non-cyclic advantage-`1` separation
  (`ves.mu ∉ ⟨g₁⟩`).
* `test_vesKeyGuess_pointwise` / `test_vesKeyGuess_zero_h_breaks`: the key-guessing bound at a
  parameter where `pair h g₂ ≠ 0` although it vanishes at another, and the `h = 0` break.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePreSigncryptionVes

open Cslib Cslib.Crypto Cslib.Crypto.ProxyReEncryption Cslib.Crypto.Protocols.Signcryption
  Cslib.Crypto.VerifiablyEncryptedSig Cslib.Probability
open scoped ENNReal NNReal

private theorem seven_prime : Nat.Prime 7 := by decide

private instance : Fact (Nat.Prime 7) := Fact.mk seven_prime

private theorem z7_totient_sub : ((7 - Nat.totient 7 : ℕ) : ℝ≥0) / 7 = (7 : ℝ≥0)⁻¹ := by
  have ht : Nat.totient 7 = 6 := by decide
  rw [ht]
  norm_num

/-! ### Proxy re-encryption (`BBS`) -/

private theorem test_bbsSingleMsg_concrete_bound_z7
    (D : ZMod 7 → ZMod 7 × ZMod 7 → ProbComp Bool) :
    Experiment.advantage (bbsSingleMsgExperiment 7 (1 : ZMod 7) 2 5 false D)
        (bbsSingleMsgExperiment 7 (1 : ZMod 7) 2 5 true D) ≤
      2 * (7 : ℝ≥0)⁻¹ + ddhAdvantage 7 (1 : ZMod 7) (ddhToBbsSingleMsg 2 D) +
        ddhAdvantage 7 (1 : ZMod 7) (ddhToBbsSingleMsg 5 D) ∧
      2 * (((7 - Nat.totient 7 : ℕ) : ℝ≥0) / 7) < 1 := by
  have hg : Function.Surjective fun r : ZMod 7 => r • (1 : ZMod 7) := fun y => ⟨y, by simp⟩
  refine ⟨(advantage_bbsSingleMsgExperiment_le_ddh hg 2 5 D).trans_eq (by
    rw [Nat.cast_ofNat, z7_totient_sub]), ?_⟩
  rw [z7_totient_sub]
  norm_num

/-! ### Zheng signcryption (`SDSS1` / `SDSS2`) -/

private theorem test_sdss2CompleteFail_hash_zero_at_zero :
    Experiment.succProbability (sdss2CompleteFailExperiment (q := 7) (G := ZMod 7) (M := ZMod 7)
      (fun K _ => K) id 1 3 4) ≤ 2 * (7 : ℝ≥0)⁻¹ :=
  succProbability_sdss2CompleteFailExperiment_le (q := 7) _ id 1 3 4 fun k hk => by
    simpa using mul_ne_zero hk (by decide : (3 : ZMod 7) ≠ 0)

private theorem test_sdss1Fork_zero_xB_breaks :
    let A : ZMod 7 → ProbComp (ForkTranscript 7) := fun _ => pure ⟨0, 0, 0, 1⟩
    Experiment.succProbability (sdss1ForkExperiment (q := 7) (1 : ZMod 7) 0 A) = 1 := by
  intro A
  have heq : ProbComp.eval (sdss1ForkExperiment (q := 7) (1 : ZMod 7) 0 A) = PMF.pure true := by
    simp only [sdss1ForkExperiment_eq, A, recoverKey1, zero_smul, mul_zero,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind,
      PMF.bind_const]
    exact congrArg PMF.pure (by decide)
  simp [Experiment.succProbability, Game.succProbability, heq]

private theorem test_sdss1Fork_zero_g_safe (xB : ZMod 7)
    (A : ZMod 7 → ProbComp (ForkTranscript 7)) :
    Experiment.succProbability (sdss1ForkExperiment (q := 7) (0 : ZMod 7) xB A) = 0 := by
  have heq : ProbComp.eval (sdss1ForkExperiment (q := 7) (0 : ZMod 7) xB A) = PMF.pure false := by
    simp only [sdss1ForkExperiment_eq, ne_eq, not_true_eq_false, false_and, decide_false,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_const]
  simp [Experiment.succProbability, Game.succProbability, heq]

/-! ### BGLS verifiably encrypted signatures (`VES`) concrete bounds & boundary checks -/

private noncomputable def vesParamsZ7 : ∀ _ : ℕ, Params (ZMod 7) (ZMod 7) (ZMod 7) 7 :=
  fun _ =>
    { g₁ := 1
      g₂ := 1
      pair := LinearMap.mul (ZMod 7) (ZMod 7) }

private theorem test_ves_z7 (n : ℕ) :
    Game.IndistinguishableWithin
        (vesReRandGame vesParamsZ7 (fun _ => (2 : ZMod 7) • (vesParamsZ7 0).g₁)
          (fun k => (vesParamsZ7 k).createVES 3 ((2 : ZMod 7) • (vesParamsZ7 k).g₁) 4 5))
        (vesCreateVESGame vesParamsZ7 (fun _ => 3) (fun _ => (2 : ZMod 7) • (vesParamsZ7 0).g₁)
          (fun _ => 4))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin (vesKeyGuessGame vesParamsZ7 (fun _ => 2) (fun _ => 4))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
      Game.succProbability
        (vesKeyGuessGame vesParamsZ7 (fun _ => 2) (fun _ => 4) vesZeroAdversary n) =
        (7 : ℝ≥0)⁻¹ := by
  have hver : ∀ k, (vesParamsZ7 k).verifyVES ((3 : ZMod 7) • (vesParamsZ7 k).g₂)
      ((2 : ZMod 7) • (vesParamsZ7 k).g₂) 4
      ((vesParamsZ7 k).createVES 3 ((2 : ZMod 7) • (vesParamsZ7 k).g₁) 4 5) := fun k =>
    (vesParamsZ7 k).verifyVES_createVES ((vesParamsZ7 k).adjudicatorKeyValid_of_sk 2)
  have hnd : ∀ k, (vesParamsZ7 k).LeftNondegenerate := fun _ x hx => by
    simpa [vesParamsZ7] using hx
  have hh : ∀ k, (vesParamsZ7 k).pair 4 (vesParamsZ7 k).g₂ ≠ 0 := by
    intro _
    simp only [vesParamsZ7, LinearMap.mul_apply', mul_one, ne_eq]
    decide
  refine ⟨?_, ?_, ?_⟩
  · simpa [vesParamsZ7] using vesReRand_indistinguishableWithin vesParamsZ7
      (fun _ => ZMod.card 7) (fun _ => one_ne_zero) hnd (fun _ => 3) (fun _ => 2) (fun _ => 4)
      (fun k => (vesParamsZ7 k).createVES 3 ((2 : ZMod 7) • (vesParamsZ7 k).g₁) 4 5) hver _
  · exact succWithin_vesKeyGuessGame vesParamsZ7 _ _ hh _
  · exact succProbability_vesKeyGuessGame_zero_eq vesParamsZ7 _ _ n (hh n)

private def vesPairProd : ZMod 7 × ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 where
  toFun a := a.1 • LinearMap.id
  map_add' _ _ := by ext; simp [add_smul]
  map_smul' _ _ := by ext; simp [mul_smul]

private noncomputable def vesParamsProd :
    ∀ _ : ℕ, Params (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) 7 :=
  fun _ =>
    { g₁ := (1, 0)
      g₂ := 1
      pair := vesPairProd }

private theorem test_ves_non_subgroup_advantage_one (n : ℕ) :
    let ves : ∀ _ : ℕ, VES (ZMod 7 × ZMod 7) := fun _ => ⟨(0, 0), (0, 1)⟩
    Game.advantage (vesReRandGame vesParamsProd (fun _ => (1, 0)) ves
        (vesSubgroupDistinguisher vesParamsProd) n)
      (vesCreateVESGame vesParamsProd (fun _ => 3) (fun _ => (1, 0)) (fun _ => (1, 0))
        (vesSubgroupDistinguisher vesParamsProd) n) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (vesReRandGame vesParamsProd (fun _ => (1, 0)) ves)
          (vesCreateVESGame vesParamsProd (fun _ => 3) (fun _ => (1, 0)) (fun _ => (1, 0)))
          (fun (_ : ℕ) (_ : Unit) D => D = vesSubgroupDistinguisher vesParamsProd)
          (fun _ _ => ((2 : ℝ≥0)⁻¹)) := by
  intro ves
  have hnot : ∀ r : ZMod 7, (ves n).mu ≠ r • (vesParamsProd n).g₁ := by
    intro r h
    have h2 : (1 : ZMod 7) = 0 := by simpa [ves, vesParamsProd] using congrArg Prod.snd h
    exact (by decide : (1 : ZMod 7) ≠ 0) h2
  have hadv := advantage_vesReRand_subgroup_eq_one vesParamsProd
    (fun _ => 3) (fun _ => (1, 0)) (fun _ => (1, 0)) ves n hnot
  refine ⟨hadv, ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt n () (vesSubgroupDistinguisher vesParamsProd) rfl
    (by rw [hadv]; norm_num)

private theorem test_vesKeyGuess_zero_h_breaks (n : ℕ) :
    Game.succProbability
      (vesKeyGuessGame vesParamsZ7 (fun _ => 2) (fun _ => 0) vesZeroAdversary n) = 1 := by
  have heq : vesKeyGuessGame vesParamsZ7 (fun _ => 2) (fun _ => 0) vesZeroAdversary n =
      PMF.pure true := by
    simp [vesKeyGuessGame_eq, vesZeroAdversary, vesParamsZ7, Params.verifyVES]
  simp [Game.succProbability, heq]

private theorem test_vesKeyGuess_pointwise (A : ∀ _ : ℕ, PMF (VES (ZMod 7))) :
    Game.succProbability
      (vesKeyGuessGame vesParamsZ7 (fun _ => 2) (fun k => if k = 0 then 0 else 4) A 1) ≤
        (7 : ℝ≥0)⁻¹ := by
  have h := succProbability_vesKeyGuessGame_le vesParamsZ7 (fun _ => 2)
    (fun k => if k = 0 then 0 else 4) A 1 (by
      simp only [one_ne_zero, ↓reduceIte, vesParamsZ7, LinearMap.mul_apply', mul_one, ne_eq]
      decide)
  simpa using h

end CslibFrontierTests.Crypto.ConcretePreSigncryptionVes
