/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Concrete
import CslibFrontier.Crypto.Protocols.DesignatedVerifierSig.Concrete
import CslibFrontier.Crypto.Protocols.UndeniableSig.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Support

/-!
# Game-level tests and sanity refutations for advanced signature schemes

Checked `ZMod 7` instantiations and broken-oracle / boundary sanity refutations for:
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.Concrete`
* `Cslib.Crypto.Protocols.UndeniableSig.Concrete`
* `Cslib.Crypto.CamenischLysyanskayaSig.Concrete`
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteAdvancedSigs

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.DesignatedVerifierSig
open Cslib.Crypto.Protocols.UndeniableSig
open Cslib.Crypto.CamenischLysyanskayaSig
open scoped ENNReal NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Designated-verifier signatures over `ZMod 7` -/

/-- Test challenge hash over `ZMod 7` returning `3` on `true` and `1` on `false`. -/
private def dvsH (_ _ _ _ : ZMod 7) (m : Bool) : ZMod 7 :=
  if m then 3 else 1

/-- Perturbed DVS signing oracle shifting `(c₁, s₁) ↦ (c₁ + 1, s₁ + skS)` on every query. -/
private noncomputable def dvsInvalidOracleGame
    (A : ∀ _ : ℕ, ProbOracleComp (fun _ : Bool => DVSSig 7) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun m =>
      (PMF.uniformOfFintype (Rand 7)).map fun rand =>
        let sig :=
          Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) m rand
        ⟨sig.c₁ + 1, sig.s₁ + 2, sig.c₂, sig.s₂⟩)
    (A n)

/-- Explicit one-query DVS verification distinguisher on `m₀ = true`. -/
private noncomputable def dvsVerifyDistinguisher
    (_ : ℕ) : ProbOracleComp (fun _ : Bool => DVSSig 7) Bool := do
  let sig ← ProbOracleComp.query true
  pure (decide (verify (1 : ZMod 7) dvsH (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) true sig))

private theorem not_verify_shift_c1 (rand : Rand 7) :
    ¬ verify (1 : ZMod 7) dvsH (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) true
      ⟨(Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).c₁ + 1,
        (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).s₁ + 2,
        (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).c₂,
        (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).s₂⟩ := by
  intro hv
  let sig :=
    Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true rand
  have hcomplete := verify_sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true rand
  have hcomm :
      commitOfSig (1 : ZMod 7) (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7))
        ⟨sig.c₁ + 1, sig.s₁ + 2, sig.c₂, sig.s₂⟩ =
        commitOfSig (1 : ZMod 7) (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) sig := by
    ext
    · dsimp only [commitOfSig]
      simp only [smul_eq_mul]
      ring
    · rfl
  rw [verify, hcomm] at hv
  rw [verify] at hcomplete
  have hadd : (sig.c₁ + 1) + sig.c₂ = (sig.c₁ + sig.c₂) + 1 := by ring
  rw [hadd, hcomplete] at hv
  have h1 : (1 : ZMod 7) ≠ 0 := by decide
  exact h1 (add_left_cancel (hv.trans (add_zero _).symm))

private theorem succProbability_dvsOracleReal_eq_one (n : ℕ) :
    Game.succProbability
      (dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5) dvsVerifyDistinguisher n) = 1 := by
  have hpure :
      dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5) dvsVerifyDistinguisher n = PMF.pure true := by
    simp only [dvsOracleRealGame, dvsVerifyDistinguisher, ProbOracleComp.query, interp_norm]
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun sig hsig => by
      have hv := verify_of_mem_support_signDist (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true hsig
      simp only [smul_eq_mul, mul_one] at hv
      simp [hv]
  simp [Game.succProbability, hpure]

private theorem succProbability_dvsInvalidOracle_eq_zero (n : ℕ) :
    Game.succProbability (dvsInvalidOracleGame dvsVerifyDistinguisher n) = 0 := by
  have hmap : dvsInvalidOracleGame dvsVerifyDistinguisher n = PMF.pure false := by
    simp only [dvsInvalidOracleGame, dvsVerifyDistinguisher, ProbOracleComp.query, interp_norm]
    change ((PMF.uniformOfFintype (Rand 7)).map _).bind (fun a => PMF.pure _) = _
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun rand _ =>
      congrArg PMF.pure (decide_eq_false_iff_not.mpr (not_verify_shift_c1 rand))
  simp [Game.succProbability, hmap]

/-- Sanity refutation: `dvsVerifyDistinguisher` separates `dvsOracleRealGame` from the broken
`(c₁ + 1, s₁ + skS)` oracle `dvsInvalidOracleGame` with exact advantage `1`. -/
private theorem dvs_zmod7_invalid_refutation :
    ¬ Game.IndistinguishableWithin
      (dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5))
      dvsInvalidOracleGame
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 () dvsVerifyDistinguisher trivial ?_
  rw [Game.advantage, succProbability_dvsOracleReal_eq_one 0,
    succProbability_dvsInvalidOracle_eq_zero 0]
  simp
  norm_num

/-! ### 2. Undeniable signatures over `ZMod 7` -/

/-- Exact `3`-round forgery probability `343⁻¹` achieved by honest `sign` over `ZMod 7`. -/
private theorem undeniable_zmod7_parallel_3_honest_exact :
    Game.succProbability (undeniableParallelCheatGame (q := fun _ => 7) (fun _ => (1 : ZMod 7))
      (fun _ => 3) (fun _ => 2) (fun _ => 4) (fun _ => 3)
      (fun _ cs i => sign (2 : ZMod 7) (cs i)) 0) = ((7 : ℝ≥0)⁻¹) ^ 3 :=
  undeniableParallelCheat_succProbability_honest (q := fun _ => 7) (fun _ => (1 : ZMod 7))
    (fun _ => 3) (fun _ => 2) (fun _ => 4) (fun _ => 3) (by decide)

/-- Non-vacuity boundary refutation: honest signature `sign 2 3 = 6` passes with probability `1`. -/
private theorem undeniable_zmod7_honest_refutation :
    ¬ Game.SuccWithin
      (undeniableCheatGame (q := fun _ => 7) (fun _ => (1 : ZMod 7))
        (fun _ => 3) (fun _ => 2) (fun _ => sign (2 : ZMod 7) ((3 : ZMod 7) • (1 : ZMod 7))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_undeniableCheat_succWithin_honest (q := fun _ => 7) (fun _ => (1 : ZMod 7))
    (fun _ => 3) (fun _ => 2) (fun _ (_ : Unit) _ => True) () 0 trivial
    (ε := fun _ _ => (1 / 2 : ℝ≥0)) (by norm_num)

/-- Broken unblinded challenge oracle omitting blinding randomness (`b = 0`) over `ZMod 7`. -/
private noncomputable def undeniableUnblindedGame
    (A : ∀ _ : ℕ, ProbOracleComp (fun _ : ZMod 7 => ZMod 7) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      fun a => PMF.pure (challenge (1 : ZMod 7) ((3 : ZMod 7) • (1 : ZMod 7)) a 0))
    (A n)

/-- Explicit one-query distinguisher querying `a = 1` and checking `c = 3`. -/
private noncomputable def undeniableChallengeDistinguisher (_ : ℕ) :
    ProbOracleComp (fun _ : ZMod 7 => ZMod 7) Bool := do
  let c ← ProbOracleComp.query (1 : ZMod 7)
  pure (decide (c = (3 : ZMod 7)))

private theorem succProbability_undeniableChallengeReal :
    Game.succProbability
      (undeniableChallengeRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => 3)
        undeniableChallengeDistinguisher 0) = (7 : ℝ≥0)⁻¹ := by
  have htrue :
      (undeniableChallengeRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => 3)
        undeniableChallengeDistinguisher 0) true = (7 : ℝ≥0∞)⁻¹ := by
    simp only [undeniableChallengeRealGame, undeniableChallengeDistinguisher,
      ProbOracleComp.query, interp_norm]
    change ((PMF.uniformOfFintype (ZMod 7)).map fun b => challenge (1 : ZMod 7) 3 1 b).bind
      (fun c => PMF.pure (decide (c = (3 : ZMod 7)))) true = _
    rw [PMF.bind_map]
    simp only [Function.comp_def, challenge, smul_eq_mul, mul_one, one_mul, add_eq_left]
    simp [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, ZMod.card]
  have h7 : (7 : ℝ≥0∞).toNNReal = 7 := by
    simpa using (ENNReal.toNNReal_coe (r := (7 : ℝ≥0)))
  simp [Game.succProbability, htrue, h7]

private theorem succProbability_undeniableUnblinded :
    Game.succProbability (undeniableUnblindedGame undeniableChallengeDistinguisher 0) = 1 := by
  have hpure : undeniableUnblindedGame undeniableChallengeDistinguisher 0 = PMF.pure true := by
    simp [undeniableUnblindedGame, undeniableChallengeDistinguisher, ProbOracleComp.query,
      interp_norm, challenge]
  simp [Game.succProbability, hpure]

/-- Sanity refutation: omitting blinding randomness `b` lets `undeniableChallengeDistinguisher`
separate `undeniableChallengeRealGame` from `undeniableUnblindedGame` with advantage `6 / 7`. -/
private theorem undeniable_zmod7_challenge_unblinded_refutation :
    ¬ Game.IndistinguishableWithin
      (undeniableChallengeRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => 3))
      undeniableUnblindedGame
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 () undeniableChallengeDistinguisher trivial ?_
  rw [Game.advantage, succProbability_undeniableChallengeReal,
    succProbability_undeniableUnblinded]
  rw [← NNReal.coe_lt_coe, coe_nndist, NNReal.dist_eq]
  norm_num

/-! ### 3. Camenisch–Lysyanskaya Scheme A over `ZMod 7` -/

/-- Toy pairing parameters over `ZMod 7` for Camenisch–Lysyanskaya Scheme A tests. -/
private def clParams7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  g₂ := 1
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Nondegeneracy of `clParams7.pair` at `g₂ = 1`. -/
private theorem clParams7_nondeg (u : ZMod 7) (hu : clParams7.pair u clParams7.g₂ = 0) :
    u = 0 := by
  simpa [clParams7] using hu

/-- Toy secret key `(2, 5)` over `ZMod 7`. -/
private def clSk7 : SecretKey 7 := ⟨2, 5⟩

/-- Explicit valid signature pair on message `3 : ZMod 7` for `clRerandOracleGame` queries. -/
private def clValidPair7 : ValidSigPair clParams7 clSk7 where
  m := 3
  σ₁ := sign clSk7 3 (2 : ZMod 7)
  σ₂ := sign clSk7 3 (5 : ZMod 7)
  hσ₁ := clParams7.verify_sign clSk7 3 (by decide)
  hσ₂ := clParams7.verify_sign clSk7 3 (by decide)

/-- One-query distinguisher querying `clValidPair7` and verifying on message `3 : ZMod 7`. -/
private noncomputable def clQueryDistinguisher (_ : ℕ) :
    ProbOracleComp (fun _ : ValidSigPair clParams7 clSk7 => Sig (ZMod 7)) Bool := do
  let σ ← ProbOracleComp.query clValidPair7
  pure (decide (clParams7.Verify (clParams7.publicKey clSk7) 3 σ))

/-- Broken oracle ignoring the queried pair and re-randomizing a signature on message `4 ≠ 3`. -/
private noncomputable def clWrongMsgOracleGame
    (A : ∀ _ : ℕ, ProbOracleComp (fun _ : ValidSigPair clParams7 clSk7 => Sig (ZMod 7)) Bool)
    (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      fun _ => rerandDist 7 (sign clSk7 4 (5 : ZMod 7)))
    (A n)

private theorem rerand_verify3_eq_pure (res : Bool) (σ : Sig (ZMod 7))
    (h : clParams7.Verify (clParams7.publicKey clSk7) 3 σ ↔ res = true) :
    (rerandDist 7 σ).bind
        (fun σ' => PMF.pure (decide (clParams7.Verify (clParams7.publicKey clSk7) 3 σ'))) =
      PMF.pure res := by
  rw [rerandDist, PMF.bind_map]
  simp only [Function.comp_def]
  have hbind : (fun t : (ZMod 7)ˣ =>
      PMF.pure (decide (clParams7.Verify (clParams7.publicKey clSk7) 3
        (rerand (t : ZMod 7) σ)))) = fun _ => PMF.pure res :=
    funext fun t => by simp [clParams7.verify_rerand_iff t.ne_zero, h]
  rw [hbind, PMF.bind_const]

/-- Distinct-message sanity refutation: querying `clValidPair7` separates `clRerandOracleGame b`
(for either `b : Bool`) from the wrong-message oracle `clWrongMsgOracleGame` with advantage `1`. -/
private theorem cl_zmod7_distinct_msg_refutation (b : Bool) :
    ¬ Game.IndistinguishableWithin
      (clRerandOracleGame (q := fun _ => 7) (fun _ => clParams7) (fun _ => clSk7) b)
      clWrongMsgOracleGame
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 () clQueryDistinguisher trivial ?_
  have h1 :
      clRerandOracleGame (q := fun _ => 7) (fun _ => clParams7) (fun _ => clSk7) b
        clQueryDistinguisher 0 = PMF.pure true := by
    simp only [clRerandOracleGame, clQueryDistinguisher, ProbOracleComp.query, interp_norm]
    refine rerand_verify3_eq_pure true _ ⟨fun _ => rfl, fun _ => ?_⟩
    cases b <;> [exact clValidPair7.hσ₁; exact clValidPair7.hσ₂]
  have h2 : clWrongMsgOracleGame clQueryDistinguisher 0 = PMF.pure false := by
    simp only [clWrongMsgOracleGame, clQueryDistinguisher, ProbOracleComp.query, interp_norm]
    refine rerand_verify3_eq_pure false _ ⟨fun hv => False.elim ?_, fun h => absurd h (by decide)⟩
    exact (by decide : (3 : ZMod 7) ≠ 4)
      (clParams7.eq_of_verify_sign clParams7_nondeg (by decide) (by decide) hv)
  rw [Game.advantage]
  simp [Game.succProbability, h1, h2]
  norm_num

end CslibFrontierTests.Crypto.ConcreteAdvancedSigs
