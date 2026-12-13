/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Security
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security and Tightness Bounds for Bulletproofs IPA

Concrete finite-control (`ControlTime.ControlProfile`) security transfers, `< 1` slack regimes,
asymptotic recovery, and unconditional/complexity-theoretic tightness witnesses for
`CslibFrontier/Crypto/Computational/BulletproofIPA/Security.lean` over any
`F : PrimeOrderGroupFamily`:

1. **Concrete slack quantities and `< 1` regimes (`ipaStepSlack`, `ipaRound1Slack`):**
   * `ipaStepSlack n m k = m⁻¹ + 3 * (2 * 2 ^ (k n + 1) + 1) / 2 ^ n`, strictly below `1` whenever
     `2 ≤ m` and `6 * (2 * 2 ^ (k n + 1) + 1) < 2 ^ n` (`ipaStepSlack_lt_one`).
   * `ipaRound1Slack n m = 12 / (m - 1) + 4 / 2 ^ n`, strictly below `1` whenever `25 ≤ m` and
     `4 ≤ n` (`ipaRound1Slack_lt_one`).
2. **Finite-control admissibility and single-step reduction (`WithinIPAStepControl`,
   `ipaStepSound_succWithin_of_control`, `negligible_ipaStepSound_of_controlWithin`):**
   Lifts any finite-control `WithinIPAStepControl` step adversary through `ipaStepToDLAdversary`
   via `VectorRelation.exists_withinDiscreteLogControl_vectorRelationToDLAdversary` to obtain a
   concrete `Game.SuccWithin` transfer from `WithinDiscreteLogControl` and recover asymptotic
   `Negligible` soundness (`negligible_ipaStepSound_of_controlWithin`).
3. **Finite-control 1-round (`2 → 1`) tree-forking extraction (`IPARound1ControlProfile`,
   `WithinIPARound1Control`, `exists_withinIPAStepControl_proverToStepAdversary`,
   `ipaTreeExtractFail_succWithin_of_control`, `pow_four_ipaRound1Accept_le_of_control`):**
   Composes `P.commit`, four fair-coin nonzero challenge samples, and four forked calls to
   `P.respond` with fixed finite-control overheads, yielding explicit 4th-power concrete extraction
   bounds and asymptotic recovery.
4. **Sharpness and impossibility witnesses:**
   * `not_discreteLogControlWithin_of_ipaStepAdversary`: concrete converse refuting
     `WithinDiscreteLogControl` from an explicit `WithinIPAStepControl` soundness break.
   * `zeroGensStepAdversary`, `inv_sq_sub_le_succProbability_ipaStepSoundGame`,
     `not_ipaStepSound_succWithin_const`: unconditional constant-profile attack outputting `P = 0`,
     `(L, R) = (0, 0)`, challenges `[1, 2, 3, 4]`, and witnesses `([1], [0]), ([2], [0]),
     ([3], [0]), ([0], [0])`, winning whenever the first two sampled `g`-generators collide to `0`
     (probability at least `M⁻² - 5 / 2 ^ n` for primes `11 ≤ q ≤ M`).
   * `ipaTreeExtractSuccGame_eq_zero_of_order_le_seven`: unconditional impossibility showing that
     for every setup producing groups of order at most `7`, no prover ever succeeds in
     `ipaTreeExtractSuccGame` (since at most `3` nonzero squares exist modulo `q ≤ 7`), witnessing
     sharpness of the `12 / (m - 1)` term in `pow_four_succProbability_ipaRound1AcceptGame_le`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaStepSlack`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ipaRound1Slack`: concrete slack terms in `ℝ≥0`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinIPAStepControl`,
  `Cslib.Crypto.PrimeOrderGroupFamily.IPARound1ControlProfile`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinIPARound1Control`: finite-control resource predicates.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaStepToVectorRelSteps`,
  `ipaStepToVectorRelControlProfile`, `ipaStepToDLSteps`, `ipaStepToDLControlProfile`,
  `forkRespondSteps`, `proverToStepSteps`, `proverToStepControlProfile`: lifted finite-control
  profiles.
* `Cslib.Crypto.PrimeOrderGroupFamily.zeroGensStepAdversary`: unconditional collision witness.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaStepSlack_lt_one`, `.ipaRound1Slack_lt_one`.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinDiscreteLogControl_ipaStepToDLAdversary`,
  `.ipaStepSound_succWithin_of_control`, `.negligible_ipaStepSound_of_controlWithin`.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinIPAStepControl_proverToStepAdversary`,
  `.ipaTreeExtractFail_succWithin_of_control`, `.pow_four_ipaRound1Accept_le_of_control`,
  `.succProbability_ipaRound1Accept_pow_four_of_controlWithin`.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_discreteLogControlWithin_of_ipaStepAdversary`,
  `.inv_sq_sub_le_succProbability_ipaStepSoundGame`, `.not_ipaStepSound_succWithin_const`,
  `.ipaTreeExtractSuccGame_eq_zero_of_order_le_seven`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped ENNReal NNReal BigOperators

/-! ## Concrete slack bounds and `< 1` regimes -/

/-- Concrete single-step 4-transcript IPA soundness slack
`1 / m + 3 * (2 * 2 ^ (k n + 1) + 1) / 2 ^ n` against group-order lower bound `m`. -/
@[expose] noncomputable def ipaStepSlack (n m : ℕ) (k : ℕ → ℕ) : ℝ≥0 :=
  (m : ℝ≥0)⁻¹ + 3 * ((2 * 2 ^ (k n + 1) + 1 : ℕ) : ℝ≥0) / 2 ^ n

/-- Concrete 1-round (`2 → 1`) tree-forking challenge-collision slack
`12 / (m - 1) + 4 / 2 ^ n` against group-order lower bound `m`. -/
@[expose] noncomputable def ipaRound1Slack (n m : ℕ) : ℝ≥0 :=
  (12 : ℝ≥0) / ((m - 1 : ℕ) : ℝ≥0) + (4 : ℝ≥0) / 2 ^ n

/-- When `2 ≤ m` and `6 * (2 * 2 ^ (k n + 1) + 1) < 2 ^ n`, `ipaStepSlack n m k` is strictly below
`1`. -/
theorem ipaStepSlack_lt_one {n m : ℕ} {k : ℕ → ℕ} (hm : 2 ≤ m)
    (hn : 6 * (2 * 2 ^ (k n + 1) + 1) < 2 ^ n) :
    ipaStepSlack n m k < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, ipaStepSlack]
  push_cast
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hm_real
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2 : 3 * (2 * (2 : ℝ) ^ (k n + 1) + 1) / 2 ^ n < 1 / 2 := by
    rw [div_lt_div_iff₀ hpow (by norm_num)]
    cast_linarith
  linarith

/-- When `25 ≤ m` and `4 ≤ n`, `ipaRound1Slack n m` is strictly below `1`. -/
theorem ipaRound1Slack_lt_one {n m : ℕ} (hm : 25 ≤ m) (hn : 4 ≤ n) :
    ipaRound1Slack n m < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, ipaRound1Slack]
  have hm_sub : (((m - 1 : ℕ) : ℝ≥0) : ℝ) = (m : ℝ) - 1 := by
    rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_one]
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow, hm_sub]
  have hm_real : (24 : ℝ) ≤ (m : ℝ) - 1 := by
    cast_linarith
  have h1 : (12 : ℝ) / ((m : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
    have hpow_nat : 16 ≤ 2 ^ n :=
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast hpow_nat
  have h2 : (4 : ℝ) / 2 ^ n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

variable (F : PrimeOrderGroupFamily)

/-! ## Finite-control admissibility predicates -/

/-- A single-step 4-transcript IPA adversary over `F` runs within finite-control profile `B`. -/
abbrev WithinIPAStepControl (n : ℕ) (B : ControlProfile)
    (adversary : F.IPAStepAdversary) : Prop :=
  WithinControlProfile (encProd encUnary (encProd F.encDesc encIPAGensWord))
    encIPAStepTranscriptWord n B fun p => adversary p.1 p.2

/-- Every uniform strict-PPT single-step IPA adversary admits a fixed polynomially bounded
finite-control profile across all security parameters `n`. -/
theorem IPAStepAdversary.IsPPT.exists_withinIPAStepControl {F : PrimeOrderGroupFamily}
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ ∀ n, F.WithinIPAStepControl n B A :=
  exists_withinControlProfile_of_isPPTOn hA

/-- Joint finite-control profile for a two-stage 1-round (`2 → 1`) prover `(commit, respond)`. -/
@[ext] structure IPARound1ControlProfile where
  /-- Finite-control profile for `commit`. -/
  commit : ControlProfile
  /-- Finite-control profile for `respond`. -/
  respond : ControlProfile

/-- A two-stage 1-round (`2 → 1`) IPA prover over `F` runs within finite-control profile `B`. -/
abbrev WithinIPARound1Control (n : ℕ) (B : IPARound1ControlProfile)
    (P : F.IPARound1Prover) : Prop :=
  WithinControlProfile (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits (encProd encIPARoundWord encBits)) n B.commit
      (fun ⟨m, inp⟩ => P.commit m inp) ∧
    WithinControlProfile
      (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord)) (encProd encBits encNat))
      encIPAWitnessWord n B.respond (fun ⟨⟨m, inp⟩, ⟨st, x⟩⟩ => P.respond m inp st x)

/-- Every uniform strict-PPT 1-round IPA prover admits fixed polynomially bounded finite-control
profiles for `commit` and `respond` across all `n`. -/
theorem IPARound1Prover.IsPPT.exists_withinIPARound1Control {F : PrimeOrderGroupFamily}
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ B : IPARound1ControlProfile,
      PolynomiallyBounded B.commit.profile ∧
      PolynomiallyBounded B.respond.profile ∧
      ∀ n, F.WithinIPARound1Control n B P := by
  obtain ⟨Bc, hcB, hcW⟩ := exists_withinControlProfile_of_isPPTOn hP.1
  obtain ⟨Br, hrB, hrW⟩ := exists_withinControlProfile_of_isPPTOn hP.2
  exact ⟨⟨Bc, Br⟩, hcB, hrB, fun n => ⟨hcW n, hrW n⟩⟩

/-! ## Finite-control single-step 4-transcript soundness -/

/-- Step schedule lifting a `WithinIPAStepControl` bound into `WithinVectorRelControl` via
`ipaGensFromList` and `ipaExtractStepWord`. -/
@[expose] def ipaStepToVectorRelSteps (c₁ d₁ c₂ d₂ : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (fun m => 3 * gluePoly c₁ d₁ m + stepEnvelope t (gluePoly c₁ d₁ m) + 4)
    (fun m => gluePoly c₂ d₂ m)

/-- Finite-control profile lifted from `WithinIPAStepControl` to `WithinVectorRelControl`. -/
@[expose] def ipaStepToVectorRelControlProfile (kGlue sGlue c₁ d₁ c₂ d₂ : ℕ)
    (B : ControlProfile) : ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := ipaStepToVectorRelSteps c₁ d₁ c₂ d₂ B.profile

/-- Combined step schedule lifting `WithinIPAStepControl` through `ipaStepToDLAdversary`. -/
@[expose] def ipaStepToDLSteps (cv₁ dv₁ cv₂ dv₂ cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ : ℕ)
    (t : ℕ → ℕ) : ℕ → ℕ :=
  vectorRelToDLSteps cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ (ipaStepToVectorRelSteps cv₁ dv₁ cv₂ dv₂ t)

/-- Combined profile lifting `WithinIPAStepControl` through `ipaStepToDLAdversary`. -/
@[expose] def ipaStepToDLControlProfile
    (kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ : ℕ)
    (B : ControlProfile) : ControlProfile :=
  vectorRelToDLControlProfile kDL sDL cd₁ dd₁ cd₂ dd₂ cd₃ dd₃
    (ipaStepToVectorRelControlProfile kVec sVec cv₁ dv₁ cv₂ dv₂ B)

/-- `ipaStepToDLSteps` preserves polynomial boundedness. -/
theorem polynomiallyBounded_ipaStepToDLSteps
    {cv₁ dv₁ cv₂ dv₂ cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ : ℕ} {t : ℕ → ℕ}
    (ht : Cslib.PolynomiallyBounded t) :
    Cslib.PolynomiallyBounded (ipaStepToDLSteps cv₁ dv₁ cv₂ dv₂ cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ t) := by
  have hg₁ := polynomiallyBounded_gluePoly cv₁ dv₁
  have hvec : Cslib.PolynomiallyBounded (ipaStepToVectorRelSteps cv₁ dv₁ cv₂ dv₂ t) :=
    polynomiallyBounded_seqTime
      ((((Cslib.PolynomiallyBounded.const 3).mul hg₁).add
        ((polynomiallyBounded_stepEnvelope ht).comp hg₁)).add (.const 4))
      (polynomiallyBounded_gluePoly cv₂ dv₂)
  exact polynomiallyBounded_vectorRelToDLSteps hvec

private noncomputable def ipaStepVecAdapter (k : ℕ → ℕ) (A : F.IPAStepAdversary) :
    F.VectorRelAdversary := fun n inp => do
  let gw := ipaGensFromList (2 ^ (k n + 1)) inp.2
  let tr ← A n (inp.1, gw)
  return (F.ipaExtractStepWord inp.1
    (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
    (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
    (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
    (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.elim
    ⟨0, []⟩ fun rel => ⟨0, rel.a ++ rel.b ++ [rel.z]⟩

private theorem ipaStepVecAdapter_prep {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × F.Desc × List (List Bool) =>
        (p.1, (p.2.1, ipaGensFromList (2 ^ (k p.1 + 1)) p.2.2)))
      (encProd encUnary (encProd F.encDesc (encList encBits)))
      (encProd encUnary (encProd F.encDesc encIPAGensWord)) := by
  have hk1 : ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
    (by polytime : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary).of_enc_eq
      fun n => by rw [Nat.pow_succ, Nat.mul_comm]
  realize_ppt [ipaGensFromList]

private theorem ipaStepVecAdapter_post :
    ComputableInPolyTime
      (fun r : F.Desc × IPAStepTranscriptWord =>
        (F.ipaExtractStepWord r.1
          (r.2.challenges.getD 0 0) (r.2.challenges.getD 1 0)
          (r.2.challenges.getD 2 0) (r.2.challenges.getD 3 0)
          (r.2.witnesses.getD 0 ⟨[], []⟩) (r.2.witnesses.getD 1 ⟨[], []⟩)
          (r.2.witnesses.getD 2 ⟨[], []⟩) (r.2.witnesses.getD 3 ⟨[], []⟩)).relation?.elim
          ⟨0, []⟩ fun rel => ⟨0, rel.a ++ rel.b ++ [rel.z]⟩)
      (encProd F.encDesc encIPAStepTranscriptWord) encVectorRelWord := by
  have _ := F.computableInPolyTime_ipaExtractStepWord
    (enc := encProd F.encDesc encIPAStepTranscriptWord)
    (d := fun r => r.1) (x0 := fun r => r.2.challenges.getD 0 0)
    (x1 := fun r => r.2.challenges.getD 1 0) (x2 := fun r => r.2.challenges.getD 2 0)
    (x3 := fun r => r.2.challenges.getD 3 0)
    (w0 := fun r => r.2.witnesses.getD 0 ⟨[], []⟩)
    (w1 := fun r => r.2.witnesses.getD 1 ⟨[], []⟩)
    (w2 := fun r => r.2.witnesses.getD 2 ⟨[], []⟩)
    (w3 := fun r => r.2.witnesses.getD 3 ⟨[], []⟩)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt

private theorem exists_withinVectorRelControl_ipaStepVecAdapter {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ kVec sVec cv₁ dv₁ cv₂ dv₂ : ℕ, 1 ≤ cv₁ ∧ 1 ≤ dv₁ ∧ 1 ≤ cv₂ ∧ 1 ≤ dv₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : F.IPAStepAdversary),
        F.WithinIPAStepControl n B A →
        F.WithinVectorRelControl n
          (ipaStepToVectorRelControlProfile kVec sVec cv₁ dv₁ cv₂ dv₂ B)
          (F.ipaStepVecAdapter k A) := by
  have hkeep : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) => p.2.1)
      (encProd encUnary (encProd F.encDesc (encList encBits))) F.encDesc := by realize_ppt
  obtain ⟨tk, sk, ck, dk, _, _, hkf⟩ := exists_keep_controlTime hkeep
  obtain ⟨tp, sp, cp, dp, _, _, hpf⟩ := exists_prepare_controlTime (F.ipaStepVecAdapter_prep hk)
  obtain ⟨t₂, s₂, cv₂, dv₂, hcv₂, hdv₂, h2⟩ := exists_pure_controlTime F.ipaStepVecAdapter_post
  refine ⟨t₂ + (tk + (tp + 2)) + 2, (sk + (sp + compOverheadStates)) + s₂ + compOverheadStates,
    ck + cp, dk + dp, cv₂, dv₂, by omega, by omega, hcv₂, hdv₂, fun n B A hA => ?_⟩
  have h1k : ComputesInControlTimeOn (encProd encUnary (encProd F.encDesc (encList encBits)))
      (encProd F.encDesc encIPAStepTranscriptWord) (tk + (B.tapes + tp + 2))
      (sk + (sp + B.states + compOverheadStates))
      (fun p => 3 * gluePoly (ck + cp) (dk + dp)
          ((encProd encUnary (encProd F.encDesc (encList encBits))) p).length +
        stepEnvelope B.profile (gluePoly (ck + cp) (dk + dp)
          ((encProd encUnary (encProd F.encDesc (encList encBits))) p).length) + 4)
      (fun p =>
        (fun tr => (p.2.1, tr)) <$> A p.1 (p.2.1, ipaGensFromList (2 ^ (k p.1 + 1)) p.2.2)) :=
    (hkf (hpf hA)).mono le_rfl le_rfl fun p => by
      have ha := gluePoly_mono (Nat.le_add_right ck cp) (Nat.le_add_right dk dp)
        (le_refl ((encProd encUnary (encProd F.encDesc (encList encBits))) p).length)
      have hb := gluePoly_mono (Nat.le_add_left cp ck) (Nat.le_add_left dp dk)
        (le_refl ((encProd encUnary (encProd F.encDesc (encList encBits))) p).length)
      have hc := stepEnvelope_mono B.profile hb
      omega
  refine ((h1k.bind_seqTime (t₁ := fun m => 3 * gluePoly (ck + cp) (dk + dp) m +
      stepEnvelope B.profile (gluePoly (ck + cp) (dk + dp) m) + 4)
    (fun _ _ h => gluePoly_mono_right cv₂ dv₂ h) h2).mono ?_ ?_ fun _ => ?_).congr fun _ => ?_
  · dsimp only [ipaStepToVectorRelControlProfile]; omega
  · dsimp only [ipaStepToVectorRelControlProfile]; omega
  · dsimp only [ipaStepToVectorRelControlProfile, ipaStepToVectorRelSteps]; exact le_rfl
  · simp only [ipaStepVecAdapter, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.bind_map, Function.comp_def]

/-- **Finite-control single-step IPA reduction.** Fixed reduction overheads independent of `A`,
`B`, and `n` lift any `WithinIPAStepControl` bound on `A` through `F.ipaStepToDLAdversary k A`. -/
theorem exists_withinDiscreteLogControl_ipaStepToDLAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ : ℕ,
      1 ≤ cv₁ ∧ 1 ≤ dv₁ ∧ 1 ≤ cv₂ ∧ 1 ≤ dv₂ ∧
      1 ≤ cd₁ ∧ 1 ≤ dd₁ ∧ 1 ≤ cd₂ ∧ 1 ≤ dd₂ ∧ 1 ≤ cd₃ ∧ 1 ≤ dd₃ ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : F.IPAStepAdversary),
        F.WithinIPAStepControl n B A →
        F.WithinDiscreteLogControl n
          (ipaStepToDLControlProfile kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ B)
          (F.ipaStepToDLAdversary k A) := by
  have hk1 : ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
    (by polytime : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary).of_enc_eq
      fun n => by rw [Nat.pow_succ, Nat.mul_comm]
  have hlen : ComputableInPolyTime (fun n => 2 * 2 ^ (k n + 1) + 1) encUnary encUnary := by
    polytime
  obtain ⟨kVec, sVec, cv₁, dv₁, cv₂, dv₂, hcv₁, hdv₁, hcv₂, hdv₂, hvec⟩ :=
    F.exists_withinVectorRelControl_ipaStepVecAdapter hk
  obtain ⟨kDL, sDL, cd₁, dd₁, cd₂, dd₂, cd₃, dd₃,
      hcd₁, hdd₁, hcd₂, hdd₂, hcd₃, hdd₃, hdl⟩ :=
    F.exists_withinDiscreteLogControl_vectorRelationToDLAdversary hlen
  refine ⟨kVec, sVec, cv₁, dv₁, cv₂, dv₂, kDL, sDL, cd₁, dd₁, cd₂, dd₂, cd₃, dd₃,
    hcv₁, hdv₁, hcv₂, hdv₂, hcd₁, hdd₁, hcd₂, hdd₂, hcd₃, hdd₃, fun n B A hA => ?_⟩
  refine (hdl n _ _ (hvec n B A hA)).congr fun p => ?_
  exact (F.eval_ipaStepToDLAdversary k A p.1 p.2).symm

/-- **Concrete single-step 4-transcript soundness transfer.** Any `Game.SuccWithin` bound on
`discreteLogGame` with error surface `εDL` transfers concretely to `ipaStepSoundGame` with
lifted finite-control profile and slack `ipaStepSlack n (m n) k`. -/
theorem ipaStepSound_succWithin_of_control {setup : ℕ → PMF F.Desc}
    {k m : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL) :
    ∃ kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ : ℕ,
      1 ≤ cv₁ ∧ 1 ≤ dv₁ ∧ 1 ≤ cv₂ ∧ 1 ≤ dv₂ ∧
      1 ≤ cd₁ ∧ 1 ≤ dd₁ ∧ 1 ≤ cd₂ ∧ 1 ≤ dd₂ ∧ 1 ≤ cd₃ ∧ 1 ≤ dd₃ ∧
      Game.SuccWithin (F.ipaStepSoundGame setup k) (WithinIPAStepControl F)
        fun n B => εDL n (ipaStepToDLControlProfile
          kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ B) +
          ipaStepSlack n (m n) k := by
  obtain ⟨kVec, sVec, cv₁, dv₁, cv₂, dv₂, kDL, sDL, cd₁, dd₁, cd₂, dd₂, cd₃, dd₃,
      hcv₁, hdv₁, hcv₂, hdv₂, hcd₁, hdd₁, hcd₂, hdd₂, hcd₃, hdd₃, hlift⟩ :=
    F.exists_withinDiscreteLogControl_ipaStepToDLAdversary hk
  refine ⟨kVec, sVec, cv₁, dv₁, cv₂, dv₂, kDL, sDL, cd₁, dd₁, cd₂, dd₂, cd₃, dd₃,
    hcv₁, hdv₁, hcv₂, hdv₂, hcd₁, hdd₁, hcd₂, hdd₂, hcd₃, hdd₃, fun n B A hA => ?_⟩
  have hbd := F.succProbability_ipaStepSoundGame_le setup k A n (m n) (hm0 n) (hm n)
  have hdl := NNReal.coe_le_coe.mpr (hdlog n _ (F.ipaStepToDLAdversary k A) (hlift n B A hA))
  rw [← NNReal.coe_le_coe]
  have hslack : (ipaStepSlack n (m n) k : ℝ) =
      (m n : ℝ)⁻¹ + 3 * (2 * (2 : ℝ) ^ (k n + 1) + 1) / (2 : ℝ) ^ n := by
    simp only [ipaStepSlack]
    push_cast
    rfl
  rw [NNReal.coe_add, hslack]
  rw [one_div] at hbd
  linarith

/-- Recover asymptotic single-step 4-transcript soundness from `WithinDiscreteLogControl`
bounds whose error surface is negligible for every polynomially bounded step profile. -/
theorem negligible_ipaStepSound_of_controlWithin {setup : ℕ → PMF F.Desc}
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaStepSoundGame setup k A n) :=
  (F.discreteLog_of_controlWithin hdlog hneg).negligible_ipaStepSoundGame hk hA

/-! ## Finite-control 1-round (`2 → 1`) tree-forking extraction -/

private lemma mono_prepRespond (c d : ℕ) (t : ℕ → ℕ) :
    Monotone (fun m => 3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) :=
  fun _ _ h => by
    have ha := gluePoly_mono_right c d h
    have hb := stepEnvelope_mono t ha
    dsimp only
    omega

private lemma polynomiallyBounded_prepRespond {c d : ℕ} {t : ℕ → ℕ}
    (ht : Cslib.PolynomiallyBounded t) :
    Cslib.PolynomiallyBounded (fun m => 3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) :=
  (((Cslib.PolynomiallyBounded.const 3).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add (.const 4)

/-- Single forked `P.respond` step schedule. -/
@[expose] def forkRespondSteps (cr dr cf df : ℕ) (tr : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => 3 * gluePoly cr dr m + stepEnvelope tr (gluePoly cr dr m) + 4)
    (fun m => gluePoly cf df m)

/-- Step schedule lifting a 1-round prover profile `(Bc, Br)` through `proverToStepAdversary`. -/
@[expose] def proverToStepSteps (cc dc cs ds cr dr cPost dPost cf df : ℕ)
    (tc tr : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => 2 * gluePoly cc dc m + stepEnvelope tc (gluePoly cc dc m) + 4)
    (seqTime (fun m => 3 * gluePoly cs ds m)
      (seqTime
        (seqTime (forkRespondSteps cr dr cPost dPost tr)
          (seqTime (forkRespondSteps cr dr cPost dPost tr)
            (seqTime (forkRespondSteps cr dr cPost dPost tr)
              (forkRespondSteps cr dr cPost dPost tr))))
        (fun m => gluePoly cf df m)))

/-- Finite-control profile lifted from `IPARound1ControlProfile` through `proverToStepAdversary`. -/
@[expose] def proverToStepControlProfile
    (kGlue sGlue cc dc cs ds cr dr cPost dPost cf df : ℕ)
    (B : IPARound1ControlProfile) : ControlProfile where
  tapes := B.commit.tapes + 4 * B.respond.tapes + kGlue
  states := B.commit.states + 4 * B.respond.states + sGlue
  profile := proverToStepSteps cc dc cs ds cr dr cPost dPost cf df B.commit.profile
    B.respond.profile

/-- `proverToStepSteps` preserves polynomial boundedness whenever `tc` and `tr` are polynomially
bounded. -/
theorem polynomiallyBounded_proverToStepSteps
    {cc dc cs ds cr dr cPost dPost cf df : ℕ} {tc tr : ℕ → ℕ}
    (htc : Cslib.PolynomiallyBounded tc) (htr : Cslib.PolynomiallyBounded tr) :
    Cslib.PolynomiallyBounded (proverToStepSteps cc dc cs ds cr dr cPost dPost cf df tc tr) := by
  have hc :=
    (((Cslib.PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly cc dc)).add
      ((polynomiallyBounded_stepEnvelope htc).comp (polynomiallyBounded_gluePoly cc dc))).add
        (.const 4)
  have hs := (Cslib.PolynomiallyBounded.const 3).mul (polynomiallyBounded_gluePoly cs ds)
  have hr := polynomiallyBounded_seqTime
    (polynomiallyBounded_prepRespond (c := cr) (d := dr) htr)
    (polynomiallyBounded_gluePoly cPost dPost)
  exact polynomiallyBounded_seqTime hc (polynomiallyBounded_seqTime hs
    (polynomiallyBounded_seqTime
      (polynomiallyBounded_seqTime hr (polynomiallyBounded_seqTime hr
        (polynomiallyBounded_seqTime hr hr)))
      (polynomiallyBounded_gluePoly cf df)))

private theorem proverToStep_commit_stage :
    ∃ kc sc cc dc : ℕ, 1 ≤ cc ∧ 1 ≤ dc ∧
      ∀ (B : IPARound1ControlProfile) (n : ℕ) (P : F.IPARound1Prover),
        F.WithinIPARound1Control n B P →
        ComputesInControlTimeOn
          (encProd encUnary (encProd F.encDesc encIPAGensWord))
          (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
            (encProd encBits (encProd encIPARoundWord encBits)))
          (B.commit.tapes + kc) (B.commit.states + sc)
          (fun p => 2 * gluePoly cc dc
              ((encProd encUnary (encProd F.encDesc encIPAGensWord)) p).length +
            stepEnvelope B.commit.profile (gluePoly cc dc
              ((encProd encUnary (encProd F.encDesc encIPAGensWord)) p).length) + 4)
          (fun p => (fun cm => (p, cm)) <$> P.commit p.1 p.2) := by
  obtain ⟨tk, sk, ck, dk, _, _, hk⟩ := exists_keep_controlTime
    (ComputableInPolyTime.of_eq (f := id)
      (encIn := encProd encUnary (encProd F.encDesc encIPAGensWord)) fun _ => rfl)
  refine ⟨tk, sk, ck + 1, dk + 1, by omega, by omega, fun B n P hP => ?_⟩
  refine ((hk hP.1).mono (by omega) (by omega) fun p => ?_).congr fun _ => rfl
  have h1 := gluePoly_mono (Nat.le_add_right ck 1) (Nat.le_add_right dk 1)
    (le_refl ((encProd encUnary (encProd F.encDesc encIPAGensWord)) p).length)
  have h2 := gluePoly_mono (Nat.le_add_left 1 ck) (Nat.le_add_left 1 dk)
    (le_refl ((encProd encUnary (encProd F.encDesc encIPAGensWord)) p).length)
  have h3 := stepEnvelope_mono B.commit.profile h2
  have h4 := le_stepEnvelope B.commit.profile
    (show ((encProd encUnary (encProd F.encDesc encIPAGensWord)) p).length ≤
        gluePoly 1 1 ((encProd encUnary (encProd F.encDesc encIPAGensWord)) p).length by
      simp [gluePoly])
  omega

private abbrev Round1ForkState (F : PrimeOrderGroupFamily) :=
  ((ℕ × F.Desc × IPAGensWord) × (List Bool × IPARoundWord × List Bool)) ×
    (List ℕ × List IPAWitnessWord)

private def encRound1ForkState (F : PrimeOrderGroupFamily) :
    Round1ForkState F ↪ List Bool :=
  encProd
    (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits (encProd encIPARoundWord encBits)))
    (encProd (encList encNat) (encList encIPAWitnessWord))

private theorem proverToStep_sample_stage :
    ∃ ks ss cs ds : ℕ, 1 ≤ cs ∧ 1 ≤ ds ∧
      ComputesInControlTimeOn
        (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
          (encProd encBits (encProd encIPARoundWord encBits)))
        (encRound1ForkState F) ks ss
        (fun z => 3 * gluePoly cs ds
          ((encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
            (encProd encBits (encProd encIPARoundWord encBits))) z).length)
        (fun z =>
          let q := F.order z.1.2.1
          (fun xs => (z, [xs.getD 0 0 % q, xs.getD 1 0 % q,
            xs.getD 2 0 % q, xs.getD 3 0 % q], [])) <$>
            OracleComp.replicate 4 (F.sampleNonzeroExp z.1.1 z.1.2.1)) := by
  let EC := encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
    (encProd encBits (encProd encIPARoundWord encBits))
  have hs : IsPPTOn EC (encList encNat) (fun z =>
      OracleComp.replicate 4 (F.sampleNonzeroExp z.1.1 z.1.2.1)) := by
    dsimp only [EC]; realize_ppt
  have hmap : ComputableInPolyTime
      (fun r : ((ℕ × F.Desc × IPAGensWord) × (List Bool × IPARoundWord × List Bool)) × List ℕ =>
        let q := F.order r.1.1.2.1
        (r.1, [r.2.getD 0 0 % q, r.2.getD 1 0 % q, r.2.getD 2 0 % q, r.2.getD 3 0 % q],
          ([] : List IPAWitnessWord)))
      (encProd EC (encList encNat)) (encRound1ForkState F) := by
    dsimp only [EC, encRound1ForkState]; realize_ppt
  obtain ⟨t₁, s₁, c₁, d₁, _, _, h1⟩ := exists_keep_ppt_controlTime hs
  obtain ⟨t₂, s₂, c₂, d₂, _, _, h2⟩ := exists_pure_controlTime hmap
  dsimp only [EC] at h1 h2
  have ht_poly : Cslib.PolynomiallyBounded
      (seqTime (fun m => 2 * gluePoly c₁ d₁ m) (fun m => gluePoly c₂ d₂ m)) :=
    polynomiallyBounded_seqTime
      ((Cslib.PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c₁ d₁))
      (polynomiallyBounded_gluePoly c₂ d₂)
  obtain ⟨cs, ds, hcs, hds, hle⟩ := exists_le_gluePoly ht_poly
  refine ⟨t₂ + t₁ + 2, s₁ + s₂ + compOverheadStates, cs, ds, hcs, hds, ?_⟩
  refine ((ComputesInControlTimeOn.bind_seqTime (t₁ := fun m => 2 * gluePoly c₁ d₁ m)
      (t₂ := fun m => gluePoly c₂ d₂ m)
      (fun _ _ h => gluePoly_mono_right c₂ d₂ h) h1 h2).mono
    le_rfl le_rfl fun z => ?_).congr fun z => ?_
  · have hz := hle ((encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
        (encProd encBits (encProd encIPARoundWord encBits))) z).length
    omega
  · simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
      Function.comp_def]
    rfl

private noncomputable def forkRespondStep (P : F.IPARound1Prover) (j : ℕ)
    (st : Round1ForkState F) : ProbComp (Round1ForkState F) := do
  let w ← P.respond st.1.1.1 st.1.1.2 st.1.2.2.2 (st.2.1.getD j 0)
  return (st.1, st.2.1, st.2.2 ++ [w])

private theorem proverToStep_respond_prep (j : ℕ) :
    ComputableInPolyTime
      (fun st : Round1ForkState F => (st.1.1, (st.1.2.2.2, st.2.1.getD j 0)))
      (encRound1ForkState F)
      (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord)) (encProd encBits encNat)) := by
  have _ : ComputableInPolyTime (fun _ : Round1ForkState F => j)
      (encRound1ForkState F) encNat :=
    ComputableInPolyTime.const j
  dsimp only [encRound1ForkState]
  realize_ppt

private theorem proverToStep_respond_post :
    ComputableInPolyTime
      (fun p : Round1ForkState F × IPAWitnessWord => (p.1.1, p.1.2.1, p.1.2.2 ++ [p.2]))
      (encProd (encRound1ForkState F) encIPAWitnessWord) (encRound1ForkState F) := by
  dsimp only [encRound1ForkState]
  realize_ppt

private theorem proverToStep_respond_stage (j : ℕ) :
    ∃ kj sj cj dj cPost dPost : ℕ, 1 ≤ cj ∧ 1 ≤ dj ∧ 1 ≤ cPost ∧ 1 ≤ dPost ∧
      ∀ (B : IPARound1ControlProfile) (n : ℕ) (P : F.IPARound1Prover),
        F.WithinIPARound1Control n B P →
        ComputesInControlTimeOn (encRound1ForkState F) (encRound1ForkState F)
          (B.respond.tapes + kj) (B.respond.states + sj)
          (fun st => forkRespondSteps cj dj cPost dPost B.respond.profile
            (encRound1ForkState F st).length)
          (F.forkRespondStep P j) := by
  have hkeep : ComputableInPolyTime (fun st : Round1ForkState F => st) (encRound1ForkState F)
      (encRound1ForkState F) := ComputableInPolyTime.of_eq fun _ => rfl
  obtain ⟨tk, sk, ck, dk, _, _, hk⟩ := exists_keep_controlTime hkeep
  obtain ⟨tp, sp, cp, dp, _, _, hp⟩ :=
    exists_prepare_controlTime (F.proverToStep_respond_prep j)
  obtain ⟨tf, sf, cPost, dPost, hcP, hdP, hf⟩ :=
    exists_pure_controlTime F.proverToStep_respond_post
  refine ⟨tf + (tk + (tp + 2)) + 2, (sk + (sp + compOverheadStates)) + sf + compOverheadStates,
    ck + cp, dk + dp, cPost, dPost, by omega, by omega, hcP, hdP, fun B n P hP => ?_⟩
  have hkr : ComputesInControlTimeOn (encRound1ForkState F)
      (encProd (encRound1ForkState F) encIPAWitnessWord)
      (B.respond.tapes + (tk + (tp + 2))) (B.respond.states + (sk + (sp + compOverheadStates)))
      (fun st => 3 * gluePoly (ck + cp) (dk + dp) (encRound1ForkState F st).length +
        stepEnvelope B.respond.profile
          (gluePoly (ck + cp) (dk + dp) (encRound1ForkState F st).length) + 4)
      (fun st => (fun w => (st, w)) <$>
        P.respond st.1.1.1 st.1.1.2 st.1.2.2.2 (st.2.1.getD j 0)) :=
    (hk (hp hP.2)).mono (by omega) (by omega) fun st => by
      have ha := gluePoly_mono (Nat.le_add_right ck cp) (Nat.le_add_right dk dp)
        (le_refl (encRound1ForkState F st).length)
      have hb := gluePoly_mono (Nat.le_add_left cp ck) (Nat.le_add_left dp dk)
        (le_refl (encRound1ForkState F st).length)
      have hc := stepEnvelope_mono B.respond.profile hb
      omega
  have hcomb := ComputesInControlTimeOn.bind_seqTime
    (t₁ := fun m => 3 * gluePoly (ck + cp) (dk + dp) m +
      stepEnvelope B.respond.profile (gluePoly (ck + cp) (dk + dp) m) + 4)
    (t₂ := fun m => gluePoly cPost dPost m)
    (fun _ _ h => gluePoly_mono_right cPost dPost h) hkr hf
  refine (hcomb.mono (by omega) (by omega) fun _ => le_rfl).congr fun _ => ?_
  simp only [forkRespondStep, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_map, Function.comp_def]

private theorem proverToStep_fork4_stage :
    ∃ kf sf cr dr cPost dPost : ℕ, 1 ≤ cr ∧ 1 ≤ dr ∧ 1 ≤ cPost ∧ 1 ≤ dPost ∧
      ∀ (B : IPARound1ControlProfile) (n : ℕ) (P : F.IPARound1Prover),
        F.WithinIPARound1Control n B P →
        ComputesInControlTimeOn (encRound1ForkState F) (encRound1ForkState F)
          (4 * B.respond.tapes + kf) (4 * B.respond.states + sf)
          (fun st =>
            (seqTime (forkRespondSteps cr dr cPost dPost B.respond.profile)
              (seqTime (forkRespondSteps cr dr cPost dPost B.respond.profile)
                (seqTime (forkRespondSteps cr dr cPost dPost B.respond.profile)
                  (forkRespondSteps cr dr cPost dPost B.respond.profile))))
              (encRound1ForkState F st).length)
          (fun st => F.forkRespondStep P 0 st >>= F.forkRespondStep P 1 >>=
            F.forkRespondStep P 2 >>= F.forkRespondStep P 3) := by
  obtain ⟨k0, s0, c0, d0, p0, q0, _, _, _, _, hr0⟩ := F.proverToStep_respond_stage 0
  obtain ⟨k1, s1, c1, d1, p1, q1, _, _, _, _, hr1⟩ := F.proverToStep_respond_stage 1
  obtain ⟨k2, s2, c2, d2, p2, q2, _, _, _, _, hr2⟩ := F.proverToStep_respond_stage 2
  obtain ⟨k3, s3, c3, d3, p3, q3, _, _, _, _, hr3⟩ := F.proverToStep_respond_stage 3
  let cr := c0 + c1 + c2 + c3
  let dr := d0 + d1 + d2 + d3
  let cPost := p0 + p1 + p2 + p3
  let dPost := q0 + q1 + q2 + q3
  refine ⟨k0 + k1 + k2 + k3 + 6, s0 + s1 + s2 + s3 + 3 * compOverheadStates,
    cr, dr, cPost, dPost, by omega, by omega, by omega, by omega, fun B n P hP => ?_⟩
  let step := forkRespondSteps cr dr cPost dPost B.respond.profile
  have hstep : Monotone step :=
    seqTime_mono (mono_prepRespond cr dr B.respond.profile)
      (fun _ _ h => gluePoly_mono_right cPost dPost h)
  have monoStep {tapes states c d p q}
      {prog : Round1ForkState F → ProbComp (Round1ForkState F)}
      (hc : c ≤ cr) (hd : d ≤ dr) (hp : p ≤ cPost) (hq : q ≤ dPost)
      (hr : ComputesInControlTimeOn (encRound1ForkState F) (encRound1ForkState F)
        tapes states (fun st => forkRespondSteps c d p q B.respond.profile
          (encRound1ForkState F st).length) prog) :
      ComputesInControlTimeOn (encRound1ForkState F) (encRound1ForkState F)
        tapes states (fun st => step (encRound1ForkState F st).length) prog :=
    hr.mono le_rfl le_rfl fun st => seqTime_le
      (t₁ := fun m => 3 * gluePoly c d m + stepEnvelope B.respond.profile (gluePoly c d m) + 4)
      (t₂ := fun m => gluePoly p q m)
      (t₁' := fun m => 3 * gluePoly cr dr m + stepEnvelope B.respond.profile (gluePoly cr dr m) + 4)
      (t₂' := fun m => gluePoly cPost dPost m)
      (fun m => by
        have ha := gluePoly_mono hc hd (le_refl m)
        have hb := stepEnvelope_mono B.respond.profile ha
        omega)
      (fun m => gluePoly_mono hp hq (le_refl m))
      (fun _ _ h => gluePoly_mono_right cPost dPost h) _
  have m0 := monoStep (by omega) (by omega) (by omega) (by omega) (hr0 B n P hP)
  have m1 := monoStep (by omega) (by omega) (by omega) (by omega) (hr1 B n P hP)
  have m2 := monoStep (by omega) (by omega) (by omega) (by omega) (hr2 B n P hP)
  have m3 := monoStep (by omega) (by omega) (by omega) (by omega) (hr3 B n P hP)
  have h23 := m2.bind_seqTime hstep m3
  have h123 := m1.bind_seqTime (seqTime_mono hstep hstep) h23
  have h0123 := m0.bind_seqTime (seqTime_mono hstep (seqTime_mono hstep hstep)) h123
  refine (h0123.mono (by omega) (by omega) fun _ => le_rfl).congr fun _ => ?_
  simp only [ProbComp.eval_bind, PMF.bind_bind]

/-- **Finite-control 1-round (`2 → 1`) prover-forking lift.** Fixed reduction overheads independent
of `P`, `B`, and `n` lift any `WithinIPARound1Control` prover profile through
`F.proverToStepAdversary P`. -/
theorem exists_withinIPAStepControl_proverToStepAdversary :
    ∃ kGlue sGlue cc dc cs ds cr dr cPost dPost cf df : ℕ,
      1 ≤ cc ∧ 1 ≤ dc ∧ 1 ≤ cs ∧ 1 ≤ ds ∧ 1 ≤ cr ∧ 1 ≤ dr ∧
      1 ≤ cPost ∧ 1 ≤ dPost ∧ 1 ≤ cf ∧ 1 ≤ df ∧
      ∀ (n : ℕ) (B : IPARound1ControlProfile) (P : F.IPARound1Prover),
        F.WithinIPARound1Control n B P →
        F.WithinIPAStepControl n
          (proverToStepControlProfile kGlue sGlue cc dc cs ds cr dr cPost dPost cf df B)
          (F.proverToStepAdversary P) := by
  obtain ⟨kc, sc, cc, dc, hcc, hdc, hc⟩ := F.proverToStep_commit_stage
  obtain ⟨ks, ss, cs, ds, hcs, hds, hs⟩ := F.proverToStep_sample_stage
  obtain ⟨kf, sf, cr, dr, cPost, dPost, hcr, hdr, hcP, hdP, hf4⟩ := F.proverToStep_fork4_stage
  have hfin : ComputableInPolyTime
      (fun st : Round1ForkState F =>
        (⟨st.1.2.1, st.1.2.2.1, st.2.1, st.2.2⟩ : IPAStepTranscriptWord))
      (encRound1ForkState F) encIPAStepTranscriptWord := by
    dsimp only [encRound1ForkState]; realize_ppt
  obtain ⟨tf, sf', cf, df, hcf, hdf, hfinC⟩ := exists_pure_controlTime hfin
  refine ⟨tf + (kf + (ks + kc + 2) + 2) + 2,
    sc + ss + sf + sf' + 3 * compOverheadStates,
    cc, dc, cs, ds, cr, dr, cPost, dPost, cf, df,
    hcc, hdc, hcs, hds, hcr, hdr, hcP, hdP, hcf, hdf, fun n B P hP => ?_⟩
  dsimp only [WithinIPAStepControl, WithinControlProfile, proverToStepControlProfile]
  let step := forkRespondSteps cr dr cPost dPost B.respond.profile
  have hstep : Monotone step :=
    seqTime_mono (mono_prepRespond cr dr B.respond.profile)
      (fun _ _ h => gluePoly_mono_right cPost dPost h)
  have hF := ComputesInControlTimeOn.bind_seqTime
    (t₁ := seqTime step (seqTime step (seqTime step step)))
    (t₂ := fun m => gluePoly cf df m)
    (fun _ _ h => gluePoly_mono_right cf df h) (hf4 B n P hP) hfinC
  have hmF : Monotone (seqTime
      (seqTime step (seqTime step (seqTime step step))) (fun m => gluePoly cf df m)) :=
    seqTime_mono (seqTime_mono hstep (seqTime_mono hstep (seqTime_mono hstep hstep)))
      (fun _ _ h => gluePoly_mono_right cf df h)
  have hsF := ComputesInControlTimeOn.bind_seqTime
    (t₁ := fun m => 3 * gluePoly cs ds m)
    (t₂ := seqTime (seqTime step (seqTime step (seqTime step step)))
      (fun m => gluePoly cf df m))
    hmF hs hF
  have hmsF : Monotone (seqTime (fun m => 3 * gluePoly cs ds m)
      (seqTime (seqTime step (seqTime step (seqTime step step)))
        (fun m => gluePoly cf df m))) :=
    seqTime_mono (fun _ _ h => Nat.mul_le_mul_left 3 (gluePoly_mono_right cs ds h)) hmF
  have hcsF := ComputesInControlTimeOn.bind_seqTime
    (t₁ := fun m => 2 * gluePoly cc dc m + stepEnvelope B.commit.profile (gluePoly cc dc m) + 4)
    (t₂ := seqTime (fun m => 3 * gluePoly cs ds m)
      (seqTime (seqTime step (seqTime step (seqTime step step)))
        (fun m => gluePoly cf df m)))
    hmsF (hc B n P hP) hsF
  refine (hcsF.mono (by omega) (by omega) fun _ => by
      dsimp only [proverToStepSteps, step]
      exact Nat.le_refl _).congr fun _ => ?_
  simp only [proverToStepAdversary, forkRespondStep, pmf_norm, Function.comp_def,
    List.getD_cons_zero, List.getD_cons_succ, List.nil_append, List.cons_append]

/-- **Concrete 1-round tree-extraction failure bound.** Any `Game.SuccWithin` bound on
`discreteLogGame` transfers concretely to `ipaTreeExtractFailGame` at `proverToStepControlProfile`
with slack `ipaStepSlack n (m n) (fun _ => 0)`. -/
theorem ipaTreeExtractFail_succWithin_of_control {setup : ℕ → PMF F.Desc}
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL) :
    ∃ kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL cd₁ dd₁ cd₂ dd₂ cd₃ dd₃
      kP sP cc dc cs ds cr dr cPost dPost cf df : ℕ,
      1 ≤ cv₁ ∧ 1 ≤ dv₁ ∧ 1 ≤ cv₂ ∧ 1 ≤ dv₂ ∧
      1 ≤ cd₁ ∧ 1 ≤ dd₁ ∧ 1 ≤ cd₂ ∧ 1 ≤ dd₂ ∧ 1 ≤ cd₃ ∧ 1 ≤ dd₃ ∧
      1 ≤ cc ∧ 1 ≤ dc ∧ 1 ≤ cs ∧ 1 ≤ ds ∧ 1 ≤ cr ∧ 1 ≤ dr ∧
      1 ≤ cPost ∧ 1 ≤ dPost ∧ 1 ≤ cf ∧ 1 ≤ df ∧
      Game.SuccWithin (F.ipaTreeExtractFailGame setup) (WithinIPARound1Control F)
        fun n B =>
          εDL n (ipaStepToDLControlProfile kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL
            cd₁ dd₁ cd₂ dd₂ cd₃ dd₃
            (proverToStepControlProfile kP sP cc dc cs ds cr dr cPost dPost cf df B)) +
          ipaStepSlack n (m n) (fun _ => 0) := by
  obtain ⟨kVec, sVec, cv₁, dv₁, cv₂, dv₂, kDL, sDL, cd₁, dd₁, cd₂, dd₂, cd₃, dd₃,
      hcv₁, hdv₁, hcv₂, hdv₂, hcd₁, hdd₁, hcd₂, hdd₂, hcd₃, hdd₃, hstep⟩ :=
    F.ipaStepSound_succWithin_of_control (setup := setup) (k := fun _ => 0) (.const 1) hm0 hm hdlog
  obtain ⟨kP, sP, cc, dc, cs, ds, cr, dr, cPost, dPost, cf, df,
      hcc, hdc, hcs, hds, hcr, hdr, hcP, hdP, hcf, hdf, hprov⟩ :=
    F.exists_withinIPAStepControl_proverToStepAdversary
  refine ⟨kVec, sVec, cv₁, dv₁, cv₂, dv₂, kDL, sDL, cd₁, dd₁, cd₂, dd₂, cd₃, dd₃,
    kP, sP, cc, dc, cs, ds, cr, dr, cPost, dPost, cf, df,
    hcv₁, hdv₁, hcv₂, hdv₂, hcd₁, hdd₁, hcd₂, hdd₂, hcd₃, hdd₃,
    hcc, hdc, hcs, hds, hcr, hdr, hcP, hdP, hcf, hdf, fun n B P hP => ?_⟩
  rw [F.ipaTreeExtractFailGame_eq_ipaStepSoundGame]
  exact hstep n _ (F.proverToStepAdversary P) (hprov n B P hP)

/-- **Concrete 1-round (`2 → 1`) finite-control knowledge extraction bound.** For any
`Game.SuccWithin` discrete-log bound `εDL`, every finite-control prover `P` under `B` satisfies
`(ε_accept n)^4 ≤ succProb(ipaTreeExtractSuccGame n) + εDL(n, B_DL) + ipaStepSlack(n, m, 0) +
ipaRound1Slack(n, m)`. -/
theorem pow_four_ipaRound1Accept_le_of_control {setup : ℕ → PMF F.Desc}
    {m : ℕ → ℕ} (hm1 : ∀ n, 1 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL) :
    ∃ Bmap : IPARound1ControlProfile → ControlProfile,
      (∀ B, PolynomiallyBounded B.commit.profile → PolynomiallyBounded B.respond.profile →
        PolynomiallyBounded (Bmap B).profile) ∧
      ∀ (n : ℕ) (B : IPARound1ControlProfile) (P : F.IPARound1Prover),
        F.WithinIPARound1Control n B P →
        (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
          Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
            εDL n (Bmap B) + ipaStepSlack n (m n) (fun _ => 0) + ipaRound1Slack n (m n) := by
  obtain ⟨kVec, sVec, cv₁, dv₁, cv₂, dv₂, kDL, sDL, cd₁, dd₁, cd₂, dd₂, cd₃, dd₃,
      kP, sP, cc, dc, cs, ds, cr, dr, cPost, dPost, cf, df,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfail⟩ :=
    F.ipaTreeExtractFail_succWithin_of_control (fun n => lt_trans Nat.zero_lt_one (hm1 n)) hm hdlog
  let Bmap : IPARound1ControlProfile → ControlProfile := fun B =>
    ipaStepToDLControlProfile kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL cd₁ dd₁ cd₂ dd₂ cd₃ dd₃
      (proverToStepControlProfile kP sP cc dc cs ds cr dr cPost dPost cf df B)
  refine ⟨Bmap, fun B hc hr => ?_, fun n B P hP => ?_⟩
  · exact polynomiallyBounded_ipaStepToDLSteps (polynomiallyBounded_proverToStepSteps hc hr)
  · have h4 := F.pow_four_succProbability_ipaRound1AcceptGame_le setup P n (m n) (hm1 n) (hm n)
    have hf := NNReal.coe_le_coe.mpr (hfail n B P hP)
    have hm_sub : (((m n - 1 : ℕ) : ℝ≥0) : ℝ) = (m n : ℝ) - 1 := by
      have := hm1 n
      rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    have hrslack : (ipaRound1Slack n (m n) : ℝ) =
        12 / ((m n : ℝ) - 1) + 4 / (2 : ℝ) ^ n := by
      simp only [ipaRound1Slack, NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow,
        hm_sub]
    rw [NNReal.coe_add] at hf
    rw [hrslack]
    linarith

/-- Recover asymptotic 1-round (`2 → 1`) knowledge extraction under finite-control `DiscreteLog`. -/
theorem succProbability_ipaRound1Accept_pow_four_of_controlWithin {setup : ℕ → PMF F.Desc}
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup P n) + ν n :=
  (F.discreteLog_of_controlWithin hdlog hneg).succProbability_ipaRound1AcceptGame_pow_four_le hP

/-! ## Sharpness and impossibility witnesses -/

/-- **Concrete converse for single-step soundness:** if a finite-control step adversary `A` breaks
`εDL n (B_DL) + ipaStepSlack n (m n) k`, then `discreteLogGame` cannot satisfy
`Game.SuccWithin ... εDL`. -/
theorem not_discreteLogControlWithin_of_ipaStepAdversary {setup : ℕ → PMF F.Desc}
    {k m : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hbreak : ∀ kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ : ℕ,
      1 ≤ cv₁ → 1 ≤ dv₁ → 1 ≤ cv₂ → 1 ≤ dv₂ →
      1 ≤ cd₁ → 1 ≤ dd₁ → 1 ≤ cd₂ → 1 ≤ dd₂ → 1 ≤ cd₃ → 1 ≤ dd₃ →
      ∃ n, ∃ B, ∃ A : F.IPAStepAdversary, F.WithinIPAStepControl n B A ∧
        εDL n (ipaStepToDLControlProfile kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL
          cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ B) + ipaStepSlack n (m n) k <
          Game.succProbability (F.ipaStepSoundGame setup k A n)) :
    ¬ Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL := by
  intro hdlog
  obtain ⟨kVec, sVec, cv₁, dv₁, cv₂, dv₂, kDL, sDL, cd₁, dd₁, cd₂, dd₂, cd₃, dd₃,
      hcv₁, hdv₁, hcv₂, hdv₂, hcd₁, hdd₁, hcd₂, hdd₂, hcd₃, hdd₃, hsucc⟩ :=
    F.ipaStepSound_succWithin_of_control hk hm0 hm hdlog
  obtain ⟨n, B, A, hA, hlt⟩ := hbreak kVec sVec cv₁ dv₁ cv₂ dv₂ kDL sDL
    cd₁ dd₁ cd₂ dd₂ cd₃ dd₃ hcv₁ hdv₁ hcv₂ hdv₂ hcd₁ hdd₁ hcd₂ hdd₂ hcd₃ hdd₃
  exact hsucc.not_of_lt n B A hA hlt

/-- Unconditional single-step adversary emitting `P = 0`, `(L, R) = (0, 0)`, challenges
`[1, 2, 3, 4]`, and witnesses `([1], [0]), ([2], [0]), ([3], [0]), ([0], [0])`. -/
@[expose] def zeroGensStepAdversary (_ : ℕ) (input : F.Desc × IPAGensWord) :
    ProbComp IPAStepTranscriptWord :=
  let zero := F.encode input.1 0
  return ⟨zero, ⟨zero, zero⟩, [1, 2, 3, 4],
    [⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩]⟩

/-- `F.zeroGensStepAdversary` is uniform strict PPT. -/
theorem isPPT_zeroGensStepAdversary : IPAStepAdversary.IsPPT F F.zeroGensStepAdversary := by
  dsimp only [IPAStepAdversary.IsPPT, zeroGensStepAdversary]
  realize_ppt

private lemma prime_ge11_not_dvd_le16 {q m : ℕ} (_hq : q.Prime) (hq11 : 11 ≤ q)
    (hm0 : 0 < m) (hm16 : m ≤ 16) (hm11 : m ≠ 11) (hm13 : m ≠ 13) :
    ¬ q ∣ m := by
  rintro ⟨t, rfl⟩
  have ht0 : 1 ≤ t := by nlinarith
  have ht1 : t < 2 := by nlinarith
  have ht_eq : t = 1 := by omega
  subst ht_eq
  rw [mul_one] at hm16 hm11 hm13
  interval_cases q <;> contradiction

private lemma zeroGensStep_sq_pairwise {q : ℕ} [Fact q.Prime] (hq11 : 11 ≤ q)
    (hnz : ∀ c : ℕ, 1 ≤ c → c ≤ 4 → ((c : ℕ) : ZMod q) ≠ 0) :
    let x : Fin 4 → (ZMod q)ˣ :=
      ![Units.mk0 ((1 : ℕ) : ZMod q) (hnz 1 (by norm_num) (by norm_num)),
        Units.mk0 ((2 : ℕ) : ZMod q) (hnz 2 (by norm_num) (by norm_num)),
        Units.mk0 ((3 : ℕ) : ZMod q) (hnz 3 (by norm_num) (by norm_num)),
        Units.mk0 ((4 : ℕ) : ZMod q) (hnz 4 (by norm_num) (by norm_num))]
    Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) := by
  have hqp : q.Prime := Fact.out
  intro x i j hij
  have hdiff {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hab : a < b) :
      ((a : ZMod q) ^ 2 ≠ (b : ZMod q) ^ 2) := by
    intro heq
    have hdvd : q ∣ b ^ 2 - a ^ 2 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.pow_le_pow_left hab.le 2),
        Nat.cast_pow, Nat.cast_pow, ← heq, sub_self]
    have hpos : 0 < b ^ 2 - a ^ 2 :=
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab (by norm_num))
    have hle : b ^ 2 - a ^ 2 ≤ 16 := (Nat.sub_le _ _).trans (by nlinarith)
    have hne11 : b ^ 2 - a ^ 2 ≠ 11 := by interval_cases a <;> interval_cases b <;> omega
    have hne13 : b ^ 2 - a ^ 2 ≠ 13 := by interval_cases a <;> interval_cases b <;> omega
    exact prime_ge11_not_dvd_le16 hqp hq11 hpos hle hne11 hne13 hdvd
  fin_cases i <;> fin_cases j <;> dsimp only [x]
  · exact absurd rfl hij
  · exact hdiff (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact hdiff (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact hdiff (a := 1) (b := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact Ne.symm (hdiff (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd rfl hij
  · exact hdiff (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact hdiff (a := 2) (b := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact Ne.symm (hdiff (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact Ne.symm (hdiff (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd rfl hij
  · exact hdiff (a := 3) (b := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact Ne.symm (hdiff (a := 1) (b := 4) (by norm_num) (by norm_num) (by norm_num))
  · exact Ne.symm (hdiff (a := 2) (b := 4) (by norm_num) (by norm_num) (by norm_num))
  · exact Ne.symm (hdiff (a := 3) (b := 4) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd rfl hij

private lemma zeroGensStep_verifies (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (hg0 : gens.g 0 = 0) (hg1 : gens.g 1 = 0)
    (hnz : ∀ c : ℕ, 1 ≤ c → c ≤ 4 → ((c : ℕ) : ZMod (F.order d)) ≠ 0) :
    let x : Fin 4 → (ZMod (F.order d))ˣ :=
      ![Units.mk0 ((1 : ℕ) : ZMod (F.order d)) (hnz 1 (by norm_num) (by norm_num)),
        Units.mk0 ((2 : ℕ) : ZMod (F.order d)) (hnz 2 (by norm_num) (by norm_num)),
        Units.mk0 ((3 : ℕ) : ZMod (F.order d)) (hnz 3 (by norm_num) (by norm_num)),
        Units.mk0 ((4 : ℕ) : ZMod (F.order d)) (hnz 4 (by norm_num) (by norm_num))]
    ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators (k := 0) gens (x j)) (wordToWitness (F.order d) 1
        (([⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩] : List IPAWitnessWord).getD
          j.val ⟨[], []⟩)) = ipaFoldTarget (0 : F.Carrier d) ⟨0, 0⟩ (x j) := by
  intro x j
  have hl : leftIdx (0 : Fin (2 ^ 0)) = 0 := rfl
  have hr : rightIdx (0 : Fin (2 ^ 0)) = 1 := rfl
  have hgfold : (ipaFoldGenerators (k := 0) gens (x j)).g 0 = 0 := by
    simp only [ipaFoldGenerators, leftHalf, rightHalf, hl, hr, hg0, hg1, smul_zero, add_zero]
  have hb0 : (wordToWitness (F.order d) 1
      (([⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩] : List IPAWitnessWord).getD
        j.val ⟨[], []⟩)).b 0 = 0 := by
    fin_cases j <;> simp [wordToWitness]
  have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by decide
  simp only [ipaCommit, dotProduct, huniv, Finset.sum_singleton, hgfold, hb0, zero_smul, smul_zero,
    add_zero, mul_zero, ipaFoldTarget]

private lemma zeroGensStep_no_witness (d : F.Desc) (hq11 : 11 ≤ F.order d)
    (hnz : ∀ c : ℕ, 1 ≤ c → c ≤ 4 → ((c : ℕ) : ZMod (F.order d)) ≠ 0) :
    let x : Fin 4 → (ZMod (F.order d))ˣ :=
      ![Units.mk0 ((1 : ℕ) : ZMod (F.order d)) (hnz 1 (by norm_num) (by norm_num)),
        Units.mk0 ((2 : ℕ) : ZMod (F.order d)) (hnz 2 (by norm_num) (by norm_num)),
        Units.mk0 ((3 : ℕ) : ZMod (F.order d)) (hnz 3 (by norm_num) (by norm_num)),
        Units.mk0 ((4 : ℕ) : ZMod (F.order d)) (hnz 4 (by norm_num) (by norm_num))]
    ¬ ∃ w : IPAWitness (ZMod (F.order d)) 2,
      ∀ j : Fin 4,
        wordToWitness (F.order d) 1
          (([⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩] : List IPAWitnessWord).getD
            j.val ⟨[], []⟩) = ipaFoldWitness (k := 0) w (x j) := by
  intro x ⟨w, hw⟩
  have h0 : w.a 0 + w.a 1 = 1 := by
    simpa [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx, x, wordToWitness] using
      congrArg (fun u => u.a 0) (hw 0).symm
  have h1 : 2 * w.a 0 + (2 : ZMod (F.order d))⁻¹ * w.a 1 = 2 := by
    simpa [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx, x, wordToWitness] using
      congrArg (fun u => u.a 0) (hw 1).symm
  have h3 : 4 * w.a 0 + (4 : ZMod (F.order d))⁻¹ * w.a 1 = 0 := by
    simpa [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx, x, wordToWitness] using
      congrArg (fun u => u.a 0) (hw 3).symm
  have hnz2 : (2 : ZMod (F.order d)) ≠ 0 := by
    simpa using hnz 2 (by norm_num) (by norm_num)
  have hnz3 : (3 : ZMod (F.order d)) ≠ 0 := by
    simpa using hnz 3 (by norm_num) (by norm_num)
  have hnz4 : (4 : ZMod (F.order d)) ≠ 0 := by
    simpa using hnz 4 (by norm_num) (by norm_num)
  have h1' : 4 * w.a 0 + w.a 1 = 4 := by
    have := congrArg ((2 : ZMod (F.order d)) * ·) h1
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hnz2, one_mul] at this
    calc 4 * w.a 0 + w.a 1 = 2 * 2 * w.a 0 + w.a 1 := by norm_num
      _ = 2 * 2 := this
      _ = 4 := by norm_num
  have h3' : 16 * w.a 0 + w.a 1 = 0 := by
    have := congrArg ((4 : ZMod (F.order d)) * ·) h3
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hnz4, one_mul, mul_zero] at this
    calc 16 * w.a 0 + w.a 1 = 4 * 4 * w.a 0 + w.a 1 := by norm_num
      _ = 0 := this
  have hwa0 : 3 * (w.a 0 - 1) = 0 := by linear_combination h1' - h0
  have ha0 : w.a 0 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hwa0).resolve_left hnz3)
  have h16 : ((16 : ℕ) : ZMod (F.order d)) = 0 := by
    norm_num
    linear_combination h3' - h0 - 15 * ha0
  rw [ZMod.natCast_eq_zero_iff] at h16
  exact prime_ge11_not_dvd_le16 (F.prime_order d) hq11 (by norm_num) (le_refl 16)
    (by norm_num) (by norm_num) h16

private lemma zeroGensStep_wins_of_g01_eq_zero (d : F.Desc) (hq11 : 11 ≤ F.order d)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (hg0 : gens.g 0 = 0) (hg1 : gens.g 1 = 0) :
    F.ipaStepTranscriptsProp d 0 gens
        ⟨F.encode d 0, ⟨F.encode d 0, F.encode d 0⟩, [1, 2, 3, 4],
          [⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩]⟩ ∧
      (F.ipaExtractStepWord d 1 2 3 4
        ⟨[1], [0]⟩ ⟨[2], [0]⟩ ⟨[3], [0]⟩ ⟨[0], [0]⟩).relation?.isSome = true := by
  have hqp : (F.order d).Prime := F.prime_order d
  have hnz (c : ℕ) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) : ((c : ℕ) : ZMod (F.order d)) ≠ 0 := by
    intro hc
    rw [ZMod.natCast_eq_zero_iff] at hc
    exact absurd hc (prime_ge11_not_dvd_le16 hqp hq11 hc1 (by omega) (by omega) (by omega))
  let x : Fin 4 → (ZMod (F.order d))ˣ :=
    ![Units.mk0 ((1 : ℕ) : ZMod (F.order d)) (hnz 1 (by norm_num) (by norm_num)),
      Units.mk0 ((2 : ℕ) : ZMod (F.order d)) (hnz 2 (by norm_num) (by norm_num)),
      Units.mk0 ((3 : ℕ) : ZMod (F.order d)) (hnz 3 (by norm_num) (by norm_num)),
      Units.mk0 ((4 : ℕ) : ZMod (F.order d)) (hnz 4 (by norm_num) (by norm_num))]
  let tr : IPAStepTranscriptWord :=
    ⟨F.encode d 0, ⟨F.encode d 0, F.encode d 0⟩, [1, 2, 3, 4],
      [⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩]⟩
  have hsq := zeroGensStep_sq_pairwise hq11 hnz
  have hch : ∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) = (x j).val := by
    intro j; fin_cases j <;> simp [tr, x]
  have hws : ∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ 0 ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ 0 := by
    intro j; fin_cases j <;> simp [tr]
  have hver : ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators (k := 0) gens (x j))
          (wordToWitness (F.order d) 1 (tr.witnesses.getD j.val ⟨[], []⟩)) =
        ipaFoldTarget (0 : F.Carrier d) ⟨0, 0⟩ (x j) :=
    F.zeroGensStep_verifies d gens hg0 hg1 hnz
  refine ⟨⟨0, ⟨0, 0⟩, x, hsq, rfl, rfl, rfl, rfl, hch, hws, hver⟩, ?_⟩
  change (F.ipaExtractStepWord d
      (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
      (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
      (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
      (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome = true
  rw [F.ipaStepSound_relation_iff_not_exists_witness d gens 0 ⟨0, 0⟩ x hsq tr hch hws hver]
  rintro ⟨w, _, hw⟩
  exact F.zeroGensStep_no_witness d hq11 hnz ⟨w, hw⟩

private lemma prob_idealGens_g01_zero (d : F.Desc) :
    ((F.ipaIdealGensLaw d 2).bind fun gens =>
        PMF.pure (decide (gens.g 0 = 0 ∧ gens.g 1 = 0))) true =
      ((F.order d : ℝ≥0∞) ^ 2)⁻¹ := by
  classical
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let f : (Fin 5 → ZMod (F.order d)) →+ (ZMod (F.order d) × ZMod (F.order d)) :=
    ⟨⟨fun e => (e 0, e 1), by simp⟩, fun a b => by simp⟩
  have hsurj : Function.Surjective f := fun ⟨a, b⟩ =>
    ⟨fun i => if i = 0 then a else if i = 1 then b else 0, by simp [f]⟩
  have hmap := Probability.PMF.uniformOfFintype_map_addHom f hsurj
  have h_eq : ((F.ipaIdealGensLaw d 2).bind fun gens =>
        PMF.pure (decide (gens.g 0 = 0 ∧ gens.g 1 = 0))) =
      ((PMF.uniformOfFintype (Fin 5 → ZMod (F.order d))).map f).bind fun p =>
        PMF.pure (decide (p = (0, 0))) := by
    simp only [ipaIdealGensLaw, PMF.bind_map, Function.comp_def, ipaGensOfExps]
    congr 1 with e
    have hinj : ∀ (s : ZMod (F.order d)), s • F.generator d = 0 ↔ s = 0 := fun s => by
      simpa [zero_smul] using (F.smul_generator_injective d).eq_iff (a := s) (b := 0)
    simp [f, hinj]
  rw [h_eq, hmap, PMF.bind_apply, tsum_eq_single (0, 0)]
  · simp [Probability.PMF.uniformOfFintype_apply, ZMod.card, sq]
  · intro p hp
    simp [hp]

/-- **Unconditional single-step collision lower bound:** on any setup generating prime orders in
`[11, M]`, `F.zeroGensStepAdversary` wins `F.ipaStepSoundGame setup (fun _ => 0)` with
probability at least `(M : ℝ)⁻¹ ^ 2 - 5 / 2 ^ n`. -/
theorem inv_sq_sub_le_succProbability_ipaStepSoundGame (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hq11 : ∀ d ∈ (setup n).support, 11 ≤ F.order d)
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    ((M : ℝ)⁻¹ ^ 2 - 5 / (2 : ℝ) ^ n : ℝ) ≤
      Game.succProbability (F.ipaStepSoundGame setup (fun _ => 0) F.zeroGensStepAdversary n) := by
  classical
  let idealGame : Game := do
    let d ← setup n
    let gens ← F.ipaIdealGensLaw d 2
    let tr ← ProbComp.eval (F.zeroGensStepAdversary n (d, gens.toWord F d))
    return decide (∃ gens' : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (0 + 1)),
      gens'.toWord F d = gens.toWord F d ∧
      F.ipaStepTranscriptsProp d 0 gens' tr ∧
      (F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome)
  have hclose : CloseTo idealGame
      (F.ipaStepSoundGame setup (fun _ => 0) F.zeroGensStepAdversary n)
      (((5 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    refine CloseTo.bind_right (setup n) fun d _ => ?_
    have hs := (F.closeTo_ipaSampleGensWord n d 2).bind_left
      (fun gw : IPAGensWord => do
        let tr ← ProbComp.eval (F.zeroGensStepAdversary n (d, gw))
        return decide (∃ gens' : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (0 + 1)),
          gens'.toWord F d = gw ∧
          F.ipaStepTranscriptsProp d 0 gens' tr ∧
          (F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
            (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
            (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
            (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome))
    rw [show (((5 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) = (2 * ((2 : ℕ) : ℝ≥0) + 1) / 2 ^ n by norm_num]
    simpa [idealGame, ipaStepSoundGame, PMF.map_bind, PMF.bind_map, Function.comp_def] using hs
  have hsub : (Game.succProbability idealGame : ℝ) - 5 / (2 : ℝ) ^ n ≤
      Game.succProbability (F.ipaStepSoundGame setup (fun _ => 0) F.zeroGensStepAdversary n) := by
    have hpt := hclose {true}
    simp only [PMF.toOuterMeasure_apply_singleton] at hpt
    ennreal_to_real at hpt
    push_cast [Game.coe_succProbability] at hpt ⊢
    linarith
  have hideal : ((M : ℝ≥0∞) ^ 2)⁻¹ ≤ idealGame true := by
    rw [← one_mul (((M : ℝ≥0∞) ^ 2)⁻¹), ← PMF.tsum_coe (setup n), ← ENNReal.tsum_mul_right]
    simp only [idealGame, PMF.bind_apply, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      zeroGensStepAdversary, ProbComp.eval_pure, PMF.pure_bind]
    refine tsum_le_tsum fun d => ?_
    by_cases hd : d ∈ (setup n).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hinv : ((M : ℝ≥0∞) ^ 2)⁻¹ ≤ ((F.order d : ℝ≥0∞) ^ 2)⁻¹ :=
        ENNReal.inv_le_inv.mpr (pow_le_pow_left₀ zero_le (Nat.cast_le.mpr (hM d hd)) 2)
      refine hinv.trans ((F.prob_idealGens_g01_zero d).symm.trans_le ?_)
      simp only [PMF.bind_apply]
      refine tsum_le_tsum fun gens => mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hg : gens.g 0 = 0 ∧ gens.g 1 = 0
      · obtain ⟨htr, hrel⟩ := F.zeroGensStep_wins_of_g01_eq_zero d (hq11 d hd) gens hg.1 hg.2
        have hwin : ∃ gens' : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
            gens'.toWord F d = gens.toWord F d ∧ F.ipaStepTranscriptsProp d 0 gens' _ ∧
            (F.ipaExtractStepWord d 1 2 3 4 ⟨[1], [0]⟩ ⟨[2], [0]⟩ ⟨[3], [0]⟩
              ⟨[0], [0]⟩).relation?.isSome = true := ⟨gens, rfl, htr, hrel⟩
        simp [hg, hwin]
      · simp [hg]
    · simp [(PMF.apply_eq_zero_iff (setup n) d).mpr hd]
  ennreal_to_real at hideal
  rw [← Game.coe_succProbability] at hideal
  rw [inv_pow]
  linarith

/-- **Constant-budget refutation for single-step IPA soundness:** when
`ε < (M : ℝ)⁻¹ ^ 2 - 5 / 2 ^ n` for a setup with orders in `[11, M]`, `ipaStepSoundGame`
cannot satisfy `Game.SuccWithin ... (fun _ _ => ε)`. -/
theorem not_ipaStepSound_succWithin_const (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hq11 : ∀ d ∈ (setup n).support, 11 ≤ F.order d)
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) {ε : ℝ≥0}
    (hlt : (ε : ℝ) < (M : ℝ)⁻¹ ^ 2 - 5 / (2 : ℝ) ^ n) :
    ¬ Game.SuccWithin (F.ipaStepSoundGame setup (fun _ => 0)) (WithinIPAStepControl F)
        (fun _ _ => ε) := by
  intro hsucc
  obtain ⟨B, _, hB⟩ := F.isPPT_zeroGensStepAdversary.exists_withinIPAStepControl
  have hbd := F.inv_sq_sub_le_succProbability_ipaStepSoundGame setup hq11 hM
  have hlt_nn : ε < Game.succProbability
      (F.ipaStepSoundGame setup (fun _ => 0) F.zeroGensStepAdversary n) := by
    rw [← NNReal.coe_lt_coe]
    exact hlt.trans_le hbd
  exact hsucc.not_of_lt n B F.zeroGensStepAdversary (hB n) hlt_nn

private lemma four_distinct_sq_false_of_prime_le_seven {q : ℕ} (hq : q.Prime) (hq7 : q ≤ 7)
    (x : Fin 4 → (ZMod q)ˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)) :
    False := by
  have : Fact q.Prime := ⟨hq⟩
  have hmem : ∀ u : (ZMod q)ˣ, u.val ^ 2 = 1 ∨ u.val ^ 2 = 2 ∨ u.val ^ 2 = 4 := by
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
      interval_cases q <;> first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact absurd hq (by decide)
    rcases hq_mem with rfl | rfl | rfl | rfl <;> decide +revert
  have hinj : Function.Injective (fun i : Fin 4 => (x i).val ^ 2) := fun i j hij =>
    by_contra fun hne => hx hne hij
  have hcard : 4 ≤ Fintype.card ({1, 2, 4} : Finset (ZMod q)) := by
    have hsub : (Finset.univ.image fun i : Fin 4 => (x i).val ^ 2) ⊆
        ({1, 2, 4} : Finset (ZMod q)) := by
      intro _ hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      rcases hmem (x i) with h | h | h <;> simp [h]
    calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
      _ = (Finset.univ.image fun i : Fin 4 => (x i).val ^ 2).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ({1, 2, 4} : Finset (ZMod q)).card := Finset.card_le_card hsub
      _ = Fintype.card ({1, 2, 4} : Finset (ZMod q)) := (Fintype.card_coe _).symm
  have h3 : Fintype.card ({1, 2, 4} : Finset (ZMod q)) ≤ 3 :=
    (Fintype.card_coe _).symm ▸ Finset.card_le_three
  omega

/-- **Unconditional small-order 1-round impossibility:** whenever every supported group at `n` has
prime order `q ≤ 7`, at most `3` nonzero squares exist modulo `q`, so no 1-round prover ever
triggers successful 4-fork extraction (`ipaTreeExtractSuccGame` succeeds with probability `0`). -/
theorem ipaTreeExtractSuccGame_eq_zero_of_order_le_seven (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) (h7 : ∀ d ∈ (setup n).support, F.order d ≤ 7) :
    Game.succProbability (F.ipaTreeExtractSuccGame setup P n) = 0 := by
  classical
  refine ENNReal.coe_inj.mp ((Game.coe_succProbability_ennreal _).trans ?_)
  simp only [ipaTreeExtractSuccGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_apply, ENNReal.coe_zero, tsum_eq_zero_iff]
  intro d
  by_cases hd : d ∈ (setup n).support
  · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun gw => ?_)
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun res => ?_)
    by_cases hres : res ∈ (ProbComp.eval (F.ipaTreeExtract P n (d, gw))).support
    · refine mul_eq_zero_of_right _ ?_
      cases res with
      | none => simp [PMF.pure_apply]
      | some out =>
        exfalso
        obtain ⟨x, hx⟩ := F.exists_four_distinct_sq_of_mem_support_ipaTreeExtract P n d gw hres
        exact four_distinct_sq_false_of_prime_le_seven (F.prime_order d) (h7 d hd) x hx
    · exact mul_eq_zero_of_left ((PMF.apply_eq_zero_iff _ _).mpr hres) _
  · exact mul_eq_zero_of_left ((PMF.apply_eq_zero_iff (setup n) d).mpr hd) _

end Cslib.Crypto.PrimeOrderGroupFamily

end
