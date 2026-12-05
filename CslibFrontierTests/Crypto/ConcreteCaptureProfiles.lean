/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Computability.Probabilistic.Time.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.Concrete
import CslibFrontier.Crypto.Computational.Encryption.StageTime
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontierTests.Crypto.AssumptionNonvacuity
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-!
# Concrete callers and non-vacuity tests for timed capture and security profiles

Exercises the shared timed-capture, step-profile, two-stage budget, DDH, and PRF prerequisite layer:

1. **Timed capture and envelopes (`CslibFrontier/Computability/Probabilistic/Time/Capture.lean`):**
   explicit arithmetic on `twoStageWrapperTime`, `stageChooseLen`, and `stageGuessLen`, plus
   instantiation of `ComputesInTimeOn.pair_poly`, `exists_keep_time`, and
   `ComputesInTimeOn.bind_seqTime`.
2. **Concrete Caller 1 — Two-stage PKE wrapper (`Encryption/StageTime.lean`):** exercises
   `exists_twoStageWrapper_time`, `WithinStageTime`, `WithinStageTimeUpTo`, and
   `withinStepProfileUpTo_of_twoStageWrapperTime` on both a constant adversary and a genuine
   ciphertext-reading adversary whose stage-2 step profile satisfies `∀ m, m ≤ T.guess m` under
   separate `(tChoose, tGuess)` budgets.
3. **Concrete Caller 2 — DDH and PRF profiles (`DiffieHellman/Concrete.lean`,
   `PseudorandomFunction/Concrete.lean`):** certifies `PrimeOrderGroupFixture.identityTest` under
   `PrimeOrderGroupFamily.WithinDDHTime` and proves non-vacuity witnesses `not_ddhWithin_const` and
   `not_prfWithin_zeroFamily` against explicit uniform distinguishers.
-/

namespace CslibFrontierTests.Crypto.ConcreteCaptureProfiles

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Explicit Envelope Arithmetic and Timed Capture -/

theorem twoStageWrapperTime_one_one_zero :
    twoStageWrapperTime 1 1 { choose := fun _ => 0, guess := fun _ => 0 } 0 = 224 := by
  simp only [twoStageWrapperTime, callTime, seqTime, stepEnvelope_const, gluePoly]
  decide

theorem stage_lens_one_one_zero :
    stageChooseLen 1 1 0 = 1 ∧ stageGuessLen 1 1 0 0 = 17 := by
  simp only [stageChooseLen, stageGuessLen, callTime, stepEnvelope_const, gluePoly]
  decide

/-- Concrete instantiation of `ComputesInTimeOn.pair_poly` retaining the input word beside a
uniform coin flip. -/
theorem pair_poly_keep_bits_coin :
    ∃ tk : ℕ → ℕ, PolynomiallyBounded tk ∧
      ∃ tp : List Bool → ℕ,
        ComputesInTimeOn encBits (encProd encBits encBool)
          (fun w => tk (encBits w).length + tp w)
          (fun w => (fun b => (w, b)) <$> ProbComp.uniform Bool) := by
  obtain ⟨tk, htk, hpair⟩ := ComputesInTimeOn.pair_poly (keep := fun w : List Bool => w)
    (input := encBits) (keepEnc := encBits) (right := encBool) ComputableInPolyTime.id'
  have hcoin : IsPPTOn encBits encBool (fun _ => ProbComp.uniform Bool) := by
    ppt
  obtain ⟨tp, -, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hcoin
  exact ⟨tk, htk, tp, hpair hcomp⟩

/-! ### Section 2: Concrete Caller 1 — Two-Stage Wrapper with Separate Stage Budgets -/

private theorem exists_const_computesInTimeOn {α β : Type} (input : α ↪ List Bool)
    (output : β ↪ List Bool) (y : β) :
    ∃ t : ℕ, ComputesInTimeOn input output (fun _ => t) (fun _ => pure y) := by
  obtain ⟨t, h⟩ := Turing.MultiTapeTM.computableInTimeAndSpace_of_const (encIn := input)
    (encOut := output) y
  exact ⟨t, h.computesInTimeOn⟩

private noncomputable def constBitAdv : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ _ := pure false

private noncomputable def firstBitCiphertextAdv : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ ct := pure (ct.headD false)

private theorem exists_firstBit_guess_stepProfile :
    ∃ T₂ : ℕ → ℕ, Monotone T₂ ∧ (∀ m, m ≤ T₂ m) ∧ PolynomiallyBounded T₂ ∧
      WithinStepProfile encGuessInput encBool T₂ (fun x => pure (x.2.2.headD false)) := by
  have hguess : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2.headD false)
      encGuessInput encBool := by
    polytime
  obtain ⟨T₀, hT₀, hc₂⟩ := exists_withinStepProfile_of_isPPTOn hguess.isPPTOn
  obtain ⟨c₂, d₂, -, -, hglue⟩ := exists_le_gluePoly hT₀
  refine ⟨fun m => gluePoly c₂ d₂ m + m, fun _ _ h =>
      add_le_add (gluePoly_mono le_rfl le_rfl h) h,
    fun _ => Nat.le_add_left _ _,
    (polynomiallyBounded_gluePoly c₂ d₂).add PolynomiallyBounded.id, ?_⟩
  exact hc₂.mono fun x => (hglue _).trans (Nat.le_add_right _ _)

private noncomputable def bitStageWrapper (adversary : Encryption.Adversary)
    (x : ℕ × List Bool) : ProbComp Bool := do
  let choice ← adversary.choose x.1 x.2
  let coin ← ProbComp.uniform Bool
  let ct : List Bool := [if coin then choice.1.2 else choice.1.1]
  adversary.guess x.1 choice.2 ct

private theorem exists_twoStageWrapper_bitStageWrapper :
    ∃ c d : ℕ, ∀ (adversary : Encryption.Adversary) (T : StageTime),
      WithinStageTime encBool T adversary →
      WithinStepProfile (encProd encUnary encBits) encBool (twoStageWrapperTime c d T)
        (bitStageWrapper adversary) := by
  have hprep₁ : ComputableInPolyTime (fun x : ℕ × List Bool => x)
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    polytime
  have hglue : IsPPTOn (encProd (encProd encUnary encBits) (encChoiceOut encBool)) encBool
      (fun _ => ProbComp.uniform Bool) := by
    ppt
  have hprep₂ : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × ChoiceOut Bool) × Bool =>
        (z.1.1.1, z.1.2.2, [if z.2 then z.1.2.1.2 else z.1.2.1.1]))
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encBool)) encBool)
      encGuessInput := by
    polytime
  have hpost : ComputableInPolyTime
      (fun w : (((ℕ × List Bool) × ChoiceOut Bool) × Bool) × Bool => w.2)
      (encProd (encProd (encProd (encProd encUnary encBits) (encChoiceOut encBool)) encBool)
        encBool) encBool := by
    polytime
  obtain ⟨c, d, hwrap⟩ := exists_twoStageWrapper_time hprep₁ hglue hprep₂ hpost
  exact ⟨c, d, fun adversary T hT => (hwrap adversary T hT).congr fun x => by
    simp [bitStageWrapper]⟩

theorem firstBitCiphertextAdv_reads_ciphertext (n : ℕ) (st : List Bool) :
    firstBitCiphertextAdv.guess n st [false] = pure false ∧
    firstBitCiphertextAdv.guess n st [true] = pure true :=
  ⟨rfl, rfl⟩

/-- Concrete Caller 1 (constant adversary): `bitStageWrapper constBitAdv` satisfies
`WithinStepProfile` with `twoStageWrapperTime` and `WithinStepProfileUpTo` with constant stage
budgets. -/
theorem caller1_constBitAdv_wrapper_profile (maxLen : ℕ → ℕ) :
    ∃ c d t₁ t₂ : ℕ,
      WithinStepProfile (encProd encUnary encBits) encBool
        (twoStageWrapperTime c d { choose := fun _ => t₁, guess := fun _ => t₂ })
        (bitStageWrapper constBitAdv) ∧
      ∀ n, WithinStepProfileUpTo (encProd encUnary encBits) encBool maxLen n
        (twoStageWrapperTime c d { choose := fun _ => t₁, guess := fun _ => t₂ } (maxLen n))
        (bitStageWrapper constBitAdv) := by
  obtain ⟨t₁, ht₁⟩ := exists_const_computesInTimeOn (encProd encUnary encBits)
    (encChoiceOut encBool) ((false, true), [])
  obtain ⟨t₂, ht₂⟩ := exists_const_computesInTimeOn encGuessInput encBool false
  obtain ⟨c, d, hwrap⟩ := exists_twoStageWrapper_bitStageWrapper
  have hstage : WithinStageTime encBool { choose := fun _ => t₁, guess := fun _ => t₂ }
      constBitAdv := ⟨ht₁, ht₂⟩
  refine ⟨c, d, t₁, t₂, hwrap constBitAdv _ hstage, fun n => ?_⟩
  exact withinStepProfileUpTo_of_twoStageWrapperTime (t := (t₁, t₂)) (hwrap constBitAdv)
    ⟨{ choose := fun _ => t₁, guess := fun _ => t₂ },
      fun _ _ => le_rfl, fun _ _ => le_rfl, hstage⟩

/-- Concrete Caller 1 (ciphertext-reading adversary): `firstBitCiphertextAdv` admits a monotone
stage-2 profile `T₂` with `∀ m, m ≤ T₂ m`, satisfies `WithinStageTimeUpTo` under separate
`(tChoose, tGuess n)` budgets, and transfers to `WithinStepProfileUpTo` on
`bitStageWrapper firstBitCiphertextAdv`. -/
theorem caller1_firstBitCiphertextAdv_wrapper_upTo (maxLen : ℕ → ℕ) :
    ∃ (c d tChoose : ℕ) (tGuess : ℕ → ℕ) (T₂ : ℕ → ℕ),
      (∀ m, m ≤ T₂ m) ∧
      PolynomiallyBounded T₂ ∧
      (∀ n, tGuess n = T₂ (stageGuessLen c d tChoose (maxLen n))) ∧
      (∀ n, WithinStageTimeUpTo encBool
        (fun k => stageChooseLen c d (maxLen k))
        (fun k t => stageGuessLen c d t (maxLen k))
        n (tChoose, tGuess n) firstBitCiphertextAdv) ∧
      (∀ n, WithinStepProfileUpTo (encProd encUnary encBits) encBool maxLen n
        (twoStageWrapperTime c d
          { choose := fun _ => tChoose, guess := fun _ => tGuess n } (maxLen n))
        (bitStageWrapper firstBitCiphertextAdv)) := by
  obtain ⟨tChoose, htChoose⟩ := exists_const_computesInTimeOn (encProd encUnary encBits)
    (encChoiceOut encBool) ((false, true), [])
  obtain ⟨T₂, hT₂mono, hT₂ge, hT₂poly, htGuess⟩ := exists_firstBit_guess_stepProfile
  obtain ⟨c, d, hwrap⟩ := exists_twoStageWrapper_bitStageWrapper
  let tGuess : ℕ → ℕ := fun n => T₂ (stageGuessLen c d tChoose (maxLen n))
  have hadm : ∀ n, WithinStageTimeUpTo encBool
      (fun k => stageChooseLen c d (maxLen k))
      (fun k t => stageGuessLen c d t (maxLen k))
      n (tChoose, tGuess n) firstBitCiphertextAdv := fun n =>
    ⟨{ choose := fun _ => tChoose, guess := T₂ },
      fun _ _ => le_rfl, fun _ hm => hT₂mono hm, ⟨htChoose, htGuess⟩⟩
  exact ⟨c, d, tChoose, tGuess, T₂, hT₂ge, hT₂poly, fun _ => rfl, hadm,
    fun n => withinStepProfileUpTo_of_twoStageWrapperTime (t := (tChoose, tGuess n))
      (hwrap firstBitCiphertextAdv) (hadm n)⟩

/-! ### Section 3: Concrete Caller 2 — DDH and PRF Profiles and Non-Vacuity Witnesses -/

/-- Concrete Caller 2 (`WithinDDHTime`): the uniform PPT distinguisher
`PrimeOrderGroupFixture.identityTest F` satisfies `F.WithinDDHTime` for a polynomial step profile
`T`. -/
theorem caller2_identityTest_withinDDHTime (F : PrimeOrderGroupFamily) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      F.WithinDDHTime T (PrimeOrderGroupFixture.identityTest F) :=
  exists_withinStepProfile_of_isPPTOn (PrimeOrderGroupFixture.identityTest_isPPT F)

/-- Negative non-vacuity witness for `PrimeOrderGroupFamily.DDHWithin`: no concrete `DDHWithin`
bound over a deterministic constant group setup `fun _ => PMF.pure d` can hold for any resource
predicate `Within` and schedule `r` admitting the uniform PPT distinguisher
`PrimeOrderGroupFixture.identityTest F` with negligible error `ε n (r n)`. -/
theorem not_ddhWithin_const {F : PrimeOrderGroupFamily} (d : F.Desc)
    {Resource : Type*} {Within : ℕ → Resource → F.DDHDistinguisher → Prop}
    {ε : ℕ → Resource → NNReal} (r : ℕ → Resource)
    (hadmit : ∀ n, Within n (r n) (PrimeOrderGroupFixture.identityTest F))
    (hneg : Negligible fun n => ε n (r n)) :
    ¬ F.DDHWithin (fun _ => PMF.pure d) Within ε := by
  intro hDDH
  refine not_negligible_const (c := (F.order d : NNReal)⁻¹ - (F.order d : NNReal)⁻¹ ^ 2) ?_
    (negligible_of_le hneg fun n => ?_)
  · intro heq
    have hq1 : (1 : ℝ) < F.order d := by exact_mod_cast (F.prime_order d).one_lt
    have hinv_pos : (0 : ℝ) < ((F.order d : ℝ))⁻¹ := inv_pos.mpr (by linarith)
    have hinv_lt : ((F.order d : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    have hlt : ((F.order d : ℝ))⁻¹ ^ 2 < ((F.order d : ℝ))⁻¹ := by nlinarith
    have hle : ((F.order d : NNReal))⁻¹ ^ 2 ≤ ((F.order d : NNReal))⁻¹ := by
      exact_mod_cast hlt.le
    have hr : ((F.order d : ℝ))⁻¹ - ((F.order d : ℝ))⁻¹ ^ 2 = 0 := by
      have hc := congrArg (fun x : NNReal => (x : ℝ)) heq
      rw [NNReal.coe_sub hle, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast,
        NNReal.coe_zero] at hc
      exact hc
    linarith
  · have hadv := hDDH n (r n) (PrimeOrderGroupFixture.identityTest F) (hadmit n)
    rw [Game.advantage, PrimeOrderGroupFixture.succProbability_ddhRealGame_identityTest,
      PrimeOrderGroupFixture.succProbability_ddhRandomGame_identityTest, NNReal.nndist_eq] at hadv
    exact le_trans (le_max_left _ _) hadv

/-- Explicit `2⁻ⁿ` non-vacuity instantiation showing `DDHWithin` fails for a deterministic constant
group setup against any resource schedule admitting `PrimeOrderGroupFixture.identityTest`. -/
theorem not_ddhWithin_const_invTwoPow {F : PrimeOrderGroupFamily} (d : F.Desc)
    {Resource : Type*} {Within : ℕ → Resource → F.DDHDistinguisher → Prop} (r : ℕ → Resource)
    (hadmit : ∀ n, Within n (r n) (PrimeOrderGroupFixture.identityTest F)) :
    ¬ F.DDHWithin (fun _ => PMF.pure d) Within (fun n _ => (2 ^ n : NNReal)⁻¹) :=
  not_ddhWithin_const d r hadmit negligible_inv_two_pow

/-- Negative non-vacuity witness for `PRFWithin`: no concrete `(Within, ε)` PRF bound for
`AssumptionNonvacuity.zeroFamily id` can hold against any resource predicate `Within` and schedule
`r` admitting the explicit `1`-query uniform `IsOraclePPT` distinguisher
`AssumptionNonvacuity.firstBitZero` (certified by `AssumptionNonvacuity.firstBitZero_isOraclePPT`)
with negligible error `ε n (r n)`. -/
theorem not_prfWithin_zeroFamily {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → NNReal}
    (r : ℕ → Resource) (hadmit : ∀ n, Within n (r n) AssumptionNonvacuity.firstBitZero)
    (hneg : Negligible fun n => ε n (r n)) :
    ¬ PRFWithin id id (AssumptionNonvacuity.zeroFamily id) Within ε := by
  intro hprf
  have hshift : Negligible fun n =>
      Game.advantage
        (prfRealGame id (AssumptionNonvacuity.zeroFamily id)
          AssumptionNonvacuity.firstBitZero (n + 1)).eval
        (prfIdealGame id id AssumptionNonvacuity.firstBitZero (n + 1)).eval :=
    (negligible_of_le hneg fun n =>
      hprf.secure n (r n) AssumptionNonvacuity.firstBitZero (hadmit n)).shift 1
  simp only [AssumptionNonvacuity.eval_prfRealGame_firstBitZero (outLen := id) Nat.succ_pos,
    AssumptionNonvacuity.eval_prfIdealGame_firstBitZero (outLen := id) Nat.succ_pos] at hshift
  refine not_negligible_const ?_ hshift
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-- Explicit `2⁻ⁿ` non-vacuity instantiation showing `PRFWithin` fails for
`AssumptionNonvacuity.zeroFamily id` against any resource schedule admitting
`AssumptionNonvacuity.firstBitZero`. -/
theorem not_prfWithin_zeroFamily_invTwoPow {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} (r : ℕ → Resource)
    (hadmit : ∀ n, Within n (r n) AssumptionNonvacuity.firstBitZero) :
    ¬ PRFWithin id id (AssumptionNonvacuity.zeroFamily id) Within
      (fun n _ => (2 ^ n : NNReal)⁻¹) :=
  not_prfWithin_zeroFamily r hadmit negligible_inv_two_pow

/-- Concrete Caller 2 (`PRFWithin`): concrete-to-asymptotic recovery bridge instantiated with
`IsOraclePPT` and negligible `2⁻ⁿ` error. -/
theorem caller2_prfWithin_recovers_pseudorandomFunction
    {family : List Bool → List Bool → List Bool}
    (hprf : PRFWithin id id family (fun _ (_ : Unit) A => IsOraclePPT Encoding.encBool A)
      (fun n _ => (2 ^ n : NNReal)⁻¹)) :
    PseudorandomFunction family :=
  hprf.pseudorandomFunction (fun _ => True)
    (fun _ hA => ⟨fun _ => (), trivial, fun _ => hA⟩)
    (fun _ _ => negligible_inv_two_pow)

end CslibFrontierTests.Crypto.ConcreteCaptureProfiles
