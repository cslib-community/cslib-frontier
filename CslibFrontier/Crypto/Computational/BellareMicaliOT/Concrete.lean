/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BellareMicaliOT.Security
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control security bounds for Bellare–Micali OT

Provides explicit concrete finite-control (`ControlProfile` and `StageControlBudgets`) security
reductions, non-trivial `< 1` slack bounds, asymptotic recoveries, and fixed-group refutations for
Bellare–Micali 1-out-of-2 oblivious transfer (`CslibFrontier/Crypto/Computational/BellareMicaliOT/
Security.lean`).

* **Receiver privacy:** unconditional statistical bound `2 / 2 ^ n` against arbitrary unbounded
  distinguishers (`bmOTReceiverPrivacy_indistinguishableWithin`), strictly below `1` whenever
  `n ≥ 2` (`bmOTSlack_lt_one`).
* **Semi-honest sender privacy (`DDH`):** finite-control admissibility `WithinBMSemiHonestControl`
  and length-capped `WithinBMSemiHonestControlUpTo`, adversary-independent reduction overhead
  `(kGlue, sGlue, c, d)` into `PrimeOrderGroupFamily.WithinDDHControl` via
  `Encryption.twoStageWrapperControlProfile`, concrete bound `ε_ddh + 5 / 2 ^ n`
  (`bmOTSemiHonestSender_indistinguishableWithin_of_ddh`), and asymptotic recovery
  (`bmOTSemiHonestSenderSecure_of_ddhControlWithin`).
* **Malicious-receiver simultaneous recovery (`WordCDH` / `CDH`):** finite-control bounds
  `WithinWordCDHControl`, `WithinCDHControl`, `WithinBMMaliciousControl`, and scalar
  `StageControlBudget` lifts via `wordToTypedCDHAdversary`, concrete bound `ε_cdh + 6 / 2 ^ n`
  (`bmOTMaliciousBothMessages_succWithin_of_wordCDH`,
  `bmOTMaliciousBothMessages_succWithin_of_cdh`), and asymptotic recoveries.
* **Non-vacuity and fixed-group refutations:** `bmOTZeroKeyReceiver` and `bmOTZeroCRSEnv` provide
  explicit finite-control witnesses whose lower bounds refute any sub-threshold concrete security
  claim on a fixed group (`not_bmOTMaliciousBothMessages_succWithin_const`,
  `not_bmOTSemiHonestSender_indistinguishableWithin_const`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023].

## Scope

The protocol is inspired by M. Bellare and S. Micali, "Non-Interactive Oblivious Transfer and
Applications" (CRYPTO 1989); the primary paper was not consulted at source, so the theorems here
are presented as standalone concrete finite-control security results for this word-level CRS
Diffie–Hellman OT construction rather than cited-paper locator claims.
-/

public section

namespace Cslib.Crypto.BellareMicaliOT

open Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Cslib.Probability.ControlTime
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeElGamalPublicKey
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_decodeElGamal
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_rightPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime

/-! ### Concrete receiver privacy -/

/-- Any additive statistical slack `c / 2 ^ n` is strictly nontrivial (`< 1`) once `c < 2 ^ n`
(for example `n ≥ 2` for `c = 2`, `n ≥ 3` for `c = 5, 6`). -/
theorem bmOTSlack_lt_one {c n : ℕ} (hc : c < 2 ^ n) : (c : ℝ≥0) / 2 ^ n < 1 := by
  have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
  have hlt : (c : ℝ≥0) < (2 : ℝ≥0) ^ n := by exact_mod_cast hc
  simpa using (div_lt_one hpow).mpr hlt

/-- Any concrete additive reduction bound `ε + c / 2 ^ n` with `ε ≤ 1 / 2` and `2 * c < 2 ^ n`
(for example `n ≥ 4` for `c = 5, 6`) is strictly nontrivial (`< 1`). -/
theorem bmOTBoundedError_lt_one {ε : ℝ≥0} {c n : ℕ} (hε : ε ≤ 1 / 2) (hc : 2 * c < 2 ^ n) :
    ε + (c : ℝ≥0) / 2 ^ n < 1 := by
  have hc2 : (c : ℝ≥0) / 2 ^ n < 1 / 2 := by
    have hpow : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n
    rw [div_lt_div_iff₀ hpow (by norm_num : (0 : ℝ≥0) < 2), one_mul]
    exact_mod_cast (by simpa [mul_comm] using hc : c * 2 < 2 ^ n)
  calc ε + (c : ℝ≥0) / 2 ^ n
      < 1 / 2 + 1 / 2 := add_lt_add_of_le_of_lt hε hc2
    _ = 1 := by norm_num

/-- **Concrete statistical receiver privacy:** for every `setup`, `chooseCRS`, and even unbounded
distinguishers, Bellare–Micali OT hides the receiver's choice bit within statistical distance
`2 / 2 ^ n` (`< 1` whenever `n ≥ 2`). -/
theorem bmOTReceiverPrivacy_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (chooseCRS : ℕ → (d : F.Desc) → ProbComp (F.Carrier d × List Bool)) :
    Game.IndistinguishableWithin
      (fun distinguish n => bmOTReceiverPrivacyGame F setup chooseCRS distinguish false n)
      (fun distinguish n => bmOTReceiverPrivacyGame F setup chooseCRS distinguish true n)
      (fun _ (_ : Unit) _ => True)
      (fun n _ => 2 / 2 ^ n) :=
  fun n _ distinguish _ => advantage_bmOTReceiverPrivacyGame_le F setup chooseCRS distinguish n

/-! ### Shared finite-control two-stage composition -/

/-- Preprocess an input in polynomial time, run a `ControlProfile`-bounded subroutine, and keep
the original input alongside the output within step schedule `twoStageStep1`. -/
private theorem exists_keepPrep_bmControl {α β : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {prepare : α → β}
    (hprep : ComputableInPolyTime prepare input middle) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input (encProd input output) (tp + t₀) (sp + s₀)
        (fun a => twoStageStep1 c d T (input a).length)
        (fun a => (fun b => (a, b)) <$> program (prepare a)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  refine ⟨t₂ + t₁ + 2, s₂ + s₁ + compOverheadStates, c₁ + c₂, d₁ + d₂, by omega, by omega,
    fun {γ} {output} {program} {tp} {sp} {T} hprog => ?_⟩
  refine (h2 (h1 hprog)).mono (by omega) (by omega) fun a => ?_
  have h1le := gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂)
    (le_refl (input a).length)
  have h2le := gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁)
    (le_refl (input a).length)
  have hstep := stepEnvelope_mono T h1le
  dsimp only [twoStageStep1]
  omega

/-- Generic adversary-independent finite-control lift for masked two-stage reductions of the form
`let c₁ ← stage₁ (prep₁ x); if cond (x, c₁) then glue >>= stage₂ ∘ prep₂ >>= post else fallback`.
Because `stage₂` halts within finite control on every typed input, invalid `cond` branches only
discard outputs distributionally via `PMF.bind_const`. -/
private theorem exists_twoStageMasked_controlTime
    {X I₁ C₁ Γ I₂ C₂ Out : Type}
    {encX : X ↪ List Bool} {encI₁ : I₁ ↪ List Bool} {encC₁ : C₁ ↪ List Bool}
    {encΓ : Γ ↪ List Bool} {encI₂ : I₂ ↪ List Bool} {encC₂ : C₂ ↪ List Bool}
    {encOut : Out ↪ List Bool}
    {prep₁ : X → I₁} {cond : X × C₁ → Bool} {glue : X × C₁ → ProbComp Γ}
    {prep₂ : (X × C₁) × Γ → I₂} {post : ((X × C₁) × Γ) × C₂ → Out} (fallback : Out)
    (hprep₁ : ComputableInPolyTime prep₁ encX encI₁)
    (hcond : ComputableInPolyTime cond (encProd encX encC₁) encBool)
    (hglue : IsPPTOn (encProd encX encC₁) encΓ glue)
    (hprep₂ : ComputableInPolyTime prep₂ (encProd (encProd encX encC₁) encΓ) encI₂)
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encX encC₁) encΓ) encC₂) encOut) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : StageControlProfile)
      (stage₁ : I₁ → ProbComp C₁) (stage₂ : I₂ → ProbComp C₂),
      WithinControlProfile encI₁ encC₁ n B.choose stage₁ →
      WithinControlProfile encI₂ encC₂ n B.guess stage₂ →
      WithinControlProfile encX encOut n (twoStageWrapperControlProfile kGlue sGlue c d B)
        (fun x => do
          let c₁ ← stage₁ (prep₁ x)
          if cond (x, c₁) then
            let g ← glue (x, c₁)
            let c₂ ← stage₂ (prep₂ ((x, c₁), g))
            return post (((x, c₁), g), c₂)
          else
            return fallback) := by
  have hpost' : ComputableInPolyTime
      (fun w : ((X × C₁) × Γ) × C₂ => if cond w.1.1 then post w else fallback)
      (encProd (encProd (encProd encX encC₁) encΓ) encC₂) encOut := by
    polytime
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keepPrep_bmControl hprep₁
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_ppt_controlTime hglue
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_keepPrep_bmControl hprep₂
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ := exists_pure_controlTime hpost'
  let c := c₁ + c₂ + c₃ + c₄
  let d := d₁ + d₂ + d₃ + d₄
  refine ⟨t₄ + (t₃ + (t₂ + t₁ + 2) + 2) + 2,
    s₁ + s₂ + compOverheadStates + s₃ + compOverheadStates + s₄ + compOverheadStates,
    c, d, by omega, by omega, fun n B stage₁ stage₂ hs1_w hs2_w => ?_⟩
  have hstep1_mono (t : ℕ → ℕ) (k m : ℕ) (h : k ≤ m) :
      twoStageStep1 c d t k ≤ twoStageStep1 c d t m := by
    have hg := gluePoly_mono_right c d h
    have hs := stepEnvelope_mono t hg
    dsimp only [twoStageStep1]; omega
  have hstep1_le {c' d' : ℕ} (hc' : c' ≤ c) (hd' : d' ≤ d) (t : ℕ → ℕ) (m : ℕ) :
      twoStageStep1 c' d' t m ≤ twoStageStep1 c d t m := by
    have hg := gluePoly_mono hc' hd' (le_refl m)
    have hs := stepEnvelope_mono t hg
    dsimp only [twoStageStep1]; omega
  have hs1 := (h1 hs1_w).mono le_rfl le_rfl fun _ => hstep1_le (by omega) (by omega) _ _
  have hs2 := h2.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl)
  have hs12 := hs1.bind_seqTime (fun _ _ h =>
    Nat.mul_le_mul_left 2 (gluePoly_mono_right c d h)) hs2
  have hs3 := (h3 hs2_w).mono le_rfl le_rfl fun _ => hstep1_le (by omega) (by omega) _ _
  have hs123 := hs12.bind_seqTime (hstep1_mono B.guess.profile) hs3
  have hs4 := h4.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hcomb := hs123.bind_seqTime (gluePoly_mono_right c d) hs4
  refine (hcomb.mono (by dsimp only [twoStageWrapperControlProfile]; omega)
    (by dsimp only [twoStageWrapperControlProfile]; omega) fun _ => le_rfl).congr fun x => ?_
  simp only [pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
  by_cases hcond_x : cond (x, c₁) = true
  · simp only [hcond_x, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  · simp [hcond_x]

/-- Lift a `ControlProfile` wrapper bound into scalar `WithinControlProfileUpTo` using
`twoStageWrapperControlBudget` and `stageGuessControlLen`. -/
private theorem withinControlProfileUpTo_of_bmWrapper
    {α Out I₁ C₁ I₂ C₂ : Type} {encX : α ↪ List Bool} {encOut : Out ↪ List Bool}
    {encI₁ : I₁ ↪ List Bool} {encC₁ : C₁ ↪ List Bool}
    {encI₂ : I₂ ↪ List Bool} {encC₂ : C₂ ↪ List Bool}
    {maxLen : ℕ → ℕ} {n kGlue sGlue c d : ℕ} {B : StageControlBudgets}
    {stage₁ : I₁ → ProbComp C₁} {stage₂ : I₂ → ProbComp C₂} {red : α → ProbComp Out}
    (hwrap : ∀ B' : StageControlProfile,
      WithinControlProfile encI₁ encC₁ n B'.choose stage₁ →
      WithinControlProfile encI₂ encC₂ n B'.guess stage₂ →
      WithinControlProfile encX encOut n (twoStageWrapperControlProfile kGlue sGlue c d B') red)
    (hs1 : WithinControlProfileUpTo encI₁ encC₁ (fun k => gluePoly c d (maxLen k)) n B.choose
      stage₁)
    (hs2 : WithinControlProfileUpTo encI₂ encC₂
      (fun k => stageGuessControlLen c d B.choose.steps (maxLen k)) n B.guess stage₂) :
    WithinControlProfileUpTo encX encOut maxLen n
      (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) red := by
  rcases hs1 with ⟨T₁, hT₁, hc₁⟩
  rcases hs2 with ⟨T₂, hT₂, hc₂⟩
  refine ⟨twoStageWrapperSteps c d T₁ T₂, fun m hm => ?_,
    hwrap ⟨⟨B.choose.tapes, B.choose.states, T₁⟩, ⟨B.guess.tapes, B.guess.states, T₂⟩⟩ hc₁ hc₂⟩
  have hm₁ : twoStageStep1 c d T₁ m ≤ twoStageStep1 c d (fun _ => B.choose.steps) (maxLen n) := by
    have hgm := gluePoly_mono_right c d hm
    have hst := stepEnvelope_le fun j hj => hT₁ j (hj.trans hgm)
    simp only [twoStageStep1, stepEnvelope_const]
    omega
  have h12 : seqTime (twoStageStep1 c d T₁) (fun k => 2 * gluePoly c d k) m ≤
      seqTime (twoStageStep1 c d (fun _ => B.choose.steps)) (fun k => 2 * gluePoly c d k)
        (maxLen n) := by
    have hg := gluePoly_mono_right c d hm₁
    dsimp only [seqTime]
    omega
  have hm₂ : twoStageStep1 c d T₂
        (seqTime (twoStageStep1 c d T₁) (fun k => 2 * gluePoly c d k) m) ≤
      twoStageStep1 c d (fun _ => B.guess.steps)
        (seqTime (twoStageStep1 c d (fun _ => B.choose.steps))
          (fun k => 2 * gluePoly c d k) (maxLen n)) := by
    have hgm := gluePoly_mono_right c d h12
    have hst := stepEnvelope_le fun j hj => hT₂ j (hj.trans hgm)
    simp only [twoStageStep1, stepEnvelope_const]
    omega
  have h123 : seqTime (seqTime (twoStageStep1 c d T₁) (fun k => 2 * gluePoly c d k))
        (twoStageStep1 c d T₂) m ≤
      seqTime (seqTime (twoStageStep1 c d (fun _ => B.choose.steps))
          (fun k => 2 * gluePoly c d k))
        (twoStageStep1 c d (fun _ => B.guess.steps)) (maxLen n) := by
    dsimp only [seqTime] at h12 hm₂ ⊢
    omega
  have hg := gluePoly_mono_right c d h123
  dsimp only [twoStageWrapperControlBudget, twoStageWrapperSteps, seqTime] at h123 hg ⊢
  omega

/-! ### Concrete semi-honest sender privacy -/

/-- Finite-control admissibility of a Bellare–Micali semi-honest environment `env` under separate
`choose` and `distinguish` `ControlProfile`s. -/
@[expose] def WithinBMSemiHonestControl (F : PrimeOrderGroupFamily) (n : ℕ)
    (B : StageControlProfile) (env : BMOTSemiHonestEnv F) : Prop :=
  WithinControlProfile (encBMOTEnvChooseIn F) encBMOTEnvChooseOut n B.choose env.choose ∧
    WithinControlProfile (encBMOTEnvDistIn F) encBool n B.guess env.distinguish

/-- Length-capped scalar `StageControlBudgets` admissibility of a Bellare–Micali semi-honest
environment `env`. -/
@[expose] def WithinBMSemiHonestControlUpTo (F : PrimeOrderGroupFamily)
    (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n : ℕ) (B : StageControlBudgets)
    (env : BMOTSemiHonestEnv F) : Prop :=
  WithinControlProfileUpTo (encBMOTEnvChooseIn F) encBMOTEnvChooseOut chooseLen n B.choose
      env.choose ∧
    WithinControlProfileUpTo (encBMOTEnvDistIn F) encBool
      (fun k => guessLen k B.choose.steps) n B.guess env.distinguish

/-- Enlarging both stage profiles preserves `WithinBMSemiHonestControl`. -/
theorem WithinBMSemiHonestControl.mono {F : PrimeOrderGroupFamily} {n : ℕ}
    {B₁ B₂ : StageControlProfile} {env : BMOTSemiHonestEnv F}
    (hw : WithinBMSemiHonestControl F n B₁ env)
    (hcT : B₁.choose.tapes ≤ B₂.choose.tapes) (hcS : B₁.choose.states ≤ B₂.choose.states)
    (hcP : ∀ m, B₁.choose.profile m ≤ B₂.choose.profile m)
    (hgT : B₁.guess.tapes ≤ B₂.guess.tapes) (hgS : B₁.guess.states ≤ B₂.guess.states)
    (hgP : ∀ m, B₁.guess.profile m ≤ B₂.guess.profile m) :
    WithinBMSemiHonestControl F n B₂ env :=
  ⟨hw.1.mono hcT hcS fun _ => hcP _, hw.2.mono hgT hgS fun _ => hgP _⟩

/-- Zero `choose` control states reject every semi-honest environment under
`WithinBMSemiHonestControl`. -/
theorem not_withinBMSemiHonestControl_zero_choose_states {F : PrimeOrderGroupFamily}
    {n tapes : ℕ} {profile : ℕ → ℕ} {guess : ControlProfile}
    {env : BMOTSemiHonestEnv F} :
    ¬ WithinBMSemiHonestControl F n ⟨⟨tapes, 0, profile⟩, guess⟩ env :=
  fun h => not_computesInControlTimeOn_zero_states h.1

/-- Zero `distinguish` control states reject every semi-honest environment under
`WithinBMSemiHonestControl`. -/
theorem not_withinBMSemiHonestControl_zero_guess_states {F : PrimeOrderGroupFamily}
    {n tapes : ℕ} {profile : ℕ → ℕ} {choose : ControlProfile}
    {env : BMOTSemiHonestEnv F} :
    ¬ WithinBMSemiHonestControl F n ⟨choose, ⟨tapes, 0, profile⟩⟩ env :=
  fun h => not_computesInControlTimeOn_zero_states h.2

/-- Every uniform strict-PPT semi-honest environment `env` runs within a single polynomial
`StageControlProfile` for all security parameters `n`. -/
theorem BMOTSemiHonestEnv.IsPPT.exists_withinBMSemiHonestControl {F : PrimeOrderGroupFamily}
    {env : BMOTSemiHonestEnv F} (henv : env.IsPPT) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧ ∀ n, WithinBMSemiHonestControl F n B env := by
  obtain ⟨bChoose, hcChoose, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn henv.1
  obtain ⟨bGuess, hcGuess, hwGuess⟩ := exists_withinControlProfile_of_isPPTOn henv.2
  exact ⟨⟨bChoose, bGuess⟩, hcChoose, hcGuess, fun n => ⟨hwChoose n, hwGuess n⟩⟩

/-- **Adversary-independent finite-control overhead for the semi-honest DDH reduction:** fixed
constants `(kGlue, sGlue, c, d)` map every `WithinBMSemiHonestControl` environment to
`PrimeOrderGroupFamily.WithinDDHControl` for `bmOTSemiHonestToDDHDistinguisher`. -/
theorem exists_withinDDHControl_bmOTSemiHonestToDDHDistinguisher
    (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : StageControlProfile) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily),
        WithinBMSemiHonestControl F.toPrimeOrderGroupFamily n B env →
        F.toPrimeOrderGroupFamily.WithinDDHControl n
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (bmOTSemiHonestToDDHDistinguisher F env) := by
  let prep₁ (x : F.toPrimeOrderGroupFamily.DDHInput) :
      BMOTEnvChooseIn F.toPrimeOrderGroupFamily :=
    ⟨x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic⟩
  let cond (xc : F.toPrimeOrderGroupFamily.DDHInput × BMOTEnvChooseOut) : Bool :=
    F.isElem (xc.1.groupParameters, xc.2.msg₀) && F.isElem (xc.1.groupParameters, xc.2.msg₁)
  let glue (xc : F.toPrimeOrderGroupFamily.DDHInput × BMOTEnvChooseOut) : ProbComp ℕ :=
    F.sampleExp xc.1.secParam xc.1.groupParameters
  let prep₂ (w : (F.toPrimeOrderGroupFamily.DDHInput × BMOTEnvChooseOut) × ℕ) :
      BMOTEnvDistIn F.toPrimeOrderGroupFamily :=
    let x := w.1.1
    let ch := w.1.2
    let b := w.2
    let cWord := F.encode x.groupParameters x.leftPublic
    let msg := bmOTReceiverMsgOf F.toPrimeOrderGroupFamily x.groupParameters cWord ch.choice b
    let eWord := F.encode x.groupParameters x.rightPublic
    let chosenMsg := if ch.choice then ch.msg₁ else ch.msg₀
    let unchosenMsg := if ch.choice then ch.msg₀ else ch.msg₁
    let chosenBody :=
      F.add (x.groupParameters, F.smul (x.groupParameters, b, eWord), chosenMsg)
    let unchosenBody := F.add (x.groupParameters,
      F.decodeElGamal (x.groupParameters, b, eWord, F.encode x.groupParameters x.candidateShared),
      unchosenMsg)
    let resp : BMOTSenderResp :=
      if ch.choice then ⟨true, eWord, unchosenBody, chosenBody⟩
      else ⟨true, eWord, chosenBody, unchosenBody⟩
    ⟨x.secParam, x.groupParameters, cWord, b, msg, resp, ch.state⟩
  have hprep₁ : ComputableInPolyTime prep₁ F.toPrimeOrderGroupFamily.encDDHInput
      (encBMOTEnvChooseIn F.toPrimeOrderGroupFamily) := by
    polytime
  have hcond : ComputableInPolyTime cond
      (encProd F.toPrimeOrderGroupFamily.encDDHInput encBMOTEnvChooseOut) encBool := by
    polytime
  have hglue : IsPPTOn
      (encProd F.toPrimeOrderGroupFamily.encDDHInput encBMOTEnvChooseOut) encNat glue := by
    realize_ppt [glue]
  have hprep₂ : ComputableInPolyTime prep₂
      (encProd (encProd F.toPrimeOrderGroupFamily.encDDHInput encBMOTEnvChooseOut) encNat)
      (encBMOTEnvDistIn F.toPrimeOrderGroupFamily) := by
    polytime
  have hpost : ComputableInPolyTime
      (fun u : ((F.toPrimeOrderGroupFamily.DDHInput × BMOTEnvChooseOut) × ℕ) × Bool => u.2)
      (encProd (encProd (encProd F.toPrimeOrderGroupFamily.encDDHInput encBMOTEnvChooseOut) encNat)
        encBool) encBool := by
    polytime
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_twoStageMasked_controlTime (fallback := false) hprep₁ hcond hglue hprep₂ hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B env henv => ?_⟩
  refine (hwrap n B env.choose env.distinguish henv.1 henv.2).congr fun x => ?_
  dsimp only [bmOTSemiHonestToDDHDistinguisher, prep₁, cond, glue, prep₂]
  simp only [ProbComp.eval_bind, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
  by_cases hcond_x :
      (F.isElem (x.groupParameters, c₁.msg₀) && F.isElem (x.groupParameters, c₁.msg₁)) = true <;>
    simp [hcond_x]

/-- **Concrete finite-control semi-honest sender privacy (`ControlProfile`):** concrete DDH
security `(WithinDDHControl F, ε)` implies concrete semi-honest sender security with additive
statistical slack `5 / 2 ^ n` (`< 1` for `n ≥ 3`). -/
theorem bmOTSemiHonestSender_indistinguishableWithin_of_ddh
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame setup)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun env n => bmOTSemiHonestSenderRealGame F setup env n)
      (fun env n => bmOTSemiHonestSenderIdealGame F setup env n)
      (WithinBMSemiHonestControl F.toPrimeOrderGroupFamily)
      fun n B => ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 5 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinDDHControl_bmOTSemiHonestToDDHDistinguisher F
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  simpa using Game.IndistinguishableWithin.of_reduction hDDH
    (bmOTSemiHonestToDDHDistinguisher F)
    (fun _ B => twoStageWrapperControlProfile kGlue sGlue c d B)
    (fun _ _ => 1) (fun n _ => 5 / 2 ^ n)
    hmap
    (fun n _ env _ => by simpa using advantage_bmOTSemiHonestSender_le_ddh F setup env n)

/-- **Concrete finite-control semi-honest sender privacy (`StageControlBudgets`):** length-capped
scalar DDH security implies scalar length-capped semi-honest sender security with additive slack
`5 / 2 ^ n`. -/
theorem bmOTSemiHonestSender_indistinguishableWithinUpTo_of_ddh
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (maxLen : ℕ → ℕ)
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame setup)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
      (fun n b D =>
        WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encDDHInput encBool maxLen n b
          fun x => D x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared)
      ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun env n => bmOTSemiHonestSenderRealGame F setup env n)
      (fun env n => bmOTSemiHonestSenderIdealGame F setup env n)
      (WithinBMSemiHonestControlUpTo F.toPrimeOrderGroupFamily
        (fun k => gluePoly c d (maxLen k))
        (fun k tMax => stageGuessControlLen c d tMax (maxLen k)))
      fun n B => ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) + 5 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinDDHControl_bmOTSemiHonestToDDHDistinguisher F
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  simpa using Game.IndistinguishableWithin.of_reduction hDDH
    (bmOTSemiHonestToDDHDistinguisher F)
    (fun n B => twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n))
    (fun _ _ => 1) (fun n _ => 5 / 2 ^ n)
    (fun n B env henv =>
      withinControlProfileUpTo_of_bmWrapper
        (fun B' h1 h2 => hmap n B' env ⟨h1, h2⟩) henv.1 henv.2)
    (fun n _ env _ => by simpa using advantage_bmOTSemiHonestSender_le_ddh F setup env n)

/-- Recover asymptotic `DDH.bmOTSemiHonestSenderSecure`-style security for every PPT semi-honest
environment from finite-control `WithinBMSemiHonestControl` bounds whose concrete error is
negligible along every polynomially bounded `StageControlProfile`. -/
theorem bmOTSemiHonestSenderSecure_of_ddhControlWithin
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame setup)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ∀ env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily, env.IsPPT →
      Negligible fun n =>
        Game.advantage (bmOTSemiHonestSenderRealGame F setup env n)
          (bmOTSemiHonestSenderIdealGame F setup env n) := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hconc⟩ :=
    bmOTSemiHonestSender_indistinguishableWithin_of_ddh F setup hDDH
  intro env henv
  obtain ⟨B, hBc, hBg, hwithin⟩ := henv.exists_withinBMSemiHonestControl
  have hpoly : PolynomiallyBounded (twoStageWrapperControlProfile kGlue sGlue c d B).profile :=
    polynomiallyBounded_twoStageWrapperSteps hBc hBg
  have hneg_wrap : Negligible fun n =>
      ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 5 / 2 ^ n :=
    (hneg _ hpoly).add (by negligible)
  exact negligible_of_le hneg_wrap fun n => hconc n B env (hwithin n)

/-! ### Concrete CDH / word-CDH finite-control bridges -/

/-- A word-level CDH adversary over `F` runs within `ControlProfile` `B` on
`PrimeOrderGroupFamily.encWordCDHInput`. -/
abbrev WithinWordCDHControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile F.encWordCDHInput encBits n B fun x => adversary x.1 x.2

/-- A typed CDH adversary over `F` runs within `ControlProfile` `B` on `F.encCDHInput`. -/
abbrev WithinCDHControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : F.CDHAdversary) : Prop :=
  WithinControlProfile F.encCDHInput encBits n B fun x =>
    F.encode x.groupParameters <$> adversary x.secParam x.groupParameters x.leftPublic x.rightPublic

/-- Recover asymptotic `PrimeOrderGroupFamily.WordCDH` from finite-control `WithinWordCDHControl`
bounds that are negligible on every polynomially bounded step profile. -/
theorem wordCDH_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhWordGame setup) (WithinWordCDHControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.WordCDH setup := by
  intro A hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hcdh n b A (hw n)

/-- Recover asymptotic `PrimeOrderGroupFamily.CDH` from finite-control `WithinCDHControl` bounds
that are negligible on every polynomially bounded step profile. -/
theorem cdh_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhGame setup) (WithinCDHControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.CDH setup := by
  intro A hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hcdh n b A (hw n)

/-- Step schedule achieved by wrapping a word-level CDH solver inside
`DecodablePrimeOrderGroupFamily.wordToTypedCDHAdversary`. -/
@[expose] def wordToTypedSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (twoStageStep1 c d t) (gluePoly c d)

/-- Finite-control profile achieved by `DecodablePrimeOrderGroupFamily.wordToTypedCDHAdversary`. -/
@[expose] def wordToTypedControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := wordToTypedSteps c d B.profile

/-- Scalar finite-control budget achieved by `wordToTypedCDHAdversary` at input length `m`. -/
@[expose] def wordToTypedControlBudget (kGlue sGlue c d : ℕ) (B : StageControlBudget)
    (m : ℕ) : StageControlBudget where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  steps := wordToTypedSteps c d (fun _ => B.steps) m

/-- `wordToTypedSteps` preserves `PolynomiallyBounded` schedules. -/
theorem polynomiallyBounded_wordToTypedSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (wordToTypedSteps c d t) :=
  polynomiallyBounded_seqTime
    ((((PolynomiallyBounded.const 3).mul (polynomiallyBounded_gluePoly c d)).add
      ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add
      (.const 4))
    (polynomiallyBounded_gluePoly c d)

/-- **Adversary-independent finite-control overhead for `wordToTypedCDHAdversary`:** fixed
overheads `(kGlue, sGlue, c, d)` lift `WithinWordCDHControl` to `WithinCDHControl`. -/
theorem exists_withinCDHControl_wordToTypedCDHAdversary (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : ControlProfile)
      (adversary : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)),
      WithinWordCDHControl F.toPrimeOrderGroupFamily n B adversary →
      WithinCDHControl F.toPrimeOrderGroupFamily n (wordToTypedControlProfile kGlue sGlue c d B)
        (F.wordToTypedCDHAdversary adversary) := by
  let prep (x : F.toPrimeOrderGroupFamily.CDHInput) : ℕ × F.Desc × List Bool × List Bool :=
    (x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic,
      F.encode x.groupParameters x.rightPublic)
  let post (w : F.toPrimeOrderGroupFamily.CDHInput × List Bool) : List Bool :=
    if F.isElem (w.1.groupParameters, w.2) then w.2 else F.encode w.1.groupParameters 0
  have hprep : ComputableInPolyTime prep F.toPrimeOrderGroupFamily.encCDHInput
      F.toPrimeOrderGroupFamily.encWordCDHInput := by
    polytime [prep]
  have hpost : ComputableInPolyTime post
      (encProd F.toPrimeOrderGroupFamily.encCDHInput encBits) encBits := by
    polytime [post]
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keepPrep_bmControl hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₂ + t₁ + 2, s₁ + s₂ + compOverheadStates, c, d, by omega, by omega,
    fun n B adversary hA => ?_⟩
  have hs1 := (h1 hA).mono (t₂ := fun a =>
      twoStageStep1 c d B.profile (F.toPrimeOrderGroupFamily.encCDHInput a).length)
      le_rfl le_rfl fun x => by
    have hg := gluePoly_mono (c' := c) (d' := d)
      (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂)
      (le_refl (F.toPrimeOrderGroupFamily.encCDHInput x).length)
    have hs := stepEnvelope_mono B.profile hg
    dsimp only [twoStageStep1]; omega
  have hs2 := h2.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁) le_rfl
  have hcomb := hs1.bind_seqTime (gluePoly_mono_right c d) hs2
  refine (hcomb.mono (by dsimp only [wordToTypedControlProfile]; omega)
    (by dsimp only [wordToTypedControlProfile]; omega) fun _ => le_rfl).congr fun x => ?_
  simp only [DecodablePrimeOrderGroupFamily.wordToTypedCDHAdversary, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, pmf_norm, Function.comp_def, prep, post]
  refine congrArg (PMF.map · _) (funext fun guess => ?_)
  exact (F.encode_decode_getD x.groupParameters guess 0).symm

/-- Scalar length-capped lift for `wordToTypedCDHAdversary`. -/
private theorem withinCDHControlUpTo_wordToTypedCDHAdversary
    {F : DecodablePrimeOrderGroupFamily} {maxLen : ℕ → ℕ} {n kGlue sGlue c d : ℕ}
    {B : StageControlBudget}
    {adversary : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)}
    (hwrap : ∀ B' : ControlProfile,
      WithinWordCDHControl F.toPrimeOrderGroupFamily n B' adversary →
      WithinCDHControl F.toPrimeOrderGroupFamily n (wordToTypedControlProfile kGlue sGlue c d B')
        (F.wordToTypedCDHAdversary adversary))
    (hA : WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun k => gluePoly c d (maxLen k)) n B fun x => adversary x.1 x.2) :
    WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encCDHInput encBits maxLen n
      (wordToTypedControlBudget kGlue sGlue c d B (maxLen n))
      (fun x => F.encode x.groupParameters <$>
        F.wordToTypedCDHAdversary adversary x.secParam x.groupParameters x.leftPublic
          x.rightPublic) := by
  rcases hA with ⟨T, hT, hc⟩
  refine ⟨wordToTypedSteps c d T, fun m hm => ?_, hwrap ⟨B.tapes, B.states, T⟩ hc⟩
  have h1 : twoStageStep1 c d T m ≤ twoStageStep1 c d (fun _ => B.steps) (maxLen n) := by
    have hgm := gluePoly_mono_right c d hm
    have hst := stepEnvelope_le fun j hj => hT j (hj.trans hgm)
    simp only [twoStageStep1, stepEnvelope_const]
    omega
  have hg := gluePoly_mono_right c d h1
  dsimp only [wordToTypedControlBudget, wordToTypedSteps, seqTime]
  omega

/-- Concrete finite-control `SuccWithin` reduction from `WithinWordCDHControl` to `WithinCDHControl`
for every `DecodablePrimeOrderGroupFamily`. -/
theorem wordCDH_succWithin_of_cdh (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcdh : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhGame setup)
      (WithinCDHControl F.toPrimeOrderGroupFamily) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.SuccWithin
      (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (WithinWordCDHControl F.toPrimeOrderGroupFamily)
      fun n B => ε n (wordToTypedControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinCDHControl_wordToTypedCDHAdversary F
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  simpa using Game.SuccWithin.of_reduction hcdh
    F.wordToTypedCDHAdversary
    (fun _ B => wordToTypedControlProfile kGlue sGlue c d B)
    (fun _ _ => 1) (fun _ _ => 0)
    hmap
    (fun n _ A _ => by
      simpa using F.succProbability_cdhWordGame_le_cdhGame setup A n)

/-! ### Concrete malicious-receiver simultaneous-recovery security -/

/-- Finite-control admissibility of a malicious receiver `R` under separate `choose` and `guess`
`ControlProfile`s. -/
@[expose] def WithinBMMaliciousControl (F : PrimeOrderGroupFamily) (n : ℕ)
    (B : StageControlProfile) (R : BMOTMaliciousReceiver F) : Prop :=
  WithinControlProfile (encBMOTEnvChooseIn F) encBMOTMalChooseOut n B.choose R.choose ∧
    WithinControlProfile (encBMOTMalGuessIn F) (encProd encBits encBits) n B.guess R.guess

/-- Length-capped scalar `StageControlBudgets` admissibility of a malicious receiver `R`. -/
@[expose] def WithinBMMaliciousControlUpTo (F : PrimeOrderGroupFamily)
    (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n : ℕ) (B : StageControlBudgets)
    (R : BMOTMaliciousReceiver F) : Prop :=
  WithinControlProfileUpTo (encBMOTEnvChooseIn F) encBMOTMalChooseOut chooseLen n B.choose
      R.choose ∧
    WithinControlProfileUpTo (encBMOTMalGuessIn F) (encProd encBits encBits)
      (fun k => guessLen k B.choose.steps) n B.guess R.guess

/-- Enlarging both stage profiles preserves `WithinBMMaliciousControl`. -/
theorem WithinBMMaliciousControl.mono {F : PrimeOrderGroupFamily} {n : ℕ}
    {B₁ B₂ : StageControlProfile} {R : BMOTMaliciousReceiver F}
    (hw : WithinBMMaliciousControl F n B₁ R)
    (hcT : B₁.choose.tapes ≤ B₂.choose.tapes) (hcS : B₁.choose.states ≤ B₂.choose.states)
    (hcP : ∀ m, B₁.choose.profile m ≤ B₂.choose.profile m)
    (hgT : B₁.guess.tapes ≤ B₂.guess.tapes) (hgS : B₁.guess.states ≤ B₂.guess.states)
    (hgP : ∀ m, B₁.guess.profile m ≤ B₂.guess.profile m) :
    WithinBMMaliciousControl F n B₂ R :=
  ⟨hw.1.mono hcT hcS fun _ => hcP _, hw.2.mono hgT hgS fun _ => hgP _⟩

/-- Zero `choose` control states reject every malicious receiver under
`WithinBMMaliciousControl`. -/
theorem not_withinBMMaliciousControl_zero_choose_states {F : PrimeOrderGroupFamily}
    {n tapes : ℕ} {profile : ℕ → ℕ} {guess : ControlProfile} {R : BMOTMaliciousReceiver F} :
    ¬ WithinBMMaliciousControl F n ⟨⟨tapes, 0, profile⟩, guess⟩ R :=
  fun h => not_computesInControlTimeOn_zero_states h.1

/-- Zero `guess` control states reject every malicious receiver under
`WithinBMMaliciousControl`. -/
theorem not_withinBMMaliciousControl_zero_guess_states {F : PrimeOrderGroupFamily}
    {n tapes : ℕ} {profile : ℕ → ℕ} {choose : ControlProfile} {R : BMOTMaliciousReceiver F} :
    ¬ WithinBMMaliciousControl F n ⟨choose, ⟨tapes, 0, profile⟩⟩ R :=
  fun h => not_computesInControlTimeOn_zero_states h.2

/-- Every uniform strict-PPT malicious receiver `R` runs within a single polynomial
`StageControlProfile` for all security parameters `n`. -/
theorem BMOTMaliciousReceiver.IsPPT.exists_withinBMMaliciousControl {F : PrimeOrderGroupFamily}
    {R : BMOTMaliciousReceiver F} (hR : R.IsPPT) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧ ∀ n, WithinBMMaliciousControl F n B R := by
  obtain ⟨bChoose, hcChoose, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn hR.1
  obtain ⟨bGuess, hcGuess, hwGuess⟩ := exists_withinControlProfile_of_isPPTOn hR.2
  exact ⟨⟨bChoose, bGuess⟩, hcChoose, hcGuess, fun n => ⟨hwChoose n, hwGuess n⟩⟩

/-- **Adversary-independent finite-control overhead for `bmOTMaliciousToWordCDHAdversary`:** fixed
constants `(kGlue, sGlue, c, d)` lift every `WithinBMMaliciousControl` receiver to
`WithinWordCDHControl`. -/
theorem exists_withinWordCDHControl_bmOTMaliciousToWordCDHAdversary
    (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : StageControlProfile) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily),
        WithinBMMaliciousControl F.toPrimeOrderGroupFamily n B R →
        WithinWordCDHControl F.toPrimeOrderGroupFamily n
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (bmOTMaliciousToWordCDHAdversary F R) := by
  let prep₁ (x : ℕ × F.Desc × List Bool × List Bool) :
      BMOTEnvChooseIn F.toPrimeOrderGroupFamily :=
    ⟨x.1, x.2.1, x.2.2.1⟩
  let cond (xc : (ℕ × F.Desc × List Bool × List Bool) × BMOTMalChooseOut) : Bool :=
    bmOTValidQuery F xc.1.2.1 xc.1.2.2.1 xc.2.query
  let glue (xc : (ℕ × F.Desc × List Bool × List Bool) × BMOTMalChooseOut) : ProbComp (ℕ × ℕ) := do
    let u₀ ← F.sampleExp xc.1.1 xc.1.2.1
    let u₁ ← F.sampleExp xc.1.1 xc.1.2.1
    return (u₀, u₁)
  let prep₂ (w : ((ℕ × F.Desc × List Bool × List Bool) × BMOTMalChooseOut) × (ℕ × ℕ)) :
      BMOTMalGuessIn F.toPrimeOrderGroupFamily :=
    let x := w.1.1
    let ch := w.1.2
    let u := w.2
    let c₀Word := F.encodeElGamalPublicKey (x.2.1, u.1)
    let c₁Word := F.encodeElGamalPublicKey (x.2.1, u.2)
    let resp : BMOTSenderResp := ⟨true, x.2.2.2, c₀Word, c₁Word⟩
    ⟨x.1, x.2.1, x.2.2.1, resp, ch.state⟩
  let post (u : (((ℕ × F.Desc × List Bool × List Bool) × BMOTMalChooseOut) × (ℕ × ℕ)) ×
      (List Bool × List Bool)) : List Bool :=
    let d := u.1.1.1.2.1
    let c₀Word := F.encodeElGamalPublicKey (d, u.1.2.1)
    let c₁Word := F.encodeElGamalPublicKey (d, u.1.2.2)
    F.add (d, F.decodeElGamal (d, 1, u.2.1, c₀Word), F.decodeElGamal (d, 1, u.2.2, c₁Word))
  have hprep₁ : ComputableInPolyTime prep₁ F.toPrimeOrderGroupFamily.encWordCDHInput
      (encBMOTEnvChooseIn F.toPrimeOrderGroupFamily) := by
    polytime [prep₁]
  have hcond : ComputableInPolyTime cond
      (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBMOTMalChooseOut) encBool := by
    polytime [cond]
  have hglue : IsPPTOn
      (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBMOTMalChooseOut)
      (encProd encNat encNat) glue := by
    realize_ppt [glue]
  have hprep₂ : ComputableInPolyTime prep₂
      (encProd (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBMOTMalChooseOut)
        (encProd encNat encNat))
      (encBMOTMalGuessIn F.toPrimeOrderGroupFamily) := by
    polytime [prep₂]
  have hpost : ComputableInPolyTime post
      (encProd (encProd (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBMOTMalChooseOut)
        (encProd encNat encNat)) (encProd encBits encBits)) encBits := by
    polytime [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_twoStageMasked_controlTime (fallback := []) hprep₁ hcond hglue hprep₂ hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B R hR => ?_⟩
  exact (hwrap n B R.choose R.guess hR.1 hR.2).congr fun x => by
    simp only [bmOTMaliciousToWordCDHAdversary, prep₁, cond, glue, prep₂, post, ProbComp.eval_bind,
      pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ch => ?_)
    by_cases hv : bmOTValidQuery F x.2.1 x.2.2.1 ch.query = true <;>
      simp [hv, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]

/-- **Concrete finite-control malicious-receiver security (`WordCDH`, `ControlProfile`):**
concrete word-CDH security `(WithinWordCDHControl F, ε)` implies concrete simultaneous-recovery
security with additive statistical slack `6 / 2 ^ n` (`< 1` for `n ≥ 3`). -/
theorem bmOTMaliciousBothMessages_succWithin_of_wordCDH
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (WithinWordCDHControl F.toPrimeOrderGroupFamily) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.SuccWithin
      (bmOTMaliciousBothMessagesGame F setup)
      (WithinBMMaliciousControl F.toPrimeOrderGroupFamily)
      fun n B => ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 6 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinWordCDHControl_bmOTMaliciousToWordCDHAdversary F
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  simpa using Game.SuccWithin.of_reduction hCDH
    (bmOTMaliciousToWordCDHAdversary F)
    (fun _ B => twoStageWrapperControlProfile kGlue sGlue c d B)
    (fun _ _ => 1) (fun n _ => 6 / 2 ^ n)
    hmap
    (fun n _ R _ => by
      rw [one_mul]
      exact succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord F setup R n)

/-- **Concrete finite-control malicious-receiver security (`CDH`, `ControlProfile`):** concrete
typed CDH security `(WithinCDHControl F, ε)` implies concrete simultaneous-recovery security via
`wordToTypedCDHAdversary` with additive statistical slack `6 / 2 ^ n`. -/
theorem bmOTMaliciousBothMessages_succWithin_of_cdh
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhGame setup)
      (WithinCDHControl F.toPrimeOrderGroupFamily) ε) :
    ∃ kW sW cW dW kR sR cR dR : ℕ, 1 ≤ cW ∧ 1 ≤ dW ∧ 1 ≤ cR ∧ 1 ≤ dR ∧ Game.SuccWithin
      (bmOTMaliciousBothMessagesGame F setup)
      (WithinBMMaliciousControl F.toPrimeOrderGroupFamily)
      fun n B =>
        ε n (wordToTypedControlProfile kW sW cW dW
          (twoStageWrapperControlProfile kR sR cR dR B)) + 6 / 2 ^ n := by
  obtain ⟨kW, sW, cW, dW, hcW, hdW, hword⟩ := wordCDH_succWithin_of_cdh F setup hCDH
  obtain ⟨kR, sR, cR, dR, hcR, hdR, hmal⟩ :=
    bmOTMaliciousBothMessages_succWithin_of_wordCDH F setup hword
  exact ⟨kW, sW, cW, dW, kR, sR, cR, dR, hcW, hdW, hcR, hdR, hmal⟩

/-- **Concrete finite-control malicious-receiver security (`WordCDH`, `StageControlBudgets`):**
scalar length-capped word-CDH security implies scalar length-capped malicious-receiver security with
additive slack `6 / 2 ^ n`. -/
theorem bmOTMaliciousBothMessages_succWithinUpTo_of_wordCDH
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (maxLen : ℕ → ℕ)
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (fun n b A => WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encWordCDHInput encBits
        maxLen n b fun x => A x.1 x.2)
      ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.SuccWithin
      (bmOTMaliciousBothMessagesGame F setup)
      (WithinBMMaliciousControlUpTo F.toPrimeOrderGroupFamily
        (fun k => gluePoly c d (maxLen k))
        (fun k tMax => stageGuessControlLen c d tMax (maxLen k)))
      fun n B => ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) + 6 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinWordCDHControl_bmOTMaliciousToWordCDHAdversary F
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  simpa using Game.SuccWithin.of_reduction hCDH
    (bmOTMaliciousToWordCDHAdversary F)
    (fun n B => twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n))
    (fun _ _ => 1) (fun n _ => 6 / 2 ^ n)
    (fun n B R hR =>
      withinControlProfileUpTo_of_bmWrapper
        (fun B' h1 h2 => hmap n B' R ⟨h1, h2⟩) hR.1 hR.2)
    (fun n _ R _ => by
      rw [one_mul]
      exact succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord F setup R n)

/-- **Concrete finite-control malicious-receiver security (`CDH`, `StageControlBudgets`):**
scalar length-capped typed CDH security implies scalar length-capped malicious-receiver security
with additive slack `6 / 2 ^ n`. -/
theorem bmOTMaliciousBothMessages_succWithinUpTo_of_cdh
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (maxLen : ℕ → ℕ)
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhGame setup)
      (fun n b A => WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encCDHInput encBits maxLen
        n b fun x => F.encode x.groupParameters <$>
          A x.secParam x.groupParameters x.leftPublic x.rightPublic)
      ε) :
    ∃ kW sW cW dW kR sR cR dR : ℕ, 1 ≤ cW ∧ 1 ≤ dW ∧ 1 ≤ cR ∧ 1 ≤ dR ∧ Game.SuccWithin
      (bmOTMaliciousBothMessagesGame F setup)
      (WithinBMMaliciousControlUpTo F.toPrimeOrderGroupFamily
        (fun k => gluePoly cR dR (gluePoly cW dW (maxLen k)))
        (fun k tMax => stageGuessControlLen cR dR tMax (gluePoly cW dW (maxLen k))))
      fun n B => ε n (wordToTypedControlBudget kW sW cW dW
        (twoStageWrapperControlBudget kR sR cR dR B (gluePoly cW dW (maxLen n))) (maxLen n)) +
        6 / 2 ^ n := by
  obtain ⟨kW, sW, cW, dW, hcW, hdW, hwordMap⟩ :=
    exists_withinCDHControl_wordToTypedCDHAdversary F
  have hwordUpTo : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (fun n b A => WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encWordCDHInput encBits
        (fun k => gluePoly cW dW (maxLen k)) n b fun x => A x.1 x.2)
      (fun n b => ε n (wordToTypedControlBudget kW sW cW dW b (maxLen n))) := by
    simpa using Game.SuccWithin.of_reduction hCDH
      F.wordToTypedCDHAdversary
      (fun n b => wordToTypedControlBudget kW sW cW dW b (maxLen n))
      (fun _ _ => 1) (fun _ _ => 0)
      (fun n b A hA => withinCDHControlUpTo_wordToTypedCDHAdversary (hwordMap n · A) hA)
      (fun n _ A _ => by
        rw [one_mul, add_zero]
        exact F.succProbability_cdhWordGame_le_cdhGame setup A n)
  obtain ⟨kR, sR, cR, dR, hcR, hdR, hmal⟩ :=
    bmOTMaliciousBothMessages_succWithinUpTo_of_wordCDH F setup
      (fun k => gluePoly cW dW (maxLen k)) hwordUpTo
  exact ⟨kW, sW, cW, dW, kR, sR, cR, dR, hcW, hdW, hcR, hdR, hmal⟩

/-- Recover asymptotic malicious-receiver simultaneous-recovery security from finite-control
`WithinWordCDHControl` bounds. -/
theorem bmOTMaliciousBothMessagesSecure_of_wordCDHControlWithin
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (WithinWordCDHControl F.toPrimeOrderGroupFamily) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ∀ R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily, R.IsPPT →
      Negligible fun n => Game.succProbability (bmOTMaliciousBothMessagesGame F setup R n) := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hconc⟩ :=
    bmOTMaliciousBothMessages_succWithin_of_wordCDH F setup hCDH
  intro R hR
  obtain ⟨B, hBc, hBg, hwithin⟩ := hR.exists_withinBMMaliciousControl
  have hpoly : PolynomiallyBounded (twoStageWrapperControlProfile kGlue sGlue c d B).profile :=
    polynomiallyBounded_twoStageWrapperSteps hBc hBg
  have hneg_wrap : Negligible fun n =>
      ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 6 / 2 ^ n :=
    (hneg _ hpoly).add (by negligible)
  exact negligible_of_le hneg_wrap fun n => hconc n B R (hwithin n)

/-- Recover asymptotic malicious-receiver simultaneous-recovery security from finite-control
`WithinCDHControl` bounds. -/
theorem bmOTMaliciousBothMessagesSecure_of_cdhControlWithin
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhGame setup)
      (WithinCDHControl F.toPrimeOrderGroupFamily) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ∀ R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily, R.IsPPT →
      Negligible fun n => Game.succProbability (bmOTMaliciousBothMessagesGame F setup R n) := by
  obtain ⟨kW, sW, cW, dW, _, _, hword⟩ := wordCDH_succWithin_of_cdh F setup hCDH
  exact bmOTMaliciousBothMessagesSecure_of_wordCDHControlWithin F setup hword
    fun b hb => hneg _ (polynomiallyBounded_wordToTypedSteps hb)

/-! ### Non-vacuity and fixed-group refutation witnesses -/

/-- Uniform strict-PPT malicious receiver that sets `pk₀ = 0`, `pk₁ = C` and returns the sender's
two ciphertext bodies directly. Whenever the CRS hits `C = 0` (probability `≈ 1 / q`), both
ciphertext bodies equal the plaintexts `(m₀, m₁)`. -/
@[expose] noncomputable def bmOTZeroKeyReceiver (F : DecodablePrimeOrderGroupFamily) :
    BMOTMaliciousReceiver F.toPrimeOrderGroupFamily where
  choose inp := pure ⟨⟨F.encodeElGamalPublicKey (inp.desc, 0), inp.crs⟩, []⟩
  guess inp := pure (inp.resp.body₀, inp.resp.body₁)

/-- `bmOTZeroKeyReceiver` is uniform strict PPT. -/
theorem isPPT_bmOTZeroKeyReceiver (F : DecodablePrimeOrderGroupFamily) :
    (bmOTZeroKeyReceiver F).IsPPT := by
  refine ⟨?_, ?_⟩
  · realize_ppt [bmOTZeroKeyReceiver]
  · realize_ppt [bmOTZeroKeyReceiver]

/-- Explicit polynomial `StageControlProfile` witness for `bmOTZeroKeyReceiver`. -/
theorem exists_withinBMMaliciousControl_zeroKeyReceiver (F : DecodablePrimeOrderGroupFamily) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∀ n, WithinBMMaliciousControl F.toPrimeOrderGroupFamily n B (bmOTZeroKeyReceiver F) :=
  (isPPT_bmOTZeroKeyReceiver F).exists_withinBMMaliciousControl

/-- Kernel reduction for `bmOTZeroKeyReceiver` on a fixed group `d`. -/
private noncomputable def bmOTZeroKeyKernel (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) (c : ZMod (F.order d)) : Game :=
  let g := F.generator d
  (ProbComp.eval (F.sampleExp n d)).bind fun μ₀ =>
    (ProbComp.eval (F.sampleExp n d)).bind fun μ₁ =>
      if bmOTValidQuery F d (F.encode d (c • g)) ⟨F.encode d 0, F.encode d (c • g)⟩ then
        (ProbComp.eval (F.sampleExp n d)).bind fun r =>
          let m₀ := F.encode d ((μ₀ : ZMod (F.order d)) • g)
          let m₁ := F.encode d ((μ₁ : ZMod (F.order d)) • g)
          PMF.pure
            (((F.encodeElGamalEncrypt (d, F.encode d 0, m₀, r)).2 == m₀) &&
             ((F.encodeElGamalEncrypt (d, F.encode d (c • g), m₁, r)).2 == m₁))
      else PMF.pure false

private theorem bmOTZeroKeyReceiver_game_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d) (bmOTZeroKeyReceiver F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun cNat =>
        bmOTZeroKeyKernel F d n (cNat : ZMod (F.order d)) := by
  let g := F.generator d
  simp only [bmOTMaliciousBothMessagesGame, Game.withSetup, bmOTSetup, bmOTZeroKeyReceiver,
    bmOTSenderRespond, F.encodeElGamalPublicKey_eq_encode, ProbComp.eval_bind, ProbComp.eval_pure,
    Nat.cast_zero, zero_smul, bmOTZeroKeyKernel, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun cNat => congrArg (PMF.bind _) (funext fun μ₀ =>
    congrArg (PMF.bind _) (funext fun μ₁ => ?_)))
  by_cases hv : bmOTValidQuery F d (F.encode d ((cNat : ZMod (F.order d)) • g))
      ⟨F.encode d 0, F.encode d ((cNat : ZMod (F.order d)) • g)⟩ = true
  · simp only [g, hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, Bool.true_and, pmf_norm]
  · simp only [g, hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, Bool.false_and,
      PMF.pure_bind]

/-- Concrete fixed-group success lower bound for `bmOTZeroKeyReceiver`:
`(F.order d)⁻¹ ≤ succProbability + 1 / 2 ^ n`. -/
theorem bmOTZeroKeyReceiver_succ_lower (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    ((F.order d : ℝ≥0)⁻¹) ≤
      Game.succProbability (bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d)
        (bmOTZeroKeyReceiver F) n) + 1 / 2 ^ n := by
  have hK0 : bmOTZeroKeyKernel F d n 0 = PMF.pure true := by
    have hv0 : bmOTValidQuery F d (F.encode d 0) ⟨F.encode d 0, F.encode d 0⟩ = true := by
      rw [bmOTValidQuery_eq_true_iff]
      exact ⟨0, 0, rfl, rfl, by simp⟩
    have hbody : ∀ μ r : ℕ,
        (F.encodeElGamalEncrypt (d, F.encode d 0,
          F.encode d ((μ : ZMod (F.order d)) • F.generator d), r)).2 =
          F.encode d ((μ : ZMod (F.order d)) • F.generator d) := by
      intro μ r
      simp [F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt]
    simp only [bmOTZeroKeyKernel, zero_smul, hv0, ↓reduceIte, hbody, beq_self_eq_true,
      Bool.and_self, PMF.bind_const]
  have hunif_ge : ((F.order d : ℝ≥0)⁻¹) ≤
      Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind
        (bmOTZeroKeyKernel F d n)) := by
    have hle : (F.order d : ℝ≥0∞)⁻¹ ≤
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind (bmOTZeroKeyKernel F d n)) true := by
      rw [PMF.bind_apply]
      calc (F.order d : ℝ≥0∞)⁻¹
          = (PMF.uniformOfFintype (ZMod (F.order d))) 0 * bmOTZeroKeyKernel F d n 0 true := by
              simp [hK0]
        _ ≤ ∑' c, (PMF.uniformOfFintype (ZMod (F.order d))) c *
              bmOTZeroKeyKernel F d n c true :=
            le_tsum (fun c => (PMF.uniformOfFintype (ZMod (F.order d))) c *
              bmOTZeroKeyKernel F d n c true) 0
    have hcoe : (((F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
        ((Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind
          (bmOTZeroKeyKernel F d n)) : ℝ≥0) : ℝ≥0∞) := by
      rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)]
      simpa [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)] using hle
    exact ENNReal.coe_le_coe.mp hcoe
  have hadv := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d (bmOTZeroKeyKernel F d n)
  rw [← bmOTZeroKeyReceiver_game_eq, Game.advantage_comm] at hadv
  exact hunif_ge.trans (Game.succProbability_le_add_of_advantage_le hadv)

/-- **Concrete fixed-group refutation for malicious-receiver recovery:** any concrete finite-control
bound `ε` on fixed group `d` that is strictly below `(F.order d)⁻¹ - 1 / 2 ^ n` at `n` and the
polynomial profile of `bmOTZeroKeyReceiver` fails `Game.SuccWithin`. -/
theorem not_bmOTMaliciousBothMessages_succWithin_const (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {ε : ℕ → StageControlProfile → ℝ≥0}
    (hbelow : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      ∃ n, ε n B < (F.order d : ℝ≥0)⁻¹ - 1 / 2 ^ n) :
    ¬ Game.SuccWithin (bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d))
        (WithinBMMaliciousControl F.toPrimeOrderGroupFamily) ε := by
  obtain ⟨B, hBc, hBg, hw⟩ := exists_withinBMMaliciousControl_zeroKeyReceiver F
  obtain ⟨n, hn⟩ := hbelow B hBc hBg
  have hlt : ε n B < Game.succProbability
      (bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d) (bmOTZeroKeyReceiver F) n) :=
    lt_of_lt_of_le hn (tsub_le_iff_right.mpr (bmOTZeroKeyReceiver_succ_lower F d n))
  exact Game.SuccWithin.not_of_lt n B (bmOTZeroKeyReceiver F) (hw n) hlt

/-- Uniform strict-PPT semi-honest environment that chooses `σ = false`, `m₀ = 0`, `m₁ = g` and
tests whether `C = 0` and `body₁ + b • ephemeral = g`. When `C = 0`, the real game always passes
(`pk₁ = -b • g`), whereas the ideal simulator passes only with probability `≈ 1 / q`. -/
@[expose] noncomputable def bmOTZeroCRSEnv (F : DecodablePrimeOrderGroupFamily) :
    BMOTSemiHonestEnv F.toPrimeOrderGroupFamily where
  choose inp := pure ⟨F.encodeElGamalPublicKey (inp.desc, 0),
    F.encodeElGamalPublicKey (inp.desc, 1), false, []⟩
  distinguish inp := pure (inp.resp.accepted &&
    decide (inp.crs = F.encodeElGamalPublicKey (inp.desc, 0)) &&
    decide (F.add (inp.desc, inp.resp.body₁, F.smul (inp.desc, inp.secret, inp.resp.ephemeral)) =
      F.encodeElGamalPublicKey (inp.desc, 1)))

/-- `bmOTZeroCRSEnv` is uniform strict PPT. -/
theorem isPPT_bmOTZeroCRSEnv (F : DecodablePrimeOrderGroupFamily) :
    (bmOTZeroCRSEnv F).IsPPT := by
  refine ⟨?_, ?_⟩
  · realize_ppt [bmOTZeroCRSEnv]
  · realize_ppt [bmOTZeroCRSEnv]

/-- Explicit polynomial `StageControlProfile` witness for `bmOTZeroCRSEnv`. -/
theorem exists_withinBMSemiHonestControl_zeroCRSEnv (F : DecodablePrimeOrderGroupFamily) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∀ n, WithinBMSemiHonestControl F.toPrimeOrderGroupFamily n B (bmOTZeroCRSEnv F) :=
  (isPPT_bmOTZeroCRSEnv F).exists_withinBMSemiHonestControl

private theorem bmOTZeroCRSEnv_real_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun cNat =>
        PMF.pure (decide ((cNat : ZMod (F.order d)) = 0)) := by
  simp only [bmOTSemiHonestSenderRealGame, Game.withSetup, bmOTSetup, bmOTZeroCRSEnv,
    bmOTReceiverQuery, bmOTSenderRespond, F.encodeElGamalPublicKey_eq_encode, F.isElem_encode,
    Bool.and_self, ↓reduceIte, bmOTValidQuery_bmOTReceiverMsgOf, ProbComp.eval_bind,
    ProbComp.eval_pure, Bool.true_and, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun cNat => ?_)
  by_cases hc0 : (cNat : ZMod (F.order d)) = 0
  · simp only [hc0, zero_smul, Nat.cast_zero, Nat.cast_one, one_smul, decide_true, Bool.true_and]
    have hbody : ∀ b r : ℕ,
        F.add (d,
          (F.encodeElGamalEncrypt (d,
            (bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d (F.encode d 0) false b).pk₁,
            F.encode d (F.generator d), r)).2,
          F.smul (d, b, F.encode d ((r : ZMod (F.order d)) • F.generator d))) =
          F.encode d (F.generator d) := by
      intro b r
      simp only [bmOTReceiverMsgOf_encode, Cslib.Crypto.Protocols.MPC.ddhOTReceiverMsg,
        Bool.false_eq_true, ↓reduceIte, F.encodeElGamalEncrypt_encode,
        PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt, F.smul_encode, F.add_encode]
      congr 1; module
    simp only [hbody, decide_true, PMF.bind_const]
  · have hne : F.encode d ((cNat : ZMod (F.order d)) • F.generator d) ≠ F.encode d 0 := fun h => by
      have h0 := F.encode_injective d h
      rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h0
      exact hc0 (F.smul_generator_injective d h0)
    simp only [Nat.cast_zero, zero_smul, hc0, hne, decide_false, Bool.false_and, PMF.bind_const]

private noncomputable def bmOTZeroCRSEnvIdealKernel (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (n : ℕ) (c u : ZMod (F.order d)) : Game :=
  (ProbComp.eval (F.sampleExp n d)).bind fun b =>
    (ProbComp.eval (F.sampleExp n d)).bind fun r =>
      PMF.pure (decide (c = 0) &&
        decide (u + (b : ZMod (F.order d)) * (r : ZMod (F.order d)) = 1))

private theorem bmOTZeroCRSEnv_ideal_eq_sample (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun cNat =>
        (ProbComp.eval (F.sampleExp n d)).bind fun uNat =>
          bmOTZeroCRSEnvIdealKernel F d n (cNat : ZMod (F.order d)) (uNat : ZMod (F.order d)) := by
  have hc_eq : ∀ cNat : ℕ, decide (F.encode d ((cNat : ZMod (F.order d)) • F.generator d) =
      F.encode d 0) = decide ((cNat : ZMod (F.order d)) = 0) := fun cNat => by
    rw [← zero_smul (ZMod (F.order d)) (F.generator d)]
    exact decide_eq_decide.mpr
      ((F.encode_injective d).eq_iff.trans (F.smul_generator_injective d).eq_iff)
  have hu_eq : ∀ b r uNat : ℕ,
      decide (F.add (d, F.encode d ((uNat : ZMod (F.order d)) • F.generator d),
        F.smul (d, b, F.encode d ((r : ZMod (F.order d)) • F.generator d))) =
        F.encode d (F.generator d)) =
      decide ((uNat : ZMod (F.order d)) + (b : ZMod (F.order d)) * (r : ZMod (F.order d)) = 1) :=
    fun b r uNat => by
      rw [F.smul_encode, F.add_encode]
      have h1 : (uNat : ZMod (F.order d)) • F.generator d +
          (b : ZMod (F.order d)) • ((r : ZMod (F.order d)) • F.generator d) =
          ((uNat : ZMod (F.order d)) +
            (b : ZMod (F.order d)) * (r : ZMod (F.order d))) • F.generator d := by
        module
      rw [h1]
      refine decide_eq_decide.mpr ((F.encode_injective d).eq_iff.trans ?_)
      simpa only [one_smul] using
        (F.smul_generator_injective d).eq_iff (b := (1 : ZMod (F.order d)))
  simp only [bmOTSemiHonestSenderIdealGame, Game.withSetup, bmOTSetup, bmOTZeroCRSEnv,
    bmOTSemiHonestSenderSim, F.encodeElGamalPublicKey_eq_encode, F.isElem_encode, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, Bool.true_and,
    Nat.cast_zero, zero_smul, Nat.cast_one, one_smul, hc_eq, hu_eq, bmOTZeroCRSEnvIdealKernel,
    pmf_norm]
  pmf_swap

private theorem bmOTZeroCRSEnv_ideal_advantage_unif (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (n : ℕ) :
    Game.advantage (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
          PMF.pure (decide (c = 0) && decide (u = 1))) ≤ 2 / 2 ^ n := by
  have hunif : (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun c =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
          bmOTZeroCRSEnvIdealKernel F d n c u) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
          PMF.pure (decide (c = 0) && decide (u = 1)) := by
    have hstep :
        (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun c =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
            bmOTZeroCRSEnvIdealKernel F d n c u) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun c =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            (ProbComp.eval (F.sampleExp n d)).bind fun r =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
                PMF.pure (decide (c = 0) &&
                  decide (u + (b : ZMod (F.order d)) * (r : ZMod (F.order d)) = 1))) := by
      simp only [bmOTZeroCRSEnvIdealKernel]
      pmf_swap
    rw [hstep]
    have hr : ∀ (c : ZMod (F.order d)) (b r : ℕ),
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
          PMF.pure (decide (c = 0) &&
            decide (u + (b : ZMod (F.order d)) * (r : ZMod (F.order d)) = 1))) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
          PMF.pure (decide (c = 0) && decide (u = 1)) := by
      intro c b r
      rw [← PMF.uniformOfFintype_bind_sub_right ((b : ZMod (F.order d)) * (r : ZMod (F.order d)))]
      simp only [sub_add_cancel]
    simp [hr, PMF.bind_const]
  rw [bmOTZeroCRSEnv_ideal_eq_sample, ← hunif]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d
    (bmOTZeroCRSEnvIdealKernel F d n)

/-- Concrete fixed-group advantage lower bound for `bmOTZeroCRSEnv`:
`(F.order d)⁻¹ - ((F.order d)⁻¹ * (F.order d)⁻¹) ≤ advantage + 3 / 2 ^ n`. -/
theorem bmOTZeroCRSEnv_advantage_lower (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    nnDist ((F.order d : ℝ≥0)⁻¹) (((F.order d : ℝ≥0)⁻¹) * ((F.order d : ℝ≥0)⁻¹)) ≤
      Game.advantage
        (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n)
        (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n) +
        3 / 2 ^ n := by
  let Preal : Game := (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
    PMF.pure (decide (c = 0))
  let Pideal : Game := (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
      PMF.pure (decide (c = 0) && decide (u = 1))
  have h1 : Game.advantage Preal
      (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n) ≤ 1 / 2 ^ n := by
    rw [bmOTZeroCRSEnv_real_eq, Game.advantage_comm]
    exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d
      (fun c => PMF.pure (decide (c = 0)))
  have h2 := bmOTZeroCRSEnv_ideal_advantage_unif F d n
  have hpreal : Game.succProbability Preal = (F.order d : ℝ≥0)⁻¹ := by
    apply ENNReal.coe_injective
    rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)]
    simp [Preal, PMF.bind_apply]
  have hpideal : Game.succProbability Pideal = ((F.order d : ℝ≥0)⁻¹) * ((F.order d : ℝ≥0)⁻¹) := by
    apply ENNReal.coe_injective
    rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ENNReal.coe_mul,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)]
    simp [Pideal, PMF.bind_apply, ite_and, Finset.sum_ite_eq']
  have htri : Game.advantage Preal Pideal ≤
      1 / 2 ^ n + (Game.advantage
        (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n)
        (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n) +
        2 / 2 ^ n) := by
    game_trans
      (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n),
      (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n)
      using [h1, le_rfl, h2]
  have htri' : Game.advantage Preal Pideal ≤
      Game.advantage
        (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n)
        (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n) +
        3 / 2 ^ n := by
    have hsum : (1 / 2 ^ n : ℝ≥0) + (Game.advantage
        (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n)
        (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n) +
        2 / 2 ^ n) =
      Game.advantage
        (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n)
        (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n) +
        3 / 2 ^ n := by
      rw [add_left_comm]
      congr 1
      rw [← add_div]
      norm_num
    exact hsum ▸ htri
  simpa [Game.advantage, hpreal, hpideal] using htri'

/-- **Concrete fixed-group refutation for semi-honest sender privacy:** any concrete finite-control
bound `ε` on fixed group `d` that drops below
`nnDist (F.order d)⁻¹ ((F.order d)⁻¹ * (F.order d)⁻¹) - 3 / 2 ^ n` at `n` and the polynomial
profile of `bmOTZeroCRSEnv` fails `Game.IndistinguishableWithin`. -/
theorem not_bmOTSemiHonestSender_indistinguishableWithin_const
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {ε : ℕ → StageControlProfile → ℝ≥0}
    (hbelow : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      ∃ n, ε n B <
        nnDist ((F.order d : ℝ≥0)⁻¹) (((F.order d : ℝ≥0)⁻¹) * ((F.order d : ℝ≥0)⁻¹)) -
          3 / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
        (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d))
        (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d))
        (WithinBMSemiHonestControl F.toPrimeOrderGroupFamily) ε := by
  obtain ⟨B, hBc, hBg, hw⟩ := exists_withinBMSemiHonestControl_zeroCRSEnv F
  obtain ⟨n, hn⟩ := hbelow B hBc hBg
  have hlt : ε n B < Game.advantage
      (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n)
      (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTZeroCRSEnv F) n) :=
    lt_of_lt_of_le hn (tsub_le_iff_right.mpr (bmOTZeroCRSEnv_advantage_lower F d n))
  exact Game.IndistinguishableWithin.not_of_lt n B (bmOTZeroCRSEnv F) (hw n) hlt

end Cslib.Crypto.BellareMicaliOT
