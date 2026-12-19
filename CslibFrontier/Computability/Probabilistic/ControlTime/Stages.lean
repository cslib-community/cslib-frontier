/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Profile
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Finite-control stage composition profiles and budgets

Higher-level finite-control reduction combinators on top of `ControlTime.Profile`: deterministic
preparation (`prepareSteps`), two-stage `sample`/`prepare` (`samplePrepareSteps`),
`keep`/`prepare`/`post` (`keepPrepSteps`, `keepPrepPostSteps`, `SampleKeepStageOverhead`), and
`prep`/`keep`/`post` wrapping (`wrapSteps`).
-/

public section

namespace Cslib.Probability.ControlTime

open Turing.MultiTapeTM

/-- Step schedule of deterministic polynomial-time preparation `(c, d)` ahead of schedule `t`. -/
@[expose, scoped grind =, prob_time_simps] def prepareSteps (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Finite-control profile lifted across deterministic polynomial-time input preparation. -/
@[expose] def prepareControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile :=
  ⟨B.tapes + kGlue, B.states + sGlue, prepareSteps c d B.profile⟩

/-- Monotonicity of `prepareSteps c d t` in the input length. -/
theorem prepareSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (prepareSteps c d t) := fun _ _ h => by
  have := stepEnvelope_mono t (gluePoly_mono_right c d h)
  grind

/-- Parameter and step-schedule monotonicity of `prepareSteps`. -/
theorem prepareSteps_le {c₁ c₂ d₁ d₂ : ℕ} {t₁ t₂ : ℕ → ℕ}
    (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) (ht : ∀ m, t₁ m ≤ t₂ m) (m : ℕ) :
    prepareSteps c₁ d₁ t₁ m ≤ prepareSteps c₂ d₂ t₂ m := by
  have := stepEnvelope_mono_both (fun k _ => ht k) (gluePoly_mono hc hd (le_refl m))
  grind

/-- Polynomial closure of `prepareSteps`. -/
theorem polynomiallyBounded_prepareSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (prepareSteps c d t) :=
  (((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add (.const 4)

/-- Scalar `StageControlBudget` lifted across deterministic polynomial-time preparation. -/
@[expose, prob_time_simps] def prepareControlBudget (kGlue sGlue c d : ℕ)
    (maxLen : ℕ → ℕ) (b : StageControlBudget) (n : ℕ) : StageControlBudget :=
  ⟨b.tapes + kGlue, b.states + sGlue, prepareSteps c d (fun _ => b.steps) (maxLen n)⟩

/-- Lifted scalar `StageControlBudget` families remain polynomial under `prepareControlBudget`. -/
theorem prepareControlBudget_isPolynomial (kGlue sGlue c d : ℕ) {maxLen : ℕ → ℕ}
    {b : ℕ → StageControlBudget} (hb : StageControlBudget.IsPolynomial b)
    (hmax : PolynomiallyBounded maxLen) :
    StageControlBudget.IsPolynomial fun n =>
      prepareControlBudget kGlue sGlue c d maxLen (b n) n := by
  refine ⟨fun n => by simp only [prob_time_simps, hb.tapes_const],
    fun n => by simp only [prob_time_simps, hb.states_const], ?_⟩
  have hsteps : (fun n => (prepareControlBudget kGlue sGlue c d maxLen (b n) n).steps) =
      fun n => 2 * gluePoly c d (maxLen n) + (b n).steps + 4 :=
    funext fun n => by simp only [prob_time_simps]
  rw [hsteps]
  exact (((PolynomiallyBounded.const 2).mul ((polynomiallyBounded_gluePoly c d).comp hmax)).add
    hb.steps_poly).add (.const 4)

private theorem add_comm_assoc_le (a b c : ℕ) : a + b + c ≤ b + (a + c) := by omega

/-- **Unified finite-control deterministic preparation (`ControlProfile` and `UpTo`).** -/
theorem exists_withinControlProfile_prepare_upTo {α β γ : Type}
    {input : α ↪ List Bool} {target : β ↪ List Bool} {output : γ ↪ List Bool}
    {prep : α → β} (hprep : ComputableInPolyTime prep input target) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      (∀ (n : ℕ) (B : ControlProfile) (program : β → ProbComp γ),
        WithinControlProfile target output n B program →
        WithinControlProfile input output n (prepareControlProfile kGlue sGlue c d B)
          (fun a => program (prep a))) ∧
      (∀ (maxLen : ℕ → ℕ) (n : ℕ) (b : StageControlBudget) (program : β → ProbComp γ),
        WithinControlProfileUpTo target output (fun k => gluePoly c d (maxLen k)) n b program →
        WithinControlProfileUpTo input output maxLen n
          (prepareControlBudget kGlue sGlue c d maxLen b n)
          (fun a => program (prep a))) := by
  obtain ⟨t₀, s₀, c, d, hc, hd, hwrap⟩ := exists_prepare_controlTime hprep
  refine ⟨t₀ + 2, s₀ + compOverheadStates, c, d, hc, hd,
    fun n B program hP => (hwrap hP).mono (Nat.add_assoc ..).le (add_comm_assoc_le ..)
      (fun _ => le_rfl),
    fun maxLen n b program ⟨T, hT, hctrl⟩ => ⟨prepareSteps c d T, fun m hm => ?_,
      (hwrap hctrl).mono (Nat.add_assoc ..).le (add_comm_assoc_le ..) (fun _ => le_rfl)⟩⟩
  have := stepEnvelope_le fun j hj => hT j (hj.trans (gluePoly_mono_right c d hm))
  simp only [prob_time_simps]
  grind

/-- **Finite-control deterministic preparation.** -/
theorem exists_withinControlProfile_prepare {α β γ : Type}
    {input : α ↪ List Bool} {target : β ↪ List Bool} {output : γ ↪ List Bool}
    {prep : α → β} (hprep : ComputableInPolyTime prep input target) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : β → ProbComp γ),
        WithinControlProfile target output n B program →
        WithinControlProfile input output n (prepareControlProfile kGlue sGlue c d B)
          (fun a => program (prep a)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h, -⟩ := exists_withinControlProfile_prepare_upTo hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, h⟩

/-- Step schedule of `keep`-sampling followed by polynomial-time preparation `(c, d)`. -/
@[expose, prob_time_simps] def samplePrepareSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => 2 * gluePoly c d m) (prepareSteps c d t)

/-- Finite-control profile lifted across `keep`-sampling and polynomial-time preparation. -/
@[expose, prob_time_simps] def samplePrepareControlProfile (kGlue sGlue c d : ℕ)
    (B : ControlProfile) : ControlProfile :=
  ⟨B.tapes + kGlue, B.states + sGlue, samplePrepareSteps c d B.profile⟩

/-- Polynomial closure of `samplePrepareSteps`. -/
theorem polynomiallyBounded_samplePrepareSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (samplePrepareSteps c d t) :=
  polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d))
    (polynomiallyBounded_prepareSteps ht)

/-- **Finite-control two-stage `sample`/`prepare` composition.** -/
theorem exists_withinControlProfile_samplePrepare {α β γ δ : Type}
    {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {target : γ ↪ List Bool} {output : δ ↪ List Bool}
    {samp : α → ProbComp β} {prep : α × β → γ}
    (hsamp : IsPPTOn input middle samp)
    (hprep : ComputableInPolyTime prep (encProd input middle) target) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : γ → ProbComp δ),
        WithinControlProfile target output n B program →
        WithinControlProfile input output n
          (samplePrepareControlProfile kGlue sGlue c d B)
          (fun a => samp a >>= fun b => program (prep (a, b))) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hfirst₀⟩ := exists_keep_ppt_controlTime hsamp
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h₂⟩ := exists_prepare_controlTime hprep
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₂ + t₁ + 4, s₁ + s₂ + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B program hP => ?_⟩
  have hfirst := hfirst₀.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂) le_rfl)
  have hsecond := (h₂ hP).mono le_rfl le_rfl fun _ =>
    prepareSteps_le (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁) (fun _ => le_rfl) _
  exact ((hfirst.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
      (prepareSteps_mono c d B.profile) hsecond).mono
    (show B.tapes + t₂ + 2 + t₁ + 2 ≤ B.tapes + (t₂ + t₁ + 4) by omega)
    (show s₁ + (s₂ + B.states + compOverheadStates) + compOverheadStates ≤
      B.states + (s₁ + s₂ + compOverheadStates + compOverheadStates) by omega)
    (fun _ => le_rfl)).congr fun a => by simp only [pmf_norm]

/-- Step schedule of retaining data alongside deterministic preparation `(c, d)`. -/
@[expose, scoped grind =, prob_time_simps] def keepPrepSteps (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Monotonicity of `keepPrepSteps c d t`. -/
theorem keepPrepSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (keepPrepSteps c d t) := fun _ _ h => by
  have := stepEnvelope_mono t (gluePoly_mono_right c d h)
  grind

/-- Pointwise dominance of `keepPrepSteps` in `(c, d)` and `t`. -/
theorem keepPrepSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) : keepPrepSteps c d t m ≤ keepPrepSteps c' d' t' m := by
  have := stepEnvelope_mono_both (fun k _ => ht k) (gluePoly_mono hc hd (le_refl m))
  grind

/-- Specialize `keepPrepSteps` monotonicity to a scalar length cap `M` and step cap `B`. -/
theorem keepPrepSteps_le_const {c d m M B : ℕ} {T : ℕ → ℕ}
    (hm : m ≤ M) (hT : ∀ j ≤ gluePoly c d M, T j ≤ B) :
    keepPrepSteps c d T m ≤ keepPrepSteps c d (fun _ => B) M := by
  have := stepEnvelope_le fun j hj => hT j (hj.trans (gluePoly_mono_right c d hm))
  simp only [prob_time_simps]
  grind

private theorem gluePoly_add_prepareSteps_le {c₁ d₁ c₂ d₂ c d m : ℕ} {t : ℕ → ℕ}
    (hc₁ : c₁ ≤ c) (hd₁ : d₁ ≤ d) (hc₂ : c₂ ≤ c) (hd₂ : d₂ ≤ d) :
    gluePoly c₁ d₁ m + prepareSteps c₂ d₂ t m ≤ keepPrepSteps c d t m := by
  have := stepEnvelope_mono t (gluePoly_mono hc₂ hd₂ (le_refl m))
  grind

/-- Polynomial closure of `keepPrepSteps`. -/
theorem polynomiallyBounded_keepPrepSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (keepPrepSteps c d t) :=
  (((PolynomiallyBounded.const 3).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add (.const 4)

/-- Step schedule of `keep`-plus-`prepare` followed by a `gluePoly c d` post-processing step. -/
@[expose] def keepPrepPostSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (keepPrepSteps c d t) (gluePoly c d)

/-- Finite-control profile lifted across `keep`, `prepare`, and `post`. -/
@[expose] def keepPrepPostControlProfile (kGlue sGlue c d : ℕ)
    (B : ControlProfile) : ControlProfile :=
  ⟨B.tapes + kGlue, B.states + sGlue, keepPrepPostSteps c d B.profile⟩

/-- Scalar finite-control budget lifted across `keep`, `prepare`, and `post` at length `m`. -/
@[expose] def keepPrepPostControlBudget (kGlue sGlue c d : ℕ)
    (B : StageControlBudget) (m : ℕ) : StageControlBudget :=
  ⟨B.tapes + kGlue, B.states + sGlue, keepPrepPostSteps c d (fun _ => B.steps) m⟩

/-- Monotonicity of `keepPrepPostSteps c d t`. -/
theorem keepPrepPostSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (keepPrepPostSteps c d t) :=
  seqTime_mono (keepPrepSteps_mono c d t) (gluePoly_mono_right c d)

/-- Pointwise dominance of `keepPrepPostSteps` in `(c, d)` and `t`. -/
theorem keepPrepPostSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    keepPrepPostSteps c d t m ≤ keepPrepPostSteps c' d' t' m :=
  seqTime_le (keepPrepSteps_le hc hd ht) (fun _ => gluePoly_mono hc hd le_rfl)
    (gluePoly_mono_right c' d') m

/-- Specialize `keepPrepPostSteps` monotonicity to a scalar length cap `M` and step cap `B`. -/
theorem keepPrepPostSteps_le_const {c d m M B : ℕ} {T : ℕ → ℕ}
    (hm : m ≤ M) (hT : ∀ j ≤ gluePoly c d M, T j ≤ B) :
    keepPrepPostSteps c d T m ≤ keepPrepPostSteps c d (fun _ => B) M := by
  have := keepPrepSteps_le_const hm hT
  simp only [keepPrepPostSteps, seqTime]
  grind

/-- Polynomial closure of `keepPrepPostSteps`. -/
theorem polynomiallyBounded_keepPrepPostSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (keepPrepPostSteps c d t) :=
  polynomiallyBounded_seqTime (polynomiallyBounded_keepPrepSteps ht)
    (polynomiallyBounded_gluePoly c d)

/-- **Finite-control `keep`-and-`prepare` stage composition.** -/
theorem exists_keepPrep_controlTime {α κ β : Type}
    {input : α ↪ List Bool} {encK : κ ↪ List Bool} {middle : β ↪ List Bool}
    {keep : α → κ} {prepare : α → β}
    (hkeep : ComputableInPolyTime keep input encK)
    (hprep : ComputableInPolyTime prepare input middle) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input (encProd encK output) (tp + t₀) (sp + s₀)
        (fun a => keepPrepSteps c d T (input a).length)
        (fun a => (fun b => (keep a, b)) <$> program (prepare a)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_controlTime hkeep
  refine ⟨t₂ + t₁ + 2, s₂ + s₁ + compOverheadStates, c₁ + c₂, d₁ + d₂, by omega, by omega,
    fun {_} {_} {_} {_} {_} {_} hprog =>
      (h2 (h1 hprog)).mono (by omega) (by omega) fun _ =>
        gluePoly_add_prepareSteps_le (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁)
          (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂)⟩

/-- **Finite-control `keep`/`prepare`/`post` stage composition.** -/
theorem exists_keepPrepPost_controlTime {α κ β γ δ : Type}
    {input : α ↪ List Bool} {encK : κ ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {final : δ ↪ List Bool}
    {keep : α → κ} {prepare : α → β} {post : κ × γ → δ}
    (hkeep : ComputableInPolyTime keep input encK)
    (hprep : ComputableInPolyTime prepare input middle)
    (hpost : ComputableInPolyTime post (encProd encK output) final) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
        ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
        ComputesInControlTimeOn input final (tp + t₀) (sp + s₀)
          (fun a => keepPrepPostSteps c d T (input a).length)
          (fun a => do
            let b ← program (prepare a)
            return post (keep a, b)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keepPrep_controlTime hkeep hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₂ + t₁ + 2, s₁ + s₂ + compOverheadStates, c, d, by omega, by omega,
    fun {_} {_} {_} {T} hprog => ?_⟩
  have h1' := (h1 hprog).mono le_rfl le_rfl fun _ =>
    keepPrepSteps_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have h2' := h2.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  exact ((h1'.bind_seqTime (t₁ := keepPrepSteps c d T) (gluePoly_mono_right c d) h2').mono
    (by omega) (by omega) fun _ => le_rfl).congr fun a => by simp only [pmf_norm]

/-- **Finite-control `WithinControlProfile` lift across `keep`, `prepare`, and `post`.** -/
theorem exists_withinControlProfile_keepPrepPost {α κ β γ δ : Type}
    {input : α ↪ List Bool} {encK : κ ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {final : δ ↪ List Bool}
    {keep : α → κ} {prepare : α → β} {post : κ × γ → δ}
    (hkeep : ComputableInPolyTime keep input encK)
    (hprep : ComputableInPolyTime prepare input middle)
    (hpost : ComputableInPolyTime post (encProd encK output) final) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : β → ProbComp γ),
        WithinControlProfile middle output n B program →
        WithinControlProfile input final n (keepPrepPostControlProfile kGlue sGlue c d B)
          (fun a => do
            let b ← program (prepare a)
            return post (keep a, b)) := by
  obtain ⟨t₀, s₀, c, d, hc, hd, h⟩ := exists_keepPrepPost_controlTime hkeep hprep hpost
  exact ⟨t₀, s₀, c, d, hc, hd, fun _ _ _ hP => h hP⟩

/-- Finite-control overhead constants for
`samplePrepareControlProfile ∘ keepPrepPostControlProfile`. -/
structure SampleKeepStageOverhead where
  /-- Extra tapes for `keep`/`prepare`/`post`. -/
  kPrep : ℕ
  /-- Extra control states for `keep`/`prepare`/`post`. -/
  sPrep : ℕ
  /-- Polynomial coefficient for `keepPrepPostSteps`. -/
  cPrep : ℕ
  /-- Polynomial degree for `keepPrepPostSteps`. -/
  dPrep : ℕ
  /-- Extra tapes for leading `samplePrepare`. -/
  kSamp : ℕ
  /-- Extra control states for leading `samplePrepare`. -/
  sSamp : ℕ
  /-- Polynomial coefficient for `samplePrepareSteps`. -/
  cSamp : ℕ
  /-- Polynomial degree for `samplePrepareSteps`. -/
  dSamp : ℕ

/-- Lift a `ControlProfile` through `SampleKeepStageOverhead`. -/
@[expose] def SampleKeepStageOverhead.controlProfile (ov : SampleKeepStageOverhead)
    (B : ControlProfile) : ControlProfile :=
  samplePrepareControlProfile ov.kSamp ov.sSamp ov.cSamp ov.dSamp
    (keepPrepPostControlProfile ov.kPrep ov.sPrep ov.cPrep ov.dPrep B)

/-- Polynomial closure of `SampleKeepStageOverhead.controlProfile`. -/
theorem SampleKeepStageOverhead.polynomiallyBounded_profile (ov : SampleKeepStageOverhead)
    {B : ControlProfile} (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (ov.controlProfile B).profile :=
  polynomiallyBounded_samplePrepareSteps (polynomiallyBounded_keepPrepPostSteps hB)

/-- Compose `exists_withinControlProfile_samplePrepare` with
`exists_withinControlProfile_keepPrepPost`. -/
theorem exists_withinControlProfile_sampleKeepPrepPost
    {X M I C Out : Type} {encX : X ↪ List Bool} {encM : M ↪ List Bool}
    {encI : I ↪ List Bool} {encC : C ↪ List Bool} {encOut : Out ↪ List Bool}
    {samp : X → ProbComp M} {prep : X × M → I} {post : (X × M) × C → Out}
    (hsamp : IsPPTOn encX encM samp)
    (hprep : ComputableInPolyTime prep (encProd encX encM) encI)
    (hpost : ComputableInPolyTime post (encProd (encProd encX encM) encC) encOut) :
    ∃ ov : SampleKeepStageOverhead,
      1 ≤ ov.cPrep ∧ 1 ≤ ov.dPrep ∧ 1 ≤ ov.cSamp ∧ 1 ≤ ov.dSamp ∧
      ∀ (n : ℕ) (B : ControlProfile) (stage : I → ProbComp C),
        WithinControlProfile encI encC n B stage →
        WithinControlProfile encX encOut n (ov.controlProfile B)
          (fun x => do
            let m ← samp x
            let res ← stage (prep (x, m))
            return post ((x, m), res)) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ :=
    exists_withinControlProfile_keepPrepPost
      (ComputableInPolyTime.of_eq (f := id) (encIn := encProd encX encM) fun _ => rfl)
      hprep hpost
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_withinControlProfile_samplePrepare hsamp
      (ComputableInPolyTime.of_eq (f := id) (encIn := encProd encX encM) fun _ => rfl)
  exact ⟨⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂⟩, hc₁, hd₁, hc₂, hd₂, fun n B stage hstage =>
    h2 n _ _ (h1 n B stage hstage)⟩

/-- Step schedule of preprocessing, target retention, and postprocessing with constants `(c, d)`. -/
@[expose, prob_time_simps] def wrapSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (prepareSteps c d (fun k => gluePoly c d k + t k)) (gluePoly c d)

/-- Finite-control profile lifted across preprocessing, target retention, and postprocessing. -/
@[expose, prob_time_simps] def wrapControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile :=
  ⟨B.tapes + kGlue, B.states + sGlue, wrapSteps c d B.profile⟩

/-- Polynomial closure of `wrapSteps`. -/
theorem polynomiallyBounded_wrapSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (wrapSteps c d t) :=
  polynomiallyBounded_seqTime
    (polynomiallyBounded_prepareSteps ((polynomiallyBounded_gluePoly c d).add ht))
    (polynomiallyBounded_gluePoly c d)

/-- **Finite-control wrap composition (`prep`, target retention, `post`).** -/
theorem exists_withinControlProfile_wrap {α γ β δ : Type}
    {input : α ↪ List Bool} {target : γ ↪ List Bool} {middle : β ↪ List Bool}
    {output : δ ↪ List Bool} {prep : α → γ} {post : γ × β → δ}
    (hprep : ComputableInPolyTime prep input target)
    (hpost : ComputableInPolyTime post (encProd target middle) output) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (prog : γ → ProbComp β),
        WithinControlProfile target middle n B prog →
        WithinControlProfile input output n (wrapControlProfile kGlue sGlue c d B)
          (fun a => (fun b => post (prep a, b)) <$> prog (prep a)) := by
  obtain ⟨kKeep, sKeep, cKeep, dKeep, _, _, hkeep⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.id' (encIn := target))
  obtain ⟨kPrep, sPrep, cPrep, dPrep, _, _, hprepCT⟩ := exists_prepare_controlTime hprep
  obtain ⟨kPost, sPost, cPost, dPost, hcPost, hdPost, hpure⟩ := exists_pure_controlTime hpost
  let c := cKeep + cPrep + cPost
  let d := dKeep + dPrep + dPost
  refine ⟨kPost + kKeep + kPrep + 4,
    sPrep + sKeep + sPost + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B prog hw => ?_⟩
  have hkeep' := (hkeep hw).mono le_rfl le_rfl (t₂ := fun b =>
    gluePoly c d (target b).length + B.profile (target b).length) fun _ => by grind
  have h1 := (hprepCT (T := fun k => gluePoly c d k + B.profile k) hkeep').mono le_rfl le_rfl
    fun _ => prepareSteps_le (c₂ := c) (d₂ := d) (by omega) (by omega) (fun _ => le_rfl) _
  have h2 := hpure.mono le_rfl le_rfl fun _ => gluePoly_mono (c' := c) (d' := d)
    (by omega) (by omega) le_rfl
  exact ((h1.bind_seqTime (gluePoly_mono_right c d) h2).mono
    (show kPost + (kKeep + B.tapes + kPrep + 2) + 2 ≤ B.tapes + (kPost + kKeep + kPrep + 4) by
      omega)
    (show sPrep + (sKeep + B.states) + compOverheadStates + sPost + compOverheadStates ≤
      B.states + (sPrep + sKeep + sPost + compOverheadStates + compOverheadStates) by omega)
    (fun _ => le_rfl)).congr fun a => by
    simp only [pmf_norm]
    rfl

end Cslib.Probability.ControlTime
