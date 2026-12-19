/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime
public import CslibFrontier.Computability.Probabilistic.ControlTime.Init
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Finite-control profiles, envelopes, and base machine lifts

Defines `ControlProfile`, monotone step envelopes (`stepEnvelope`), polynomial glue bounds
(`gluePoly`), sequential step composition (`seqTime`), global/capped profile predicates, and base
finite-control machine composition and extraction theorems (`#5285`).
-/

public section

namespace Cslib.Probability.ControlTime

open Turing.MultiTapeTM

/-- Concrete length-indexed finite-control resource profile: maximum tape count, finite-control
state cardinality, and encoded-input-length step schedule `profile`. -/
structure ControlProfile where
  /-- Maximum number of machine tapes. -/
  tapes : ℕ
  /-- Maximum cardinality of the finite control state space. -/
  states : ℕ
  /-- Step schedule indexed by encoded input length. -/
  profile : ℕ → ℕ

/-- Monotone envelope `max_{k ≤ m} T k` of a step profile `T`. -/
@[expose] def stepEnvelope (T : ℕ → ℕ) (m : ℕ) : ℕ :=
  Finset.sup (Finset.range (m + 1)) T

/-- Polynomial bound `c * (m + 1) ^ d` charged for fixed polynomial-time glue. -/
@[expose] def gluePoly (c d m : ℕ) : ℕ :=
  c * (m + 1) ^ d

/-- Step charge `2 * t₁ m + t₂ (t₁ m) + 4` of running a length-`m` stage within `t₁` steps
followed by a stage within `t₂` steps of its (at most `t₁ m`-bit) intermediate output. -/
@[expose, scoped grind =, prob_time_simps] def seqTime (t₁ t₂ : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * t₁ m + t₂ (t₁ m) + 4

/-- Every entry up to `m` is bounded by `stepEnvelope T m`. -/
theorem le_stepEnvelope (T : ℕ → ℕ) {k m : ℕ} (h : k ≤ m) : T k ≤ stepEnvelope T m :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- Monotonicity of `stepEnvelope T` in the length cap. -/
theorem stepEnvelope_mono (T : ℕ → ℕ) : Monotone (stepEnvelope T) := fun _ _ h =>
  Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

/-- Pointwise and length-cap monotonicity of `stepEnvelope`. -/
theorem stepEnvelope_le {T : ℕ → ℕ} {m t : ℕ} (h : ∀ k ≤ m, T k ≤ t) : stepEnvelope T m ≤ t :=
  Finset.sup_le fun k hk => h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Simultaneous function and cap monotonicity of `stepEnvelope`. -/
theorem stepEnvelope_mono_both {t₁ t₂ : ℕ → ℕ} {m₁ m₂ : ℕ}
    (ht : ∀ k ≤ m₁, t₁ k ≤ t₂ k) (hm : m₁ ≤ m₂) :
    stepEnvelope t₁ m₁ ≤ stepEnvelope t₂ m₂ :=
  stepEnvelope_le fun k hk => (ht k hk).trans (le_stepEnvelope t₂ (hk.trans hm))

/-- Constant schedules are fixed points of `stepEnvelope`. -/
@[simp, prob_time_simps]
theorem stepEnvelope_const (t m : ℕ) : stepEnvelope (fun _ => t) m = t :=
  Finset.sup_const ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ t

/-- Joint monotonicity of `gluePoly` in coefficient, degree, and input length. -/
theorem gluePoly_mono {c d c' d' m m' : ℕ} (hc : c ≤ c') (hd : d ≤ d') (hm : m ≤ m') :
    gluePoly c d m ≤ gluePoly c' d' m' :=
  Nat.mul_le_mul hc (le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ hm) d)
    (Nat.pow_le_pow_right (Nat.succ_pos m') hd))

scoped grind_pattern gluePoly_mono => gluePoly c d m, gluePoly c' d' m'

/-- Monotonicity of `gluePoly c d` in its length argument. -/
theorem gluePoly_mono_right (c d : ℕ) : Monotone (gluePoly c d) := fun _ _ h =>
  gluePoly_mono le_rfl le_rfl h

/-- Sequential composition of monotone schedules is monotone. -/
theorem seqTime_mono {t₁ t₂ : ℕ → ℕ} (h₁ : Monotone t₁) (h₂ : Monotone t₂) :
    Monotone (seqTime t₁ t₂) := fun _ _ h => by
  have := h₁ h
  have := h₂ this
  grind

/-- Pointwise monotonicity of `seqTime` when the upper second schedule is monotone. -/
theorem seqTime_le {t₁ t₂ t₁' t₂' : ℕ → ℕ} (h₁ : ∀ m, t₁ m ≤ t₁' m) (h₂ : ∀ m, t₂ m ≤ t₂' m)
    (h₂' : Monotone t₂') (m : ℕ) : seqTime t₁ t₂ m ≤ seqTime t₁' t₂' m := by
  have := h₁ m
  have := (h₂ (t₁ m)).trans (h₂' (h₁ m))
  grind

/-- Monotone envelopes preserve polynomial boundedness. -/
theorem polynomiallyBounded_stepEnvelope {T : ℕ → ℕ} (hT : PolynomiallyBounded T) :
    PolynomiallyBounded (stepEnvelope T) := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hT
  exact PolynomiallyBounded.of_forall_le c d fun m => stepEnvelope_le fun k hk =>
    (hle k).trans (gluePoly_mono le_rfl le_rfl hk)

/-- Every `gluePoly c d` is polynomially bounded. -/
theorem polynomiallyBounded_gluePoly (c d : ℕ) : PolynomiallyBounded (gluePoly c d) :=
  (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)

/-- Sequential schedule composition preserves polynomial boundedness. -/
theorem polynomiallyBounded_seqTime {t₁ t₂ : ℕ → ℕ} (h₁ : PolynomiallyBounded t₁)
    (h₂ : PolynomiallyBounded t₂) : PolynomiallyBounded (seqTime t₁ t₂) :=
  (((PolynomiallyBounded.const 2).mul h₁).add (h₂.comp h₁)).add (.const 4)

/-- Every polynomially bounded function lies below some `gluePoly c d` with `1 ≤ c` and `1 ≤ d`. -/
theorem exists_le_gluePoly {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ m, f m ≤ gluePoly c d m := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hf
  exact ⟨c + 1, d + 1, Nat.le_add_left 1 c, Nat.le_add_left 1 d, fun m =>
    (hle m).trans (gluePoly_mono (Nat.le_succ c) (Nat.le_succ d) le_rfl)⟩

/-- A program runs within the finite-control profile `b : ControlProfile` (at most `b.tapes`
work tapes, `b.states` control states, and `b.profile |(input a)|` halting steps). -/
@[expose] def WithinGlobalControlProfile {α β : Type} (input : α ↪ List Bool)
    (output : β ↪ List Bool) (b : ControlProfile) (program : α → ProbComp β) : Prop :=
  ComputesInControlTimeOn input output b.tapes b.states
    (fun a => b.profile (input a).length) program

/-- Constant indexed adapter for security games whose budgets may depend on a security
parameter. Admission for a fixed profile is global, independent of the parameter. -/
@[expose] def WithinControlProfile {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool) :
    ℕ → ControlProfile → (α → ProbComp β) → Prop :=
  fun _ => WithinGlobalControlProfile input output

/-- A program satisfies scalar finite-control budget `b : StageControlBudget` up to input length
`maxLen n`. -/
@[expose] def WithinControlProfileUpTo {α β : Type} (input : α ↪ List Bool)
    (output : β ↪ List Bool) (maxLen : ℕ → ℕ) (n : ℕ) (b : StageControlBudget)
    (program : α → ProbComp β) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ b.steps) ∧
    ComputesInControlTimeOn input output b.tapes b.states (fun a => T (input a).length) program

end Cslib.Probability.ControlTime

namespace Cslib.Probability

open Turing.MultiTapeTM ControlTime

namespace ComputesInControlTimeOn

variable {α β γ : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
  {output : γ ↪ List Bool} {tapes states tapes₁ tapes₂ states₁ states₂ : ℕ}
  {t t₁ : α → ℕ} {program program' : α → ProbComp γ}

/-- Distributional equality preserves the realizing finite-control machine and budget. -/
theorem congr (h : ComputesInControlTimeOn input output tapes states t program)
    (heq : ∀ a, ProbComp.eval (program a) = ProbComp.eval (program' a)) :
    ComputesInControlTimeOn input output tapes states t program' := by
  rcases h with ⟨k, State, hfin, machine, hk, hs, hmachine⟩
  exact ⟨k, State, hfin, machine, hk, hs, fun a =>
    ⟨(congrArg (PMF.map output) (heq a)).symm.trans (hmachine a).1, (hmachine a).2⟩⟩

/-- Every supported encoded output has length at most the step budget `t a`. -/
theorem length_le (h : ComputesInControlTimeOn input output tapes states t program) (a : α)
    {result : γ} (hresult : result ∈ (ProbComp.eval (program a)).support) :
    (output result).length ≤ t a :=
  h.computesInTimeOn.length_le a hresult

/-- Sequence two finite-control halting realizations, charging additive tapes `+ 2`, additive
control states `+ compOverheadStates`, and `2 * t₁ a + t₂' a + 4` steps. -/
theorem bind {first : α → ProbComp β} {second : β → ProbComp γ} {t₂ : β → ℕ} {t₂' : α → ℕ}
    (hfirst : ComputesInControlTimeOn input middle tapes₁ states₁ t₁ first)
    (hsecond : ComputesInControlTimeOn middle output tapes₂ states₂ t₂ second)
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ b ≤ t₂' a) :
    ComputesInControlTimeOn input output (tapes₂ + tapes₁ + 2)
      (states₁ + states₂ + compOverheadStates) (fun a => 2 * t₁ a + t₂' a + 4)
      (fun a => do
        let b ← first a
        second b) := by
  obtain ⟨k₁, State₁, _, m₁, hk₁, hs₁, hm₁⟩ := hfirst
  obtain ⟨k₂, State₂, _, m₂, hk₂, hs₂, hm₂⟩ := hsecond
  obtain ⟨State, hfin, m, hcard, hm⟩ := ComputesInTimeOn.exists_comp_machine m₁ m₂ hm₁ hm₂ ht₂
  exact ⟨k₂ + k₁ + 2, State, hfin, m, by omega, by omega, hm⟩

/-- Sequential composition of finite-control length-indexed budgets when the second step profile
is monotone. -/
theorem bind_seqTime {first : α → ProbComp β} {second : β → ProbComp γ} {t₁ t₂ : ℕ → ℕ}
    (ht₂ : Monotone t₂)
    (h₁ : ComputesInControlTimeOn input middle tapes₁ states₁
      (fun a => t₁ (input a).length) first)
    (h₂ : ComputesInControlTimeOn middle output tapes₂ states₂
      (fun b => t₂ (middle b).length) second) :
    ComputesInControlTimeOn input output (tapes₂ + tapes₁ + 2)
      (states₁ + states₂ + compOverheadStates) (fun a => seqTime t₁ t₂ (input a).length)
      (fun a => first a >>= second) :=
  h₁.bind h₂ fun a _ hb => ht₂ (h₁.length_le a hb)

end ComputesInControlTimeOn

namespace ControlTime

/-- Lift a deterministic time-and-space computation to a finite-control halting realization. -/
theorem exists_computesInControlTimeOn_of_computableInTimeAndSpace {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f input output t s) :
    ∃ tapes states : ℕ,
      ComputesInControlTimeOn input output tapes states t (fun a => pure (f a)) := by
  obtain ⟨k, State, hfinite, m, hm⟩ := h.computesInTimeOn
  exact ⟨k, Nat.card State, k, State, hfinite, m, le_rfl, le_rfl, hm⟩

/-- **Finite-control retention of polynomial-time data across encoding-preserving maps.** -/
theorem exists_keep_controlTime_of_enc {α₀ κ : Type} {enc₀ : α₀ ↪ List Bool}
    {keepEnc : κ ↪ List Bool} {keep₀ : α₀ → κ}
    (hkeep : ComputableInPolyTime keep₀ enc₀ keepEnc) :
    ∃ tapes₀ states₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {α β : Type} {input : α ↪ List Bool}
      {right : β ↪ List Bool} {f : α → α₀} (_hf : ∀ a, input a = enc₀ (f a))
      {program : α → ProbComp β} {tapes₂ states₂ : ℕ} {tp : α → ℕ},
      ComputesInControlTimeOn input right tapes₂ states₂ tp program →
      ComputesInControlTimeOn input (encProd keepEnc right) (tapes₀ + tapes₂)
        (states₀ + states₂) (fun a => gluePoly c d (input a).length + tp a)
        (fun a => (fun b => (keep₀ (f a), b)) <$> program a) := by
  have hdel : ComputableInPolyTime (fun a => delimit (keepEnc (keep₀ a))) enc₀ encBits :=
    ComputableInPolyTime.delimit.comp (ComputableInPolyTime.of_enc_eq hkeep fun _ => rfl)
  obtain ⟨k₀, s₀, c, d, hc, hd, hprep⟩ := ComputesInTimeOn.exists_prepend_polyTime_machine hdel
  refine ⟨k₀, s₀, c, d, hc, hd,
    fun {α} {β} {input} {right} {f} hf {program} {tapes₂} {states₂} {tp}
      ⟨k₂, State₂, _, m₂, hk₂, hs₂, hm₂⟩ => ?_⟩
  obtain ⟨State, hfin, m, hcard, hm⟩ := hprep hf m₂ hm₂
  exact ⟨max k₀ k₂, State, hfin, m, by omega, by omega, hm⟩

/-- **Finite-control retention of polynomial-time data.** -/
theorem exists_keep_controlTime {α κ : Type} {input : α ↪ List Bool} {keepEnc : κ ↪ List Bool}
    {keep : α → κ} (hkeep : ComputableInPolyTime keep input keepEnc) :
    ∃ tapes₀ states₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {β : Type} {right : β ↪ List Bool}
      {program : α → ProbComp β} {tapes₂ states₂ : ℕ} {tp : α → ℕ},
      ComputesInControlTimeOn input right tapes₂ states₂ tp program →
      ComputesInControlTimeOn input (encProd keepEnc right) (tapes₀ + tapes₂)
        (states₀ + states₂) (fun a => gluePoly c d (input a).length + tp a)
        (fun a => (fun b => (keep a, b)) <$> program a) := by
  obtain ⟨tapes₀, states₀, c, d, hc, hd, h⟩ := exists_keep_controlTime_of_enc hkeep
  exact ⟨tapes₀, states₀, c, d, hc, hd, fun hprog => h (f := id) (fun _ => rfl) hprog⟩

/-- **Finite-control deterministic glue.** -/
theorem exists_pure_controlTime {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f input output) :
    ∃ tapes₀ states₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesInControlTimeOn input output tapes₀ states₀ (fun a => gluePoly c d (input a).length)
        (fun a => pure (f a)) := by
  obtain ⟨_, _, ht, _, hcomp⟩ := hf.exists_bounds
  obtain ⟨c, d, hc, hd, hle⟩ := exists_le_gluePoly ht
  obtain ⟨tapes₀, states₀, htime⟩ :=
    exists_computesInControlTimeOn_of_computableInTimeAndSpace hcomp
  exact ⟨tapes₀, states₀, c, d, hc, hd, htime.mono le_rfl le_rfl fun a => hle _⟩

/-- **Finite-control preparation of an adversary stage.** -/
theorem exists_prepare_controlTime {α β : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {prepare : α → β} (hprep : ComputableInPolyTime prepare input middle) :
    ∃ tapes₀ states₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tapesp statesp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tapesp statesp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input output (tapesp + tapes₀ + 2)
        (states₀ + statesp + compOverheadStates)
        (fun a => 2 * gluePoly c d (input a).length +
          stepEnvelope T (gluePoly c d (input a).length) + 4)
        (fun a => program (prepare a)) := by
  obtain ⟨tapes₀, states₀, c, d, hc, hd, hpure⟩ := exists_pure_controlTime hprep
  refine ⟨tapes₀, states₀, c, d, hc, hd, fun {_} {_} {_} {_} {_} {T} hprog => ?_⟩
  refine (hpure.bind hprog fun a b hb => ?_).congr fun a => by simp only [pmf_norm]
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
  rw [hb]
  exact le_stepEnvelope T (hpure.length_le a (by rw [ProbComp.eval_pure, PMF.mem_support_pure_iff]))

/-- Every uniform strict PPT program admits fixed finite-control dimensions `(tapes, states)` and
polynomial step bound `gluePoly c d`. -/
theorem exists_computesInControlTimeOn_of_isPPTOn {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {program : α → ProbComp β} (h : IsPPTOn input output program) :
    ∃ tapes states c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesInControlTimeOn input output tapes states
        (fun a => gluePoly c d (input a).length) program := by
  obtain ⟨_, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h
  obtain ⟨c, d, hle⟩ := ht.exists_le
  obtain ⟨k, State, hfinite, m, hm⟩ := hcomp.mono fun a =>
    (hle a).trans (gluePoly_mono (Nat.le_succ c) (Nat.le_succ d) le_rfl)
  exact ⟨k, Nat.card State, c + 1, d + 1, Nat.le_add_left 1 c, Nat.le_add_left 1 d,
    k, State, hfinite, m, le_rfl, le_rfl, hm⟩

/-- Uniform strict PPT provides a single polynomially bounded profile on all inputs. -/
theorem exists_withinGlobalControlProfile_of_isPPTOn {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {program : α → ProbComp β} (h : IsPPTOn input output program) :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      WithinGlobalControlProfile input output b program := by
  obtain ⟨tapes, states, c, d, -, -, hc⟩ := exists_computesInControlTimeOn_of_isPPTOn h
  exact ⟨⟨tapes, states, gluePoly c d⟩, polynomiallyBounded_gluePoly c d, hc⟩

/-- Adapter for indexed games. The same global certificate applies at every index. -/
theorem exists_withinControlProfile_of_isPPTOn {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {program : α → ProbComp β} (h : IsPPTOn input output program) :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      ∀ n, WithinControlProfile input output n b program := by
  obtain ⟨b, hb, hw⟩ := exists_withinGlobalControlProfile_of_isPPTOn h
  exact ⟨b, hb, fun _ => hw⟩

/-- Every `WithinGlobalControlProfile` realization with a polynomially bounded step profile yields a
uniform strict PPT program (`IsPPTOn`). -/
theorem isPPTOn_of_withinControlProfile {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {B : ControlProfile} {prog : α → ProbComp β}
    (hB : PolynomiallyBounded B.profile) (hw : WithinGlobalControlProfile input output B prog) :
    IsPPTOn input output prog := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hB
  exact hw.computesInTimeOn.isPPTOn (PolyBounded.of_forall_le c d fun x => hle (input x).length)

/-- Realize `(fun a => (fun b => (a, b)) <$> program a)` with finite control and `2 * gluePoly`
steps for any uniform strict PPT `program`. -/
theorem exists_keep_ppt_controlTime {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {program : α → ProbComp β}
    (hprog : IsPPTOn input output program) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesInControlTimeOn input (encProd input output) t₀ s₀
        (fun a => 2 * gluePoly c d (input a).length)
        (fun a => (fun b => (a, b)) <$> program a) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_computesInControlTimeOn_of_isPPTOn hprog
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  exact ⟨t₂ + t₁, s₂ + s₁, c₁ + c₂, d₁ + d₂, by omega, by omega,
    (h2 h1).mono le_rfl le_rfl fun _ => by grind⟩

end ControlTime

end Cslib.Probability
