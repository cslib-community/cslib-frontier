/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Computability.Probabilistic.ControlTime
public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.IID
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete Finite-Control Security, Noise Margins, and Breaks for BGV

This module provides concrete finite-control (`ControlTime.ControlProfile` and scalar
`StageControlBudget`) reductions, dimensionless `< 1` noise-margin regime criteria, and concrete
break and sharpness witnesses for the symmetric and leveled BGV scheme in
`CslibFrontier.Crypto.Computational.RLWE.BGV`.

## Main results

* `Cslib.Crypto.RLWE.BGV.WithinModuleLWEControl`,
  `Cslib.Crypto.RLWE.BGV.WithinModuleLWEControlUpTo`,
  `Cslib.Crypto.RLWE.BGV.WithinDistinguisherControlUpTo`,
  `Cslib.Crypto.RLWE.BGV.decisionModuleLWEWith_of_controlWithin`:
  finite-control `ControlProfile` and bounded-length `StageControlBudget` admissibility for
  Module-LWE and distinguishing games, plus asymptotic recovery.
* `Cslib.Crypto.RLWE.BGV.fixedMessageControlWithin_of_moduleLWE`,
  `Cslib.Crypto.RLWE.BGV.fixedMessageControlWithin_upTo_of_moduleLWE`,
  `Cslib.Crypto.RLWE.BGV.fixedMessage_of_controlWithin`:
  concrete RLWE-to-BGV single-ciphertext confidentiality transfers with explicit
  `(kGlue, sGlue, c, d)` overheads and zero constructed-reduction premises.
* `Cslib.Crypto.RLWE.BGV.evalKeyFixedMessageControlWithin_of_circularSecure`,
  `Cslib.Crypto.RLWE.BGV.evalKeyFixedMessageControlWithin_upTo_of_circularSecure`,
  `Cslib.Crypto.RLWE.BGV.moduleLWEControlWithin_of_circularControlWithin`,
  `Cslib.Crypto.RLWE.BGV.moduleLWEControlWithin_upTo_of_circularControlWithin`:
  concrete joint `(evk, ct)` confidentiality and sample-projection reductions from finite-control
  BGV circular security.
* `Cslib.Crypto.RLWE.BGV.decryptFailProb_le_sum_coords`,
  `Cslib.Crypto.RLWE.BGV.modSwitch_shrinks_of_margin`,
  `Cslib.Crypto.RLWE.BGV.LeveledParams.satisfiesChain_of_margin`,
  `Cslib.Crypto.RLWE.BGV.leveledEval_correct_of_margin`,
  `Cslib.Crypto.RLWE.BGV.bgvRegime_lt_one_of_margins`:
  sampled-noise decryption failure union bounds, dimensionless `< 1` modulus-switching and leveled
  parameter criteria, and simultaneous correctness and privacy in `< 1` regimes.
* `Cslib.Crypto.RLWE.BGV.advantage_nonCoprimeModGDistinguisher_eq`,
  `Cslib.Crypto.RLWE.BGV.not_bgvControlWithin_of_nonCoprime`,
  `Cslib.Crypto.RLWE.BGV.not_moduleLWEControlWithin_zeroSecretError`,
  `Cslib.Crypto.RLWE.BGV.not_bgvControlWithin_zeroSecretError`,
  `Cslib.Crypto.RLWE.BGV.not_bgvControlWithin_zeroNoise`,
  `Cslib.Crypto.RLWE.BGV.not_decrypt_encrypt_of_two_mul_eq_q`,
  `Cslib.Crypto.RLWE.BGV.modSwitch_fails_without_congruence`,
  `Cslib.Crypto.RLWE.BGV.negacyclicMul_attains_bound`:
  concrete finite-control breaks (non-coprime `gcd t q > 1` even under uniform secret and noise,
  zero secret/noise, and uniform-secret zero noise) and exact parameter/noise sharpness witnesses.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Probability Turing.MultiTapeTM ControlTime
open scoped ENNReal NNReal

/-! ### Section 1: Finite-Control Module-LWE and Distinguisher Infrastructure -/

/-- Finite-control `ControlProfile` admissibility for typed rank/dimension Module-LWE
distinguishers over `ModuleLWE.encInput`. -/
abbrev WithinModuleLWEControl {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)] (_κ : ℕ)
    (B : ControlProfile) (D : ModuleLWE.Distinguisher m d n q) : Prop :=
  WithinControlProfile (ModuleLWE.encInput m d n q) encBool _κ B
    fun x => D x.secParam x.matrix x.target

/-- Bounded-length scalar `StageControlBudget` admissibility for Module-LWE distinguishers. -/
abbrev WithinModuleLWEControlUpTo {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (maxLen : ℕ → ℕ) (κ : ℕ) (b : StageControlBudget)
    (D : ModuleLWE.Distinguisher m d n q) : Prop :=
  WithinControlProfileUpTo (ModuleLWE.encInput m d n q) encBool maxLen κ b
    fun x => D x.secParam x.matrix x.target

/-- Bounded-length scalar `StageControlBudget` admissibility for word-level distinguishers. -/
abbrev WithinDistinguisherControlUpTo
    (maxLen : ℕ → ℕ) (n : ℕ) (b : StageControlBudget)
    (adversary : Distinguisher) : Prop :=
  WithinControlProfileUpTo (encProd encUnary encBits) encBool maxLen n b
    fun x => adversary x.1 x.2

/-- Word-level `WithinDistinguisherControl` lifts directly to `WithinModuleLWEControl` via
`ModuleLWE.Distinguisher.ofWords` with zero overhead. -/
theorem withinModuleLWEControl_ofWords {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {κ : ℕ} {B : ControlProfile} {W : Distinguisher}
    (hW : WithinDistinguisherControl κ B W) :
    WithinModuleLWEControl κ B
      (ModuleLWE.Distinguisher.ofWords (m := m) (d := d) (n := n) (q := q) W) := by
  obtain ⟨k, State, hfin, machine, hk, hs, hrun⟩ := hW
  exact ⟨k, State, hfin, machine, hk, hs, fun x => hrun (ModuleLWE.Input.words x)⟩

/-- Word-level `WithinDistinguisherControlUpTo` lifts directly to `WithinModuleLWEControlUpTo` via
`ModuleLWE.Distinguisher.ofWords` with zero overhead. -/
theorem withinModuleLWEControlUpTo_ofWords {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {maxLen : ℕ → ℕ} {κ : ℕ} {b : StageControlBudget} {W : Distinguisher}
    (hW : WithinDistinguisherControlUpTo maxLen κ b W) :
    WithinModuleLWEControlUpTo maxLen κ b
      (ModuleLWE.Distinguisher.ofWords (m := m) (d := d) (n := n) (q := q) W) := by
  obtain ⟨T, hT, k, State, hfin, machine, hk, hs, hrun⟩ := hW
  exact ⟨T, hT, k, State, hfin, machine, hk, hs, fun x => hrun (ModuleLWE.Input.words x)⟩

/-- Recover uniform asymptotic `DecisionModuleLWEWith` from finite-control `WithinModuleLWEControl`
bounds whose error surface is negligible along every polynomially bounded step profile. -/
theorem decisionModuleLWEWith_of_controlWithin {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher m d n q) κ =>
        ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      WithinModuleLWEControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionModuleLWEWith m d n q secret error := by
  rw [decisionModuleLWEWith_iff_encoded]
  refine indistinguishable_of_controlWithin (ε := ε) (fun κ B W hW => ?_) hneg
  dsimp only
  rw [ModuleLWE.distinguishingGame_realEnsemble, ModuleLWE.distinguishingGame_uniformEnsemble]
  exact hconc κ B _ (withinModuleLWEControl_ofWords hW)

/-- Target input length threshold needed to realize a `samplePrepare` reduction up to `maxLen n`. -/
@[expose] def samplePrepareTargetLen (c d : ℕ) (maxLen : ℕ → ℕ) (n : ℕ) : ℕ :=
  gluePoly c d (2 * gluePoly c d (maxLen n))

/-- Scalar `StageControlBudget` lifted across a `samplePrepare` reduction with parameters
`(kGlue, sGlue, c, d)` up to input length `maxLen n`. -/
@[expose] def samplePrepareControlBudget (kGlue sGlue c d : ℕ) (maxLen : ℕ → ℕ)
    (b : StageControlBudget) (n : ℕ) : StageControlBudget where
  tapes := b.tapes + kGlue
  states := b.states + sGlue
  steps := samplePrepareSteps c d (fun _ => b.steps) (maxLen n)

/-- Lifted scalar `StageControlBudget` families remain polynomial when the underlying budget family
and input length cap `maxLen` are polynomial. -/
theorem samplePrepareControlBudget_isPolynomial (kGlue sGlue c d : ℕ) {maxLen : ℕ → ℕ}
    {b : ℕ → StageControlBudget} (hb : StageControlBudget.IsPolynomial b)
    (hmax : PolynomiallyBounded maxLen) :
    StageControlBudget.IsPolynomial fun n =>
      samplePrepareControlBudget kGlue sGlue c d maxLen (b n) n := by
  refine ⟨fun n => by simp only [samplePrepareControlBudget, hb.tapes_const],
    fun n => by simp only [samplePrepareControlBudget, hb.states_const], ?_⟩
  have hg := polynomiallyBounded_gluePoly c d
  have h1 : PolynomiallyBounded fun n => 2 * gluePoly c d (maxLen n) :=
    (PolynomiallyBounded.const 2).mul (hg.comp hmax)
  have h2 : PolynomiallyBounded fun n =>
      2 * gluePoly c d (2 * gluePoly c d (maxLen n)) + (b n).steps + 4 :=
    (((PolynomiallyBounded.const 2).mul (hg.comp h1)).add hb.steps_poly).add (.const 4)
  have hsteps :
      (fun n => (samplePrepareControlBudget kGlue sGlue c d maxLen (b n) n).steps) =
        fun n =>
          2 * (2 * gluePoly c d (maxLen n)) +
            (2 * gluePoly c d (2 * gluePoly c d (maxLen n)) + (b n).steps + 4) + 4 := by
    funext n
    simp only [samplePrepareControlBudget, samplePrepareSteps, seqTime, stepEnvelope_const]
  rw [hsteps]
  exact (((PolynomiallyBounded.const 2).mul h1).add h2).add (.const 4)

/-- Lift bounded-length `WithinControlProfileUpTo` across a uniform `samplePrepare` reduction
lemma. -/
theorem withinControlProfileUpTo_of_samplePrepare {α β γ δ : Type}
    {input : α ↪ List Bool} {target : γ ↪ List Bool} {output : δ ↪ List Bool}
    {samp : α → ProbComp β} {prep : α × β → γ} {kGlue sGlue c d : ℕ}
    (hsp : ∀ (n : ℕ) (B : ControlProfile) (program : γ → ProbComp δ),
      WithinControlProfile target output n B program →
      WithinControlProfile input output n (samplePrepareControlProfile kGlue sGlue c d B)
        (fun a => samp a >>= fun b => program (prep (a, b))))
    {maxLen : ℕ → ℕ} {n : ℕ} {b : StageControlBudget} {program : γ → ProbComp δ}
    (hw : WithinControlProfileUpTo target output (samplePrepareTargetLen c d maxLen) n b
      program) :
    WithinControlProfileUpTo input output maxLen n
      (samplePrepareControlBudget kGlue sGlue c d maxLen b n)
      (fun a => samp a >>= fun y => program (prep (a, y))) := by
  obtain ⟨T, hT, hctrl⟩ := hw
  refine ⟨samplePrepareSteps c d T, fun m hm => ?_, ?_⟩
  · have h1 := gluePoly_mono_right c d hm
    have h2 : gluePoly c d (2 * gluePoly c d m) ≤ samplePrepareTargetLen c d maxLen n :=
      gluePoly_mono_right c d (by omega)
    have hstep : stepEnvelope T (gluePoly c d (2 * gluePoly c d m)) ≤ b.steps :=
      stepEnvelope_le fun j hj => hT j (hj.trans h2)
    simp only [samplePrepareControlBudget, samplePrepareTargetLen, samplePrepareSteps, seqTime,
      stepEnvelope_const] at h2 ⊢
    omega
  · exact hsp n ⟨b.tapes, b.states, T⟩ program hctrl

private theorem samplePrepareSteps_mono_params {c₁ c₂ d₁ d₂ : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂)
    (t : ℕ → ℕ) (m : ℕ) :
    samplePrepareSteps c₁ d₁ t m ≤ samplePrepareSteps c₂ d₂ t m := by
  have h1 : gluePoly c₁ d₁ m ≤ gluePoly c₂ d₂ m := gluePoly_mono hc hd le_rfl
  have h2 : gluePoly c₁ d₁ (2 * gluePoly c₁ d₁ m) ≤ gluePoly c₂ d₂ (2 * gluePoly c₂ d₂ m) :=
    gluePoly_mono hc hd (by omega)
  have h3 := stepEnvelope_mono t h2
  simp only [samplePrepareSteps, seqTime]
  omega

/-- Monotonicity of `WithinDistinguisherControl` in finite-control resources. -/
theorem withinDistinguisherControl_mono {n : ℕ} {B₁ B₂ : ControlProfile} {W : Distinguisher}
    (h : WithinDistinguisherControl n B₁ W)
    (ht : B₁.tapes ≤ B₂.tapes) (hs : B₁.states ≤ B₂.states)
    (hp : ∀ m, B₁.profile m ≤ B₂.profile m) :
    WithinDistinguisherControl n B₂ W :=
  h.mono ht hs fun _ => hp _

/-- Shrinking the input length cap preserves `WithinDistinguisherControlUpTo`. -/
theorem withinDistinguisherControlUpTo_mono_maxLen {maxLen₁ maxLen₂ : ℕ → ℕ} {n : ℕ}
    {b : StageControlBudget} {W : Distinguisher}
    (h : WithinDistinguisherControlUpTo maxLen₂ n b W) (hle : maxLen₁ n ≤ maxLen₂ n) :
    WithinDistinguisherControlUpTo maxLen₁ n b W := by
  obtain ⟨T, hT, hctrl⟩ := h
  exact ⟨T, fun m hm => hT m (hm.trans hle), hctrl⟩

/-- Enlarging the scalar `StageControlBudget` preserves `WithinDistinguisherControlUpTo`. -/
theorem withinDistinguisherControlUpTo_mono_budget {maxLen : ℕ → ℕ} {n : ℕ}
    {b₁ b₂ : StageControlBudget} {W : Distinguisher}
    (h : WithinDistinguisherControlUpTo maxLen n b₁ W) (hle : b₁.Le b₂) :
    WithinDistinguisherControlUpTo maxLen n b₂ W := by
  obtain ⟨T, hT, hctrl⟩ := h
  exact ⟨T, fun m hm => (hT m hm).trans hle.2.2, hctrl.mono hle.1 hle.2.1 fun _ => le_rfl⟩

/-- Lift finite-control distinguisher admissibility (`WithinDistinguisherControl` and
`WithinDistinguisherControlUpTo`) across any deterministic polynomial-time word transformation
`f : ℕ × List Bool → List Bool`, with uniform `(kGlue, sGlue, c, d)` overheads independent of the
adversary and security parameter. -/
theorem exists_withinDistinguisherControl_map {f : ℕ × List Bool → List Bool}
    (hf : ComputableInPolyTime f (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      (∀ n B adversary, WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (samplePrepareControlProfile kGlue sGlue c d B)
          fun κ w => adversary κ (f (κ, w))) ∧
      (∀ maxLen n b adversary,
        WithinDistinguisherControlUpTo (samplePrepareTargetLen c d maxLen) n b adversary →
        WithinDistinguisherControlUpTo maxLen n
          (samplePrepareControlBudget kGlue sGlue c d maxLen b n)
          fun κ w => adversary κ (f (κ, w))) := by
  let samp : ℕ × List Bool → ProbComp Unit := fun _ => pure ()
  let prep : (ℕ × List Bool) × Unit → ℕ × List Bool := fun p => (p.1.1, f p.1)
  have hsamp : IsPPTOn (encProd encUnary encBits) encUnit samp :=
    (ComputableInPolyTime.const ()).isPPTOn
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) encUnit) (encProd encUnary encBits) :=
    ((ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst (encProd encUnary encBits) encUnit)).prod
      (hf.comp (ComputableInPolyTime.fst (encProd encUnary encBits) encUnit))
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hsp⟩ :=
    exists_withinControlProfile_samplePrepare
      (input := encProd encUnary encBits) (middle := encUnit)
      (target := encProd encUnary encBits) (output := encBool) hsamp hprep
  have heval (adversary : Distinguisher) (a : ℕ × List Bool) :
      ProbComp.eval (samp a >>= fun y => adversary (prep (a, y)).1 (prep (a, y)).2) =
        ProbComp.eval (adversary a.1 (f a)) := by
    simp only [samp, prep, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hW => ?_, fun maxLen n b adversary hW => ?_⟩
  · exact (hsp n B (fun x => adversary x.1 x.2) hW).congr (heval adversary)
  · obtain ⟨T, hT, hctrl⟩ :=
      withinControlProfileUpTo_of_samplePrepare hsp (maxLen := maxLen) (n := n) (b := b) hW
    exact ⟨T, hT, hctrl.congr (heval adversary)⟩

/-- Combine two deterministic polynomial-time word maps `(f₀, f₁)` into a single shared overhead
tuple `(kGlue, sGlue, c, d)` (`1 ≤ c`, `1 ≤ d`) suitable for symmetric two-message hybrids without
requiring error monotonicity. -/
theorem exists_withinDistinguisherControl_pairMap {f₀ f₁ : ℕ × List Bool → List Bool}
    (hf₀ : ComputableInPolyTime f₀ (encProd encUnary encBits) encBits)
    (hf₁ : ComputableInPolyTime f₁ (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      (∀ n B adversary, WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (samplePrepareControlProfile kGlue sGlue c d B)
          (fun κ w => adversary κ (f₀ (κ, w))) ∧
        WithinDistinguisherControl n (samplePrepareControlProfile kGlue sGlue c d B)
          (fun κ w => adversary κ (f₁ (κ, w)))) ∧
      (∀ maxLen n b adversary,
        WithinDistinguisherControlUpTo (samplePrepareTargetLen c d maxLen) n b adversary →
        WithinDistinguisherControlUpTo maxLen n
          (samplePrepareControlBudget kGlue sGlue c d maxLen b n)
          (fun κ w => adversary κ (f₀ (κ, w))) ∧
        WithinDistinguisherControlUpTo maxLen n
          (samplePrepareControlBudget kGlue sGlue c d maxLen b n)
          (fun κ w => adversary κ (f₁ (κ, w)))) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hprof₀, hup₀⟩ := exists_withinDistinguisherControl_map hf₀
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hprof₁, hup₁⟩ := exists_withinDistinguisherControl_map hf₁
  let kG := max k₀ k₁
  let sG := max s₀ s₁
  let cG := max c₀ c₁
  let dG := max d₀ d₁
  have htar₀ (maxLen : ℕ → ℕ) (n : ℕ) :
      samplePrepareTargetLen c₀ d₀ maxLen n ≤ samplePrepareTargetLen cG dG maxLen n := by
    have hinner : gluePoly c₀ d₀ (maxLen n) ≤ gluePoly cG dG (maxLen n) :=
      gluePoly_mono (le_max_left c₀ c₁) (le_max_left d₀ d₁) le_rfl
    exact gluePoly_mono (le_max_left c₀ c₁) (le_max_left d₀ d₁) (by omega)
  have htar₁ (maxLen : ℕ → ℕ) (n : ℕ) :
      samplePrepareTargetLen c₁ d₁ maxLen n ≤ samplePrepareTargetLen cG dG maxLen n := by
    have hinner : gluePoly c₁ d₁ (maxLen n) ≤ gluePoly cG dG (maxLen n) :=
      gluePoly_mono (le_max_right c₀ c₁) (le_max_right d₀ d₁) le_rfl
    exact gluePoly_mono (le_max_right c₀ c₁) (le_max_right d₀ d₁) (by omega)
  refine ⟨kG, sG, cG, dG, hc₀.trans (le_max_left _ _), hd₀.trans (le_max_left _ _),
    fun n B adv hW => ⟨?_, ?_⟩, fun maxLen n b adv hW => ⟨?_, ?_⟩⟩
  · exact withinDistinguisherControl_mono (hprof₀ n B adv hW)
      (Nat.add_le_add_left (le_max_left _ _) _) (Nat.add_le_add_left (le_max_left _ _) _)
      fun m => samplePrepareSteps_mono_params (le_max_left _ _) (le_max_left _ _) B.profile m
  · exact withinDistinguisherControl_mono (hprof₁ n B adv hW)
      (Nat.add_le_add_left (le_max_right _ _) _) (Nat.add_le_add_left (le_max_right _ _) _)
      fun m => samplePrepareSteps_mono_params (le_max_right _ _) (le_max_right _ _) B.profile m
  · exact withinDistinguisherControlUpTo_mono_budget
      (hup₀ maxLen n b adv (withinDistinguisherControlUpTo_mono_maxLen hW (htar₀ maxLen n)))
      ⟨Nat.add_le_add_left (le_max_left _ _) _, Nat.add_le_add_left (le_max_left _ _) _,
        samplePrepareSteps_mono_params (le_max_left _ _) (le_max_left _ _) _ _⟩
  · exact withinDistinguisherControlUpTo_mono_budget
      (hup₁ maxLen n b adv (withinDistinguisherControlUpTo_mono_maxLen hW (htar₁ maxLen n)))
      ⟨Nat.add_le_add_left (le_max_right _ _) _, Nat.add_le_add_left (le_max_right _ _) _,
        samplePrepareSteps_mono_params (le_max_right _ _) (le_max_right _ _) _ _⟩

/-! ### Section 2: Concrete Rank-1 RLWE-to-BGV Fixed-Message Confidentiality -/

/-- Word-level reduction distinguisher transforming a rank-1 `ModuleLWE` word via
`scaleShiftWord` before invoking `W`. -/
@[expose] def scaleShiftDistinguisher (q t : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (W : Distinguisher) : Distinguisher :=
  fun κ w => W κ (scaleShiftWord (q κ) (t κ) (mCoeffs κ) w)

private theorem bgv_scaleShift_twoHop_advantage_le (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ)) (W : Distinguisher) (κ : ℕ) :
    let W₀ := scaleShiftDistinguisher q t
      (fun k => coeffResidues (castPoly (q := q k) (centerLiftPoly (m₀ k)))) W
    let W₁ := scaleShiftDistinguisher q t
      (fun k => coeffResidues (castPoly (q := q k) (centerLiftPoly (m₁ k)))) W
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₀ κ) (W κ))
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₁ κ) (W κ)) ≤
      ModuleLWE.advantage (secret κ) (error κ)
        (ModuleLWE.Distinguisher.ofWords (m := fun _ => 1) (d := fun _ => 1) (n := d) (q := q)
          W₀ κ) +
      ModuleLWE.advantage (secret κ) (error κ)
        (ModuleLWE.Distinguisher.ofWords (m := fun _ => 1) (d := fun _ => 1) (n := d) (q := q)
          W₁ κ) := by
  dsimp only
  let mc₀ := fun k => coeffResidues (castPoly (q := q k) (centerLiftPoly (m₀ k)))
  let mc₁ := fun k => coeffResidues (castPoly (q := q k) (centerLiftPoly (m₁ k)))
  let W₀ := scaleShiftDistinguisher q t mc₀ W
  let W₁ := scaleShiftDistinguisher q t mc₁ W
  have hreal₀ : distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
      (fun k => polyLaw (error k)) m₀ κ) (W κ) =
      ModuleLWE.realGame (secret κ) (error κ)
        (ModuleLWE.Distinguisher.ofWords (m := fun _ => 1) (d := fun _ => 1) (n := d) (q := q)
          W₀ κ) := by
    rw [← realEnsemble_map_scaleShiftWord d q t secret error m₀ hcop κ,
      ← ModuleLWE.distinguishingGame_realEnsemble]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      scaleShiftDistinguisher, W₀, mc₀]
  have hreal₁ : distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
      (fun k => polyLaw (error k)) m₁ κ) (W κ) =
      ModuleLWE.realGame (secret κ) (error κ)
        (ModuleLWE.Distinguisher.ofWords (m := fun _ => 1) (d := fun _ => 1) (n := d) (q := q)
          W₁ κ) := by
    rw [← realEnsemble_map_scaleShiftWord d q t secret error m₁ hcop κ,
      ← ModuleLWE.distinguishingGame_realEnsemble]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      scaleShiftDistinguisher, W₁, mc₁]
  have hunif₀ : distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ)
      (W κ) = ModuleLWE.randomGame
        (ModuleLWE.Distinguisher.ofWords (m := fun _ => 1) (d := fun _ => 1) (n := d) (q := q)
          W₀ κ) := by
    conv_lhs => rw [← uniformEnsemble_map_scaleShiftWord d q t m₀ hcop κ]
    rw [← ModuleLWE.distinguishingGame_uniformEnsemble]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      scaleShiftDistinguisher, W₀, mc₀]
  have hunif₁ : distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ)
      (W κ) = ModuleLWE.randomGame
        (ModuleLWE.Distinguisher.ofWords (m := fun _ => 1) (d := fun _ => 1) (n := d) (q := q)
          W₁ κ) := by
    conv_lhs => rw [← uniformEnsemble_map_scaleShiftWord d q t m₁ hcop κ]
    rw [← ModuleLWE.distinguishingGame_uniformEnsemble]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      scaleShiftDistinguisher, W₁, mc₁]
  rw [hreal₀, hreal₁]
  refine (Game.advantage_triangle _
    (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ)) _).trans
    (add_le_add ?_ ?_)
  · rw [hunif₀]
    rfl
  · rw [hunif₁, Game.advantage_comm]
    rfl

/-- **Concrete RLWE-to-BGV single-ciphertext confidentiality (`ControlProfile`)**: a finite-control
rank-1 Module-LWE bound `ε` transfers to a concrete BGV fixed-message indistinguishability bound
`2 * ε κ (samplePrepareControlProfile kGlue sGlue c d B)` with uniform `(kGlue, sGlue, c, d)` and
zero constructed-reduction premises. -/
theorem fixedMessageControlWithin_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q) κ =>
        ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      WithinModuleLWEControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₀ κ) (W κ))
        (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₁ κ) (W κ))
        WithinDistinguisherControl
        (fun κ B => 2 * ε κ (samplePrepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprof, _⟩ :=
    exists_withinDistinguisherControl_pairMap
      (computableInPolyTime_scaleShiftWord hq ht hm₀)
      (computableInPolyTime_scaleShiftWord hq ht hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => ?_⟩
  obtain ⟨hW₀, hW₁⟩ := hprof κ B W hW
  have h0 := hlwe κ (samplePrepareControlProfile kGlue sGlue c dGlue B) _
    (withinModuleLWEControl_ofWords hW₀)
  have h1 := hlwe κ (samplePrepareControlProfile kGlue sGlue c dGlue B) _
    (withinModuleLWEControl_ofWords hW₁)
  exact (bgv_scaleShift_twoHop_advantage_le d q t secret error m₀ m₁ hcop W κ).trans
    ((add_le_add h0 h1).trans_eq (two_mul _).symm)

/-- **Concrete RLWE-to-BGV single-ciphertext confidentiality (scalar `StageControlBudget` `UpTo`)**:
a bounded-length finite-control rank-1 Module-LWE bound transfers directly to scalar
`StageControlBudget` BGV indistinguishability. -/
theorem fixedMessageControlWithin_upTo_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (lweMaxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q) κ =>
        ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControlUpTo lweMaxLen) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₀ κ) (W κ))
        (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₁ κ) (W κ))
        (WithinDistinguisherControlUpTo (samplePrepareTargetLen c dGlue lweMaxLen))
        (fun κ b => 2 * ε κ (samplePrepareControlBudget kGlue sGlue c dGlue lweMaxLen b κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, _, hup⟩ :=
    exists_withinDistinguisherControl_pairMap
      (computableInPolyTime_scaleShiftWord hq ht hm₀)
      (computableInPolyTime_scaleShiftWord hq ht hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ b W hW => ?_⟩
  obtain ⟨hW₀, hW₁⟩ := hup lweMaxLen κ b W hW
  have h0 := hlwe κ (samplePrepareControlBudget kGlue sGlue c dGlue lweMaxLen b κ) _
    (withinModuleLWEControlUpTo_ofWords hW₀)
  have h1 := hlwe κ (samplePrepareControlBudget kGlue sGlue c dGlue lweMaxLen b κ) _
    (withinModuleLWEControlUpTo_ofWords hW₁)
  exact (bgv_scaleShift_twoHop_advantage_le d q t secret error m₀ m₁ hcop W κ).trans
    ((add_le_add h0 h1).trans_eq (two_mul _).symm)

/-- Recover uniform strict-PPT BGV fixed-message indistinguishability directly from a finite-control
rank-1 `ModuleLWE` bound. -/
theorem fixedMessage_of_controlWithin (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q) κ =>
        ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      WithinModuleLWEControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun k => polyLaw (secret k)) (fun k => polyLaw (error k)) m₀)
      (encodedEnsemble d q t (fun k => polyLaw (secret k)) (fun k => polyLaw (error k)) m₁) := by
  obtain ⟨kGlue, sGlue, c, dGlue, -, -, hconc⟩ :=
    fixedMessageControlWithin_of_moduleLWE d q t secret error m₀ m₁ hcop hq ht hm₀ hm₁ hlwe
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hB' : PolynomiallyBounded (samplePrepareControlProfile kGlue sGlue c dGlue B).profile :=
    polynomiallyBounded_samplePrepareSteps hB
  exact Negligible.const_mul (hneg _ hB') 2

/-! ### Section 3: Concrete Joint `(evk, ct)` Confidentiality and Sample Projection -/

/-- Word-level reduction distinguisher transforming `(evk, sampleWord)` into `(evk, ct(m))` via
`evalKeyScaleShiftWord` before invoking `W`. -/
@[expose] def evalKeyScaleShiftDistinguisher (q t : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (W : Distinguisher) : Distinguisher :=
  fun κ w => W κ (evalKeyScaleShiftWord (q κ) (t κ) (mCoeffs κ) w)

/-- Project out the rank-1 `ModuleLWE` sample word from an encoded `(evk, sampleWord)` input. -/
@[expose] def evalKeySampleProj (word : List Bool) : List Bool :=
  ((Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode word).2

/-- Distinguisher running a sample-level distinguisher `W` on `evalKeySampleProj`. -/
@[expose] def evalKeySampleProjDistinguisher (W : Distinguisher) : Distinguisher :=
  fun κ w => W κ (evalKeySampleProj w)

private theorem bgv_evalKey_twoHop_advantage_le (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ)) (W : Distinguisher) (κ : ℕ) :
    let W₀ := evalKeyScaleShiftDistinguisher q t
      (fun j => coeffResidues (castPoly (q := q j) (centerLiftPoly (m₀ j)))) W
    let W₁ := evalKeyScaleShiftDistinguisher q t
      (fun j => coeffResidues (castPoly (q := q j) (centerLiftPoly (m₁ j)))) W
    Game.advantage
        (distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ))
        (distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ)) ≤
      Game.advantage
        (distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W₀ κ))
        (distinguishingGame (circularIdealEnsemble d q ℓ κ) (W₀ κ)) +
      Game.advantage
        (distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W₁ κ))
        (distinguishingGame (circularIdealEnsemble d q ℓ κ) (W₁ κ)) := by
  dsimp only
  let mc₀ := fun j => coeffResidues (castPoly (q := q j) (centerLiftPoly (m₀ j)))
  let mc₁ := fun j => coeffResidues (castPoly (q := q j) (centerLiftPoly (m₁ j)))
  let W₀ := evalKeyScaleShiftDistinguisher q t mc₀ W
  let W₁ := evalKeyScaleShiftDistinguisher q t mc₁ W
  have hreal₀ : distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ) =
      distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W₀ κ) := by
    rw [← circularRealEnsemble_map_evalKeyScaleShiftWord d q t b ℓ k hk secret error m₀ hcop κ]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      evalKeyScaleShiftDistinguisher, W₀, mc₀]
  have hreal₁ : distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ) =
      distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W₁ κ) := by
    rw [← circularRealEnsemble_map_evalKeyScaleShiftWord d q t b ℓ k hk secret error m₁ hcop κ]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      evalKeyScaleShiftDistinguisher, W₁, mc₁]
  have hid₀ : distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ) =
      distinguishingGame (circularIdealEnsemble d q ℓ κ) (W₀ κ) := by
    conv_lhs => rw [← circularIdealEnsemble_map_evalKeyScaleShiftWord d q t ℓ m₀ hcop κ]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      evalKeyScaleShiftDistinguisher, W₀, mc₀]
  have hid₁ : distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ) =
      distinguishingGame (circularIdealEnsemble d q ℓ κ) (W₁ κ) := by
    conv_lhs => rw [← circularIdealEnsemble_map_evalKeyScaleShiftWord d q t ℓ m₁ hcop κ]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      evalKeyScaleShiftDistinguisher, W₁, mc₁]
  rw [hreal₀, hreal₁]
  refine (Game.advantage_triangle _
    (distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ)) _).trans (add_le_add ?_ ?_)
  · rw [hid₀]
  · rw [hid₁, Game.advantage_comm]

/-- **Concrete joint `(evk, ct)` confidentiality (`ControlProfile`)**: a finite-control circular
security bound `ε` on `(circularRealEnsemble, circularIdealEnsemble)` yields concrete joint
fixed-message indistinguishability of `(rlk, autk, ct(m₀))` vs `(rlk, autk, ct(m₁))`. -/
theorem evalKeyFixedMessageControlWithin_of_circularSecure (d q t b ℓ k : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ =>
          distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ))
        (fun W κ =>
          distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ))
        WithinDistinguisherControl
        (fun κ B => 2 * ε κ (samplePrepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprof, _⟩ :=
    exists_withinDistinguisherControl_pairMap
      (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₀)
      (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => ?_⟩
  obtain ⟨hW₀, hW₁⟩ := hprof κ B W hW
  let B' := samplePrepareControlProfile kGlue sGlue c dGlue B
  exact (bgv_evalKey_twoHop_advantage_le d q t b ℓ k hk secret error m₀ m₁ hcop W κ).trans
    ((add_le_add (hcirc κ B' _ hW₀) (hcirc κ B' _ hW₁)).trans_eq (two_mul _).symm)

/-- **Concrete joint `(evk, ct)` confidentiality (scalar `StageControlBudget` `UpTo`)**:
bounded-length finite-control circular security transfers directly to joint `(evk, ct(m))`
indistinguishability under scalar `StageControlBudget`. -/
theorem evalKeyFixedMessageControlWithin_upTo_of_circularSecure (d q t b ℓ k : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (circMaxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      (WithinDistinguisherControlUpTo circMaxLen) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ =>
          distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ))
        (fun W κ =>
          distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ))
        (WithinDistinguisherControlUpTo (samplePrepareTargetLen c dGlue circMaxLen))
        (fun κ budget =>
          2 * ε κ (samplePrepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, _, hup⟩ :=
    exists_withinDistinguisherControl_pairMap
      (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₀)
      (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ budget W hW => ?_⟩
  obtain ⟨hW₀, hW₁⟩ := hup circMaxLen κ budget W hW
  let b' := samplePrepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ
  exact (bgv_evalKey_twoHop_advantage_le d q t b ℓ k hk secret error m₀ m₁ hcop W κ).trans
    ((add_le_add (hcirc κ b' _ hW₀) (hcirc κ b' _ hW₁)).trans_eq (two_mul _).symm)

/-- Recover asymptotic `CircularSecure` from a finite-control concrete circular-security bound. -/
theorem circularSecure_of_controlWithin (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ)) (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    CircularSecure d q t b ℓ k hk secret error :=
  indistinguishable_of_controlWithin hcirc hneg

/-- Recover uniform strict-PPT joint `(evk, ct)` fixed-message indistinguishability directly from
a finite-control concrete circular-security bound. -/
theorem evalKeyFixedMessage_of_controlWithin (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ)) (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀)
      (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁) :=
  evalKey_fixedMessage_of_circularSecure d q t b ℓ k hk secret error m₀ m₁ hcop hq ht hm₀ hm₁
    (circularSecure_of_controlWithin d q t b ℓ k hk secret error hcirc hneg)

private theorem circularRealEnsemble_map_sampleProj (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ)) (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) :
    (circularRealEnsemble d q t b ℓ k hk secret error κ).map evalKeySampleProj =
      ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ := by
  simp only [circularRealEnsemble, ModuleLWE.realEnsemble, ModuleLWE.sampleLaw, evalKeySampleProj,
    encodeEvalAndSample, pmf_norm, Decoder.decode_enc]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [PMF.bind_const, PMF.bind_const]

private theorem circularIdealEnsemble_map_sampleProj (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) :
    (circularIdealEnsemble d q ℓ κ).map evalKeySampleProj =
      ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ := by
  simp only [circularIdealEnsemble, ModuleLWE.uniformEnsemble, evalKeySampleProj,
    encodeEvalAndSample, pmf_norm, Decoder.decode_enc]
  rw [PMF.bind_const]
  exact PMF.bind_pure_comp ModuleLWE.encodeSample _

private theorem computableInPolyTime_evalKeySampleProj :
    ComputableInPolyTime (fun p : ℕ × List Bool => evalKeySampleProj p.2)
      (encProd encUnary encBits) encBits := by
  have hdec :=
    (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).computableInPolyTime
  exact (hdec.comp (ComputableInPolyTime.snd encUnary encBits)).snd'

/-- Concrete sample projection (`ControlProfile`): a finite-control circular-security bound implies
a concrete word-level rank-1 Module-LWE bound with `samplePrepareControlProfile` overhead. -/
theorem moduleLWEControlWithin_of_circularControlWithin (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ)) (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ =>
          distinguishingGame (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ)
            (W κ))
        (fun W κ =>
          distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
        WithinDistinguisherControl
        (fun κ B => ε κ (samplePrepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprof, _⟩ :=
    exists_withinDistinguisherControl_map computableInPolyTime_evalKeySampleProj
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => ?_⟩
  dsimp only
  rw [← circularRealEnsemble_map_sampleProj d q t b ℓ k hk secret error κ,
    ← circularIdealEnsemble_map_sampleProj d q ℓ κ]
  simpa only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def] using
    hcirc κ (samplePrepareControlProfile kGlue sGlue c dGlue B) _ (hprof κ B W hW)

/-- Concrete sample projection (scalar `StageControlBudget` `UpTo`): bounded-length finite-control
circular security implies a concrete bounded-length word-level rank-1 Module-LWE bound. -/
theorem moduleLWEControlWithin_upTo_of_circularControlWithin (d q t b ℓ k : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (circMaxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      (WithinDistinguisherControlUpTo circMaxLen) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ =>
          distinguishingGame (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ)
            (W κ))
        (fun W κ =>
          distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
        (WithinDistinguisherControlUpTo (samplePrepareTargetLen c dGlue circMaxLen))
        (fun κ budget =>
          ε κ (samplePrepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, _, hup⟩ :=
    exists_withinDistinguisherControl_map computableInPolyTime_evalKeySampleProj
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ budget W hW => ?_⟩
  dsimp only
  rw [← circularRealEnsemble_map_sampleProj d q t b ℓ k hk secret error κ,
    ← circularIdealEnsemble_map_sampleProj d q ℓ κ]
  simpa only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def] using
    hcirc κ (samplePrepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ) _
      (hup circMaxLen κ budget W hW)

/-! ### Section 4: Noise-Margin and `< 1` Regime Criteria -/

/-- Fresh BGV decryption fails over integer error `errorIntLaw` at most with the probability that
some noise coordinate exceeds `B_e`, provided `2 * (t / 2 + t * B_e) < q`. -/
theorem decryptFailProb_le_of_tail {d t q B_e : ℕ} [NeZero t]
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t / 2 + t * B_e) < q) :
    (errorIntLaw.toOuterMeasure {e | decrypt t s (encrypt t s a e m) ≠ m}).toReal ≤
      (errorIntLaw.toOuterMeasure {e | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|}).toReal := by
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (errorIntLaw.toOuterMeasure.mono fun e he => ?_)
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hnot
  exact he (decrypt_encrypt s a e m hnot hq)

/-- Union bound over `Fin d` coordinates for fresh BGV decryption failure probability. -/
theorem decryptFailProb_le_sum_coords {d t q B_e : ℕ} [NeZero t]
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t / 2 + t * B_e) < q) :
    (errorIntLaw.toOuterMeasure {e | decrypt t s (encrypt t s a e m) ≠ m}).toReal ≤
      ∑ i : Fin d, (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal := by
  refine (decryptFailProb_le_of_tail errorIntLaw s a m hq).trans ?_
  have hcov : {e : Negacyclic ℤ d | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|} =
      ⋃ i ∈ (Finset.univ : Finset (Fin d)), {e | (B_e : ℤ) < |e.coeffs i|} :=
    Set.ext fun e => by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  rw [hcov]
  exact Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le errorIntLaw Finset.univ _

/-- Uniform per-coordinate tail `< 1 / d` guarantees fresh BGV decryption failure `< 1`. -/
theorem decryptFailProb_lt_one_of_coordTail {d t q B_e : ℕ} [NeZero t]
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t / 2 + t * B_e) < q) {p_coord : ℝ}
    (htail : ∀ i : Fin d,
      (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord)
    (hlt : (d : ℝ) * p_coord < 1) :
    (errorIntLaw.toOuterMeasure {e | decrypt t s (encrypt t s a e m) ≠ m}).toReal < 1 := by
  refine (decryptFailProb_le_sum_coords errorIntLaw s a m hq).trans_lt ?_
  have hsum : ∑ i : Fin d,
      (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ (d : ℝ) * p_coord := by
    calc ∑ i : Fin d, (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal
        ≤ ∑ _i : Fin d, p_coord := Finset.sum_le_sum fun i _ => htail i
      _ = (d : ℝ) * p_coord := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  exact hsum.trans_lt hlt

/-- Dimensionless `< 1` modulus-switching shrinkage criterion: whenever the scaling ratio plus
normalized rounding floor `(t/2) * (1 + d * B_s) / B` is at most `1` and `2 * B / q' < 1`,
`modSwitch` preserves `‖v'‖_∞ ≤ B` and decrypts cleanly at modulus `q'`. -/
theorem modSwitch_shrinks_of_margin {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hq' : 0 < q') (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v)
    (hm : castPoly (q := t) v = m) {B : ℝ} (hB_pos : 0 < B)
    (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ B)
    (hshrink : ((q' : ℝ) / (q : ℝ)) +
      (((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ))) / B ≤ 1)
    (hdec : (2 * B) / (q' : ℝ) < 1) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' ct).phase (castPoly (q := q') s_int) = castPoly (q := q') v' ∧
      castPoly (q := t) v' = m ∧
      (∀ i : Fin d, |(v'.coeffs i : ℝ)| ≤ B) ∧
      decrypt t (castPoly (q := q') s_int) (modSwitch t q q' ct) = m := by
  obtain ⟨v', hph', hcast', hbd⟩ :=
    modSwitch_phase_and_noise_le ht hq hmod s_int hs ct v hphase
  have hB_le : ((q' : ℝ) / (q : ℝ)) * B + ((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) ≤ B := by
    have hmul := mul_le_mul_of_nonneg_right hshrink hB_pos.le
    rwa [one_mul, add_mul, div_mul_cancel₀ _ hB_pos.ne'] at hmul
  have hv' : ∀ i : Fin d, |(v'.coeffs i : ℝ)| ≤ B := fun i => by
    have hmul := mul_le_mul_of_nonneg_left (hv i)
      (div_nonneg (Nat.cast_nonneg q') (Nat.cast_nonneg q))
    exact (hbd i).trans (by linarith)
  have h2B : 2 * B < (q' : ℝ) := by
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'
    simpa only [one_mul] using (div_lt_one hq'_pos).mp hdec
  have hdec' : decrypt t (castPoly (q := q') s_int) (modSwitch t q q' ct) = m := by
    refine decrypt_of_phase (castPoly (q := q') s_int) _ v' m hph' (hcast'.trans hm) fun i => ?_
    have hi := hv' i
    have hlt : (2 : ℝ) * |(v'.coeffs i : ℝ)| < (q' : ℝ) := by linarith
    exact_mod_cast hlt
  exact ⟨v', hph', hcast'.trans hm, hv', hdec'⟩

/-- Constructive `< 1` dimensionless ratio criterion discharging `LeveledParams.SatisfiesChain`. -/
theorem LeveledParams.satisfiesChain_of_margin {d t L A : ℕ} (P : LeveledParams d t L) {B : ℝ}
    (hB_pos : 0 < B) (hfresh : (P.freshBd : ℝ) / B ≤ 1)
    (hmul : ∀ j < L,
      (((P.q j : ℝ) / (P.q (j + 1) : ℝ)) *
          ((d : ℝ) * ((A : ℝ) * B) * ((A : ℝ) * B) +
            (t : ℝ) * (P.ksLen (j + 1) : ℝ) * (d : ℝ) *
              ((2 ^ P.b (j + 1) - 1 : ℕ) : ℝ) * (P.kskBd : ℝ)) +
        ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ))) / B ≤ 1)
    (hsw : ∀ j < L,
      (((P.q j : ℝ) / (P.q (j + 1) : ℝ)) * ((A : ℝ) * B) +
        ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ))) / B ≤ 1) :
    P.SatisfiesChain A B := by
  refine ⟨hB_pos.le, (div_le_one hB_pos).mp hfresh, fun j hj => ?_, fun j hj => ?_⟩
  · exact (div_le_one hB_pos).mp (hmul j hj)
  · exact (div_le_one hB_pos).mp (hsw j hj)

/-- Leveled BGV evaluation correctness from normalized `< 1` noise margins
(`satisfiesChain_of_margin` plus `2 * (A * B) / P.q 0 < 1`). -/
theorem leveledEval_correct_of_margin {d t L A : ℕ} (P : LeveledParams d t L) {B : ℝ}
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : P.ValidRelinKeys s_int rlk e_rlk)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → Ciphertext d (P.q L))
    (hfresh : P.ValidFreshInputs s_int inputs cts)
    (hB_pos : 0 < B) (hfreshBd : (P.freshBd : ℝ) / B ≤ 1)
    (hmul : ∀ j < L,
      (((P.q j : ℝ) / (P.q (j + 1) : ℝ)) *
          ((d : ℝ) * ((A : ℝ) * B) * ((A : ℝ) * B) +
            (t : ℝ) * (P.ksLen (j + 1) : ℝ) * (d : ℝ) *
              ((2 ^ P.b (j + 1) - 1 : ℕ) : ℝ) * (P.kskBd : ℝ)) +
        ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ))) / B ≤ 1)
    (hsw : ∀ j < L,
      (((P.q j : ℝ) / (P.q (j + 1) : ℝ)) * ((A : ℝ) * B) +
        ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ))) / B ≤ 1)
    (hdec : (2 * ((A : ℝ) * B)) / (P.q 0 : ℝ) < 1)
    (c : Circuit d t L 0) (hA : c.maxAddFactor ≤ A) :
    decrypt t (castPoly (q := P.q 0) s_int) (c.evalCt P rlk cts) = c.evalPlain inputs := by
  have hchain := P.satisfiesChain_of_margin hB_pos hfreshBd hmul hsw
  have hq0 : (0 : ℝ) < (P.q 0 : ℝ) := Nat.cast_pos.mpr (P.hq_pos 0 (Nat.zero_le L))
  have hdec' : 2 * ((A : ℝ) * B) < (P.q 0 : ℝ) := (div_lt_one hq0).mp hdec
  exact leveledEval_correct_of_chain P s_int hs rlk e_rlk hrlk inputs cts hfresh hchain hdec' c hA

/-- Union bound for `N` i.i.d. fresh error samples producing fresh ciphertexts bounded by
`P.freshBd` simultaneously across all `N` inputs and `d` coordinates. -/
theorem freshInputsValidProb_ge_of_coordTail {d t L N B_e : ℕ} (P : LeveledParams d t L)
    [NeZero t] (errorIntLaw : PMF (Negacyclic ℤ d))
    (inputs : Fin N → Negacyclic (ZMod t) d) (hbd : t / 2 + t * B_e ≤ P.freshBd) {p_coord : ℝ}
    (htail : ∀ i : Fin d,
      (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord) :
    1 - (N : ℝ) * (d : ℝ) * p_coord ≤
      ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure
        {e_vec | ∀ (r : Fin N) (i : Fin d),
          |(centerLiftPoly (inputs r) + (t : ℤ) • e_vec r).coeffs i| ≤ P.freshBd}).toReal := by
  let good : Set (Fin N → Negacyclic ℤ d) :=
    {e_vec | ∀ (r : Fin N) (i : Fin d),
      |(centerLiftPoly (inputs r) + (t : ℤ) • e_vec r).coeffs i| ≤ P.freshBd}
  let bad : Set (Fin N → Negacyclic ℤ d) :=
    {e_vec | ∃ r : Fin N, ∃ i : Fin d, (B_e : ℤ) < |(e_vec r).coeffs i|}
  have hsub : goodᶜ ⊆ bad := fun e_vec he => by
    by_contra hnot
    simp only [bad, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    refine he fun r i => ?_
    have hm := abs_centerLiftPoly_le (inputs r) i
    have he_r := hnot r i
    have htri := abs_add_le ((centerLiftPoly (inputs r)).coeffs i) (((t : ℤ) • e_vec r).coeffs i)
    have hsmul : |((t : ℤ) • e_vec r).coeffs i| = (t : ℤ) * |(e_vec r).coeffs i| := by
      rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast]
    have hmul : (t : ℤ) * |(e_vec r).coeffs i| ≤ (t : ℤ) * B_e :=
      mul_le_mul_of_nonneg_left he_r (Int.natCast_nonneg t)
    have hle1 : |(centerLiftPoly (inputs r) + (t : ℤ) • e_vec r).coeffs i| ≤
        |(centerLiftPoly (inputs r)).coeffs i| + (t : ℤ) * |(e_vec r).coeffs i| := by
      rw [Negacyclic.coeffs_add, Pi.add_apply, ← hsmul]
      exact htri
    omega
  have hbad_le : ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure bad).toReal ≤
      (N : ℝ) * (d : ℝ) * p_coord := by
    rw [← Cslib.Probability.PMF.piFin_const]
    let E : Fin N → Set (Negacyclic ℤ d) := fun _ => {e | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|}
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_piFin_exists_le
      (fun _ : Fin N => errorIntLaw) E).trans ?_
    have hone (r : Fin N) : (errorIntLaw.toOuterMeasure (E r)).toReal ≤ (d : ℝ) * p_coord := by
      have hcov : E r =
          ⋃ i ∈ (Finset.univ : Finset (Fin d)), {e | (B_e : ℤ) < |e.coeffs i|} :=
        Set.ext fun _ => by simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ,
          exists_true_left]
      rw [hcov]
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _).trans ?_
      calc ∑ i : Fin d, (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal
          ≤ ∑ _i : Fin d, p_coord := Finset.sum_le_sum fun i _ => htail i
        _ = (d : ℝ) * p_coord := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ r : Fin N, (errorIntLaw.toOuterMeasure (E r)).toReal
        ≤ ∑ _r : Fin N, (d : ℝ) * p_coord := Finset.sum_le_sum fun r _ => hone r
      _ = (N : ℝ) * (d : ℝ) * p_coord := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hcompl_le : ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure goodᶜ).toReal ≤
      (N : ℝ) * (d : ℝ) * p_coord :=
    (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure.mono hsub)).trans hbad_le
  have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid errorIntLaw N) good
  linarith

/-- **Simultaneous leveled correctness and finite-control privacy `< 1` regime criterion**:
when `(N * d * p_coord) < 1` and the leveled modulus-switching / decryption ratios are `< 1`,
(1) with probability at least `1 - N * d * p_coord > 0` every fresh-noise sample makes all leveled
circuits of fan-in `≤ A` evaluate and decrypt correctly, and (2) every bounded-control
distinguisher between `m₀` and `m₁` has advantage at most `2 * ε`. -/
theorem bgvRegime_lt_one_of_margins {d t L N A B_e : ℕ} (P : LeveledParams d t L) [NeZero t]
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : P.ValidRelinKeys s_int rlk e_rlk)
    (hN : 0 < N) (inputs : Fin N → Negacyclic (ZMod t) d)
    (a : Fin N → Negacyclic (ZMod (P.q L)) d) (hbd : t / 2 + t * B_e ≤ P.freshBd)
    {p_coord B : ℝ}
    (htail : ∀ i : Fin d,
      (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord)
    (hfail_lt : (N : ℝ) * (d : ℝ) * p_coord < 1)
    (hB_pos : 0 < B) (hfreshBd : (P.freshBd : ℝ) / B ≤ 1)
    (hmul : ∀ j < L,
      (((P.q j : ℝ) / (P.q (j + 1) : ℝ)) *
          ((d : ℝ) * ((A : ℝ) * B) * ((A : ℝ) * B) +
            (t : ℝ) * (P.ksLen (j + 1) : ℝ) * (d : ℝ) *
              ((2 ^ P.b (j + 1) - 1 : ℕ) : ℝ) * (P.kskBd : ℝ)) +
        ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ))) / B ≤ 1)
    (hsw : ∀ j < L,
      (((P.q j : ℝ) / (P.q (j + 1) : ℝ)) * ((A : ℝ) * B) +
        ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ))) / B ≤ 1)
    (hdec : (2 * ((A : ℝ) * B)) / (P.q 0 : ℝ) < 1)
    (dF qF tF : ℕ → ℕ) [∀ κ, NeZero (qF κ)]
    (secF errF : (κ : ℕ) → PMF (Fin 1 → Fin (dF κ) → ZMod (qF κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (tF κ)) (dF κ))
    (hcop : ∀ κ, Nat.Coprime (tF κ) (qF κ))
    (hqF : ComputableInPolyTime qF encUnary encNat)
    (htF : ComputableInPolyTime tF encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := qF κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := qF κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) dF qF) κ =>
        ModuleLWE.realGame (secF κ) (errF κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ)) WithinModuleLWEControl ε) :
    let inputsNat (idx : ℕ) : Negacyclic (ZMod t) d := inputs ⟨idx % N, Nat.mod_lt idx hN⟩
    let ctsOf (e_vec : Fin N → Negacyclic ℤ d) (idx : ℕ) : Ciphertext d (P.q L) :=
      encrypt t (castPoly (q := P.q L) s_int) (a ⟨idx % N, Nat.mod_lt idx hN⟩)
        (e_vec ⟨idx % N, Nat.mod_lt idx hN⟩) (inputsNat idx)
    (0 < 1 - (N : ℝ) * (d : ℝ) * p_coord ∧
      1 - (N : ℝ) * (d : ℝ) * p_coord ≤
        ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure
          {e_vec | ∀ c : Circuit d t L 0, c.maxAddFactor ≤ A →
            decrypt t (castPoly (q := P.q 0) s_int) (c.evalCt P rlk (ctsOf e_vec)) =
              c.evalPlain inputsNat}).toReal) ∧
    (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (encodedEnsemble dF qF tF (fun k => polyLaw (secF k))
          (fun k => polyLaw (errF k)) m₀ κ) (W κ))
        (fun W κ => distinguishingGame (encodedEnsemble dF qF tF (fun k => polyLaw (secF k))
          (fun k => polyLaw (errF k)) m₁ κ) (W κ))
        WithinDistinguisherControl
        (fun κ prof => 2 * ε κ (samplePrepareControlProfile kGlue sGlue c dGlue prof))) := by
  dsimp only
  refine ⟨⟨sub_pos.mpr hfail_lt, ?_⟩,
    fixedMessageControlWithin_of_moduleLWE dF qF tF secF errF m₀ m₁ hcop hqF htF hm₀ hm₁ hlwe⟩
  refine (freshInputsValidProb_ge_of_coordTail P errorIntLaw inputs hbd htail).trans ?_
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure.mono fun e_vec he => fun c hA => ?_)
  refine leveledEval_correct_of_margin P s_int hs rlk e_rlk hrlk
    (fun idx => inputs ⟨idx % N, Nat.mod_lt idx hN⟩) _ (fun idx => ?_)
    hB_pos hfreshBd hmul hsw hdec c hA
  let r : Fin N := ⟨idx % N, Nat.mod_lt idx hN⟩
  refine ⟨centerLiftPoly (inputs r) + (t : ℤ) • e_vec r, ?_, ?_, fun i => ?_⟩
  · simpa only [encrypt] using phase_encrypt t (castPoly (q := P.q L) s_int) (a r) (e_vec r)
      (inputs r)
  · rw [map_add, castPoly_smul_self, add_zero, castPoly_centerLiftPoly]
  · exact he r i

/-! ### Section 5: Concrete Breaks and Sharpness Witnesses -/

private theorem flattenPolyVec_headD_zero {m d q : ℕ} (hm : 0 < m) (hd : 0 < d)
    (b : Fin m → Fin d → ZMod q) :
    ((List.ofFn fun c : Fin (m * d) => (flattenPolyVec b c).val).headD 0) =
      (b ⟨0, hm⟩ ⟨0, hd⟩).val := by
  have h0 : 0 < m * d := Nat.mul_pos hm hd
  rw [List.headD_eq_head?, List.head?_eq_getElem?]
  simp only [List.getElem?_ofFn, h0, ↓reduceDIte, Option.getD_some, flattenPolyVec,
    Function.comp_apply, Function.uncurry, finProdFinEquiv_symm_apply]
  have h1 : (⟨0, h0⟩ : Fin (m * d)).divNat = ⟨0, hm⟩ := Fin.ext (Nat.zero_div d)
  have h2 : (⟨0, h0⟩ : Fin (m * d)).modNat = ⟨0, hd⟩ := Fin.ext (Nat.zero_mod d)
  rw [h1, h2]

private theorem encodeCiphertext_rows_eq {d q : ℕ} (hd : 0 < d) (ct : Ciphertext d q) :
    ((Decoder.list (Decoder.list Decoder.nat)).decode
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext ct)).1).map (fun row => row.headD 0) =
      List.ofFn fun i : Fin d => (ct.mask.coeffs i).val := by
  have hdec : (Decoder.list (Decoder.list Decoder.nat)).decode
      ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext ct)).1 =
      List.ofFn fun i : Fin (1 * d) => List.ofFn fun j : Fin (1 * d) =>
        (expandModuleMatrix ((pairToCtEquiv d q).symm ct).1 i j).val := by
    simp only [encodeCiphertext, ModuleLWE.encodeSample, Decoder.decode_enc,
      ModuleSIS.encodeMatrix, SIS.encodeMatrix]
  rw [hdec, List.map_ofFn]
  refine List.ext_getElem (by simp only [List.length_ofFn, one_mul]) fun i h1 h2 => ?_
  have hi_d : i < d := by simpa only [List.length_ofFn, one_mul] using h1
  simp only [List.getElem_ofFn, Function.comp_apply, List.headD_eq_head?, List.head?_eq_getElem?]
  have h0 : 0 < 1 * d := by simpa only [one_mul] using hd
  simp only [List.getElem?_ofFn, h0, ↓reduceDIte, Option.getD_some]
  have hp : (⟨i, by simpa only [one_mul] using hi_d⟩ : Fin (1 * d)) =
      finProdFinEquiv ((0 : Fin 1), ⟨i, hi_d⟩) :=
    Fin.ext (by dsimp [finProdFinEquiv])
  have hq0 : (⟨0, h0⟩ : Fin (1 * d)) = finProdFinEquiv ((0 : Fin 1), ⟨0, hd⟩) :=
    Fin.ext (by dsimp [finProdFinEquiv])
  rw [hp, hq0, expandModuleMatrix_apply]
  simp only [rotMatrix, Matrix.of_apply, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
  rfl

private theorem encodeCiphertext_headD_eq {d q : ℕ} (hd : 0 < d)
    (ct : Ciphertext d q) :
    ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext ct)).2.headD 0 = (ct.body.coeffs ⟨0, hd⟩).val := by
  simp only [encodeCiphertext, ModuleLWE.encodeSample, Decoder.decode_enc]
  exact flattenPolyVec_headD_zero zero_lt_one hd ((pairToCtEquiv d q).symm ct).2

/-- Efficient distinguisher for non-coprime `t, q` (`1 < g`, `g ∣ t`, `g ∣ q`): outputs `true` iff
column `0` of the matrix (every ciphertext mask coefficient) vanishes modulo `g` and the first
target entry (ciphertext body coefficient `0`) equals `1 % g`. -/
@[expose] def nonCoprimeModGDistinguisher (g : ℕ) : Distinguisher := fun _ word =>
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  pure ((rows.all fun row => decide (row.headD 0 % g = 0)) &&
    decide (p.2.headD 0 % g = 1 % g))

private theorem isPPT_colHeadPred {rowPred headPred : ℕ → Bool}
    (hrow : ComputableInPolyTime rowPred encNat encBool)
    (hheadPred : ComputableInPolyTime headPred encNat encBool) :
    IsPPT encBool (fun _ word =>
      let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
      let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
      pure ((rows.all fun row => rowPred (row.headD 0)) && headPred (p.2.headD 0))) := by
  have hdec :=
    (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have hrows :=
    (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hdec.fst'
  have hrowHead : ComputableInPolyTime
      (fun p : List Bool × List ℕ => p.2.headD 0) (encProd encBits (encList encNat)) encNat :=
    (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
      (ComputableInPolyTime.snd encBits (encList encNat))
  have hrowTest : ComputableInPolyTime
      (fun p : List Bool × List ℕ => rowPred (p.2.headD 0))
      (encProd encBits (encList encNat)) encBool :=
    hrow.comp hrowHead
  have hlhs := ComputableInPolyTime.allWithInput
    (test := fun _ row => rowPred (row.headD 0)) hrows hrowTest
  have hhead :=
    (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hdec.snd'
  have hrhs : ComputableInPolyTime (fun word : List Bool =>
      headPred (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word).2.headD 0))
      encBits encBool :=
    hheadPred.comp hhead
  exact (ComputableInPolyTime.bool_and.comp (hlhs.prod hrhs)).isPPT

/-- `nonCoprimeModGDistinguisher g` runs in uniform strict polynomial time. -/
theorem isPPT_nonCoprimeModGDistinguisher (g : ℕ) :
    IsPPT encBool (nonCoprimeModGDistinguisher g) := by
  have hrow : ComputableInPolyTime (fun n : ℕ => decide (n % g = 0)) encNat encBool :=
    (ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.id' (encIn := encNat)).prod
        (ComputableInPolyTime.const g))).decide_eq' (ComputableInPolyTime.const 0)
  have hheadPred : ComputableInPolyTime (fun n : ℕ => decide (n % g = 1 % g)) encNat encBool :=
    (ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.id' (encIn := encNat)).prod
        (ComputableInPolyTime.const g))).decide_eq' (ComputableInPolyTime.const (1 % g))
  exact isPPT_colHeadPred hrow hheadPred

private theorem mod_dvd_eq_zero_iff {g q : ℕ} [NeZero q] (hgq : g ∣ q) (x : ZMod q) :
    x.val % g = 0 ↔ ZMod.castHom hgq (ZMod g) x = 0 := by
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgq (NeZero.pos q)
  have : NeZero g := ⟨hg_pos.ne'⟩
  rw [← ZMod.val_eq_zero, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

private theorem body_zero_mod_eq {d t q g : ℕ} [NeZero q] (hg : 1 < g) (hgt : g ∣ t) (hgq : g ∣ q)
    (hd : 0 < d) (ht_pos : 0 < t) (s a e : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (ha : ∀ i : Fin d, (a.coeffs i).val % g = 0) :
    ((encryptMod t s a e m).body.coeffs ⟨0, hd⟩).val % g = (m.coeffs ⟨0, hd⟩).val % g := by
  have : NeZero g := ⟨(lt_trans zero_lt_one hg).ne'⟩
  have : NeZero t := ⟨ht_pos.ne'⟩
  have ha0 : Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g)) a = 0 := by
    ext i
    simp only [Negacyclic.coeffs_mapPoly, Negacyclic.coeffs_zero, Pi.zero_apply]
    exact (mod_dvd_eq_zero_iff hgq _).mp (ha i)
  have ht0 : ZMod.castHom hgq (ZMod g) (t : ZMod q) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact hgt
  have hcast_m : ZMod.castHom hgq (ZMod g)
      ((castPoly (q := q) (centerLiftPoly m)).coeffs ⟨0, hd⟩) =
      ZMod.castHom hgt (ZMod g) (m.coeffs ⟨0, hd⟩) := by
    have h0 := congrArg (fun x => x.coeffs ⟨0, hd⟩) (castPoly_centerLiftPoly m)
    simp only [castPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom] at h0 ⊢
    rw [map_intCast, ← h0, map_intCast]
  have hpoly := congrArg (fun p : Negacyclic (ZMod g) d => p.coeffs ⟨0, hd⟩) (show
      Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g)) (encryptMod t s a e m).body =
        Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g)) (castPoly (centerLiftPoly m)) by
    simp only [encryptMod, map_add, map_mul, Negacyclic.mapPoly_smul, ha0, zero_mul, ht0,
      zero_smul, zero_add])
  have hz := congrArg ZMod.val (by
    simpa only [Negacyclic.coeffs_mapPoly, Function.comp_apply] using hpoly.trans hcast_m)
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ hgq, Nat.mod_mod_of_dvd _ hgt] using hz

private theorem eval_nonCoprimeModG_on_encryptMod {d t q g : ℕ} [NeZero q]
    (hg : 1 < g) (hgt : g ∣ t) (hgq : g ∣ q) (hd : 0 < d) (ht_pos : 0 < t) (κ : ℕ)
    (s a e : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) :
    (ProbComp.eval (nonCoprimeModGDistinguisher g κ
        (encodeCiphertext (encryptMod t s a e m))) : PMF Bool) =
      if ∀ i : Fin d, (a.coeffs i).val % g = 0 then
        PMF.pure (decide ((m.coeffs ⟨0, hd⟩).val % g = 1 % g))
      else PMF.pure false := by
  have hmap : (((Decoder.list (Decoder.list Decoder.nat)).decode
      ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext (encryptMod t s a e m))).1).all fun row =>
          decide (row.headD 0 % g = 0)) =
      (((Decoder.list (Decoder.list Decoder.nat)).decode
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext (encryptMod t s a e m))).1).map fun row =>
            row.headD 0).all (fun v => decide (v % g = 0)) := by
    rw [List.all_map]; rfl
  have hall : (((Decoder.list (Decoder.list Decoder.nat)).decode
      ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext (encryptMod t s a e m))).1).all fun row =>
          decide (row.headD 0 % g = 0)) =
      decide (∀ i : Fin d, (a.coeffs i).val % g = 0) := by
    rw [hmap, encodeCiphertext_rows_eq hd (encryptMod t s a e m), Bool.eq_iff_iff,
      List.all_eq_true, decide_eq_true_iff]
    simp only [List.mem_ofFn, decide_eq_true_eq, forall_exists_index, forall_apply_eq_imp_iff]
    rfl
  simp only [nonCoprimeModGDistinguisher, ProbComp.eval_pure, encodeCiphertext_headD_eq hd]
  rw [hall]
  split_ifs with ha
  · rw [decide_eq_true ha, Bool.true_and, body_zero_mod_eq hg hgt hgq hd ht_pos s a e m ha]
  · rw [decide_eq_false ha, Bool.false_and]

private theorem prob_uniform_mask_mod_dvd {d q g : ℕ} [NeZero q]
    (hg : 1 < g) (hgq : g ∣ q) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).toOuterMeasure
      {a | ∀ i : Fin d, (a.coeffs i).val % g = 0}) = ((g : ℝ≥0∞) ^ d)⁻¹ := by
  obtain ⟨k, hq⟩ := hgq
  subst hq
  have hg_pos : 0 < g := lt_trans zero_lt_one hg
  have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (NeZero.pos (g * k))
  let S : Finset (Negacyclic (ZMod (g * k)) d) :=
    Finset.univ.filter fun a => ∀ i : Fin d, (a.coeffs i).val % g = 0
  let f : (Fin d → Fin k) → Negacyclic (ZMod (g * k)) d := fun v =>
    Negacyclic.ofCoeffs fun i => ((g * (v i).val : ℕ) : ZMod (g * k))
  have hf_inj : Function.Injective f := fun v₁ v₂ hv => by
    ext i
    have hi := congrArg (fun p : Negacyclic (ZMod (g * k)) d => (p.coeffs i).val) hv
    have hlt₁ : g * (v₁ i).val < g * k := Nat.mul_lt_mul_of_pos_left (v₁ i).isLt hg_pos
    have hlt₂ : g * (v₂ i).val < g * k := Nat.mul_lt_mul_of_pos_left (v₂ i).isLt hg_pos
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hi
    exact Nat.mul_left_cancel hg_pos hi
  have hf_fin : S = Finset.univ.image f := by
    ext a
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ha
      refine ⟨fun i => ⟨(a.coeffs i).val / g, (Nat.div_lt_iff_lt_mul hg_pos).mpr (by
        have hlt : (a.coeffs i).val < g * k := ZMod.val_lt _
        linarith)⟩, ?_⟩
      ext i
      have hdiv := Nat.div_add_mod (a.coeffs i).val g
      rw [ha i, add_zero] at hdiv
      simp only [f, hdiv, ZMod.natCast_zmod_val]
    · rintro ⟨v, rfl⟩ i
      have hlt : g * (v i).val < g * k := Nat.mul_lt_mul_of_pos_left (v i).isLt hg_pos
      simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_mod_right]
  have hcard_S : S.card = k ^ d := by
    rw [hf_fin, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hcard_tot : Fintype.card (Negacyclic (ZMod (g * k)) d) = g ^ d * k ^ d := by
    rw [Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      mul_pow]
  have hset : (S : Set (Negacyclic (ZMod (g * k)) d)) =
      {a | ∀ i : Fin d, (a.coeffs i).val % g = 0} := by
    ext a; simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
  rw [← hset, PMF.toOuterMeasure_apply_finset (PMF.uniformOfFintype _) S]
  simp only [PMF.uniformOfFintype_apply, hcard_S, hcard_tot, Finset.sum_const, nsmul_eq_mul]
  have hne : ((k ^ d : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero d hk_pos.ne')
  have htop : ((k ^ d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (pow_ne_zero d hg_pos.ne')))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm, ENNReal.mul_inv_cancel hne htop, mul_one,
    Nat.cast_pow]

private theorem prob_nonCoprimeModG_one (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (g κ : ℕ) (hg : 1 < g) (hgt : g ∣ t κ) (hgq : g ∣ q κ) (hd : 0 < d κ)
    (ht_pos : 0 < t κ) :
    (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
        (fun k => polyLaw (error k)) (fun _ => 1) κ)
      (nonCoprimeModGDistinguisher g κ)) true = ((g : ℝ≥0∞) ^ (d κ))⁻¹ := by
  have : NeZero (t κ) := ⟨ht_pos.ne'⟩
  have hm1_val : ((1 : Negacyclic (ZMod (t κ)) (d κ)).coeffs ⟨0, hd⟩).val % g = 1 % g := by
    simp only [Negacyclic.coeffs_one, ↓reduceIte, ZMod.val_one_eq_one_mod,
      Nat.mod_mod_of_dvd _ hgt]
  have hconst (s e : Negacyclic (ZMod (q κ)) (d κ)) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun a =>
        ProbComp.eval (nonCoprimeModGDistinguisher g κ
          (encodeCiphertext (encryptMod (t κ) s a e 1)))) true = ((g : ℝ≥0∞) ^ (d κ))⁻¹ := by
    rw [PMF.bind_apply]
    calc (∑' a, (PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ)) a) *
            (ProbComp.eval (nonCoprimeModGDistinguisher g κ
              (encodeCiphertext (encryptMod (t κ) s a e 1)))) true)
        = (PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).toOuterMeasure
            {a | ∀ i : Fin (d κ), (a.coeffs i).val % g = 0} := by
          rw [PMF.toOuterMeasure_apply]
          refine tsum_congr fun a => ?_
          rw [eval_nonCoprimeModG_on_encryptMod hg hgt hgq hd ht_pos κ s a e 1, hm1_val,
            decide_eq_true rfl]
          split_ifs with ha
          · simp only [PMF.pure_apply_self, mul_one]
            exact (Set.indicator_of_mem ha _).symm
          · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero]
            exact (Set.indicator_of_notMem ha _).symm
      _ = ((g : ℝ≥0∞) ^ (d κ))⁻¹ := prob_uniform_mask_mod_dvd hg hgq
  simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw, pmf_norm]
  have hs_eq (s : Fin 1 → Fin (d κ) → ZMod (q κ)) :
      (((PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun a =>
        (error κ).bind fun e =>
          ProbComp.eval (nonCoprimeModGDistinguisher g κ
            (encodeCiphertext (encryptMod (t κ) { coeffs := s 0 } a { coeffs := e 0 } 1)))) true)
        = ((g : ℝ≥0∞) ^ (d κ))⁻¹ := by
    rw [PMF.bind_comm]
    simp only [PMF.bind_apply, hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [PMF.bind_apply]
  simpa only [PMF.bind_apply] using
    calc (∑' s : Fin 1 → Fin (d κ) → ZMod (q κ), (secret κ) s *
            (((PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun a =>
              (error κ).bind fun e =>
                ProbComp.eval (nonCoprimeModGDistinguisher g κ
                  (encodeCiphertext (encryptMod (t κ) { coeffs := s 0 } a
                    { coeffs := e 0 } 1)))) true))
        = ∑' s, (secret κ) s * ((g : ℝ≥0∞) ^ (d κ))⁻¹ := tsum_congr fun s => congrArg _ (hs_eq s)
      _ = ((g : ℝ≥0∞) ^ (d κ))⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem prob_nonCoprimeModG_zero (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (g κ : ℕ) (hg : 1 < g) (hgt : g ∣ t κ) (hgq : g ∣ q κ) (hd : 0 < d κ)
    (ht_pos : 0 < t κ) :
    (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
        (fun k => polyLaw (error k)) (fun _ => 0) κ)
      (nonCoprimeModGDistinguisher g κ)) true = 0 := by
  have : NeZero (t κ) := ⟨ht_pos.ne'⟩
  have hm0_val : ((0 : Negacyclic (ZMod (t κ)) (d κ)).coeffs ⟨0, hd⟩).val % g ≠ 1 % g := by
    simp only [Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero, Nat.zero_mod,
      Nat.mod_eq_of_lt hg]
    exact zero_ne_one
  have hzero (s a e : Negacyclic (ZMod (q κ)) (d κ)) :
      (ProbComp.eval (nonCoprimeModGDistinguisher g κ
        (encodeCiphertext (encryptMod (t κ) s a e 0)))) true = 0 := by
    rw [eval_nonCoprimeModG_on_encryptMod hg hgt hgq hd ht_pos κ s a e 0]
    split_ifs <;> simp only [hm0_val, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
  simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw, pmf_norm,
    PMF.bind_apply, hzero, mul_zero, tsum_zero]

/-- Exact fixed-message advantage of `nonCoprimeModGDistinguisher g` between `1` and `0` when
`1 < g`, `g ∣ t κ`, `g ∣ q κ`, `0 < d κ`, and `0 < t κ`: equals `((g : ℝ≥0) ^ (d κ))⁻¹` for
**every** `secret` and `error` distribution (including uniform secret and uniform error, where
`ModuleLWE` advantage is `0`). -/
theorem advantage_nonCoprimeModGDistinguisher_eq (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (g κ : ℕ) (hg : 1 < g) (hgt : g ∣ t κ) (hgq : g ∣ q κ) (hd : 0 < d κ)
    (ht_pos : 0 < t κ) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) (fun _ => 1) κ) (nonCoprimeModGDistinguisher g κ))
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) (fun _ => 0) κ) (nonCoprimeModGDistinguisher g κ)) =
      ((g : ℝ≥0) ^ (d κ))⁻¹ := by
  have hp1 := prob_nonCoprimeModG_one d q t secret error g κ hg hgt hgq hd ht_pos
  have hp0 := prob_nonCoprimeModG_zero d q t secret error g κ hg hgt hgq hd ht_pos
  rw [Game.advantage_eq_tsub_of_le (by simp only [Game.succProbability, hp1, hp0]; exact bot_le)]
  simp only [Game.succProbability, hp1, hp0, ENNReal.toNNReal_zero, tsub_zero]
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_pow, ← ENNReal.coe_inv
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (lt_trans zero_lt_one hg).ne')), ENNReal.toNNReal_coe]

/-- No finite-control BGV bound `< ((g : ℝ≥0) ^ (d κ))⁻¹` can hold when `1 < g` divides both
`t κ` and `q κ` (`0 < d κ`, `0 < t κ`), even when `secret` and `error` are uniform. -/
theorem not_bgvControlWithin_of_nonCoprime (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (g κ : ℕ) (hg : 1 < g) (hgt : g ∣ t κ) (hgq : g ∣ q κ) (hd : 0 < d κ)
    (ht_pos : 0 < t κ) {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
        (fun j => polyLaw (error j)) (fun _ => 1) k) (W k))
      (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
        (fun j => polyLaw (error j)) (fun _ => 0) k) (W k))
      WithinDistinguisherControl ε) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ((g : ℝ≥0) ^ (d κ))⁻¹ ≤ ε κ B := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_nonCoprimeModGDistinguisher g).on
  refine ⟨B, hB, ?_⟩
  have hle := hconc κ B (nonCoprimeModGDistinguisher g) (hw κ)
  rwa [advantage_nonCoprimeModGDistinguisher_eq d q t secret error g κ hg hgt hgq hd ht_pos] at hle

/-- Asymptotic BGV fixed-message indistinguishability fails for constant non-coprime `(d, t, q)`
with `1 < g`, `g ∣ t`, `g ∣ q`, `0 < t`, even under uniform secret and uniform error. -/
theorem not_fixedMessage_of_nonCoprime (d q t g : ℕ) [NeZero q]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin d → ZMod q))
    (hg : 1 < g) (hgt : g ∣ t) (hgq : g ∣ q) (hd : 0 < d) (ht_pos : 0 < t) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        (fun k => polyLaw (secret k)) (fun k => polyLaw (error k)) (fun _ => 1))
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        (fun k => polyLaw (secret k)) (fun k => polyLaw (error k)) (fun _ => 0)) := by
  intro hci
  have hneg := hci (nonCoprimeModGDistinguisher g) (isPPT_nonCoprimeModGDistinguisher g)
  have hpos : (0 : ℝ≥0) < ((g : ℝ≥0) ^ d)⁻¹ := by positivity
  refine not_negligible_const hpos.ne' (hneg.congr fun κ => ?_)
  dsimp only
  exact advantage_nonCoprimeModGDistinguisher_eq (fun _ => d) (fun _ => q) (fun _ => t)
    secret error g κ hg hgt hgq hd ht_pos

/-- Distinguisher returning `true` iff the first target entry `b[0][0]` equals `0`. -/
@[expose] def zeroTargetDistinguisher : Distinguisher := fun _ word =>
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  pure (decide (p.2.headD 0 = 0))

/-- `zeroTargetDistinguisher` runs in uniform strict polynomial time. -/
theorem isPPT_zeroTargetDistinguisher : IsPPT encBool zeroTargetDistinguisher := by
  have hdec :=
    (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have hhead :=
    (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hdec.snd'
  exact (hhead.decide_eq' (ComputableInPolyTime.const 0)).isPPT

private theorem prob_uniform_coord_zero {m d q : ℕ} [NeZero q] (hm : 0 < m) (hd : 0 < d) :
    ((PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).toOuterMeasure
      {b | b ⟨0, hm⟩ ⟨0, hd⟩ = 0}) = (q : ℝ≥0∞)⁻¹ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let e1 : (Fin (m' + 1) → Fin (d' + 1) → ZMod q) ≃
      (Fin (d' + 1) → ZMod q) × (Fin m' → Fin (d' + 1) → ZMod q) :=
    (Fin.insertNthEquiv (fun _ => Fin (d' + 1) → ZMod q) 0).symm
  let e2 : (Fin (d' + 1) → ZMod q) ≃ ZMod q × (Fin d' → ZMod q) :=
    (Fin.insertNthEquiv (fun _ => ZMod q) 0).symm
  let e : (Fin (m' + 1) → Fin (d' + 1) → ZMod q) ≃
      ZMod q × ((Fin d' → ZMod q) × (Fin m' → Fin (d' + 1) → ZMod q)) :=
    (e1.trans (e2.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
  have hset : {b : Fin (m' + 1) → Fin (d' + 1) → ZMod q | b ⟨0, hm⟩ ⟨0, hd⟩ = 0} =
      {b | (e b).1 = 0} := by
    ext b
    rfl
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e (fun x => x = 0),
    PMF.toOuterMeasure_apply, tsum_eq_single (0 : ZMod q)]
  · simp only [Set.mem_ofPred_eq, Set.indicator_of_mem, PMF.uniformOfFintype_apply, ZMod.card]
  · intro x hx
    simp only [Set.mem_ofPred_eq, hx, not_false_eq_true, Set.indicator_of_notMem]

/-- Exact advantage of `zeroTargetDistinguisher` against rank/dimension `ModuleLWE` with zero
secret and zero error when `0 < m κ` and `0 < n κ`: equals `1 - (q κ : ℝ≥0)⁻¹`. -/
theorem advantage_moduleLWE_zeroTargetDistinguisher (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hm : 0 < m κ) (hd : 0 < n κ) :
    ModuleLWE.advantage (m := m κ) (d := d κ) (n := n κ) (q := q κ) (PMF.pure 0) (PMF.pure 0)
        (ModuleLWE.Distinguisher.ofWords (m := m) (d := d) (n := n) (q := q)
          zeroTargetDistinguisher κ) =
      1 - (q κ : ℝ≥0)⁻¹ := by
  have hreal : (ModuleLWE.realGame (m := m κ) (d := d κ) (n := n κ) (q := q κ)
      (PMF.pure 0) (PMF.pure 0)
      (ModuleLWE.Distinguisher.ofWords zeroTargetDistinguisher κ)) true = 1 := by
    simp only [ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.Distinguisher.ofWords,
      zeroTargetDistinguisher, ModuleLWE.encodeSample, Decoder.decode_enc, ProbComp.eval_pure,
      pmf_norm, ModuleLWE.sample]
    have hflat (A : Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod (q κ))) :
        (List.ofFn fun c : Fin (m κ * n κ) =>
          (flattenPolyVec (moduleSISMap A 0 + 0) c).val).headD 0 = 0 := by
      have h0 : moduleSISMap A 0 + 0 = 0 := by simp only [moduleSISMap_zero, add_zero]
      rw [h0, flattenPolyVec_headD_zero hm hd]
      simp only [Pi.zero_apply, ZMod.val_zero]
    simp only [hflat, decide_true, PMF.bind_const, PMF.pure_apply_self]
  have hrand : (ModuleLWE.randomGame (m := m κ) (d := d κ) (n := n κ) (q := q κ)
      (ModuleLWE.Distinguisher.ofWords zeroTargetDistinguisher κ)) true = (q κ : ℝ≥0∞)⁻¹ := by
    rw [ModuleLWE.randomGame_eq, ← Cslib.Probability.PMF.uniformOfFintype_prod]
    simp only [ModuleLWE.Distinguisher.ofWords, zeroTargetDistinguisher, ModuleLWE.encodeSample,
      Decoder.decode_enc, ProbComp.eval_pure, pmf_norm]
    have heq : ((PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).bind fun b =>
        PMF.pure (decide ((List.ofFn fun c => (flattenPolyVec b c).val).headD 0 = 0))) true =
        (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).toOuterMeasure
          {b | b ⟨0, hm⟩ ⟨0, hd⟩ = 0} := by
      rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun b => ?_
      rw [flattenPolyVec_headD_zero hm hd]
      by_cases hb : b ⟨0, hm⟩ ⟨0, hd⟩ = 0
      · simp only [hb, ZMod.val_zero, decide_true, PMF.pure_apply_self, mul_one,
          Set.mem_ofPred_eq, Set.indicator_of_mem]
      · simp only [hb, ZMod.val_eq_zero, decide_false, PMF.pure_apply, Bool.true_eq_false,
          ↓reduceIte, mul_zero, Set.mem_ofPred_eq, not_false_eq_true, Set.indicator_of_notMem]
    rw [PMF.bind_apply]
    have hinner := heq.trans (prob_uniform_coord_zero hm hd)
    simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hle : (q κ : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)
  rw [ModuleLWE.advantage, Game.advantage_eq_tsub_of_le]
  · simp only [Game.succProbability, hreal, hrand, ENNReal.toNNReal_one]
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne (q κ))),
      ENNReal.toNNReal_coe]
  · simp only [Game.succProbability, hreal, hrand, ENNReal.toNNReal_one]
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne (q κ))),
      ENNReal.toNNReal_coe]
    exact hle

/-- No finite-control `ModuleLWE` bound `< 1 - (q κ : ℝ≥0)⁻¹` can hold with zero secret and zero
error when `0 < m κ` and `0 < n κ`. -/
theorem not_moduleLWEControlWithin_zeroSecretError (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hm : 0 < m κ) (hd : 0 < n κ) {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher m d n q) k =>
        ModuleLWE.realGame (PMF.pure 0) (PMF.pure 0) (D k))
      (fun D k => ModuleLWE.randomGame (D k))
      WithinModuleLWEControl ε) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      1 - (q κ : ℝ≥0)⁻¹ ≤ ε κ B := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn isPPT_zeroTargetDistinguisher.on
  refine ⟨B, hB, ?_⟩
  have hle := hconc κ B (ModuleLWE.Distinguisher.ofWords zeroTargetDistinguisher)
    (withinModuleLWEControl_ofWords (hw κ))
  dsimp only at hle
  rw [← ModuleLWE.advantage, advantage_moduleLWE_zeroTargetDistinguisher m d n q κ hm hd] at hle
  exact hle

private theorem centerLiftPoly_zero_eq {d t : ℕ} :
    centerLiftPoly (0 : Negacyclic (ZMod t) d) = 0 := by
  ext i
  simp only [centerLiftPoly, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.valMinAbs_zero]

private theorem centerLiftPoly_one_coeff_zero {d t : ℕ} (hd : 0 < d) (ht : 2 ≤ t) :
    (centerLiftPoly (1 : Negacyclic (ZMod t) d)).coeffs ⟨0, hd⟩ = 1 := by
  have : NeZero t := ⟨by omega⟩
  simp only [centerLiftPoly, Negacyclic.coeffs_one, ↓reduceIte]
  refine (ZMod.valMinAbs_spec (1 : ZMod t) 1).mpr ⟨Int.cast_one.symm, Set.mem_Ioc.mpr ?_⟩
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  constructor <;> linarith

/-- Exact fixed-message advantage of `zeroTargetDistinguisher` on BGV with zero secret and zero
noise between `0` and `1` when `0 < d κ`, `2 ≤ t κ`, `2 ≤ q κ`: equals `1` (even when
`Nat.Coprime (t κ) (q κ)`). -/
theorem advantage_bgv_zeroTargetDistinguisher (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hd : 0 < d κ) (ht : 2 ≤ t κ) (hq : 2 ≤ q κ) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) κ) (zeroTargetDistinguisher κ))
        (distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) κ) (zeroTargetDistinguisher κ)) = 1 := by
  have : NeZero (t κ) := ⟨by omega⟩
  have h0_law : polyLaw (PMF.pure (0 : Fin 1 → Fin (d κ) → ZMod (q κ))) = PMF.pure 0 := by
    simp only [polyLaw, PMF.pure_map]; rfl
  have hp0 :
      (distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) κ)
        (zeroTargetDistinguisher κ)) true = 1 := by
    simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw, h0_law,
      pmf_norm, ProbComp.eval_pure, zeroTargetDistinguisher,
      encodeCiphertext_headD_eq hd, encryptMod, mul_zero, smul_zero, add_zero,
      centerLiftPoly_zero_eq, map_zero, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero,
      decide_true, PMF.bind_const, PMF.pure_apply_self]
  have hp1 :
      (distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) κ)
        (zeroTargetDistinguisher κ)) true = 0 := by
    have hq_val : ((castPoly (q := q κ) (centerLiftPoly
        (1 : Negacyclic (ZMod (t κ)) (d κ)))).coeffs ⟨0, hd⟩).val = 1 := by
      simp only [castPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
        centerLiftPoly_one_coeff_zero hd ht, Int.cast_one, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (by omega : 1 < q κ)]
    simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw, h0_law,
      pmf_norm, ProbComp.eval_pure, zeroTargetDistinguisher,
      encodeCiphertext_headD_eq hd, encryptMod, mul_zero, smul_zero, add_zero, zero_add, hq_val,
      one_ne_zero, decide_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
  rw [Game.advantage_eq_tsub_of_le (by simp only [Game.succProbability, hp0, hp1]; exact bot_le)]
  simp only [Game.succProbability, hp0, hp1, ENNReal.toNNReal_one, ENNReal.toNNReal_zero, tsub_zero]

/-- No finite-control BGV bound `< 1` can hold under zero secret and zero error when `0 < d κ`,
`2 ≤ t κ`, `2 ≤ q κ`. -/
theorem not_bgvControlWithin_zeroSecretError (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hd : 0 < d κ) (ht : 2 ≤ t κ) (hq : 2 ≤ q κ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun W k => distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
        (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) k) (W k))
      (fun W k => distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
        (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) k) (W k))
      WithinDistinguisherControl ε) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ 1 ≤ ε κ B := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn isPPT_zeroTargetDistinguisher.on
  refine ⟨B, hB, ?_⟩
  have hle := hconc κ B zeroTargetDistinguisher (hw κ)
  rwa [advantage_bgv_zeroTargetDistinguisher d q t κ hd ht hq] at hle

/-- Distinguisher checking `A` column `0` equals `0` and `b[0][0] = 0`, breaking noiseless BGV
even under a uniform secret. -/
@[expose] def maskAndBodyZeroDistinguisher : Distinguisher := fun _ word =>
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  pure ((rows.all fun row => decide (row.headD 0 = 0)) && decide (p.2.headD 0 = 0))

/-- `maskAndBodyZeroDistinguisher` runs in uniform strict polynomial time. -/
theorem isPPT_maskAndBodyZeroDistinguisher : IsPPT encBool maskAndBodyZeroDistinguisher := by
  have hzero : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encNat encBool :=
    (ComputableInPolyTime.id' (encIn := encNat)).decide_eq' (ComputableInPolyTime.const 0)
  exact isPPT_colHeadPred hzero hzero

private theorem eval_maskAllZero_eq {d q t : ℕ} (hd : 0 < d)
    (s a e : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) :
    (((Decoder.list (Decoder.list Decoder.nat)).decode
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext (encryptMod t s a e m))).1).all fun row =>
            decide (row.headD 0 = 0)) =
      decide (a = 0) := by
  have hmap : (((Decoder.list (Decoder.list Decoder.nat)).decode
      ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext (encryptMod t s a e m))).1).all fun row =>
          decide (row.headD 0 = 0)) =
      (((Decoder.list (Decoder.list Decoder.nat)).decode
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext (encryptMod t s a e m))).1).map fun row =>
            row.headD 0).all (fun v => decide (v = 0)) := by
    rw [List.all_map]; rfl
  rw [hmap, encodeCiphertext_rows_eq hd, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  simp only [List.mem_ofFn, decide_eq_true_eq, forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun h => Negacyclic.ext (funext fun i => by
      rw [Negacyclic.coeffs_zero, Pi.zero_apply, ← ZMod.val_eq_zero]; exact h i),
    fun h i => by
      subst h; simp only [encryptMod, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero]⟩

private theorem eval_maskAndBodyZero_on_zero {d q t : ℕ} (hd : 0 < d) (κ : ℕ)
    (s a : Negacyclic (ZMod q) d) :
    ProbComp.eval (maskAndBodyZeroDistinguisher κ
        (encodeCiphertext (encryptMod t s a 0 (0 : Negacyclic (ZMod t) d)))) =
      if a = 0 then PMF.pure true else PMF.pure false := by
  simp only [maskAndBodyZeroDistinguisher, ProbComp.eval_pure, encodeCiphertext_headD_eq hd]
  rw [eval_maskAllZero_eq hd s a 0 0]
  split_ifs with ha
  · subst ha
    simp only [decide_true, Bool.true_and, encryptMod, zero_mul, smul_zero, add_zero,
      centerLiftPoly_zero_eq, map_zero, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero]
  · simp only [decide_eq_false ha, Bool.false_and]

private theorem eval_maskAndBodyZero_on_one {d q t : ℕ} (hd : 0 < d)
    (ht : 2 ≤ t) (hq : 2 ≤ q) (κ : ℕ) (s a : Negacyclic (ZMod q) d) :
    (ProbComp.eval (maskAndBodyZeroDistinguisher κ
        (encodeCiphertext (encryptMod t s a 0 (1 : Negacyclic (ZMod t) d))))) true = 0 := by
  have hq_val : ((castPoly (q := q) (centerLiftPoly
      (1 : Negacyclic (ZMod t) d))).coeffs ⟨0, hd⟩).val = 1 := by
    simp only [castPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
      centerLiftPoly_one_coeff_zero hd ht, Int.cast_one, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < q)]
  simp only [maskAndBodyZeroDistinguisher, ProbComp.eval_pure, encodeCiphertext_headD_eq hd]
  rw [eval_maskAllZero_eq hd s a 0 1]
  by_cases ha : a = 0
  · subst ha
    simp only [decide_true, Bool.true_and, encryptMod, zero_mul, smul_zero, add_zero, zero_add,
      hq_val, one_ne_zero, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
  · simp only [decide_eq_false ha, Bool.false_and, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]

private theorem prob_maskAndBodyZero_zero (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) (hd : 0 < d κ) :
    (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
        (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) κ)
      (maskAndBodyZeroDistinguisher κ)) true = ((q κ : ℝ≥0∞) ^ (d κ))⁻¹ := by
  have h0_law : polyLaw (PMF.pure (0 : Fin 1 → Fin (d κ) → ZMod (q κ))) = PMF.pure 0 := by
    simp only [polyLaw, PMF.pure_map]; rfl
  have hsingle (s : Negacyclic (ZMod (q κ)) (d κ)) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun a =>
        ProbComp.eval (maskAndBodyZeroDistinguisher κ
          (encodeCiphertext (encryptMod (t κ) s a 0 0)))) true = ((q κ : ℝ≥0∞) ^ (d κ))⁻¹ := by
    rw [PMF.bind_apply, tsum_eq_single (0 : Negacyclic (ZMod (q κ)) (d κ))]
    · rw [eval_maskAndBodyZero_on_zero hd κ s 0]
      simp only [↓reduceIte, PMF.pure_apply_self, mul_one,
        PMF.uniformOfFintype_apply, Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun,
        Fintype.card_fin, ZMod.card, Nat.cast_pow]
    · intro a ha
      rw [eval_maskAndBodyZero_on_zero hd κ s a]
      simp only [ha, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, mul_zero]
  simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw, h0_law,
    pmf_norm, PMF.bind_apply, hsingle, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem prob_maskAndBodyZero_one (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 0 < d κ) (ht : 2 ≤ t κ) (hq : 2 ≤ q κ) :
    (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
        (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) κ)
      (maskAndBodyZeroDistinguisher κ)) true = 0 := by
  have h0_law : polyLaw (PMF.pure (0 : Fin 1 → Fin (d κ) → ZMod (q κ))) = PMF.pure 0 := by
    simp only [polyLaw, PMF.pure_map]; rfl
  simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw, h0_law,
    pmf_norm, PMF.bind_apply, eval_maskAndBodyZero_on_one hd ht hq, mul_zero, tsum_zero]

/-- Exact advantage of `maskAndBodyZeroDistinguisher` against noiseless BGV (`error = PMF.pure 0`)
for **arbitrary** secret distribution (including uniform secret): equals `((q κ : ℝ≥0) ^ (d κ))⁻¹`.
-/
theorem advantage_bgv_zeroNoise_maskAndBodyZero (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 0 < d κ) (ht : 2 ≤ t κ) (hq : 2 ≤ q κ) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) κ) (maskAndBodyZeroDistinguisher κ))
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) κ) (maskAndBodyZeroDistinguisher κ)) =
      ((q κ : ℝ≥0) ^ (d κ))⁻¹ := by
  have hp0 := prob_maskAndBodyZero_zero d q t secret κ hd
  have hp1 := prob_maskAndBodyZero_one d q t secret κ hd ht hq
  rw [Game.advantage_eq_tsub_of_le (by simp only [Game.succProbability, hp0, hp1]; exact bot_le)]
  simp only [Game.succProbability, hp0, hp1, ENNReal.toNNReal_zero, tsub_zero]
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_pow,
    ← ENNReal.coe_inv (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne (q κ)))),
    ENNReal.toNNReal_coe]

/-- No finite-control BGV bound `< ((q κ : ℝ≥0) ^ (d κ))⁻¹` can hold without error noise, even for
uniform secret `secret`. -/
theorem not_bgvControlWithin_zeroNoise (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 0 < d κ) (ht : 2 ≤ t κ) (hq : 2 ≤ q κ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
        (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) k) (W k))
      (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
        (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) k) (W k))
      WithinDistinguisherControl ε) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ((q κ : ℝ≥0) ^ (d κ))⁻¹ ≤ ε κ B := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn isPPT_maskAndBodyZeroDistinguisher.on
  refine ⟨B, hB, ?_⟩
  have hle := hconc κ B maskAndBodyZeroDistinguisher (hw κ)
  rwa [advantage_bgv_zeroNoise_maskAndBodyZero d q t secret κ hd ht hq] at hle

/-- **Sharpness of `2 * ‖v‖_∞ < q` and `2 * (t / 2 + t * B_e) < q`**: at `t = 3`, `q = 8`, `d = 1`,
`B_e = 1` (`Nat.Coprime 3 8`), equality `2 * (t / 2 + t * B_e) = 8 = q` and
`2 * |v.coeffs 0| = 8 = q` holds for `m = 2`, `e = -1`, yet decryption fails for every key and
mask. -/
theorem not_decrypt_encrypt_of_two_mul_eq_q (s a : Negacyclic (ZMod 8) 1) :
    let t := 3
    let q := 8
    let B_e := 1
    let e : Negacyclic ℤ 1 := -1
    let m : Negacyclic (ZMod t) 1 := 2
    Nat.Coprime t q ∧
      2 * (t / 2 + t * B_e) = q ∧
      (∀ i : Fin 1, |e.coeffs i| ≤ B_e) ∧
      2 * |(centerLiftPoly m + (t : ℤ) • e).coeffs ⟨0, by decide⟩| = q ∧
      decrypt t s (encrypt t s a e m) ≠ m := by
  refine ⟨by decide, by decide, fun i => ?_, by decide, fun hdec => ?_⟩
  · fin_cases i
    decide
  · have hphase : (encrypt 3 s a (-1 : Negacyclic ℤ 1) (2 : Negacyclic (ZMod 3) 1)).phase s =
        castPoly (q := 8) (-4 : Negacyclic ℤ 1) := by
      rw [phase_encrypt]
      congr 1
      decide
    rw [decrypt, hphase] at hdec
    revert hdec
    decide

/-- **Necessity of `q' ≡ q [MOD t]` in `modSwitch`**: even with zero noise (`e = 0`) and strictly
within the decryption bound, `modSwitch 2 5 4` corrupts plaintext decryption for `s_int = 2`,
`a = 2`, `m = 0`. -/
theorem modSwitch_fails_without_congruence :
    let t := 2
    let q := 5
    let q' := 4
    let s_int : Negacyclic ℤ 1 := 2
    let a : Negacyclic (ZMod q) 1 := 2
    let m : Negacyclic (ZMod t) 1 := 0
    let ct := encrypt t (castPoly (q := q) s_int) a 0 m
    ¬ (q' ≡ q [MOD t]) ∧
      decrypt t (castPoly (q := q) s_int) ct = m ∧
      decrypt t (castPoly (q := q') s_int) (modSwitch t q q' ct) ≠ m := by
  refine ⟨by decide, by rw [decrypt_encrypt (B_e := 0)]; all_goals decide, fun h => ?_⟩
  revert h
  decide

/-- **Tightness of `d * B₁ * B₂` negacyclic multiplication bound**: for every `d > 0` and bounds
`B₁ B₂ : ℕ`, the constant-sign coefficient vectors achieve exact magnitude `d * B₁ * B₂` at the
top coordinate `⟨d - 1, hd⟩`. -/
theorem negacyclicMul_attains_bound {d : ℕ} (hd : 0 < d) (B₁ B₂ : ℕ) :
    let a : Fin d → ℤ := fun _ => (B₁ : ℤ)
    let b : Fin d → ℤ := fun _ => (B₂ : ℤ)
    (∀ i, |a i| ≤ B₁) ∧ (∀ j, |b j| ≤ B₂) ∧
      |negacyclicMul a b ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩| = (d : ℤ) * B₁ * B₂ := by
  refine ⟨fun _ => by simp only [Int.abs_natCast, le_rfl],
    fun _ => by simp only [Int.abs_natCast, le_rfl], ?_⟩
  have hsum : negacyclicMul (fun _ : Fin d => (B₁ : ℤ))
      (fun _ : Fin d => (B₂ : ℤ)) ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ =
      (d : ℤ) * B₁ * B₂ := by
    simp only [negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply]
    have hcond (j : Fin d) : j.val ≤ d - 1 := Nat.le_pred_of_lt j.isLt
    simp only [hcond, ↓reduceDIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
  rw [hsum, abs_of_nonneg (by positivity)]

end Cslib.Crypto.RLWE.BGV
