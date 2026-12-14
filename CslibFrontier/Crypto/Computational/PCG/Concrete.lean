/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.PCG
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control PCG security, reductions, and degenerate separations

Provides finite-control (`Probability.ControlTime.ControlProfile`,
`Cslib.Crypto.WithinDistinguisherControl`) reductions, postprocessing transfers, asymptotic
recovery, and exact `= 1` degenerate-PCG refutation witnesses complementing
`CslibFrontier/Crypto/Computational/PCG.lean` (`#4088`, `#5285`).

## Main definitions

* `Cslib.Crypto.guardedSampleSteps`, `Cslib.Crypto.guardedSampleControlProfile`: finite-control
  step schedule and profile for reductions that run a PPT sampler returning `(flag, (n, w))` and
  invoke the target distinguisher only when `flag = true`.
* `Cslib.Crypto.ReverseSampleableCorrelation.rsampleDist`: the reverse-sampled joint word
  distribution from Definition 11.
* `Cslib.Crypto.PCG.emptyPCG`, `Cslib.Crypto.emptyPairDist`: degenerate constant-empty `PCG`
  construction and universal length-zero distinguisher.

## Main results

* `Cslib.Crypto.polynomiallyBounded_guardedSampleSteps`,
  `Cslib.Crypto.exists_withinDistinguisherControl_guardedSample`,
  `Cslib.Crypto.exists_withinDistinguisherControl_postprocess`: adversary-independent
  finite-control composition lifts for guarded-sample and postprocessing distinguisher reductions.
* `Cslib.Crypto.ReverseSampleableCorrelation.ofExact_indistinguishableWithin`,
  `Cslib.Crypto.subfieldVOLECorrelation_indistinguishableWithin`: unconditional `0`-error concrete
  reverse-sampleability for exact correlations and `subfieldVOLECorrelation`.
* `Cslib.Crypto.PCG.isSecure_of_controlWithin`: asymptotic `PCG.IsSecure` recovery from
  concrete `WithinDistinguisherControl` bounds.
* `Cslib.Crypto.PCG.trivial_correct_indistinguishableWithin`,
  `Cslib.Crypto.PCG.trivial_secureAt_of_controlWithin`,
  `Cslib.Crypto.PCG.trivial_isSecure_of_controlWithin`: finite-control `PCG.trivial` reduction and
  recovery.
* `Cslib.Crypto.PCG.postprocess_realView_indistinguishableWithin`: concrete postprocessing transfer
  preserving `WithinDistinguisherControl` security across downstream PPT protocols.
* `Cslib.Crypto.advantage_emptyPCG_realCorrelation_eq_one`,
  `Cslib.Crypto.advantage_emptyPCG_realView_false_eq_one`,
  `Cslib.Crypto.advantage_emptyPCG_realView_true_eq_one`,
  `Cslib.Crypto.not_indistinguishableWithin_emptyPCG_correct_of_lt_one`,
  `Cslib.Crypto.not_indistinguishableWithin_emptyPCG_secureAt_of_lt_one`,
  `Cslib.Crypto.not_isSecure_emptyPCG`: exact `= 1` advantage bounds and universal refutations for
  `PCG.emptyPCG`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §4.1 (Definitions 10–12, pp. 17–18, full version HAL `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Finite-control guarded-sample and postprocessing distinguisher lifts -/

/-- Step schedule of a reduction running a sampler inside `gluePoly c d` steps, invoking a
distinguisher of schedule `T` on `(n, word)` while retaining the boolean guard `flag`, and
computing `flag && out` in `gluePoly c d` steps. -/
@[expose] def guardedSampleSteps (c d : ℕ) (T : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (seqTime (fun m => gluePoly c d m)
      (fun m => gluePoly c d m + prepareSteps c d T m))
    (fun m => gluePoly c d m)

/-- Finite-control profile lifted across a guarded-sample reduction with adversary-independent
overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def guardedSampleControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := guardedSampleSteps c d B.profile

/-- Polynomial closure of `guardedSampleSteps`. -/
theorem polynomiallyBounded_guardedSampleSteps {c d : ℕ} {T : ℕ → ℕ}
    (hT : PolynomiallyBounded T) :
    PolynomiallyBounded (guardedSampleSteps c d T) :=
  let hg := polynomiallyBounded_gluePoly c d
  polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime hg (hg.add (polynomiallyBounded_prepareSteps hT)))
    hg

/-- Adversary-independent finite-control lifting for guarded-sample distinguisher reductions: runs
`samp (k, w)` to obtain `(flag, (k', w'))` and returns `D k' w'` when `flag = true` or `pure false`
when `flag = false`. -/
theorem exists_withinDistinguisherControl_guardedSample
    {samp : ℕ × List Bool → ProbComp (Bool × (ℕ × List Bool))}
    (hsamp : IsPPTOn (encProd encUnary encBits) (encProd encBool (encProd encUnary encBits)) samp) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinDistinguisherControl n (guardedSampleControlProfile kGlue sGlue c d B)
          (fun k w => do
            let (flag, (k', w')) ← samp (k, w)
            if flag then D k' w' else pure false) := by
  let encMid : (Bool × (ℕ × List Bool)) ↪ List Bool :=
    encProd encBool (encProd encUnary encBits)
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_computesInControlTimeOn_of_isPPTOn hsamp
  have hprepSnd : ComputableInPolyTime (Prod.snd : Bool × (ℕ × List Bool) → ℕ × List Bool)
      encMid (encProd encUnary encBits) := by realize_ppt
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_prepare_controlTime hprepSnd
  have hkeepFst : ComputableInPolyTime (Prod.fst : Bool × (ℕ × List Bool) → Bool)
      encMid encBool := by realize_ppt
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_keep_controlTime hkeepFst
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encProd encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ := exists_pure_controlTime hand
  let c := c₁ + c₂ + c₃ + c₄
  let d := d₁ + d₂ + d₃ + d₄
  refine ⟨t₄ + (t₃ + (t₂ + 2) + t₁ + 2) + 2,
    s₁ + (s₃ + (s₂ + compOverheadStates)) + compOverheadStates + s₄ + compOverheadStates,
    c, d, by omega, by omega, fun n B D hD => ?_⟩
  have hs1 := h1.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hs2 := h2 (output := encBool) (T := B.profile) (program := fun p => D p.1 p.2) hD
  have hs3 := (h3 hs2).mono
      (t₂ := fun p => gluePoly c d (encMid p).length + prepareSteps c d B.profile (encMid p).length)
      le_rfl le_rfl fun p => by
    simp only [prepareSteps]
    have hg : gluePoly c₃ d₃ (encMid p).length ≤ gluePoly c d (encMid p).length :=
      gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) (le_refl (encMid p).length)
    have hgc : gluePoly c₂ d₂ (encMid p).length ≤ gluePoly c d (encMid p).length :=
      gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
    have henv := stepEnvelope_mono B.profile hgc
    omega
  have hmono23 : Monotone (fun m => gluePoly c d m + prepareSteps c d B.profile m) := fun _ _ h =>
    Nat.add_le_add (gluePoly_mono_right c d h) (prepareSteps_mono c d B.profile h)
  have hs123 := hs1.bind_seqTime hmono23 hs3
  have hs4 := h4.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hcomb := (hs123.bind_seqTime (gluePoly_mono_right c d) hs4).mono
    (tapes₂ := B.tapes + (t₄ + (t₃ + (t₂ + 2) + t₁ + 2) + 2))
    (states₂ := B.states +
      (s₁ + (s₃ + (s₂ + compOverheadStates)) + compOverheadStates + s₄ + compOverheadStates))
    (by omega) (by omega) fun _ => le_rfl
  refine hcomb.congr fun x => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun (flag, (k', w')) _ => ?_
  cases flag <;> simp [Function.comp_def]

/-- Adversary-independent finite-control lifting for probabilistic postprocessing distinguishers:
feeds the output of `proc k w` directly to `D k`. -/
theorem exists_withinDistinguisherControl_postprocess
    {proc : ℕ → List Bool → ProbComp (List Bool)}
    (hproc : IsPPTOn (encProd encUnary encBits) encBits fun p => proc p.1 p.2) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinDistinguisherControl n (samplePrepareControlProfile kGlue sGlue c d B)
          fun k w => proc k w >>= D k := by
  have hprep : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2))
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ :=
    exists_withinControlProfile_samplePrepare hproc hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD =>
    (h n B (fun p => D p.1 p.2) hD).congr fun _ => rfl⟩

/-! ### 2. Concrete reverse-sampleability, PCG finite-control bounds, and recovery -/

namespace ReverseSampleableCorrelation

/-- The framed joint distribution obtained by drawing `(r₀, r₁) ← C.sample n` and reverse-sampling
party `!known`'s output from party `known`'s output. -/
@[expose] noncomputable def rsampleDist (C : ReverseSampleableCorrelation) (known : Bool) (n : ℕ) :
    PMF (List Bool) :=
  ProbComp.eval do
    let (r0, r1) ← C.sample n
    if known then
      let r0' ← C.rsample true n r1
      return encProd encBits encBits (r0', r1)
    else
      let r1' ← C.rsample false n r0
      return encProd encBits encBits (r0, r1')

private theorem rsampleDist_eq_dist_of_exact (C : ReverseSampleableCorrelation)
    (known : Bool) (n : ℕ)
    (hexact : ProbComp.eval (do
      let p ← C.sample n
      if known then
        let r0' ← C.rsample true n p.2
        return (r0', p.2)
      else
        let r1' ← C.rsample false n p.1
        return (p.1, r1')) = ProbComp.eval (C.sample n)) :
    C.rsampleDist known n = C.dist n := by
  have h1 : C.rsampleDist known n =
      (ProbComp.eval do
        let p ← C.sample n
        if known then
          let r0' ← C.rsample true n p.2
          return (r0', p.2)
        else
          let r1' ← C.rsample false n p.1
          return (p.1, r1')).map (encProd encBits encBits) := by
    cases known <;>
      simp only [rsampleDist, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rw [h1, hexact]
  rfl

/-- Any exact reverse sampler yields `0`-error concrete indistinguishability against arbitrary
adversary classes and resource predicates. -/
theorem ofExact_indistinguishableWithin {Resource : Type*}
    (C : CorrelationGenerator) (rsample : Bool → ℕ → List Bool → ProbComp (List Bool))
    (hPPT : ∀ known, IsPPTOn (encProd encUnary encBits) encBits fun p => rsample known p.1 p.2)
    (hexact : ∀ (known : Bool) (n : ℕ),
      ProbComp.eval (do
        let (r0, r1) ← C.sample n
        if known then
          let r0' ← rsample true n r1
          return (r0', r1)
        else
          let r1' ← rsample false n r0
          return (r0, r1')) = ProbComp.eval (C.sample n))
    (Within : ℕ → Resource → Distinguisher → Prop) (known : Bool) :
    Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        ((ReverseSampleableCorrelation.ofExact C rsample hPPT hexact).rsampleDist known n) (D n))
      (fun D n => distinguishingGame (C.dist n) (D n)) Within (fun _ _ => 0) := by
  intro n _ D _
  have heq : (ReverseSampleableCorrelation.ofExact C rsample hPPT hexact).rsampleDist known n =
      C.dist n := by
    simpa only [ReverseSampleableCorrelation.ofExact, CorrelationGenerator.dist] using
      rsampleDist_eq_dist_of_exact (ReverseSampleableCorrelation.ofExact C rsample hPPT hexact)
        known n (by simpa only [ReverseSampleableCorrelation.ofExact] using hexact known n)
  simp only [heq, Game.advantage_self, le_rfl]

end ReverseSampleableCorrelation

/-- `subfieldVOLECorrelation M hM` satisfies `0`-error concrete reverse-sampleability for arbitrary
adversary classes and resource predicates. -/
theorem subfieldVOLECorrelation_indistinguishableWithin {Resource : Type*}
    (M : ℕ → ℕ) (hM : ComputableInPolyTime M encUnary encUnary)
    (Within : ℕ → Resource → Distinguisher → Prop) (known : Bool) :
    Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        ((subfieldVOLECorrelation M hM).rsampleDist known n) (D n))
      (fun D n => distinguishingGame ((subfieldVOLECorrelation M hM).dist n) (D n))
      Within (fun _ _ => 0) := by
  intro n _ D _
  have heq : (subfieldVOLECorrelation M hM).rsampleDist known n =
      (subfieldVOLECorrelation M hM).dist n :=
    ReverseSampleableCorrelation.rsampleDist_eq_dist_of_exact (subfieldVOLECorrelation M hM)
      known n (by
      simp only [subfieldVOLECorrelation_sample, subfieldVOLECorrelation_rsample]
      exact subfieldVOLECorrelation_rsample_exact M known n)
  simp only [heq, Game.advantage_self, le_rfl]

namespace PCG

/-- Recover asymptotic `G.IsSecure` (`Correct ∧ Secure`) from finite-control
`WithinDistinguisherControl` bounds whose error surfaces are negligible along every polynomially
bounded step profile. -/
theorem isSecure_of_controlWithin {C : ReverseSampleableCorrelation} (G : PCG C)
    {εC : ℕ → ControlProfile → ℝ≥0} {εS : Bool → ℕ → ControlProfile → ℝ≥0}
    (hC : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (G.realCorrelation n) (D n))
      (fun D n => distinguishingGame (C.dist n) (D n)) WithinDistinguisherControl εC)
    (hnegC : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εC n B)
    (hS : ∀ corrupt, Game.IndistinguishableWithin
      (fun D n => distinguishingGame (G.realView corrupt n) (D n))
      (fun D n => distinguishingGame (G.idealView corrupt n) (D n))
      WithinDistinguisherControl (εS corrupt))
    (hnegS : ∀ corrupt (B : ControlProfile),
      PolynomiallyBounded B.profile → Negligible fun n => εS corrupt n B) :
    G.IsSecure :=
  ⟨indistinguishable_of_controlWithin hC hnegC, fun corrupt =>
    indistinguishable_of_controlWithin (hS corrupt) (hnegS corrupt)⟩

/-- `PCG.trivial C` satisfies unconditional `0`-error concrete correctness over arbitrary adversary
classes and resource predicates. -/
theorem trivial_correct_indistinguishableWithin {Resource : Type*}
    (C : ReverseSampleableCorrelation) (Within : ℕ → Resource → Distinguisher → Prop) :
    Game.IndistinguishableWithin
      (fun D n => distinguishingGame ((PCG.trivial C).realCorrelation n) (D n))
      (fun D n => distinguishingGame (C.dist n) (D n)) Within (fun _ _ => 0) := by
  intro n _ D _
  have heq : (PCG.trivial C).realCorrelation n = C.dist n := rfl
  simp only [heq, Game.advantage_self, le_rfl]

/-- Finite-control concrete security transfer for `PCG.trivial C`: lifts concrete
`WithinDistinguisherControl` reverse-sampleability bounds `(ε₀, ε₁)` to `PCG.trivial C` with
adversary-independent `prepareControlProfile` overheads for `corrupt = true` and `0` overhead for
`corrupt = false`. -/
theorem trivial_secureAt_of_controlWithin (C : ReverseSampleableCorrelation)
    {ε₀ ε₁ : ℕ → ControlProfile → ℝ≥0}
    (h₀ : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (C.rsampleDist false n) (D n))
      (fun D n => distinguishingGame (C.dist n) (D n)) WithinDistinguisherControl ε₀)
    (h₁ : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (C.rsampleDist true n) (D n))
      (fun D n => distinguishingGame (C.dist n) (D n)) WithinDistinguisherControl ε₁) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ corrupt : Bool,
      Game.IndistinguishableWithin
        (fun D n => distinguishingGame ((PCG.trivial C).realView corrupt n) (D n))
        (fun D n => distinguishingGame ((PCG.trivial C).idealView corrupt n) (D n))
        WithinDistinguisherControl
        fun n B => if corrupt then ε₁ n (prepareControlProfile kGlue sGlue c d B) else ε₀ n B := by
  let dec := Decoder.pair Decoder.bits Decoder.bits
  let swap : ℕ × List Bool → ℕ × List Bool := fun p =>
    let pair := dec.decode p.2
    (p.1, encProd encBits encBits (pair.2, pair.1))
  have hswap : ComputableInPolyTime swap (encProd encUnary encBits)
      (encProd encUnary encBits) := by
    have _ := dec.computableInPolyTime
    realize_ppt [swap]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_prepare hswap
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun corrupt n B D hD => ?_⟩
  cases corrupt
  · have hL : (PCG.trivial C).realView false n = C.dist n := rfl
    have hR : (PCG.trivial C).idealView false n = C.rsampleDist false n := rfl
    dsimp only
    rw [hL, hR, Game.advantage_comm]
    exact h₀ n B D hD
  · let D' : Distinguisher := fun k w => D k (swap (k, w)).2
    have hD' : WithinDistinguisherControl n (prepareControlProfile kGlue sGlue c d B) D' :=
      (hwrap n B (fun p => D p.1 p.2) hD).congr fun _ => rfl
    have hL : distinguishingGame ((PCG.trivial C).realView true n) (D n) =
        distinguishingGame (C.dist n) (D' n) := by
      simp only [distinguishingGame_eq_bind, CorrelationGenerator.dist, PCG.realView,
        PCG.trivial, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, D',
        swap, dec.decode_enc]
    have hR : distinguishingGame ((PCG.trivial C).idealView true n) (D n) =
        distinguishingGame (C.rsampleDist true n) (D' n) := by
      simp only [distinguishingGame_eq_bind, ReverseSampleableCorrelation.rsampleDist,
        PCG.idealView, PCG.trivial, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, D', swap, dec.decode_enc]
    dsimp only
    simpa only [hL, hR, Game.advantage_comm, ↓reduceIte] using h₁ n _ D' hD'

/-- Witness recovery of `(PCG.trivial C).IsSecure` through concrete `WithinDistinguisherControl`
reverse-sampling bounds negligible along every polynomially bounded step profile (note that
`PCG.trivial_isSecure` derives `(PCG.trivial C).IsSecure` directly from `C.indistinguishable`
without routing through finite control). -/
theorem trivial_isSecure_of_controlWithin (C : ReverseSampleableCorrelation)
    {ε₀ ε₁ : ℕ → ControlProfile → ℝ≥0}
    (h₀ : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (C.rsampleDist false n) (D n))
      (fun D n => distinguishingGame (C.dist n) (D n)) WithinDistinguisherControl ε₀)
    (hneg₀ : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε₀ n B)
    (h₁ : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (C.rsampleDist true n) (D n))
      (fun D n => distinguishingGame (C.dist n) (D n)) WithinDistinguisherControl ε₁)
    (hneg₁ : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε₁ n B) :
    (PCG.trivial C).IsSecure := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hsec⟩ := trivial_secureAt_of_controlWithin C h₀ h₁
  refine isSecure_of_controlWithin (PCG.trivial C)
    (trivial_correct_indistinguishableWithin C WithinDistinguisherControl)
    (fun _ _ => negligible_zero) hsec fun corrupt B hB => ?_
  cases corrupt
  · simpa only [Bool.false_eq_true, ↓reduceIte] using hneg₀ B hB
  · simpa only [↓reduceIte] using
      hneg₁ (prepareControlProfile kGlue sGlue c d B) (polynomiallyBounded_prepareSteps hB)

/-- Concrete finite-control postprocessing transfer for `PCG.realView` vs `PCG.idealView`:
composing any uniform strict-PPT protocol step `proc : ℕ → List Bool → ProbComp (List Bool)`
with a `WithinDistinguisherControl` PCG security bound incurs only adversary-independent
`samplePrepareControlProfile` overheads. -/
theorem postprocess_realView_indistinguishableWithin {C : ReverseSampleableCorrelation} (G : PCG C)
    {corrupt : Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (hG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (G.realView corrupt n) (D n))
      (fun D n => distinguishingGame (G.idealView corrupt n) (D n)) WithinDistinguisherControl ε)
    {proc : ℕ → List Bool → ProbComp (List Bool)}
    (hproc : IsPPTOn (encProd encUnary encBits) encBits fun p => proc p.1 p.2) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun D n => distinguishingGame ((G.realView corrupt n).bind (ProbComp.eval ∘ proc n)) (D n))
        (fun D n =>
          distinguishingGame ((G.idealView corrupt n).bind (ProbComp.eval ∘ proc n)) (D n))
        WithinDistinguisherControl
        fun n B => ε n (samplePrepareControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinDistinguisherControl_postprocess hproc
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD => ?_⟩
  have hD' := hwrap n B D hD
  have hL : distinguishingGame ((G.realView corrupt n).bind (ProbComp.eval ∘ proc n)) (D n) =
      distinguishingGame (G.realView corrupt n) (fun w => proc n w >>= D n) := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
      PMF.bind_bind, Function.comp_def]
  have hR : distinguishingGame ((G.idealView corrupt n).bind (ProbComp.eval ∘ proc n)) (D n) =
      distinguishingGame (G.idealView corrupt n) (fun w => proc n w >>= D n) := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
      PMF.bind_bind, Function.comp_def]
  dsimp only
  rw [hL, hR]
  exact hG n (samplePrepareControlProfile kGlue sGlue c d B) (fun k w => proc k w >>= D k) hD'

/-! ### 3. Degenerate `PCG` sharpness (`= 1`) and universal refutations -/

/-- Degenerate constant-empty PCG producing `([], [])` seeds and `[]` expanded outputs. -/
@[expose] def emptyPCG (C : ReverseSampleableCorrelation) : PCG C where
  gen := fun _ => pure ([], [])
  isPPT_gen := by realize_ppt
  expand := fun _ _ _ => []
  polyTime_expand := fun _ => by realize_ppt

end PCG

/-- Deterministic polynomial-time pair-emptiness distinguisher inspecting whether the first
(`snd = false`) or second (`snd = true`) coordinate of a framed pair is empty. -/
@[expose] noncomputable def emptyPairDist (snd : Bool) : Distinguisher :=
  let dec := Decoder.pair Decoder.bits Decoder.bits
  fun _ w => pure ((if snd then (dec.decode w).2 else (dec.decode w).1).length == 0)

/-- Uniform strict-PPT certificate for `emptyPairDist`. -/
theorem isPPT_emptyPairDist (snd : Bool) : IsPPT encBool (emptyPairDist snd) := by
  let dec := Decoder.pair Decoder.bits Decoder.bits
  have _ := dec.computableInPolyTime
  cases snd <;> realize_ppt [emptyPairDist]

/-- Finite-control profile witness for `emptyPairDist`. -/
theorem exists_withinDistinguisherControl_emptyPairDist (snd : Bool) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B (emptyPairDist snd) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_emptyPairDist snd).on

/-- `emptyPCG` separates `realCorrelation` from `subfieldVOLECorrelation.dist` with exact advantage
`1` at every `n` satisfying `1 ≤ M n`. -/
theorem advantage_emptyPCG_realCorrelation_eq_one {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary) {n : ℕ} (hMpos : 1 ≤ M n) :
    Game.advantage
        (distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realCorrelation n)
          (emptyPairDist false n))
        (distinguishingGame ((subfieldVOLECorrelation M hM).dist n)
          (emptyPairDist false n)) = 1 := by
  have hL : distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realCorrelation n)
      (emptyPairDist false n) = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, PCG.realCorrelation, PCG.emptyPCG, ProbComp.eval_pure,
      PMF.pure_map, PMF.monad_bind_eq_bind, PMF.pure_bind, emptyPairDist, Decoder.decode_enc,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, beq_self_eq_true]
  have hR : distinguishingGame ((subfieldVOLECorrelation M hM).dist n)
      (emptyPairDist false n) = PMF.pure false := by
    simp only [distinguishingGame_eq_bind, CorrelationGenerator.dist,
      subfieldVOLECorrelation_sample, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind, emptyPairDist, Decoder.decode_enc, Bool.false_eq_true, ↓reduceIte]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun u hu => ?_
    have hu_len : u.length = M n := BitString.length_of_mem_support_uniformList hu
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun v _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    have hfalse : (u.length + v.length == 0) = false := by simp [hu_len]; omega
    simp [hfalse]
  rw [hL, hR]
  norm_num [Game.advantage, Game.succProbability]

/-- `emptyPCG` separates `realView false` from `idealView false` on `subfieldVOLECorrelation` with
exact advantage `1` whenever `1 ≤ n`. -/
theorem advantage_emptyPCG_realView_false_eq_one {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary) {n : ℕ} (hpos : 1 ≤ n) :
    Game.advantage
        (distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realView false n)
          (emptyPairDist true n))
        (distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).idealView false n)
          (emptyPairDist true n)) = 1 := by
  have hL : distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realView false n)
      (emptyPairDist true n) = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, PCG.realView, PCG.emptyPCG, ProbComp.eval_pure,
      PMF.pure_map, PMF.monad_bind_eq_bind, PMF.pure_bind, emptyPairDist, Decoder.decode_enc,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, beq_self_eq_true]
  have hR : distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).idealView false n)
      (emptyPairDist true n) = PMF.pure false := by
    simp only [distinguishingGame_eq_bind, PCG.idealView, subfieldVOLECorrelation_rsample,
      PCG.emptyPCG, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, emptyPairDist,
      Decoder.decode_enc]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun delta hd => ?_
    have hd_len : delta.length = n := BitString.length_of_mem_support_uniformList hd
    have hfalse : (delta.length + M n * n == 0) = false := by
      simp only [hd_len, beq_eq_false_iff_ne, ne_eq]
      omega
    simp [hfalse]
  rw [hL, hR]
  norm_num [Game.advantage, Game.succProbability]

/-- `emptyPCG` separates `realView true` from `idealView true` on `subfieldVOLECorrelation` with
exact advantage `1` at every `n` satisfying `1 ≤ M n`. -/
theorem advantage_emptyPCG_realView_true_eq_one {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary) {n : ℕ} (hMpos : 1 ≤ M n) :
    Game.advantage
        (distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realView true n)
          (emptyPairDist true n))
        (distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).idealView true n)
          (emptyPairDist true n)) = 1 := by
  have hL : distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realView true n)
      (emptyPairDist true n) = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, PCG.realView, PCG.emptyPCG, ProbComp.eval_pure,
      PMF.pure_map, PMF.monad_bind_eq_bind, PMF.pure_bind, emptyPairDist, Decoder.decode_enc,
      ↓reduceIte, List.length_nil, beq_self_eq_true]
  have hR : distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).idealView true n)
      (emptyPairDist true n) = PMF.pure false := by
    simp only [distinguishingGame_eq_bind, PCG.idealView, subfieldVOLECorrelation_rsample,
      PCG.emptyPCG, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, emptyPairDist, Decoder.decode_enc]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun u hu => ?_
    have hu_len : u.length = M n := BitString.length_of_mem_support_uniformList hu
    have hfalse : (u.length + M n * n == 0) = false := by
      simp only [hu_len, beq_eq_false_iff_ne, ne_eq]
      omega
    simp [hfalse]
  rw [hL, hR]
  norm_num [Game.advantage, Game.succProbability]

/-- Universal refutation of concrete `PCG.Correct` for `PCG.emptyPCG` at every bound `< 1`. -/
theorem not_indistinguishableWithin_emptyPCG_correct_of_lt_one {Resource : Type*} {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (hMpos : 1 ≤ M n₀)
    (hWithin : Within n₀ r₀ (emptyPairDist false)) (hlt : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
        (fun D n => distinguishingGame
          ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realCorrelation n) (D n))
        (fun D n => distinguishingGame ((subfieldVOLECorrelation M hM).dist n) (D n))
        Within ε := fun h =>
  not_lt_of_ge
    (advantage_emptyPCG_realCorrelation_eq_one hM hMpos ▸ h n₀ r₀ _ hWithin) hlt

/-- Universal refutation of concrete `PCG.SecureAt corrupt` for `PCG.emptyPCG` at every bound
`< 1`. -/
theorem not_indistinguishableWithin_emptyPCG_secureAt_of_lt_one {Resource : Type*} {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary) (corrupt : Bool)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource}
    (hpos : if corrupt then 1 ≤ M n₀ else 1 ≤ n₀)
    (hWithin : Within n₀ r₀ (emptyPairDist true)) (hlt : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
        (fun D n => distinguishingGame
          ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realView corrupt n) (D n))
        (fun D n => distinguishingGame
          ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).idealView corrupt n) (D n))
        Within ε := by
  intro h
  have h1 : Game.advantage
      (distinguishingGame
        ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realView corrupt n₀)
        (emptyPairDist true n₀))
      (distinguishingGame
        ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).idealView corrupt n₀)
        (emptyPairDist true n₀)) = 1 := by
    cases corrupt
    · exact advantage_emptyPCG_realView_false_eq_one hM hpos
    · exact advantage_emptyPCG_realView_true_eq_one hM hpos
  exact not_lt_of_ge (h1 ▸ h n₀ r₀ _ hWithin) hlt

/-- Asymptotic non-vacuity refutation: `emptyPCG` fails `Correct`, `SecureAt false`, and
`SecureAt true` whenever `1 ≤ M n` holds eventually. -/
theorem not_isSecure_emptyPCG {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary)
    (hMev : ∀ᶠ n in Filter.atTop, 1 ≤ M n) :
    let G := PCG.emptyPCG (subfieldVOLECorrelation M hM)
    ¬ G.Correct ∧ ¬ G.SecureAt false ∧ ¬ G.SecureAt true := by
  intro G
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact not_negligible_of_eventually_eq_one
      (hMev.mono fun _ => advantage_emptyPCG_realCorrelation_eq_one hM)
      (h _ (isPPT_emptyPairDist _))
  · exact not_negligible_of_eventually_eq_one
      ((Filter.eventually_ge_atTop 1).mono fun _ => advantage_emptyPCG_realView_false_eq_one hM)
      (h _ (isPPT_emptyPairDist _))
  · exact not_negligible_of_eventually_eq_one
      (hMev.mono fun _ => advantage_emptyPCG_realView_true_eq_one hM) (h _ (isPPT_emptyPairDist _))

end Cslib.Crypto
