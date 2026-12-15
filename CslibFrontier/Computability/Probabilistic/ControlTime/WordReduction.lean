/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Finite-control word-reduction composition (`sample`/`prepare`/`subroutine`/`post`)

Provides the explicit finite-control step schedule `wordReductionSteps`, profile transformer
`wordReductionControlProfile`, and generic lifting theorem `exists_wordReduction_controlTime` for
reductions of the form `samp a >>= fun s => program (prep (a, s)) >>= fun r => post ((a, s), r)`.

## Main definitions

* `Cslib.Probability.ControlTime.wordReductionSteps`,
  `Cslib.Probability.ControlTime.wordReductionControlProfile`: step schedule and finite-control
  profile lifted across `sample`/`prepare`/subroutine/post-processing reduction overheads.

## Main results

* `Cslib.Probability.ControlTime.polynomiallyBounded_wordReductionSteps`: polynomial closure of
  `wordReductionSteps`.
* `Cslib.Probability.ControlTime.exists_wordReduction_controlTime`: generic finite-control
  reduction lift with fixed overheads `(kGlue, sGlue, c, d)` independent of `program` and `n`.
-/

namespace Cslib.Probability.ControlTime

open Probability Turing.MultiTapeTM

section

public section

/-- Explicit step schedule achieved by a `sample`/`prepare`/post-processing word reduction with
polynomial glue constants `(c, d)` wrapping an adversary profile `t`. -/
@[expose] def wordReductionSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (seqTime (fun m => 2 * gluePoly c d m)
      (fun m => 3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4))
    (gluePoly c d)

/-- Finite-control profile lifted across `sample`/`prepare`/post-processing reduction overheads
`(kGlue, sGlue, c, d)`. -/
@[expose] def wordReductionControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := wordReductionSteps c d B.profile

/-- Polynomial closure of `wordReductionSteps`. -/
theorem polynomiallyBounded_wordReductionSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) : PolynomiallyBounded (wordReductionSteps c d t) := by
  have hg := polynomiallyBounded_gluePoly c d
  exact polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul hg)
      ((((PolynomiallyBounded.const 3).mul hg).add
        ((polynomiallyBounded_stepEnvelope ht).comp hg)).add (.const 4)))
    hg

private theorem keepPrepSteps_mono (c d : ℕ) (t : ℕ → ℕ) :
    Monotone fun m => 3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4 :=
  fun _ _ h => by
    have h₁ := gluePoly_mono_right c d h
    have h₂ := stepEnvelope_mono t h₁
    dsimp only
    omega

private theorem exists_keep_prep_controlTime {α β : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {prepare : α → β}
    (hprep : ComputableInPolyTime prepare input middle) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input (encProd input output) (tp + t₀) (sp + s₀)
        (fun a => 3 * gluePoly c d (input a).length +
          stepEnvelope T (gluePoly c d (input a).length) + 4)
        (fun a => (fun b => (a, b)) <$> program (prepare a)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  refine ⟨t₂ + t₁ + 2, s₂ + s₁ + compOverheadStates, c₁ + c₂, d₁ + d₂, by omega, by omega,
    fun {γ} {output} {program} {tp} {sp} {T} hprog => ?_⟩
  have hc := h2 (h1 hprog)
  refine hc.mono (by omega) (by omega) fun a => ?_
  have h₁_le : gluePoly c₁ d₁ (input a).length ≤ gluePoly (c₁ + c₂) (d₁ + d₂) (input a).length :=
    gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂) le_rfl
  have h₂_le : gluePoly c₂ d₂ (input a).length ≤ gluePoly (c₁ + c₂) (d₁ + d₂) (input a).length :=
    gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁) le_rfl
  have hstep : stepEnvelope T (gluePoly c₁ d₁ (input a).length) ≤
      stepEnvelope T (gluePoly (c₁ + c₂) (d₁ + d₂) (input a).length) :=
    stepEnvelope_mono T h₁_le
  omega

/-- **Generic finite-control word-reduction composition**: fixed overheads `(kGlue, sGlue, c, d)`
(independent of `program`, `B`, and `n`) lift any `WithinControlProfile` bound on
`program : γ → ProbComp δ` across `samp`, `prep`, and `post`. -/
theorem exists_wordReduction_controlTime
    {α β γ δ ζ : Type}
    {encX : α ↪ List Bool} {encS : β ↪ List Bool}
    {encMid : γ ↪ List Bool} {encOut : δ ↪ List Bool} {encFinal : ζ ↪ List Bool}
    {samp : α → ProbComp β} {prep : α × β → γ} {post : (α × β) × δ → ProbComp ζ}
    (hsamp : IsPPTOn encX encS samp)
    (hprep : ComputableInPolyTime prep (encProd encX encS) encMid)
    (hpost : IsPPTOn (encProd (encProd encX encS) encOut) encFinal post) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : γ → ProbComp δ),
        WithinControlProfile encMid encOut n B program →
        WithinControlProfile encX encFinal n (wordReductionControlProfile kGlue sGlue c d B)
          (fun a => do
            let s ← samp a
            let r ← program (prep (a, s))
            post ((a, s), r)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hfirst₀⟩ := exists_keep_ppt_controlTime hsamp
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_prep_controlTime hprep
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_computesInControlTimeOn_of_isPPTOn hpost
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  refine ⟨t₃ + t₂ + t₁ + 4, s₁ + s₂ + s₃ + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B program hB => ?_⟩
  have hfirst : ComputesInControlTimeOn encX (encProd encX encS) t₁ s₁
      (fun a => 2 * gluePoly c d (encX a).length)
      (fun a => (fun s => (a, s)) <$> samp a) :=
    hfirst₀.mono le_rfl le_rfl fun _ =>
      Nat.mul_le_mul_left 2
        (gluePoly_mono (Nat.le_add_right c₁ c₂ |>.trans (Nat.le_add_right _ c₃))
          (Nat.le_add_right d₁ d₂ |>.trans (Nat.le_add_right _ d₃)) le_rfl)
  have hsecond : ComputesInControlTimeOn (encProd encX encS)
      (encProd (encProd encX encS) encOut) (B.tapes + t₂) (B.states + s₂)
      (fun z => 3 * gluePoly c d (encProd encX encS z).length +
        stepEnvelope B.profile (gluePoly c d (encProd encX encS z).length) + 4)
      (fun z => (fun r => (z, r)) <$> program (prep z)) :=
    (h2 hB).mono le_rfl le_rfl fun z => by
      have hg := gluePoly_mono (show c₂ ≤ c by omega) (show d₂ ≤ d by omega)
        (le_refl (encProd encX encS z).length)
      have hs := stepEnvelope_mono B.profile hg
      omega
  have h12 := hfirst.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
    (keepPrepSteps_mono c d B.profile) hsecond
  have hthird : ComputesInControlTimeOn (encProd (encProd encX encS) encOut) encFinal t₃ s₃
      (fun z => gluePoly c d (encProd (encProd encX encS) encOut z).length) post :=
    h3.mono le_rfl le_rfl fun _ =>
      gluePoly_mono (show c₃ ≤ c by omega) (show d₃ ≤ d by omega) le_rfl
  have hcomb := h12.bind_seqTime (gluePoly_mono_right c d) hthird
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun a => ?_
  · dsimp only [wordReductionControlProfile]; omega
  · dsimp only [wordReductionControlProfile]; omega
  simp only [pmf_norm, Function.comp_def]

end

end

end Cslib.Probability.ControlTime
