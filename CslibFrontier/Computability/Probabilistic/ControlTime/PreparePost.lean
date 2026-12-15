/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind

/-!
# Finite-control prepare-keep-post composition

Shared step schedules, `ControlProfile` and `StageControlBudget` wrappers, monotonicity laws, and
uniform finite-control realization theorem (`exists_preparePost_controlTime`) for single-subroutine
reductions of the form `a ↦ do let y ← sub (prep a); pure (post (a, y))`.

## Main definitions

* `Cslib.Probability.ControlTime.preparePostSteps`: step schedule of retaining the input,
  preprocessing it, running a subroutine with schedule `t`, and postprocessing `(a, y)`.
* `Cslib.Probability.ControlTime.preparePostControlProfile`: lifted finite-control
  `ControlProfile` under overheads `(kGlue, sGlue, c, d)`.
* `Cslib.Probability.ControlTime.preparePostControlBudget`: lifted scalar `StageControlBudget` at
  input length `m`.

## Main results

* `Cslib.Probability.ControlTime.polynomiallyBounded_preparePostSteps`: polynomial closure of
  `preparePostSteps`.
* `Cslib.Probability.ControlTime.preparePostSteps_mono`,
  `Cslib.Probability.ControlTime.preparePostSteps_le`,
  `Cslib.Probability.ControlTime.preparePostSteps_le_const`: monotonicity in length, constants,
  and scalar caps.
* `Cslib.Probability.ControlTime.exists_preparePost_controlTime`: adversary-independent
  finite-control composition theorem.
-/

public section

namespace Cslib.Probability.ControlTime

open Turing.MultiTapeTM

/-- Step schedule of retaining the input, preprocessing it, running a subroutine with step
schedule `t`, and applying polynomial-time postprocessing. -/
@[expose] def preparePostSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => 3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) (gluePoly c d)

/-- Finite-control profile lifted across input retention, preprocessing, and postprocessing
overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def preparePostControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := preparePostSteps c d B.profile

/-- Scalar finite-control budget lifted across input retention, preprocessing, and postprocessing
overheads `(kGlue, sGlue, c, d)` at input length `m`. -/
@[expose] def preparePostControlBudget (kGlue sGlue c d : ℕ) (B : StageControlBudget)
    (m : ℕ) : StageControlBudget where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  steps := preparePostSteps c d (fun _ => B.steps) m

/-- Polynomial closure of `preparePostSteps`. -/
theorem polynomiallyBounded_preparePostSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (preparePostSteps c d t) :=
  polynomiallyBounded_seqTime
    ((((PolynomiallyBounded.const 3).mul (polynomiallyBounded_gluePoly c d)).add
      ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add
      (.const 4))
    (polynomiallyBounded_gluePoly c d)

/-- `preparePostSteps c d t` is monotone in input length. -/
theorem preparePostSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (preparePostSteps c d t) := by
  refine seqTime_mono (fun _ _ h => ?_) (gluePoly_mono_right c d)
  have h1 := gluePoly_mono_right c d h
  have h2 := stepEnvelope_mono t h1
  omega

/-- Monotonicity of `preparePostSteps` in the reduction constants `(c, d)`. -/
theorem preparePostSteps_le {c₁ c₂ d₁ d₂ : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) (t : ℕ → ℕ)
    (m : ℕ) : preparePostSteps c₁ d₁ t m ≤ preparePostSteps c₂ d₂ t m := by
  have h1 : ∀ k, 3 * gluePoly c₁ d₁ k + stepEnvelope t (gluePoly c₁ d₁ k) + 4 ≤
      3 * gluePoly c₂ d₂ k + stepEnvelope t (gluePoly c₂ d₂ k) + 4 := fun k => by
    have hg := gluePoly_mono hc hd (le_refl k)
    have hs := stepEnvelope_mono t hg
    omega
  exact seqTime_le h1 (fun k => gluePoly_mono hc hd (le_refl k)) (gluePoly_mono_right c₂ d₂) m

/-- Specialize `preparePostSteps` monotonicity to a scalar length cap `M` and step cap `B`. -/
theorem preparePostSteps_le_const {c d m M B : ℕ} {T : ℕ → ℕ}
    (hm : m ≤ M) (hT : ∀ j ≤ gluePoly c d M, T j ≤ B) :
    preparePostSteps c d T m ≤ preparePostSteps c d (fun _ => B) M := by
  have hgm := gluePoly_mono_right c d hm
  have hstep := stepEnvelope_le fun j hj => hT j (hj.trans hgm)
  have hpre : 3 * gluePoly c d m + stepEnvelope T (gluePoly c d m) + 4 ≤
      3 * gluePoly c d M + stepEnvelope (fun _ => B) (gluePoly c d M) + 4 := by
    simp only [stepEnvelope_const]
    omega
  have hg2 := gluePoly_mono_right c d hpre
  simp only [preparePostSteps, seqTime] at hg2 ⊢
  omega

/-- **Finite-control prepare-keep-post composition:** for polynomial-time `prep` and `post`, fixed
overheads `(kGlue, sGlue, c, d)` (`1 ≤ c`, `1 ≤ d`) lift any finite-control subroutine `sub` to
`fun a => do let y ← sub (prep a); pure (post (a, y))`. -/
theorem exists_preparePost_controlTime {α γ δ ω : Type}
    {input : α ↪ List Bool} {target : γ ↪ List Bool}
    {encMid : δ ↪ List Bool} {encOut : ω ↪ List Bool}
    {prep : α → γ} {post : α × δ → ω}
    (hprep : ComputableInPolyTime prep input target)
    (hpost : ComputableInPolyTime post (encProd input encMid) encOut) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {tapesp statesp : ℕ} {T : ℕ → ℕ} {sub : γ → ProbComp δ},
        ComputesInControlTimeOn target encMid tapesp statesp (fun g => T (target g).length) sub →
        ComputesInControlTimeOn input encOut (tapesp + kGlue) (statesp + sGlue)
          (fun a => preparePostSteps c d T (input a).length)
          (fun a => do let y ← sub (prep a); pure (post (a, y))) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hp⟩ := exists_prepare_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, hk⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, hpure⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  refine ⟨t₃ + t₂ + t₁ + 4, s₁ + s₂ + s₃ + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun {tapesp} {statesp} {T} {sub} hsub => ?_⟩
  have hfirst : ComputesInControlTimeOn input (encProd input encMid) (t₂ + (tapesp + t₁ + 2))
      (s₂ + (s₁ + statesp + compOverheadStates))
      (fun x => 3 * gluePoly c d (input x).length +
        stepEnvelope T (gluePoly c d (input x).length) + 4)
      (fun x => (fun y => (x, y)) <$> sub (prep x)) := by
    refine (hk (hp hsub)).mono le_rfl le_rfl fun x => ?_
    have h₁ := gluePoly_mono (show c₁ ≤ c by omega) (show d₁ ≤ d by omega)
      (le_refl (input x).length)
    have h₂ := gluePoly_mono (show c₂ ≤ c by omega) (show d₂ ≤ d by omega)
      (le_refl (input x).length)
    have hs := stepEnvelope_mono T h₁
    omega
  have hsecond : ComputesInControlTimeOn (encProd input encMid) encOut t₃ s₃
      (fun p => gluePoly c d (encProd input encMid p).length) (fun p => pure (post p)) :=
    hpure.mono le_rfl le_rfl fun p =>
      gluePoly_mono (show c₃ ≤ c by omega) (show d₃ ≤ d by omega) le_rfl
  refine ((hfirst.bind_seqTime (gluePoly_mono_right c d) hsecond).mono ?_ ?_ fun _ =>
    le_rfl).congr fun a => ?_
  · omega
  · omega
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
    Function.comp_def]

end Cslib.Probability.ControlTime
