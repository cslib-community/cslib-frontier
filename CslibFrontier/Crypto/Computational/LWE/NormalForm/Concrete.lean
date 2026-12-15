/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.NormalForm
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete finite-control bounds and refutations for normal-form prime LWE

Original concrete-security infrastructure (`#4088`, not registered textbook theorem endpoints of
[Peikert2016]) building on `Cslib.Crypto.PrimeLWE`
(`CslibFrontier/Crypto/Computational/LWE/NormalForm.lean`),
`Cslib.Crypto.WithinDistinguisherControl` (`CslibFrontier/Crypto/Computational/Control.lean`), and
`Cslib.Probability.ControlTime` (`#5285`):

1. **Finite-control decision and search reductions (`normalControlProfile`,
   `normalDecisionReduction`, `normalSearchReduction`, `isPPT_normalDecisionReduction`,
   `isPPT_normalSearchReduction`, `decisionNormalForm_controlWithin`,
   `searchNormalForm_controlWithin`, `decisionNormalForm_of_controlWithin`,
   `searchNormalForm_of_controlWithin`):**
   lifts arbitrary `WithinDistinguisherControl` and `WithinPrimeSearchControl` adversaries to
   explicit `normalControlProfile` overheads via `ControlTime.exists_withinControlProfile_prepare`,
   `ControlTime.exists_keep_controlTime`, and `ComputesInControlTimeOn.bind_seqTime`, deriving
   factor-`4` finite-control transfers and recovering asymptotic decision and search security along
   every polynomially bounded step schedule.
2. **Concrete noiseless and small-modulus / parameter refutations (`normalZeroNoiseHeadDist`,
   `normalZeroSecretGuess`):**
   * Uniform strict-PPT noiseless normal-form distinguisher `normalZeroNoiseHeadDist` achieving
     advantage at least `1 - 1 / q κ ≥ 1 / 2` whenever `1 ≤ m κ`, refuting finite-control
     `WithinDistinguisherControl` bounds strictly below `1 - 1 / q κ` and asymptotic normal-form
     decision security under zero noise.
   * Uniform strict-PPT zero-secret solver `normalZeroSecretGuess` achieving search success
     probability `1` under zero noise and `1 / (q κ) ^ (n κ)` under uniform noise (hence `1` at
     `n = 0` for any noise and `1 / 2` at `q = 2, n = 1`), refuting finite-control
     `WithinPrimeSearchControl` and asymptotic zero-noise search security.

## References

* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016] (February 17, 2016 author PDF),
  Section 4.2.1 (printed p. 23), as background for normal-form prime-modulus LWE.
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

section FiniteControlTransfers

/-! ### Finite-control predicates, reductions, and lifted profiles -/

/-- A prime-modulus search LWE solver runs within finite-control profile `B` (`B.tapes`,
`B.states`, `B.profile`) on `encProd encUnary encBits (κ, word)`. -/
abbrev WithinPrimeSearchControl (_κ : ℕ) (B : ControlProfile)
    (adversary : ℕ → List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBits _κ B fun x => adversary x.1 x.2

/-- Lifted finite-control profile for normal-form reductions: prepares transformed samples with
overheads `(c₁, d₁)` and postprocesses the retained input and sub-adversary output with polynomial
glue `(c₂, d₂)`. -/
@[expose] def normalControlProfile (kGlue sGlue c₁ d₁ c₂ d₂ : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := seqTime (prepareSteps c₁ d₁ B.profile) (gluePoly c₂ d₂)

/-- Polynomial closure of `normalControlProfile`'s step schedule. -/
theorem polynomiallyBounded_normalControlProfile (kGlue sGlue c₁ d₁ c₂ d₂ : ℕ)
    {B : ControlProfile} (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B).profile :=
  polynomiallyBounded_seqTime (polynomiallyBounded_prepareSteps hB)
    (polynomiallyBounded_gluePoly c₂ d₂)

/-- Uniform normal-form decision reduction inferring `(n, m)` from the framed matrix input `word`.
-/
@[expose] def normalDecisionReduction (q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (adversary : Distinguisher) : Distinguisher :=
  fun κ word =>
    reduceNormalDecision (n := inferredDim word) (m := inferredSamples word) (q := q κ)
      (adversary κ) word

/-- Uniform normal-form search reduction inferring `(n, m)` from the framed matrix input `word`. -/
@[expose] def normalSearchReduction (q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (adversary : ℕ → List Bool → ProbComp (List Bool)) :
    ℕ → List Bool → ProbComp (List Bool) :=
  fun κ word =>
    reduceNormalSearch (n := inferredDim word) (m := inferredSamples word) (q := q κ)
      (adversary κ) word

/-- `normalDecisionReduction` is uniform strict PPT whenever `q` is computable in binary
polynomial time and `adversary` is uniform strict PPT. -/
theorem isPPT_normalDecisionReduction (q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat) {adversary : Distinguisher}
    (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (normalDecisionReduction q adversary) := by
  have _ := computableInPolyTime_inferredDim
  have _ := computableInPolyTime_inferredSamples
  have _ := hq
  exact isPPTOn_reduceNormalDecision (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) hadversary

/-- `normalSearchReduction` is uniform strict PPT whenever `q` is computable in binary polynomial
time and `adversary` is uniform strict PPT. -/
theorem isPPT_normalSearchReduction (q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    {adversary : ℕ → List Bool → ProbComp (List Bool)} (hadversary : IsPPT encBits adversary) :
    IsPPT encBits (normalSearchReduction q adversary) := by
  have _ := computableInPolyTime_inferredDim
  have _ := computableInPolyTime_inferredSamples
  have _ := hq
  exact isPPTOn_reduceNormalSearch (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) hadversary

/-- Generic finite-control lift across deterministic input preparation, retaining the original
input, and deterministic postprocessing. -/
private theorem exists_withinControlProfile_normalLift {α β γ : Type}
    {input : α ↪ List Bool} {midOut : β ↪ List Bool} {out : γ ↪ List Bool}
    {prep : α → α} {post : α × β → γ}
    (hprep : ComputableInPolyTime prep input input)
    (hpost : ComputableInPolyTime post (encProd input midOut) out) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (κ : ℕ) (B : ControlProfile) (program : α → ProbComp β),
        WithinControlProfile input midOut κ B program →
        WithinControlProfile input out κ (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)
          fun a => (fun b => post (a, b)) <$> program (prep a) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_withinControlProfile_prepare hprep
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.id' (encIn := input))
  obtain ⟨k₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_pure_controlTime hpost
  refine ⟨k₂ + k₁ + k₃ + 2, s₂ + s₁ + s₃ + compOverheadStates,
    c₁ + c₂, d₁ + d₂, c₃, d₃, by omega, by omega, hc₃, hd₃, fun κ B program hP => ?_⟩
  have hkeep := h2 (h1 κ B program hP)
  have hkeep' : ComputesInControlTimeOn input (encProd input midOut)
      (k₂ + (B.tapes + k₁)) (s₂ + (B.states + s₁))
      (fun a => prepareSteps (c₁ + c₂) (d₁ + d₂) B.profile (input a).length)
      (fun a => (fun b => (a, b)) <$> program (prep a)) := by
    refine hkeep.mono le_rfl le_rfl fun a => ?_
    dsimp only [prepareControlProfile, prepareSteps]
    have hg1 := gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂)
      (le_refl (input a).length)
    have hgsum : gluePoly c₁ d₁ (input a).length + gluePoly c₂ d₂ (input a).length ≤
        gluePoly (c₁ + c₂) (d₁ + d₂) (input a).length := by
      dsimp only [gluePoly]
      have hpow1 : ((input a).length + 1) ^ d₁ ≤ ((input a).length + 1) ^ (d₁ + d₂) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d₁ d₂)
      have hpow2 : ((input a).length + 1) ^ d₂ ≤ ((input a).length + 1) ^ (d₁ + d₂) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left d₂ d₁)
      calc
        c₁ * ((input a).length + 1) ^ d₁ + c₂ * ((input a).length + 1) ^ d₂ ≤
            c₁ * ((input a).length + 1) ^ (d₁ + d₂) + c₂ * ((input a).length + 1) ^ (d₁ + d₂) :=
          Nat.add_le_add (Nat.mul_le_mul_left c₁ hpow1) (Nat.mul_le_mul_left c₂ hpow2)
        _ = (c₁ + c₂) * ((input a).length + 1) ^ (d₁ + d₂) := (Nat.add_mul _ _ _).symm
    have hstep := stepEnvelope_mono B.profile hg1
    omega
  have hcomb := hkeep'.bind_seqTime (gluePoly_mono_right c₃ d₃) h3
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun a => ?_
  · dsimp only [normalControlProfile]; omega
  · dsimp only [normalControlProfile]; omega
  · simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
      Function.comp_def]
    exact PMF.bind_pure_comp (fun b => post (a, b)) (program (prep a)).eval

private theorem computableInPolyTime_normalPrepareArgs {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime (fun x : ℕ × List Bool => inferredDim x.2)
        (encProd encUnary encBits) encUnary ∧
      ComputableInPolyTime (fun x : ℕ × List Bool => q x.1)
        (encProd encUnary encBits) encNat ∧
      ComputableInPolyTime
        (fun x : ℕ × List Bool =>
          prepareNormalWord (inferredDim x.2) (inferredSamples x.2) (q x.1) x.2)
        (encProd encUnary encBits) (encProd encBool encBits) := by
  have hdim : ComputableInPolyTime (fun x : ℕ × List Bool => inferredDim x.2)
      (encProd encUnary encBits) encUnary := by
    have _ := computableInPolyTime_inferredDim
    realize_ppt
  have hsamp : ComputableInPolyTime (fun x : ℕ × List Bool => inferredSamples x.2)
      (encProd encUnary encBits) encUnary := by
    have _ := computableInPolyTime_inferredSamples
    realize_ppt
  have hq' : ComputableInPolyTime (fun x : ℕ × List Bool => q x.1)
      (encProd encUnary encBits) encNat := by
    have _ := hq
    realize_ppt
  exact ⟨hdim, hq', computableInPolyTime_prepareNormalWord hdim hsamp hq' (by realize_ppt)⟩

/-- Explicit finite-control lift for `normalDecisionReduction`: fixed overheads
`(kGlue, sGlue, c₁, d₁, c₂, d₂)` independent of `adversary`, `κ`, and `B` map every
`WithinDistinguisherControl` distinguisher into `normalControlProfile`. -/
theorem exists_withinDistinguisherControl_normalDecisionReduction (q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (hq : ComputableInPolyTime q encUnary encNat) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (κ : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl κ B adversary →
        WithinDistinguisherControl κ (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)
          (normalDecisionReduction q adversary) := by
  let encIn := encProd encUnary encBits
  obtain ⟨_, _, hprepWord⟩ := computableInPolyTime_normalPrepareArgs hq
  let prep : ℕ × List Bool → ℕ × List Bool := fun x =>
    (x.1, (prepareNormalWord (inferredDim x.2) (inferredSamples x.2) (q x.1) x.2).2)
  let post : (ℕ × List Bool) × Bool → Bool := fun p =>
    (prepareNormalWord (inferredDim p.1.2) (inferredSamples p.1.2) (q p.1.1) p.1.2).1 && p.2
  have hprep : ComputableInPolyTime prep encIn encIn := by
    have _ := hprepWord
    realize_ppt [prep]
  have hpost : ComputableInPolyTime post (encProd encIn encBool) encBool := by
    have _ := hprepWord
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hlift⟩ :=
    exists_withinControlProfile_normalLift hprep hpost
  refine ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun κ B adversary hA => ?_⟩
  refine (hlift κ B (fun x => adversary x.1 x.2) hA).congr fun ⟨k, word⟩ => ?_
  dsimp only [normalDecisionReduction, prep, post]
  rw [reduceNormalDecision_eq_prepare]
  by_cases hflag : (prepareNormalWord (inferredDim word) (inferredSamples word) (q k) word).1 = true
  · simp [hflag]
  · have hfalse :
        (prepareNormalWord (inferredDim word) (inferredSamples word) (q k) word).1 = false :=
      Bool.eq_false_iff.mpr hflag
    simp only [hfalse, Bool.false_and, ProbComp.eval_map]
    exact PMF.map_const _ false

/-- Explicit finite-control lift for `normalSearchReduction`: fixed overheads
`(kGlue, sGlue, c₁, d₁, c₂, d₂)` independent of `adversary`, `κ`, and `B` map every
`WithinPrimeSearchControl` solver into `normalControlProfile`. -/
theorem exists_withinPrimeSearchControl_normalSearchReduction (q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (hq : ComputableInPolyTime q encUnary encNat) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (κ : ℕ) (B : ControlProfile) (adversary : ℕ → List Bool → ProbComp (List Bool)),
        WithinPrimeSearchControl κ B adversary →
        WithinPrimeSearchControl κ (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)
          (normalSearchReduction q adversary) := by
  let encIn := encProd encUnary encBits
  obtain ⟨hdim, hq', hprepWord⟩ := computableInPolyTime_normalPrepareArgs hq
  have hrecWord : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        recoverNormalSearchWord (inferredDim p.1.2) (q p.1.1) p.1.2 p.2)
      (encProd encIn encBits) encBits :=
    computableInPolyTime_recoverNormalSearchWord
      (hdim.comp (ComputableInPolyTime.fst encIn encBits))
      (hq'.comp (ComputableInPolyTime.fst encIn encBits))
      ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst encIn encBits))
      (ComputableInPolyTime.snd encIn encBits)
  let prep : ℕ × List Bool → ℕ × List Bool := fun x =>
    (x.1, (prepareNormalWord (inferredDim x.2) (inferredSamples x.2) (q x.1) x.2).2)
  let post : (ℕ × List Bool) × List Bool → List Bool := fun p =>
    if (prepareNormalWord (inferredDim p.1.2) (inferredSamples p.1.2) (q p.1.1) p.1.2).1 then
      recoverNormalSearchWord (inferredDim p.1.2) (q p.1.1) p.1.2 p.2
    else []
  have hprep : ComputableInPolyTime prep encIn encIn := by
    have _ := hprepWord
    realize_ppt [prep]
  have hpost : ComputableInPolyTime post (encProd encIn encBits) encBits := by
    have _ := hprepWord
    have _ := hrecWord
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hlift⟩ :=
    exists_withinControlProfile_normalLift hprep hpost
  refine ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun κ B adversary hA => ?_⟩
  refine (hlift κ B (fun x => adversary x.1 x.2) hA).congr fun ⟨k, word⟩ => ?_
  dsimp only [normalSearchReduction, prep, post]
  rw [reduceNormalSearch_eq_prepare]
  by_cases hflag : (prepareNormalWord (inferredDim word) (inferredSamples word) (q k) word).1 = true
  · simp [hflag]
  · simp only [ite_eq_right hflag, ProbComp.eval_map, ProbComp.eval_pure]
    exact PMF.map_const _ []

/-! ### Single-parameter bounds, finite-control transfers, and asymptotic recovery -/

/-- Pointwise factor-`4` concrete advantage bound for `normalDecisionReduction` at parameter `κ`.
-/
theorem advantage_errorSecret_le_four_mul_normalDecisionReduction (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (adversary : Distinguisher) (κ : ℕ) :
    Game.advantage
        (distinguishingGame (realEnsembleErrorSecret n m q noise κ) (adversary κ))
        (distinguishingGame (uniformEnsemble n m q κ) (adversary κ)) ≤
      4 * Game.advantage
        (distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ)
          (normalDecisionReduction q adversary κ))
        (distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ)
          (normalDecisionReduction q adversary κ)) := by
  have hcongr (D : PMF (Matrix (Fin (n κ + m κ)) (Fin (n κ + 1)) (ZMod (q κ)))) :
      distinguishingGame (D.map (encMatrix (n κ + m κ) (n κ + 1) (q κ)))
          (normalDecisionReduction q adversary κ) =
        distinguishingGame (D.map (encMatrix (n κ + m κ) (n κ + 1) (q κ)))
          (reduceNormalDecision (n := n κ) (m := m κ) (q := q κ) (adversary κ)) := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def, normalDecisionReduction, inferredDim_encMatrix, inferredSamples_encMatrix]
  have hRred :
      distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ)
          (normalDecisionReduction q adversary κ) =
        distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ)
          (reduceNormalDecision (n := n κ) (m := m κ) (q := q κ) (adversary κ)) :=
    hcongr _
  have hUred :
      distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ)
          (normalDecisionReduction q adversary κ) =
        distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ)
          (reduceNormalDecision (n := n κ) (m := m κ) (q := q κ) (adversary κ)) :=
    hcongr _
  rw [hRred, hUred]
  exact advantage_errorSecret_le_four_mul_reduceNormalDecision (n κ) (m κ) (q κ) (noise κ)
    (adversary κ)

/-- Pointwise factor-`4` concrete search bound for `normalSearchReduction` at parameter `κ`. -/
theorem succProbability_searchGameErrorSecret_le_four_mul_normalSearchReduction (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (adversary : ℕ → List Bool → ProbComp (List Bool)) (κ : ℕ) :
    Game.succProbability (searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (adversary κ)) ≤
      4 * Game.succProbability
        (searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (normalSearchReduction q adversary κ)) := by
  have hcongr :
      searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (normalSearchReduction q adversary κ) =
        searchGame (n κ) (n κ + m κ) (q κ) (noise κ)
          (reduceNormalSearch (n := n κ) (m := m κ) (q := q κ) (adversary κ)) := by
    simp only [searchGame, normalSearchReduction, inferredDim_encMatrix, inferredSamples_encMatrix]
  rw [hcongr]
  exact succProbability_searchGameErrorSecret_le_four_mul_reduceNormalSearch (n κ) (m κ) (q κ)
    (noise κ) (adversary κ)

/-- **Concrete finite-control normal-form decision transfer:** whenever `q` is computable in binary
polynomial time, any finite-control uniform-secret decision bound `(WithinDistinguisherControl, ε)`
on `n κ + m κ` samples yields fixed overheads `(kGlue, sGlue, c₁, d₁, c₂, d₂)` and a concrete
`Game.IndistinguishableWithin` bound `4 * ε κ (normalControlProfile ... B)` for error-secret
normal form on `m κ` samples. -/
theorem decisionNormalForm_controlWithin (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (hq : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdec : Game.IndistinguishableWithin
      (fun (D : Distinguisher) κ =>
        distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ) (D κ))
      (fun (D : Distinguisher) κ =>
        distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ) (D κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.IndistinguishableWithin
        (fun (D : Distinguisher) κ =>
          distinguishingGame (realEnsembleErrorSecret n m q noise κ) (D κ))
        (fun (D : Distinguisher) κ =>
          distinguishingGame (uniformEnsemble n m q κ) (D κ))
        WithinDistinguisherControl
        (fun κ B => 4 * ε κ (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinDistinguisherControl_normalDecisionReduction q hq
  refine ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, ?_⟩
  simpa only [add_zero] using
    Game.IndistinguishableWithin.of_reduction hdec (normalDecisionReduction q)
      (fun _ B => normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)
      (fun _ _ => 4) (fun _ _ => 0) hmap fun κ _ adversary _ => by
        simpa only [add_zero] using
          advantage_errorSecret_le_four_mul_normalDecisionReduction n m q noise adversary κ

/-- Concrete-to-asymptotic recovery of error-secret decision-LWE indistinguishability from
finite-control `WithinDistinguisherControl` uniform-secret bounds that are negligible along every
polynomially bounded step profile. -/
theorem decisionNormalForm_of_controlWithin (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (hq : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdec : Game.IndistinguishableWithin
      (fun (D : Distinguisher) κ =>
        distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ) (D κ))
      (fun (D : Distinguisher) κ =>
        distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ) (D κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable (realEnsembleErrorSecret n m q noise)
      (uniformEnsemble n m q) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, -, -, -, -, hconc⟩ :=
    decisionNormalForm_controlWithin n m q noise hq hdec
  exact indistinguishable_of_controlWithin hconc fun B hB =>
    (hneg _ (polynomiallyBounded_normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ hB)).const_mul 4

/-- **Concrete finite-control normal-form search transfer:** whenever `q` is computable in binary
polynomial time, any finite-control uniform-secret search bound `(WithinPrimeSearchControl, ε)`
on `n κ + m κ` samples yields fixed overheads `(kGlue, sGlue, c₁, d₁, c₂, d₂)` and a concrete
`Game.SuccWithin` bound `4 * ε κ (normalControlProfile ... B)` for `searchGameErrorSecret` on
`m κ` samples. -/
theorem searchNormalForm_controlWithin (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (hq : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsearch : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (A κ))
      WithinPrimeSearchControl ε) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
          searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (A κ))
        WithinPrimeSearchControl
        (fun κ B => 4 * ε κ (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinPrimeSearchControl_normalSearchReduction q hq
  refine ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, ?_⟩
  simpa only [add_zero] using
    Game.SuccWithin.of_reduction hsearch (normalSearchReduction q)
      (fun _ B => normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)
      (fun _ _ => 4) (fun _ _ => 0) hmap fun κ _ adversary _ => by
        simpa only [add_zero] using
          succProbability_searchGameErrorSecret_le_four_mul_normalSearchReduction n m q noise
            adversary κ

/-- Concrete-to-asymptotic recovery of error-secret search-LWE security from finite-control
`WithinPrimeSearchControl` uniform-secret bounds that are negligible along every polynomially
bounded step profile. -/
theorem searchNormalForm_of_controlWithin (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (hq : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsearch : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (A κ))
      WithinPrimeSearchControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
      IsPPT encBits adversary →
        Negligible fun κ =>
          Game.succProbability
            (searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (adversary κ)) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, -, -, -, -, hconc⟩ :=
    searchNormalForm_controlWithin n m q noise hq hsearch
  intro adversary hadversary
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadversary
  exact negligible_of_le
    ((hneg _ (polynomiallyBounded_normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ hB)).const_mul 4)
    fun κ => hconc κ B adversary (hw κ)

end FiniteControlTransfers

section Refutations

/-! ### Concrete zero-noise, small-modulus, and guessing refutations -/

/-- Explicit uniform strict-PPT distinguisher for noiseless error-secret LWE: checks whether
row `0`, entry `0` of the decoded residue matrix equals `0` modulo `q κ`. -/
@[expose] def normalZeroNoiseHeadDist (q : ℕ → ℕ) : Distinguisher :=
  fun κ word => pure (decide (((decodeZModRows (q κ) word).getD 0 []).getD 0 0 = 0))

/-- `normalZeroNoiseHeadDist q` is uniform strict PPT (`IsPPT encBool`) whenever `q` is
computable in binary polynomial time. -/
@[program_certificate]
theorem isPPT_normalZeroNoiseHeadDist {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encNat) :
    IsPPT encBool (normalZeroNoiseHeadDist q) := by
  have hdec := computableInPolyTime_decodeZModRows
    (hq.comp (ComputableInPolyTime.fst encUnary encBits))
    (ComputableInPolyTime.snd encUnary encBits)
  realize_ppt [normalZeroNoiseHeadDist]

private theorem normalZeroNoiseHeadDist_encMatrix {m k q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (M : Matrix (Fin m) (Fin k) (ZMod q)) (hk : 0 < k) :
    normalZeroNoiseHeadDist (fun _ => q) 0 (encMatrix m k q M) =
      pure (decide (M ⟨0, hm⟩ ⟨0, hk⟩ = 0)) := by
  dsimp only [normalZeroNoiseHeadDist]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  set v := ((decodeZModRows q (encMatrix m k q M)).getD 0 []).getD 0 0
  have hv_lt : v < q := by
    dsimp only [v, decodeZModRows]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hrow : (frames (encMatrix m k q M))[0]? with
    | none => simp [hq]
    | some r =>
      simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      cases hcol : (frames r)[0]? with
      | none => exact hq
      | some w =>
        simp only [Option.map_some, Option.getD_some]
        have hnonneg : 0 ≤ decodeIntBin w % (q : ℤ) := Int.emod_nonneg _ (by omega)
        have hlt : decodeIntBin w % (q : ℤ) < q := Int.emod_lt_of_pos _ (by omega)
        omega
  have hcast : (v : ZMod q) = M ⟨0, hm⟩ ⟨0, hk⟩ := by
    have h := decodeZModRows_getD_cast hq (encMatrix m k q M) ⟨0, hm⟩ ⟨0, hk⟩
    rwa [decodeMatrix_encMatrix] at h
  constructor
  · intro hv0
    rw [← hcast, hv0, Nat.cast_zero]
  · intro hM0
    have hdvd : q ∣ v := (ZMod.natCast_eq_zero_iff v q).mp (hcast.trans hM0)
    exact Nat.eq_zero_of_dvd_of_lt hdvd hv_lt

private theorem realGame_normalZeroNoiseHeadDist_eq_one {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))] {κ : ℕ} (hm : 0 < m κ) :
    Game.succProbability
      (distinguishingGame (realEnsembleErrorSecret n m q (fun _ => PMF.pure 0) κ)
        (normalZeroNoiseHeadDist q κ)) = 1 := by
  have hqp : 0 < q κ := (Fact.out : Nat.Prime (q κ)).pos
  have hhead :
      ∀ s : Fin (n κ) → ZMod (q κ),
        ∀ A : Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)),
        ∀ e : Fin (m κ) → ZMod (q κ),
          (s = 0) → (e = 0) →
          (LWE.publicMatrix A s e) ⟨0, hm⟩ ⟨0, Nat.succ_pos (n κ)⟩ = 0 := by
    intro s A e hs he
    subst hs he
    simp [LWE.publicMatrix]
  have hev :
      distinguishingGame (realEnsembleErrorSecret n m q (fun _ => PMF.pure 0) κ)
          (normalZeroNoiseHeadDist q κ) = PMF.pure true := by
    rw [distinguishingGame_eq_bind, realEnsembleErrorSecret, PMF.monad_bind_eq_bind, PMF.bind_map]
    dsimp only [publicMatrixLawErrorSecret, Function.comp_def]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun s hs => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun A _ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun e he => ?_
    have hs0 : s = 0 := by
      ext i
      rw [PMF.mem_support_pi_iff] at hs
      simpa [PMF.mem_support_pure_iff] using hs i
    have he0 : e = 0 := by
      ext i
      rw [PMF.mem_support_pi_iff] at he
      simpa [PMF.mem_support_pure_iff] using he i
    have hM := normalZeroNoiseHeadDist_encMatrix hm hqp (LWE.publicMatrix A s e) (Nat.succ_pos _)
    dsimp only [normalZeroNoiseHeadDist] at hM ⊢
    rw [hM, hhead s A e hs0 he0]
    simp
  rw [Game.succProbability, hev, PMF.pure_apply]
  simp

private theorem uniformGame_normalZeroNoiseHeadDist_eq_inv {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))] {κ : ℕ} (hm : 0 < m κ) :
    Game.succProbability
      (distinguishingGame (uniformEnsemble n m q κ) (normalZeroNoiseHeadDist q κ)) =
      1 / (q κ : ℝ≥0) := by
  have hqp : 0 < q κ := (Fact.out : Nat.Prime (q κ)).pos
  let i₀ : Fin (m κ) := ⟨0, hm⟩
  let p₀ : Fin (m κ) × Fin (n κ + 1) := (i₀, 0)
  let E : ZMod (q κ) × ({p : Fin (m κ) × Fin (n κ + 1) // p ≠ p₀} → ZMod (q κ)) ≃
      Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (q κ)) :=
    { toFun := fun x i j => if h : (i, j) = p₀ then x.1 else x.2 ⟨(i, j), h⟩
      invFun := fun M => (M i₀ 0, fun p => M p.val.fst p.val.snd)
      left_inv := fun ⟨a, f⟩ => by
        ext
        · simp [p₀]
        · rename_i p
          simp [p.property]
      right_inv := fun M => by
        ext i j
        by_cases h : (i, j) = p₀
        · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
          dsimp only
          split_ifs
          rfl
        · simp [h] }
  have hpmf :
      distinguishingGame (uniformEnsemble n m q κ) (normalZeroNoiseHeadDist q κ) =
        (PMF.uniformOfFintype (ZMod (q κ))).map (fun a => decide (a = 0)) := by
    rw [distinguishingGame_eq_bind, uniformEnsemble]
    simp only [pmf_norm, Function.comp_def]
    trans ((PMF.uniformOfFintype
        (ZMod (q κ) × ({p : Fin (m κ) × Fin (n κ + 1) // p ≠ p₀} → ZMod (q κ)))).bind
      fun x => PMF.pure (decide (x.1 = 0)))
    · relabel_uniform E with x
      have hM := normalZeroNoiseHeadDist_encMatrix hm hqp (E x) (Nat.succ_pos _)
      have hE0 : E x ⟨0, hm⟩ ⟨0, Nat.succ_pos _⟩ = x.1 := by
        dsimp only [E, Equiv.coe_fn_mk]
        split_ifs with h
        · rfl
        · exact absurd (Prod.ext rfl rfl) h
      dsimp only [normalZeroNoiseHeadDist] at hM ⊢
      rw [hM, hE0, ProbComp.eval_pure]
    · rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm, Function.comp_def]
      rw [show (fun a : ZMod (q κ) =>
            (PMF.uniformOfFintype
              ({p : Fin (m κ) × Fin (n κ + 1) // p ≠ p₀} → ZMod (q κ))).bind
              (fun _ => PMF.pure (decide (a = 0)))) =
          fun a => PMF.pure (decide (a = 0)) from funext fun _ => PMF.bind_const _ _]
      exact PMF.bind_pure_comp (fun a => decide (a = 0)) (PMF.uniformOfFintype (ZMod (q κ)))
  have hev :
      distinguishingGame (uniformEnsemble n m q κ) (normalZeroNoiseHeadDist q κ) true =
        ((1 / (q κ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [hpmf, PMF.map_apply, tsum_eq_single 0]
    · simp only [decide_true, ↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card, one_div]
      rw [ENNReal.coe_inv (by exact_mod_cast hqp.ne')]
      rfl
    · intro a ha0
      simp [ha0]
  rw [Game.succProbability, hev, ENNReal.toNNReal_coe]

/-- Exact `1 - 1 / q κ` distinguishing advantage lower bound for `normalZeroNoiseHeadDist` against
noiseless normal-form LWE whenever `0 < m κ` (`1 - 1 / q κ ≥ 1 / 2` for every prime `q κ`). -/
theorem one_sub_inv_le_advantage_normalZeroNoiseHeadDist (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] {κ : ℕ} (hm : 0 < m κ) :
    (1 : ℝ≥0) - 1 / (q κ : ℝ≥0) ≤
      Game.advantage
        (distinguishingGame (realEnsembleErrorSecret n m q (fun _ => PMF.pure 0) κ)
          (normalZeroNoiseHeadDist q κ))
        (distinguishingGame (uniformEnsemble n m q κ) (normalZeroNoiseHeadDist q κ)) := by
  have hreal := realGame_normalZeroNoiseHeadDist_eq_one (n := n) (m := m) (q := q) hm
  have hunif := uniformGame_normalZeroNoiseHeadDist_eq_inv (n := n) (m := m) (q := q) hm
  have hqp : (0 : ℝ) < (q κ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime (q κ)).pos
  have hqge : (1 : ℝ) ≤ (q κ : ℝ) := by
    exact_mod_cast (Fact.out : Nat.Prime (q κ)).one_lt.le
  refine tsub_le_iff_right.mpr ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_add, Game.coe_advantage, hreal, hunif,
    NNReal.coe_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
  have hinv_le : (1 : ℝ) / (q κ : ℝ) ≤ 1 := div_le_one_of_le₀ hqge hqp.le
  exact le_trans (by linarith) (add_le_add (le_abs_self _) le_rfl)

/-- Finite-control noiseless normal-form decision refutation: whenever `q` is computable in binary
polynomial time, a single polynomially bounded `ControlProfile` `B` refutes
`Game.IndistinguishableWithin _ _ WithinDistinguisherControl ε` at every `(κ, m κ)` with
`0 < m κ` and `ε κ B < 1 - 1 / (q κ : ℝ≥0)`. -/
theorem exists_controlProfile_not_normalDecision_indistinguishableWithin_zeroNoise
    (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))] (hq : ComputableInPolyTime q encUnary encNat) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), 0 < m κ → ε κ B < 1 - 1 / (q κ : ℝ≥0) →
        ¬ Game.IndistinguishableWithin
          (fun (D : Distinguisher) k =>
            distinguishingGame (realEnsembleErrorSecret n m q (fun _ => PMF.pure 0) k) (D k))
          (fun (D : Distinguisher) k =>
            distinguishingGame (uniformEnsemble n m q k) (D k))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_normalZeroNoiseHeadDist hq)
  exact ⟨B, hBpoly, fun κ hm hlt =>
    Game.IndistinguishableWithin.not_of_lt κ B (normalZeroNoiseHeadDist q) (hB κ)
      (lt_of_lt_of_le hlt (one_sub_inv_le_advantage_normalZeroNoiseHeadDist n m q hm))⟩

/-- Unconditional asymptotic refutation of noiseless normal-form decision LWE whenever `q` is
computable in binary polynomial time and at least one sample is present (`0 < m κ`). -/
theorem not_computationallyIndistinguishable_normalDecision_zeroNoise (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ∀ κ, 0 < m κ) :
    ¬ ComputationallyIndistinguishable
      (realEnsembleErrorSecret n m q (fun _ => PMF.pure 0))
      (uniformEnsemble n m q) := by
  intro hci
  refine not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_le (hci (normalZeroNoiseHeadDist q) (isPPT_normalZeroNoiseHeadDist hq))
      fun κ => ?_)
  have h2 : (2 : ℝ) ≤ (q κ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime (q κ)).two_le
  have hinv_le_nn : (1 : ℝ≥0) / (q κ : ℝ≥0) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (Fact.out : Nat.Prime (q κ)).one_lt.le) (Nat.cast_nonneg _)
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) ≤ ((1 : ℝ≥0) - 1 / (q κ : ℝ≥0) : ℝ≥0) := by
    have hinv : (1 : ℝ) / (q κ : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2
    rw [NNReal.coe_sub hinv_le_nn]
    cast_linarith
  exact (show (1 / 2 : ℝ≥0) ≤ 1 - 1 / (q κ : ℝ≥0) from hhalf).trans
    (one_sub_inv_le_advantage_normalZeroNoiseHeadDist n m q (hm κ))

/-- Explicit uniform strict-PPT zero-secret solver returning `encList encIntBin (replicate (n κ) 0)`
(`= encZModVec (n κ) (q κ) 0`). -/
@[expose] def normalZeroSecretGuess (n : ℕ → ℕ) : ℕ → List Bool → ProbComp (List Bool) :=
  fun κ _ => pure (encList encIntBin (List.replicate (n κ) (0 : ℤ)))

private theorem normalZeroSecretGuess_eq_encZModVec (n q : ℕ) :
    encList encIntBin (List.replicate n (0 : ℤ)) = encZModVec n q 0 := by
  dsimp only [encZModVec, Function.Embedding.coeFn_mk]
  rw [encList_eq_encList_bits_map (enc := encIntBin),
    encList_eq_encList_bits_map (enc := encZMod q), List.map_replicate, List.map_ofFn]
  congr 1
  rw [Function.comp_def, ← List.ofFn_const (α := List Bool) n (encIntBin 0)]
  congr 1
  funext i
  simp [encZMod, ZMod.cast_zero]

/-- `normalZeroSecretGuess n` is uniform strict PPT (`IsPPT encBits`) whenever `n` is computable
in unary polynomial time. -/
@[program_certificate]
theorem isPPT_normalZeroSecretGuess {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary) :
    IsPPT encBits (normalZeroSecretGuess n) := by
  have _ := hn.comp (ComputableInPolyTime.fst encUnary encBits)
  realize_ppt [normalZeroSecretGuess]

/-- Under zero noise `PMF.pure 0`, `normalZeroSecretGuess n` wins `searchGameErrorSecret` with
exact probability `1` for every `(n, m, q)`. -/
theorem succProbability_searchGameErrorSecret_zeroNoise_zeroGuess_eq_one (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (κ : ℕ) :
    Game.succProbability
      (searchGameErrorSecret (n κ) (m κ) (q κ) (PMF.pure 0) (normalZeroSecretGuess n κ)) = 1 := by
  have hgame :
      searchGameErrorSecret (n κ) (m κ) (q κ) (PMF.pure 0) (normalZeroSecretGuess n κ) =
        PMF.pure true := by
    simp only [searchGameErrorSecret, normalZeroSecretGuess,
      normalZeroSecretGuess_eq_encZModVec (n κ) (q κ),
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun s hs =>
      PMF.bind_eq_pure_of_forall_mem_support fun A _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun e _ => ?_
    have hs0 : s = 0 := by
      ext i
      rw [PMF.mem_support_pi_iff] at hs
      simpa [PMF.mem_support_pure_iff] using hs i
    simp [hs0]
  rw [Game.succProbability, hgame, PMF.pure_apply]
  simp

/-- Under uniform noise `PMF.uniformOfFintype (ZMod (q κ))`, `normalZeroSecretGuess n` wins
`searchGameErrorSecret` with exact probability `1 / (q κ : ℝ≥0) ^ (n κ)` (giving `1` at `n κ = 0`
and `1 / 2` at `q κ = 2, n κ = 1`). -/
theorem succProbability_searchGameErrorSecret_uniformNoise_zeroGuess_eq (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (κ : ℕ) :
    Game.succProbability
      (searchGameErrorSecret (n κ) (m κ) (q κ) (PMF.uniformOfFintype (ZMod (q κ)))
        (normalZeroSecretGuess n κ)) =
      1 / (q κ : ℝ≥0) ^ (n κ) := by
  have hqp : 0 < q κ := (Fact.out : Nat.Prime (q κ)).pos
  have hev :
      searchGameErrorSecret (n κ) (m κ) (q κ) (PMF.uniformOfFintype (ZMod (q κ)))
          (normalZeroSecretGuess n κ) true =
        ((1 / (q κ : ℝ≥0) ^ (n κ) : ℝ≥0) : ℝ≥0∞) := by
    simp only [searchGameErrorSecret, normalZeroSecretGuess,
      normalZeroSecretGuess_eq_encZModVec (n κ) (q κ),
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.bind_const, PMF.pi_uniformOfFintype, PMF.bind_apply, PMF.pure_apply,
      PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [tsum_eq_single (0 : Fin (n κ) → ZMod (q κ))]
    · simp only [decide_true, ↓reduceIte, mul_one, one_div]
      rw [ENNReal.coe_inv (pow_ne_zero _ (by exact_mod_cast hqp.ne'))]
      push_cast
      rfl
    · intro s hs0
      simp [(encZModVec (n κ) (q κ)).injective.eq_iff, hs0.symm]
  rw [Game.succProbability, hev, ENNReal.toNNReal_coe]

/-- Finite-control noiseless normal-form search refutation: whenever `n` is computable in unary
polynomial time, a single polynomially bounded `ControlProfile` `B` refutes
`Game.SuccWithin _ WithinPrimeSearchControl ε` at every `κ` with `ε κ B < 1`. -/
theorem exists_controlProfile_not_normalSearch_succWithin_zeroNoise
    (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))] (hn : ComputableInPolyTime n encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), ε κ B < 1 →
        ¬ Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) k =>
            searchGameErrorSecret (n k) (m k) (q k) (PMF.pure 0) (A k))
          WithinPrimeSearchControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn (isPPT_normalZeroSecretGuess hn)
  exact ⟨B, hBpoly, fun κ hlt =>
    Game.SuccWithin.not_of_lt κ B (normalZeroSecretGuess n) (hB κ)
      (by
        simpa only [succProbability_searchGameErrorSecret_zeroNoise_zeroGuess_eq_one] using hlt)⟩

/-- Unconditional asymptotic refutation of zero-noise error-secret search LWE whenever `n` is
computable in unary polynomial time. -/
theorem not_searchNormalForm_zeroNoise (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary) :
    ¬ ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
        IsPPT encBits adversary →
          Negligible fun κ =>
            Game.succProbability
              (searchGameErrorSecret (n κ) (m κ) (q κ) (PMF.pure 0) (adversary κ)) := by
  intro hsec
  refine not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero ?_
  simpa only [succProbability_searchGameErrorSecret_zeroNoise_zeroGuess_eq_one] using
    hsec (normalZeroSecretGuess n) (isPPT_normalZeroSecretGuess hn)

/-- Finite-control uniform-noise / small-modulus normal-form search refutation: a single
polynomially bounded `ControlProfile` `B` refutes any bound `ε κ B < 1 / (q κ : ℝ≥0) ^ (n κ)`
(capturing small modulus/dimension instances such as `q = 2, n = 1` below `1 / 2` and `n = 0`
below `1`). -/
theorem exists_controlProfile_not_normalSearch_succWithin_uniformNoise_lt
    (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))] (hn : ComputableInPolyTime n encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), ε κ B < 1 / (q κ : ℝ≥0) ^ (n κ) →
        ¬ Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) k =>
            searchGameErrorSecret (n k) (m k) (q k) (PMF.uniformOfFintype (ZMod (q k))) (A k))
          WithinPrimeSearchControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn (isPPT_normalZeroSecretGuess hn)
  exact ⟨B, hBpoly, fun κ hlt =>
    Game.SuccWithin.not_of_lt κ B (normalZeroSecretGuess n) (hB κ)
      (by
        simpa only [succProbability_searchGameErrorSecret_uniformNoise_zeroGuess_eq] using hlt)⟩

end Refutations

end Cslib.Crypto.PrimeLWE
