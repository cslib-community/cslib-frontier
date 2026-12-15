/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Commitment.BDLOP
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Concrete
public import CslibFrontier.Crypto.Game.Concrete

import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.LWE.Module.ControlUpTo
import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith

/-!
# Concrete Finite-Control Security, Regime Criteria, and Parameter Breaks for BDLOP

Provides finite-control concrete reductions, asymptotic recovery, explicit `< 1` regime criteria,
and concrete parameter-degeneration breaks for the systematic BDLOP commitment scheme of
`CslibFrontier/Crypto/Computational/Commitment/BDLOP.lean`:

* **Finite-control Hermite Module-SIS and BDLOP binding (`WithinHermiteModuleSISControl`,
  `WithinBDLOPBindingControl`, `bdlopBindingControlWithin_of_hermiteSIS`,
  `bdlopBinding_of_controlWithin`, `bdlopBinding_lt_one_of_bounds`)**: tracks fixed adversary-
  and `κ`-independent `ControlProfile` overheads for `bdlopBindingToHermiteSIS`, transfers
  `HermiteModuleSIS` bounds into `Game.SuccWithin` for `bdlopBindingExperiment`, recovers
  asymptotic PPT binding security, and states explicit `< 1` regime criteria.
* **Finite-control BDLOP hiding (`bdlop_hiding_ensemble_advantage_le_moduleLWE`,
  `bdlopHidingControlWithin_uniform_of_moduleLWE`, `bdlopHidingControlWithin_of_moduleLWE`,
  `bdlop_hiding_indistinguishable_uniform_of_controlWithin`,
  `bdlop_hiding_indistinguishable_of_controlWithin`, `bdlopHiding_lt_one_of_bounds`)**: lifts
  `BDLOP.bdlopHidingWordProc` to uniform `samplePrepareControlProfile` overheads, transfers
  `WithinModuleLWEControl` concrete bounds to `WithinDistinguisherControl` hiding for both single
  commitments and message pairs, and recovers asymptotic hiding.
* **Sharpness and parameter-degeneration breaks**:
  - `bdlopSystematicKeyBindingAdversary`: uniform strict-PPT binding breaker winning
    `bdlopBindingExperiment` with probability `1` whenever `0 < l κ`, `0 < d κ`, `2 ≤ q κ`,
    `1 ≤ β_f κ`, `1 ≤ β_r κ`, and `(0 < n_b κ → q κ / 2 ≤ β_r κ)` (covering both `n_b = 0` and
    insufficient modulus `q / 2 ≤ β_r`).
  - `hermiteBasisSolver`: uniform strict-PPT `q · e₀` solver breaking `HermiteModuleSIS M` when
    `0 < M.d κ + M.k κ` and `M.q κ ≤ M.β κ`.
  - `bdlopT2ZeroDistinguisher`: uniform strict-PPT distinguisher breaking BDLOP hiding with
    advantage `1 - (q κ : ℝ≥0)⁻¹` (and `1` between `0` and `m₁ 0 0 ≠ 0`) when `r₂ = 0` and
    either `r₃ = 0` or `k_s = 0` (regardless of `r₁`).
  - `bdlopParityAtOneDistinguisher`: uniform strict-PPT even-modulus parity-at-`1` distinguisher
    achieving exact advantage `1 / 4` when `k_s = 1`, `2 ∣ q`, and `r₂ = 0`, even with uniform
    `r₁` and uniform `r₃`.

## Scope

* Systematic BDLOP keys (`bdlopSystematicKey`, `bdlopSystematicKeyLaw`), matching `BDLOP.Binding`
  and `BDLOP.Hiding`.
* Computational hiding uses the modular-sampled word bridge `BDLOP.bdlopHidingWordProc` on
  `bdlopHidingEnsemble` and `bdlopUniformEnsemble`, carrying the `2 * (n_b * l * d) / 2 ^ κ`
  sampling slack (`4 * (n_b * l * d) / 2 ^ κ` for message pairs).

## Main definitions

* `Cslib.Crypto.WithinHermiteModuleSISControl`, `Cslib.Crypto.WithinBDLOPBindingControl`,
  `Cslib.Crypto.BDLOPBindingControlOverhead`: finite-control admissibility predicates and fixed
  binding-reduction control profile overheads.
* `Cslib.Crypto.bdlopHidingWordDistinguisher`: certified word-level Module-LWE distinguisher
  wrapping `BDLOP.bdlopHidingWordProc`.
* `Cslib.Crypto.bdlopSystematicKeyBindingAdversary`, `Cslib.Crypto.hermiteBasisSolver`: uniform
  strict-PPT binding and Hermite Module-SIS degenerate-parameter breakers.
* `Cslib.Crypto.bdlopT2ZeroDistinguisher`, `Cslib.Crypto.bdlopParityAtOneDistinguisher`: uniform
  strict-PPT hiding distinguishers for degenerate randomness and even-modulus unmasked commitments.

## Main results

* `Cslib.Crypto.hermiteModuleSIS_of_controlWithin`,
  `Cslib.Crypto.exists_withinControl_bdlopBindingToHermiteSIS`,
  `Cslib.Crypto.bdlopBindingControlWithin_of_hermiteSIS`,
  `Cslib.Crypto.bdlopBinding_of_controlWithin`,
  `Cslib.Crypto.bdlopBinding_lt_one_of_bounds`,
  `Cslib.Crypto.bdlopBinding_controlWithin_lt_one`: concrete finite-control binding reductions,
  asymptotic recovery, and `< 1` regime bounds.
* `Cslib.Crypto.isPPT_bdlopHidingWordDistinguisher`,
  `Cslib.Crypto.exists_withinControl_bdlopHidingWordDistinguisher`,
  `Cslib.Crypto.bdlop_hiding_ensemble_advantage_le_moduleLWE`,
  `Cslib.Crypto.bdlopHidingControlWithin_uniform_of_moduleLWE`,
  `Cslib.Crypto.bdlopHidingControlWithin_of_moduleLWE`,
  `Cslib.Crypto.bdlop_hiding_indistinguishable_uniform_of_controlWithin`,
  `Cslib.Crypto.bdlop_hiding_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.bdlopHiding_lt_one_of_bounds`,
  `Cslib.Crypto.bdlopHiding_pair_lt_one_of_bounds`: concrete finite-control hiding reductions,
  asymptotic recovery, and `< 1` regime bounds.
* `Cslib.Crypto.succProbability_bdlopBindingExperiment_systematicBreak`,
  `Cslib.Crypto.not_bdlopBinding_succWithin_of_systematicBreak`,
  `Cslib.Crypto.not_bdlopBinding_of_systematicBreak`,
  `Cslib.Crypto.not_hermiteModuleSIS_of_q_le_beta`: concrete and asymptotic binding and
  Hermite-SIS refutations.
* `Cslib.Crypto.advantage_bdlopT2ZeroDistinguisher_eq`,
  `Cslib.Crypto.advantage_bdlopT2ZeroDistinguisher_pair_eq_one`,
  `Cslib.Crypto.not_bdlopHidingControlWithin_of_zeroHidingRand`,
  `Cslib.Crypto.not_bdlopHiding_indistinguishable_of_zeroHidingRand`,
  `Cslib.Crypto.not_bdlopHiding_pair_indistinguishable_of_zeroHidingRand`,
  `Cslib.Crypto.advantage_bdlopParityAtOneDistinguisher_eq_quarter`,
  `Cslib.Crypto.not_bdlopHidingControlWithin_of_evenMod_zeroR2`,
  `Cslib.Crypto.not_bdlopHiding_indistinguishable_of_evenMod_zeroR2`: exact advantage formulas and
  concrete/asymptotic hiding refutations.

## References

* [C. Baum, I. Damgård, V. Lyubashevsky, S. Oechsner, and C. Peikert, *More Efficient
  Commitments from Structured Lattice Assumptions*][BaumDLOP2018], SCN 2018.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*][DucasEtAl2018],
  TCHES 2018.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### Section 1: Finite-Control Hermite Module-SIS and BDLOP Binding -/

section ConcreteBinding

/-- Finite-control admissibility predicate for `ModuleSISParams.HermiteSolver` over
`M.encInput`. -/
abbrev WithinHermiteModuleSISControl (M : ModuleSISParams) (_κ : ℕ) (B : ControlProfile)
    (S : M.HermiteSolver) : Prop :=
  WithinControlProfile M.encInput encBits _κ B fun x =>
    ModuleSIS.encodeVec <$> S x.secParam x.matrix

/-- Recover asymptotic `HermiteModuleSIS M` from concrete `WithinHermiteModuleSISControl`
bounds that are negligible along every polynomially bounded step profile. -/
theorem hermiteModuleSIS_of_controlWithin (M : ModuleSISParams) {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun (S : M.HermiteSolver) κ => ProbComp.eval (ModuleSIS.hermiteExperiment (M.β κ) (S κ)))
      (WithinHermiteModuleSISControl M) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    HermiteModuleSIS M := by
  intro S hS; obtain ⟨B, hpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn hS
  exact negligible_of_le (hneg B hpoly) fun κ => hconc κ B S (hB κ)

/-- Finite-control admissibility predicate for `BDLOPBindingAdversary n_b l k_s d q` over
`BDLOPBindingInput.encInput`. -/
abbrev WithinBDLOPBindingControl (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (_κ : ℕ) (B : ControlProfile) (𝒜 : BDLOPBindingAdversary n_b l k_s d q) : Prop :=
  WithinControlProfile (BDLOPBindingInput.encInput n_b l k_s d q) encBits _κ B fun x =>
    encodeBDLOPBindingOutput <$> 𝒜 x.secParam x.key

/-- Fixed control-profile overheads for `bdlopBindingToHermiteSIS`: sampling `A₂_right`
(`c₁, d₁`), retaining dimension parameters alongside `𝒜` (`c₂, d₂`), and postprocessing
`BDLOP.extractBindingDiffWord` (`c₃, d₃`). -/
@[ext]
structure BDLOPBindingControlOverhead where
  /-- Multiplicative constant for sampling the systematic `A₂` block. -/
  c₁ : ℕ
  /-- Degree exponent for sampling the systematic `A₂` block. -/
  d₁ : ℕ
  /-- Multiplicative constant for retaining parameter schedules around `𝒜`. -/
  c₂ : ℕ
  /-- Degree exponent for retaining parameter schedules around `𝒜`. -/
  d₂ : ℕ
  /-- Multiplicative constant for extracting the kernel difference vector. -/
  c₃ : ℕ
  /-- Degree exponent for extracting the kernel difference vector. -/
  d₃ : ℕ
  /-- Additional work tapes used by the reduction glue. -/
  kGlue : ℕ
  /-- Additional control states used by the reduction glue. -/
  sGlue : ℕ

/-- Lift a `BDLOPBindingAdversary` control profile across `bdlopBindingToHermiteSIS`. -/
@[expose] def BDLOPBindingControlOverhead.controlProfile
    (ov : BDLOPBindingControlOverhead) (B : ControlProfile) : ControlProfile where
  tapes := B.tapes + ov.kGlue
  states := B.states + ov.sGlue
  profile := seqTime (fun m => gluePoly ov.c₁ ov.d₁ m)
    (seqTime (fun m => gluePoly ov.c₂ ov.d₂ m + stepEnvelope B.profile m)
      (fun m => gluePoly ov.c₃ ov.d₃ m))

/-- Lifting a polynomially bounded `ControlProfile` across `BDLOPBindingControlOverhead` preserves
polynomial boundedness. -/
theorem BDLOPBindingControlOverhead.polynomiallyBounded_profile
    (ov : BDLOPBindingControlOverhead) {B : ControlProfile}
    (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (ov.controlProfile B).profile :=
  polynomiallyBounded_seqTime (polynomiallyBounded_gluePoly ov.c₁ ov.d₁)
    (polynomiallyBounded_seqTime
      ((polynomiallyBounded_gluePoly ov.c₂ ov.d₂).add (polynomiallyBounded_stepEnvelope hB))
      (polynomiallyBounded_gluePoly ov.c₃ ov.d₃))

private lemma isPPTOn_bdlopBindingSampleInput (n_b l k_s d q β_f β_r prec : ℕ → ℕ)
    (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    IsPPTOn (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput
      (BDLOPBindingInput.encInput n_b l k_s d q)
      (fun x => do
        let A₂_right ← sampleModMatrix (l x.secParam) (k_s x.secParam) (d x.secParam)
          ((q x.secParam).size + prec x.secParam) (q x.secParam)
        return ⟨x.secParam, bdlopSystematicKey x.matrix A₂_right⟩) := by
  let sampW : (bdlopSISParams n_b l k_s d q β_f β_r hq).Input → ProbComp (List Bool) :=
    fun x => do
      let A₂_list ← OracleComp.replicate (l x.secParam) (OracleComp.replicate (k_s x.secParam)
        (OracleComp.replicate (d x.secParam)
          (ProbComp.sampleModNat ((q x.secParam).size + prec x.secParam) (q x.secParam))))
      return encProd encUnary encBits
        (x.secParam, BDLOP.bdlopBindingKeyWord (n_b x.secParam) (l x.secParam) (k_s x.secParam)
          (d x.secParam) (q x.secParam) (ModuleSIS.encodeMatrix x.matrix) A₂_list)
  have hsampW : IsPPTOn (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encBits sampW := by
    have hsec : ComputableInPolyTime
        (fun x : (bdlopSISParams n_b l k_s d q β_f β_r hq).Input => x.secParam)
        (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp'
        (ComputableInPolyTime.of_eq (f := ModuleSISParams.Input.words) fun _ => rfl)
    have hmat : ComputableInPolyTime
        (fun x : (bdlopSISParams n_b l k_s d q β_f β_r hq).Input =>
          ModuleSIS.encodeMatrix x.matrix)
        (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp'
        (ComputableInPolyTime.of_eq (f := ModuleSISParams.Input.words) fun _ => rfl)
    have hq' : ComputableInPolyTime
        (fun x : (bdlopSISParams n_b l k_s d q β_f β_r hq).Input => q x.secParam)
        (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encNat := hq_pt.comp' hsec
    have hsize : ComputableInPolyTime
        (fun x : (bdlopSISParams n_b l k_s d q β_f β_r hq).Input =>
          (q x.secParam).size + prec x.secParam)
        (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hq')
        (hprec.comp' hsec)
    have _ := isPPTOn_sampleModNat hsize hq'
    realize_ppt [sampW]
  refine isPPTOn_iff_encoded.mpr (hsampW.congr fun ⟨κ, A₁m⟩ => ?_)
  dsimp only [sampW, bdlopSISParams] at A₁m ⊢
  have hmat : ProbComp.eval (sampleModMatrix (l κ) (k_s κ) (d κ) ((q κ).size + prec κ) (q κ)) =
      PMF.pi fun _ => PMF.pi fun _ => PMF.pi fun _ =>
        (ProbComp.eval (ProbComp.sampleModNat ((q κ).size + prec κ) (q κ))).map
          (Nat.cast : ℕ → ZMod (q κ)) := by
    change ProbComp.eval (OracleComp.replicateFin _ (OracleComp.replicateFin _
      (OracleComp.replicateFin _ ((Nat.cast : ℕ → ZMod (q κ)) <$>
        ProbComp.sampleModNat ((q κ).size + prec κ) (q κ))))) = _
    simp only [ProbComp.eval_replicateFin, ProbComp.eval_map]
  conv_lhs => rw [ProbComp.eval_bind, eval_sampleModNat_coefficients, PMF.bind_map]
  conv_rhs => rw [ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind, hmat]
  refine congrArg (PMF.bind _) (funext fun A₂ => ?_)
  simp only [Function.comp_def, ProbComp.eval_pure, PMF.pure_map]
  rw [BDLOP.bdlopBindingKeyWord_eq (n_b κ) (l κ) (k_s κ) (d κ) (q κ) A₁m A₂]
  rfl

/-- Explicit finite-control overhead witness for `bdlopBindingToHermiteSIS`: fixed overheads
`ov : BDLOPBindingControlOverhead` independent of `κ`, `B`, and `𝒜` lift any
`WithinBDLOPBindingControl` adversary to `WithinHermiteModuleSISControl`. -/
theorem exists_withinControl_bdlopBindingToHermiteSIS
    (n_b l k_s d q β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    ∃ ov : BDLOPBindingControlOverhead,
      ∀ (κ : ℕ) (B : ControlProfile) (𝒜 : BDLOPBindingAdversary n_b l k_s d q),
        WithinBDLOPBindingControl n_b l k_s d q κ B 𝒜 →
        WithinHermiteModuleSISControl (bdlopSISParams n_b l k_s d q β_f β_r hq)
          κ (ov.controlProfile B) (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜) := by
  let M := bdlopSISParams n_b l k_s d q β_f β_r hq
  let samp : M.Input → ProbComp (BDLOPBindingInput n_b l k_s d q) := fun x => do
    let A₂_right ← sampleModMatrix (l x.secParam) (k_s x.secParam) (d x.secParam)
      ((q x.secParam).size + prec x.secParam) (q x.secParam)
    return ⟨x.secParam, bdlopSystematicKey x.matrix A₂_right⟩
  obtain ⟨t₁, s₁, c₁, d₁, -, -, hsamp⟩ := exists_computesInControlTimeOn_of_isPPTOn
    (isPPTOn_bdlopBindingSampleInput n_b l k_s d q β_f β_r prec hq hn_b hl hks hd hq_pt hprec)
  have hySec : ComputableInPolyTime
      (fun y : BDLOPBindingInput n_b l k_s d q => y.secParam)
      (BDLOPBindingInput.encInput n_b l k_s d q) encUnary := by
    have _ : ComputableInPolyTime (BDLOPBindingInput.words (n_b := n_b) (l := l) (k_s := k_s)
        (d := d) (q := q)) (BDLOPBindingInput.encInput n_b l k_s d q)
        (encProd encUnary encBits) := ComputableInPolyTime.of_eq fun _ => rfl
    change ComputableInPolyTime (fun y => (BDLOPBindingInput.words y).1) _ _; polytime
  have hkeepPoly : ComputableInPolyTime
      (fun y : BDLOPBindingInput n_b l k_s d q => (n_b y.secParam + (l y.secParam + k_s y.secParam),
        d y.secParam))
      (BDLOPBindingInput.encInput n_b l k_s d q) (encProd encUnary encUnary) := by polytime
  obtain ⟨t₂, s₂, c₂, d₂, -, -, hkeep⟩ := exists_keep_controlTime hkeepPoly
  have hpostPoly : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => BDLOP.extractBindingDiffWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
    exact BDLOP.computableInPolyTime_extractBindingDiffWord
      (by polytime) (by polytime) (by polytime)
  obtain ⟨t₃, s₃, c₃, d₃, -, -, hpure⟩ := exists_pure_controlTime hpostPoly
  refine ⟨⟨c₁, d₁, c₂, d₂, c₃, d₃, t₂ + t₁ + t₃ + 4, s₁ + s₂ + s₃ + 2 * compOverheadStates⟩,
    fun κ B 𝒜 h𝒜 => ?_⟩
  have hmid0 := hkeep (h𝒜.mono le_rfl le_rfl fun y => le_stepEnvelope B.profile le_rfl)
  have hmid : ComputesInControlTimeOn (BDLOPBindingInput.encInput n_b l k_s d q) encBits
      (t₃ + (t₂ + B.tapes) + 2) ((s₂ + B.states) + s₃ + compOverheadStates)
      (fun y => seqTime (fun m => gluePoly c₂ d₂ m + stepEnvelope B.profile m)
        (fun m => gluePoly c₃ d₃ m) (BDLOPBindingInput.encInput n_b l k_s d q y).length)
      (fun y => do
        let p ← (fun out => ((n_b y.secParam + (l y.secParam + k_s y.secParam), d y.secParam),
          out)) <$> (encodeBDLOPBindingOutput <$> 𝒜 y.secParam y.key)
        return BDLOP.extractBindingDiffWord p.1.1 p.1.2 p.2) :=
    hmid0.bind_seqTime (gluePoly_mono_right c₃ d₃) hpure
  have hmonoMid : Monotone (seqTime (fun m => gluePoly c₂ d₂ m + stepEnvelope B.profile m)
      (fun m => gluePoly c₃ d₃ m)) :=
    seqTime_mono ((gluePoly_mono_right c₂ d₂).add (stepEnvelope_mono B.profile))
      (gluePoly_mono_right c₃ d₃)
  have hfull := (hsamp.bind_seqTime hmonoMid hmid).mono
    (tapes₂ := B.tapes + (t₂ + t₁ + t₃ + 4))
    (states₂ := B.states + (s₁ + s₂ + s₃ + 2 * compOverheadStates))
    (by omega) (by omega) (fun _ => le_rfl)
  refine hfull.congr fun ⟨k, A₁m⟩ => ?_
  dsimp only [M, bdlopSISParams, samp, bdlopBindingToHermiteSIS] at A₁m ⊢
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, pmf_norm,
    Function.comp_def]
  exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _)
    (funext fun out => congrArg PMF.pure (BDLOP.extractBindingDiffWord_encode out)))

/-- **Concrete finite-control BDLOP binding reduction**: concrete `WithinHermiteModuleSISControl`
bound `ε` transfers to `Game.SuccWithin` for `bdlopBindingExperiment` with overhead
`ov : BDLOPBindingControlOverhead` and sampling slack `(l * k_s * d) / 2 ^ prec`. -/
theorem bdlopBindingControlWithin_of_hermiteSIS
    (n_b l k_s d q β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin
      (fun (S : (bdlopSISParams n_b l k_s d q β_f β_r hq).HermiteSolver) κ =>
        ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ) (S κ)))
      (WithinHermiteModuleSISControl (bdlopSISParams n_b l k_s d q β_f β_r hq)) ε) :
    ∃ ov : BDLOPBindingControlOverhead, Game.SuccWithin
      (fun 𝒜 κ => ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ) (𝒜 κ)))
      (WithinBDLOPBindingControl n_b l k_s d q)
      (fun κ B => ε κ (ov.controlProfile B) + ((l κ * k_s κ * d κ : ℕ) : ℝ≥0) / 2 ^ prec κ) := by
  obtain ⟨ov, hmap⟩ := exists_withinControl_bdlopBindingToHermiteSIS n_b l k_s d q β_f β_r prec
    hq hn_b hl hks hd hq_pt hprec
  refine ⟨ov, fun κ B 𝒜 h𝒜 => ?_⟩
  refine (bdlop_binding_succProbability_le_hermiteExperiment n_b l k_s d q β_f β_r prec hq 𝒜
    κ).trans (add_le_add ?_ le_rfl)
  exact hSIS κ (ov.controlProfile B) _ (hmap κ B 𝒜 h𝒜)

/-- **Asymptotic BDLOP binding recovery from finite-control Hermite Module-SIS**: if concrete
`WithinHermiteModuleSISControl` bounds `ε` are negligible along every polynomially bounded profile,
then every uniform strict-PPT BDLOP binding adversary has negligible success probability. -/
theorem bdlopBinding_of_controlWithin (n_b l k_s d q β_f β_r : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) (hq_pt : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin
      (fun (S : (bdlopSISParams n_b l k_s d q β_f β_r hq).HermiteSolver) κ =>
        ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ) (S κ)))
      (WithinHermiteModuleSISControl (bdlopSISParams n_b l k_s d q β_f β_r hq)) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ∀ 𝒜 : BDLOPBindingAdversary n_b l k_s d q, 𝒜.IsPPT → Negligible fun κ =>
      Game.succProbability (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ) (𝒜 κ))) := by
  obtain ⟨ov, hconc⟩ := bdlopBindingControlWithin_of_hermiteSIS n_b l k_s d q β_f β_r id hq
    hn_b hl hks hd hq_pt ComputableInPolyTime.id' hSIS
  have hsampNeg : Negligible fun κ => ((l κ * k_s κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ := by negligible
  intro 𝒜 h𝒜; obtain ⟨B, hB, hctrl⟩ := exists_withinControlProfile_of_isPPTOn h𝒜
  exact negligible_of_le ((hneg (ov.controlProfile B) (ov.polynomiallyBounded_profile hB)).add
    hsampNeg) fun κ => hconc κ B 𝒜 (hctrl κ)

/-- **Concrete `< 1` BDLOP binding regime**: when the Hermite Module-SIS bound and modular
sampling error sum to strictly less than `1`, `bdlopBindingExperiment` succeeds with probability
strictly below `1`. -/
theorem bdlopBinding_lt_one_of_bounds
    {n_b l k_s d q β_f β_r prec : ℕ → ℕ} (hq : ∀ κ, NeZero (q κ))
    (𝒜 : BDLOPBindingAdversary n_b l k_s d q) (κ : ℕ) {ε_sis ε_samp : ℝ≥0}
    (hsis : Game.succProbability (ProbComp.eval (ModuleSIS.hermiteExperiment
      (2 * d κ * β_f κ * β_r κ) (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 κ))) ≤ ε_sis)
    (hsamp : ((l κ * k_s κ * d κ : ℕ) : ℝ≥0) / 2 ^ prec κ ≤ ε_samp)
    (hlt : ε_sis + ε_samp < 1) :
    Game.succProbability (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ) (𝒜 κ))) < 1 :=
  (bdlop_binding_succProbability_le_hermiteExperiment n_b l k_s d q β_f β_r prec hq 𝒜 κ).trans_lt
    ((add_le_add hsis hsamp).trans_lt hlt)

/-- **Concrete finite-control `< 1` BDLOP binding regime**: any `WithinBDLOPBindingControl`
adversary at `(κ, B)` satisfies `succProbability < 1` whenever the lifted Hermite Module-SIS error
plus `(l κ * k_s κ * d κ) / 2 ^ prec κ` is strictly below `1`. -/
theorem bdlopBinding_controlWithin_lt_one (n_b l k_s d q β_f β_r prec : ℕ → ℕ)
    (hq : ∀ κ, NeZero (q κ)) (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin
      (fun (S : (bdlopSISParams n_b l k_s d q β_f β_r hq).HermiteSolver) κ =>
        ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ) (S κ)))
      (WithinHermiteModuleSISControl (bdlopSISParams n_b l k_s d q β_f β_r hq)) ε) :
    ∃ ov : BDLOPBindingControlOverhead,
      ∀ (κ : ℕ) (B : ControlProfile) (𝒜 : BDLOPBindingAdversary n_b l k_s d q),
        WithinBDLOPBindingControl n_b l k_s d q κ B 𝒜 →
        ε κ (ov.controlProfile B) + ((l κ * k_s κ * d κ : ℕ) : ℝ≥0) / 2 ^ prec κ < 1 →
        Game.succProbability
          (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ) (𝒜 κ))) < 1 := by
  obtain ⟨ov, hconc⟩ := bdlopBindingControlWithin_of_hermiteSIS n_b l k_s d q β_f β_r prec hq
    hn_b hl hks hd hq_pt hprec hSIS
  exact ⟨ov, fun κ B 𝒜 h𝒜 hlt => (hconc κ B 𝒜 h𝒜).trans_lt hlt⟩

end ConcreteBinding

/-! ### Section 2: Concrete Finite-Control BDLOP Hiding and Asymptotic Recovery -/

section ConcreteHiding

/-- Certified word-level Module-LWE distinguisher wrapping `BDLOP.bdlopHidingWordProc` around a
word distinguisher `W` for encoded BDLOP `(key, com)` samples. -/
@[expose] noncomputable def bdlopHidingWordDistinguisher
    (n_b l k_s d q : ℕ → ℕ) (mRes : ℕ → List (List ℕ)) (W : Distinguisher) :
    ModuleLWE.Distinguisher (fun κ => n_b κ + l κ) k_s d q :=
  ModuleLWE.Distinguisher.ofWords fun κ sw =>
    BDLOP.bdlopHidingWordProc n_b l k_s d q mRes κ sw >>= W κ

/-- Uniform strict-PPT efficiency witness for `bdlopHidingWordDistinguisher`. -/
theorem isPPT_bdlopHidingWordDistinguisher
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (mRes : ℕ → List (List ℕ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mRes encUnary BDLOP.encPolyVecRes)
    {W : Distinguisher} (hW : IsPPT encBool W) :
    (bdlopHidingWordDistinguisher n_b l k_s d q mRes W).IsPPT := by
  have _ := (BDLOP.isPPT_bdlopHidingWordProc n_b l k_s d q mRes hn_b hl hks hd hq hm).on
  have _ := hW.on
  have hW_on : IsPPTOn (encProd encUnary encBits) encBool fun x =>
      BDLOP.bdlopHidingWordProc n_b l k_s d q mRes x.1 x.2 >>= W x.1 := by
    realize_ppt
  exact hW_on.preprocess (prepare := ModuleLWE.Input.words)
    (ComputableInPolyTime.of_eq fun _ => rfl)

/-- Finite-control overhead certificate for `bdlopHidingWordDistinguisher`: fixed reduction
overheads `(kGlue, sGlue, c, dGlue)` independent of `κ`, `B`, and `W` lift any
`WithinDistinguisherControl` distinguisher to `WithinModuleLWEControl`. -/
theorem exists_withinControl_bdlopHidingWordDistinguisher
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (mRes : ℕ → List (List ℕ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mRes encUnary BDLOP.encPolyVecRes) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Distinguisher),
        WithinDistinguisherControl κ B W →
        WithinModuleLWEControl (fun k => n_b k + l k) k_s d q κ
          (samplePrepareControlProfile kGlue sGlue c dGlue B)
          (bdlopHidingWordDistinguisher n_b l k_s d q mRes W) := by
  let samp : ℕ × List Bool → ProbComp (List (List (List ℕ))) := fun p =>
    OracleComp.replicate (n_b p.1) (OracleComp.replicate (l p.1)
      (OracleComp.replicate (d p.1) (ProbComp.sampleModNat ((q p.1).size + p.1) (q p.1))))
  let prep : (ℕ × List Bool) × List (List (List ℕ)) → ℕ × List Bool := fun ⟨p, A₁₁_res⟩ =>
    (p.1, BDLOP.bdlopHidingBuildWord (n_b p.1) (l p.1) (k_s p.1) (d p.1) (q p.1)
      (mRes p.1) A₁₁_res p.2)
  have hfst : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encUnary := ComputableInPolyTime.fst encUnary encBits
  have hq' : ComputableInPolyTime (fun p : ℕ × List Bool => q p.1)
      (encProd encUnary encBits) encNat := hq.comp' hfst
  have hsize : ComputableInPolyTime (fun p : ℕ × List Bool => (q p.1).size + p.1)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hq') hfst
  have _ := isPPTOn_sampleModNat hsize hq'
  have hsamp : IsPPTOn (encProd encUnary encBits) (encList (encList (encList encNat))) samp := by
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) (encList (encList (encList encNat))))
      (encProd encUnary encBits) := by
    have h1 : ComputableInPolyTime
        (fun z : (ℕ × List Bool) × List (List (List ℕ)) => z.1.1)
        (encProd (encProd encUnary encBits) (encList (encList (encList encNat)))) encUnary :=
      hfst.comp' (ComputableInPolyTime.fst (encProd encUnary encBits) _)
    have h2 : ComputableInPolyTime
        (fun z : (ℕ × List Bool) × List (List (List ℕ)) => z.1.2)
        (encProd (encProd encUnary encBits) (encList (encList (encList encNat)))) encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp'
        (ComputableInPolyTime.fst (encProd encUnary encBits) _)
    have h3 : ComputableInPolyTime
        (fun z : (ℕ × List Bool) × List (List (List ℕ)) => z.2)
        (encProd (encProd encUnary encBits) (encList (encList (encList encNat))))
        (encList (encList (encList encNat))) :=
      ComputableInPolyTime.snd (encProd encUnary encBits) _
    exact h1.prod (BDLOP.computableInPolyTime_bdlopHidingBuildWord (hn_b.comp' h1) (hl.comp' h1)
      (hks.comp' h1) (hd.comp' h1) (hq.comp' h1) (hm.comp' h1) h3 h2)
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hctrl⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  refine ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun κ B W hW => ?_⟩
  have hword : WithinDistinguisherControl κ (samplePrepareControlProfile kGlue sGlue c dGlue B)
      (fun k sw => BDLOP.bdlopHidingWordProc n_b l k_s d q mRes k sw >>= W k) := by
    refine (hctrl κ B (fun p => W p.1 p.2) hW).congr fun p => ?_
    dsimp only [samp, prep, BDLOP.bdlopHidingWordProc]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  exact withinModuleLWEControl_ofWords hword

private lemma advantage_bind_distinguisher_le_of_closeTo
    {left right : PMF (List Bool)} {δ : ℝ≥0}
    (hcl : CloseTo left right (δ : ℝ≥0∞)) (W : List Bool → ProbComp Bool) :
    Game.advantage (distinguishingGame left W) (distinguishingGame right W) ≤ δ := by
  simp only [distinguishingGame_eq_bind]
  exact Game.advantage_bind_le_of_closeTo hcl (fun w => ProbComp.eval (W w))

/-- **Concrete single-instance BDLOP hiding advantage bound from Module-LWE**: for any word
distinguisher `W` and security parameter `κ`, the distinguishing advantage between
`bdlopHidingEnsemble` and `bdlopUniformEnsemble` is bounded by the `ModuleLWE.advantage` of
`bdlopHidingWordDistinguisher` plus `2 * ((n_b κ * l κ * d κ) / 2 ^ κ)`. -/
theorem bdlop_hiding_ensemble_advantage_le_moduleLWE
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (W : Distinguisher) :
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ) (W κ))
        (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ) (W κ)) ≤
      ModuleLWE.advantage (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ))
        (bdlopHidingWordDistinguisher n_b l k_s d q (fun j => polyVecResidues (m j)) W κ) +
        2 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ) := by
  let δ : ℝ≥0 := ((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ
  have h1 := advantage_bind_distinguisher_le_of_closeTo
    (bdlop_hiding_closeTo_real_at n_b l k_s d q r₁Law r₂Law r₃Law m κ) (W κ)
  have h2 := advantage_bind_distinguisher_le_of_closeTo
    (bdlop_hiding_closeTo_uniform_at n_b l k_s d q m κ) (W κ)
  let D := bdlopHidingWordDistinguisher n_b l k_s d q (fun j => polyVecResidues (m j)) W
  have heqR : distinguishingGame ((ModuleLWE.realEnsemble (fun k => n_b k + l k) k_s d q r₃Law
      (fun k => bdlopCombineError (r₁Law k) (r₂Law k)) κ).bind fun sw =>
        ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
          (fun k => List.ofFn fun j => List.ofFn fun i => (m k j i).val) κ sw)) (W κ) =
      ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ) := by
    have hr := ModuleLWE.distinguishingGame_realEnsemble (m := fun k => n_b k + l k) (d := k_s)
      (n := d) (q := q) r₃Law (fun k => bdlopCombineError (r₁Law k) (r₂Law k))
      (fun k sw => BDLOP.bdlopHidingWordProc n_b l k_s d q (fun j => polyVecResidues (m j)) k sw >>=
        W k) κ
    dsimp only [D, bdlopHidingWordDistinguisher]; rw [← hr]
    simp only [distinguishingGame_eq_bind, ProbComp.eval_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]; rfl
  have heqU : distinguishingGame ((ModuleLWE.uniformEnsemble (fun k => n_b k + l k) k_s d q
      κ).bind fun sw =>
        ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
          (fun k => List.ofFn fun j => List.ofFn fun i => (m k j i).val) κ sw)) (W κ) =
      ModuleLWE.randomGame (D κ) := by
    have hu := ModuleLWE.distinguishingGame_uniformEnsemble (m := fun k => n_b k + l k) (d := k_s)
      (n := d) (q := q) (fun k sw => BDLOP.bdlopHidingWordProc n_b l k_s d q
        (fun j => polyVecResidues (m j)) k sw >>= W k) κ
    dsimp only [D, bdlopHidingWordDistinguisher]; rw [← hu]
    simp only [distinguishingGame_eq_bind, ProbComp.eval_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]; rfl
  rw [heqR] at h1; rw [heqU] at h2
  rw [← show δ + Game.advantage
      (ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
      (ModuleLWE.randomGame (D κ)) + δ =
      ModuleLWE.advantage (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ) + 2 * δ by
    dsimp only [D, δ, ModuleLWE.advantage]; ring]
  game_trans [ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ),
    ModuleLWE.randomGame (D κ)] using [h1, le_rfl, h2]

/-- **Concrete finite-control BDLOP uniform hiding**: transfers any concrete
`WithinModuleLWEControl` bound `ε` to `Game.IndistinguishableWithin` between `bdlopHidingEnsemble`
and `bdlopUniformEnsemble` over `WithinDistinguisherControl`. -/
theorem bdlopHidingControlWithin_uniform_of_moduleLWE
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m κ j i).val)
      encUnary BDLOP.encPolyVecRes)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun κ => n_b κ + l κ) k_s d q) κ =>
        ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => n_b κ + l κ) k_s d q) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ =>
          distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ) (W κ))
        (fun W κ => distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ) (W κ))
        WithinDistinguisherControl
        (fun κ B => ε κ (samplePrepareControlProfile kGlue sGlue c dGlue B) +
          2 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hmap⟩ :=
    exists_withinControl_bdlopHidingWordDistinguisher n_b l k_s d q
      (fun k => polyVecResidues (m k)) hn_b hl hks hd hq hm
  refine ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun κ B W hW => ?_⟩
  exact (bdlop_hiding_ensemble_advantage_le_moduleLWE n_b l k_s d q r₁Law r₂Law r₃Law m κ
    W).trans (add_le_add (hlwe κ _ _ (hmap κ B W hW)) le_rfl)

/-- **Concrete finite-control BDLOP message-pair hiding**: transfers any concrete
`WithinModuleLWEControl` bound `ε` to `Game.IndistinguishableWithin` between two polynomial-time
message ensembles `m₀` and `m₁` with shared `(kGlue, sGlue, c, dGlue)` overheads. -/
theorem bdlopHidingControlWithin_of_moduleLWE
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m₀ κ j i).val)
      encUnary BDLOP.encPolyVecRes)
    (hm₁ : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m₁ κ j i).val)
      encUnary BDLOP.encPolyVecRes)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun κ => n_b κ + l κ) k_s d q) κ =>
        ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => n_b κ + l κ) k_s d q) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ =>
          distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ) (W κ))
        (fun W κ =>
          distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ) (W κ))
        WithinDistinguisherControl
        (fun κ B => ε κ (samplePrepareControlProfile kGlue sGlue c dGlue B) +
          ε κ (samplePrepareControlProfile kGlue sGlue c dGlue B) +
          4 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ)) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hmap₀⟩ :=
    exists_withinControl_bdlopHidingWordDistinguisher n_b l k_s d q
      (fun k => polyVecResidues (m₀ k)) hn_b hl hks hd hq hm₀
  obtain ⟨k₁, s₁, c₁, d₁, -, -, hmap₁⟩ :=
    exists_withinControl_bdlopHidingWordDistinguisher n_b l k_s d q
      (fun k => polyVecResidues (m₁ k)) hn_b hl hks hd hq hm₁
  let kG := max k₀ k₁
  let sG := max s₀ s₁
  let cG := max c₀ c₁
  let dG := max d₀ d₁
  refine ⟨kG, sG, cG, dG, hc₀.trans (le_max_left _ _), hd₀.trans (le_max_left _ _),
    fun κ B W hW => ?_⟩
  have hmono (k s c' d' : ℕ) (hk : k ≤ kG) (hs : s ≤ sG) (hc : c' ≤ cG) (hd' : d' ≤ dG)
      {D : ModuleLWE.Distinguisher (fun k => n_b k + l k) k_s d q}
      (hD : WithinModuleLWEControl (fun k => n_b k + l k) k_s d q κ
        (samplePrepareControlProfile k s c' d' B) D) :
      WithinModuleLWEControl (fun k => n_b k + l k) k_s d q κ
        (samplePrepareControlProfile kG sG cG dG B) D :=
    hD.mono (Nat.add_le_add_left hk _) (Nat.add_le_add_left hs _) fun x => by
      dsimp only [samplePrepareControlProfile, samplePrepareSteps]
      exact seqTime_le (fun _ => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd' le_rfl))
        (fun y => prepareSteps_le hc hd' (fun _ => le_rfl) y)
        (prepareSteps_mono cG dG B.profile)
        ((ModuleLWE.encInput (fun k => n_b k + l k) k_s d q x).length)
  have hW₀ := hlwe κ _ _ (hmono k₀ s₀ c₀ d₀ (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _) (hmap₀ κ B W hW))
  have hW₁ := hlwe κ _ _ (hmono k₁ s₁ c₁ d₁ (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) (hmap₁ κ B W hW))
  have hb₀ := (bdlop_hiding_ensemble_advantage_le_moduleLWE n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ
    W).trans (add_le_add hW₀ le_rfl)
  have hb₁ := (bdlop_hiding_ensemble_advantage_le_moduleLWE n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ
    W).trans (add_le_add hW₁ le_rfl)
  calc
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ) (W κ))
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ) (W κ))
      ≤ Game.advantage
          (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ) (W κ))
          (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ) (W κ)) +
        Game.advantage
          (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ) (W κ))
          (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ) (W κ)) :=
        Game.advantage_triangle _ _ _
    _ ≤ _ := by
        rw [Game.advantage_comm (distinguishingGame (bdlopUniformEnsemble _ _ _ _ _ κ) (W κ))]
        exact (add_le_add hb₀ hb₁).trans_eq (by ring)

/-- Recover asymptotic `ComputationallyIndistinguishable` uniform BDLOP hiding directly from
finite-control `WithinModuleLWEControl` bounds. -/
theorem bdlop_hiding_indistinguishable_uniform_of_controlWithin
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m κ j i).val)
      encUnary BDLOP.encPolyVecRes)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun κ => n_b κ + l κ) k_s d q) κ =>
        ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => n_b κ + l κ) k_s d q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m)
      (bdlopUniformEnsemble n_b l k_s d q) := by
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, hconc⟩ :=
    bdlopHidingControlWithin_uniform_of_moduleLWE n_b l k_s d q r₁Law r₂Law r₃Law m
      hn_b hl hks hd hq hm hlwe
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  exact (hneg _ (polynomiallyBounded_samplePrepareSteps hB)).add
    (by have : Negligible fun κ => 2 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ) := by negligible
        exact this)

/-- Recover asymptotic `ComputationallyIndistinguishable` message-pair BDLOP hiding directly
from finite-control `WithinModuleLWEControl` bounds. -/
theorem bdlop_hiding_indistinguishable_of_controlWithin
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m₀ κ j i).val)
      encUnary BDLOP.encPolyVecRes)
    (hm₁ : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m₁ κ j i).val)
      encUnary BDLOP.encPolyVecRes)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun κ => n_b κ + l κ) k_s d q) κ =>
        ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => n_b κ + l κ) k_s d q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀)
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁) :=
  (bdlop_hiding_indistinguishable_uniform_of_controlWithin n_b l k_s d q r₁Law r₂Law r₃Law m₀
      hn_b hl hks hd hq hm₀ hlwe hneg).trans
    (bdlop_hiding_indistinguishable_uniform_of_controlWithin n_b l k_s d q r₁Law r₂Law r₃Law m₁
      hn_b hl hks hd hq hm₁ hlwe hneg).symm

/-- **Concrete `< 1` BDLOP hiding regime**: when the Module-LWE distinguishing advantage plus
`2 * (n_b κ * l κ * d κ) / 2 ^ κ` is strictly below `1`, the hiding advantage of `W κ` is strictly
below `1`. -/
theorem bdlopHiding_lt_one_of_bounds
    {n_b l k_s d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (W : Distinguisher) {ε_lwe : ℝ≥0}
    (hlwe : ModuleLWE.advantage (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ))
      (bdlopHidingWordDistinguisher n_b l k_s d q (fun j => polyVecResidues (m j)) W κ) ≤ ε_lwe)
    (hlt : ε_lwe + 2 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ) < 1) :
    Game.advantage
      (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ) (W κ))
      (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ) (W κ)) < 1 :=
  (bdlop_hiding_ensemble_advantage_le_moduleLWE n_b l k_s d q r₁Law r₂Law r₃Law m κ W).trans_lt
    ((add_le_add hlwe le_rfl).trans_lt hlt)

/-- **Concrete `< 1` BDLOP message-pair hiding regime**: explicit triangle bound strictly below `1`
for two messages `m₀, m₁`. -/
theorem bdlopHiding_pair_lt_one_of_bounds
    {n_b l k_s d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (W : Distinguisher) {ε₀ ε₁ : ℝ≥0}
    (h₀ : ModuleLWE.advantage (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ))
      (bdlopHidingWordDistinguisher n_b l k_s d q (fun j => polyVecResidues (m₀ j)) W κ) ≤ ε₀)
    (h₁ : ModuleLWE.advantage (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ))
      (bdlopHidingWordDistinguisher n_b l k_s d q (fun j => polyVecResidues (m₁ j)) W κ) ≤ ε₁)
    (hlt : ε₀ + ε₁ + 4 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ) < 1) :
    Game.advantage
      (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ) (W κ))
      (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ) (W κ)) <
      1 := by
  have hb₀ := (bdlop_hiding_ensemble_advantage_le_moduleLWE n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ
    W).trans (add_le_add h₀ le_rfl)
  have hb₁ := (bdlop_hiding_ensemble_advantage_le_moduleLWE n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ
    W).trans (add_le_add h₁ le_rfl)
  have hb : Game.advantage
      (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ) (W κ))
      (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ) (W κ)) ≤
      (ε₀ + 2 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ)) +
        (ε₁ + 2 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ)) := by
    game_trans (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ) (W κ)) using [hb₀, hb₁]
  exact (hb.trans_eq (by ring)).trans_lt hlt

end ConcreteHiding

/-! ### Section 3: Sharpness and Parameter-Degeneration Refutations -/

section ConcreteBreaks

/-! #### 3A. Degenerate Binding and Hermite Module-SIS Breakers -/

private def centerLiftNat (q v : ℕ) : ℤ :=
  if 2 * v ≤ q then (v : ℤ) else (v : ℤ) - (q : ℤ)

private lemma cast_centerLiftNat (q v : ℕ) : (centerLiftNat q v : ZMod q) = (v : ZMod q) := by
  dsimp only [centerLiftNat]
  split_ifs <;> simp

private lemma abs_centerLiftNat_le (q v : ℕ) (hv : v < q) : |centerLiftNat q v| ≤ (q / 2 : ℕ) := by
  dsimp only [centerLiftNat]
  split_ifs with h
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    omega
  · rw [abs_of_neg (by omega)]
    omega

/-- Explicit uniform strict-PPT BDLOP binding breaker for systematic keys when `n_b = 0` or
`q / 2 ≤ β_r`: lifts column `n_b` of `key.A₁` (rows `< n_b`) into `r₁` (`|r₁| ≤ q / 2`), sets
`r₂ = e_{n_b}` (`|r₂| ≤ 1`), and opens `bdlopCommit key r₁ 0` to `0` and `-e₀`. -/
@[expose] def bdlopSystematicKeyBindingAdversary (n_b l k_s d q : ℕ → ℕ) :
    BDLOPBindingAdversary n_b l k_s d q := fun κ key =>
  pure <|
    if hl : 0 < l κ then
      let colNb : Fin (n_b κ + (l κ + k_s κ)) := ⟨n_b κ, by omega⟩
      let r₁ : Fin (n_b κ + (l κ + k_s κ)) → Fin (d κ) → ℤ := fun j t =>
        if hj : j.val < n_b κ then
          let v := (key.A₁ ⟨j.val, hj⟩ colNb t).val
          if 2 * v ≤ q κ then (v : ℤ) else (v : ℤ) - (q κ : ℤ)
        else 0
      let r₂ : Fin (n_b κ + (l κ + k_s κ)) → Fin (d κ) → ℤ := fun j t =>
        if j.val = n_b κ ∧ t.val = 0 then 1 else 0
      let m₁ : Fin (l κ) → Fin (d κ) → ZMod (q κ) := 0
      let m₂ : Fin (l κ) → Fin (d κ) → ZMod (q κ) := fun i t =>
        if i.val = 0 ∧ t.val = 0 then -1 else 0
      let fOne : Fin (d κ) → ℤ := (1 : Negacyclic ℤ (d κ)).coeffs
      ⟨bdlopCommit key (fun j i => (r₁ j i : ZMod (q κ))) m₁, ⟨fOne, r₁, m₁⟩, ⟨fOne, r₂, m₂⟩⟩
    else
      ⟨⟨0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

private def bdlopSystematicKeyBindingWord (n_b l k_s d q : ℕ) (keyWord : List Bool) : List Bool :=
  let keyPair := (Decoder.pair Decoder.bits Decoder.bits).decode keyWord
  let a₁Res := ModuleLWE.entryResidues n_b (n_b + (l + k_s)) d
    ((Decoder.list (Decoder.list Decoder.nat)).decode keyPair.1)
  let a₂Res := ModuleLWE.entryResidues l (n_b + (l + k_s)) d
    ((Decoder.list (Decoder.list Decoder.nat)).decode keyPair.2)
  if 0 < l then
    let r₁Mod : List (List ℕ) := (List.range (n_b + (l + k_s))).map fun j =>
      if j < n_b then (a₁Res.getD j []).getD n_b [] else List.replicate d 0
    let r₁Int : List (List ℤ) := (List.range (n_b + (l + k_s))).map fun j =>
      if j < n_b then (List.range d).map fun t =>
        centerLiftNat q (((a₁Res.getD j []).getD n_b []).getD t 0)
      else List.replicate d 0
    let t₁Res := (List.range n_b).map fun i =>
      negacyclicInnerResidues d q (a₁Res.getD i []) r₁Mod
    let t₂Res := (List.range l).map fun i =>
      negacyclicInnerResidues d q (a₂Res.getD i []) r₁Mod
    let comWord := encProd (encList (encList encNat)) (encList (encList encNat)) (t₁Res, t₂Res)
    let fOne : List ℤ := (List.range d).map fun t => if t = 0 then 1 else 0
    let r₂Int : List (List ℤ) := (List.range (n_b + (l + k_s))).map fun j =>
      if j = n_b then fOne else List.replicate d 0
    let m₁Res : List (List ℕ) := List.replicate l (List.replicate d 0)
    let m₂Res : List (List ℕ) := (List.range l).map fun i =>
      if i = 0 then (List.range d).map fun t => if t = 0 then (q - 1) % q else 0
      else List.replicate d 0
    let op₁Word := encProd (encList encIntBin)
      (encProd (encList (encList encIntBin)) (encList (encList encNat))) (fOne, r₁Int, m₁Res)
    let op₂Word := encProd (encList encIntBin)
      (encProd (encList (encList encIntBin)) (encList (encList encNat))) (fOne, r₂Int, m₂Res)
    encProd encBits (encProd encBits encBits) (comWord, op₁Word, op₂Word)
  else
    let zF := List.replicate d (0 : ℤ)
    let zR := List.replicate (n_b + (l + k_s)) zF
    let zT₁ := List.replicate n_b (List.replicate d 0)
    let zWord := encProd (encList encIntBin)
      (encProd (encList (encList encIntBin)) (encList (encList encNat))) (zF, zR, [])
    let zCom := encProd (encList (encList encNat)) (encList (encList encNat)) (zT₁, [])
    encProd encBits (encProd encBits encBits) (zCom, zWord, zWord)

private lemma bdlopSystematicKeyBindingWord_r1 {n_b l k_s d q : ℕ} [NeZero q] (hl : 0 < l)
    (key : BDLOPKey d q n_b l (n_b + (l + k_s))) :
    ((List.range (n_b + (l + k_s))).map fun j =>
        if j < n_b then ((List.ofFn fun i => polyVecResidues (key.A₁ i)).getD j []).getD n_b []
        else List.replicate d 0) =
      polyVecResidues (fun j : Fin (n_b + (l + k_s)) => fun t : Fin d =>
        if hj : j.val < n_b then
          (centerLiftNat q ((key.A₁ ⟨j.val, hj⟩ ⟨n_b, by omega⟩ t).val) : ZMod q)
        else 0) ∧
    ((List.range (n_b + (l + k_s))).map fun j =>
        if j < n_b then (List.range d).map fun t =>
          centerLiftNat q ((((List.ofFn fun i => polyVecResidues (key.A₁ i)).getD j []).getD
            n_b []).getD t 0)
        else List.replicate d 0) =
      List.ofFn fun j : Fin (n_b + (l + k_s)) => List.ofFn fun t : Fin d =>
        if hj : j.val < n_b then centerLiftNat q ((key.A₁ ⟨j.val, hj⟩ ⟨n_b, by omega⟩ t).val)
        else 0 := by
  refine ⟨?_, ?_⟩ <;> apply List.ext_getElem (by simp [polyVecResidues]) fun j hj _ => ?_
  · simp only [List.getElem_map, List.getElem_range]
    conv_rhs => simp only [polyVecResidues, List.getElem_ofFn]
    split_ifs with hjn
    · rw [List.getD_ofFn_of_lt _ hjn]; dsimp only [polyVecResidues]
      rw [List.getD_ofFn_of_lt _ (by omega : n_b < n_b + (l + k_s))]
      apply List.ext_getElem (by simp [polyResidues]) fun t ht _ => ?_
      have htd : t < d := by simpa [polyResidues] using ht
      simp [polyResidues, cast_centerLiftNat]
    · simp [polyResidues, List.ofFn_const]
  · simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    split_ifs with hjn
    · rw [List.getD_ofFn_of_lt _ hjn]; dsimp only [polyVecResidues]
      rw [List.getD_ofFn_of_lt _ (by omega : n_b < n_b + (l + k_s))]
      apply List.ext_getElem (by simp) fun t ht _ => ?_
      have htd : t < d := by simpa using ht
      simp [polyResidues, htd]
    · simp [List.ofFn_const]

private lemma bdlopSystematic_sisMap_word {r c d q : ℕ} [NeZero q]
    (M : Matrix (Fin r) (Fin c) (Fin d → ZMod q)) (v : Fin c → Fin d → ZMod q) :
    ((List.range r).map fun i => negacyclicInnerResidues d q
        ((List.ofFn fun i => polyVecResidues (M i)).getD i []) (polyVecResidues v)) =
      List.ofFn fun i => List.ofFn fun t => (moduleSISMap M v i t).val := by
  apply List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < r := by simpa using hi
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_ofFn_of_lt _ hi', negacyclicInnerResidues_polyVecResidues]
  apply List.ext_getElem (by simp [polyResidues]) fun t ht _ => ?_
  have htd : t < d := by simpa [polyResidues] using ht
  simp [polyResidues, innerPoly, moduleSISMap, List.getElem_ofFn]

private lemma bdlopSystematicKeyBindingWord_eq (n_b l k_s d q : ℕ) [NeZero q]
    (key : BDLOPKey d q n_b l (n_b + (l + k_s))) :
    bdlopSystematicKeyBindingWord n_b l k_s d q (encodeBDLOPKey key) =
      encodeBDLOPBindingOutput
        (if hl : 0 < l then
          let colNb : Fin (n_b + (l + k_s)) := ⟨n_b, by omega⟩
          let r₁ : Fin (n_b + (l + k_s)) → Fin d → ℤ := fun j t =>
            if hj : j.val < n_b then centerLiftNat q ((key.A₁ ⟨j.val, hj⟩ colNb t).val) else 0
          let r₂ : Fin (n_b + (l + k_s)) → Fin d → ℤ := fun j t =>
            if j.val = n_b ∧ t.val = 0 then 1 else 0
          let m₁ : Fin l → Fin d → ZMod q := 0
          let m₂ : Fin l → Fin d → ZMod q := fun i t => if i.val = 0 ∧ t.val = 0 then -1 else 0
          ⟨bdlopCommit key (fun j i => (r₁ j i : ZMod q)) m₁,
            ⟨(1 : Negacyclic ℤ d).coeffs, r₁, m₁⟩, ⟨(1 : Negacyclic ℤ d).coeffs, r₂, m₂⟩⟩
        else ⟨⟨0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩) := by
  unfold bdlopSystematicKeyBindingWord
  simp only [encodeBDLOPKey, Decoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix]
  split_ifs with hl
  · obtain ⟨hr₁Mod, hr₁Int⟩ := bdlopSystematicKeyBindingWord_r1 hl key
    have hrCast : (fun j : Fin (n_b + (l + k_s)) => fun t : Fin d =>
        if hj : j.val < n_b then (centerLiftNat q ((key.A₁ ⟨j.val, hj⟩ ⟨n_b, by omega⟩ t).val) :
          ZMod q)
        else 0) = fun j t =>
          ((if hj : j.val < n_b then centerLiftNat q ((key.A₁ ⟨j.val, hj⟩ ⟨n_b, by omega⟩ t).val)
            else 0 : ℤ) : ZMod q) := by funext j t; split_ifs <;> simp
    have hfOne : ((List.range d).map fun t => if t = 0 then (1 : ℤ) else 0) =
        List.ofFn (1 : Negacyclic ℤ d).coeffs :=
      List.ext_getElem (by simp) fun t ht _ => by simp [Negacyclic.coeffs_one]
    have ht₁ := bdlopSystematic_sisMap_word key.A₁ fun j t =>
      if hj : j.val < n_b then (centerLiftNat q ((key.A₁ ⟨j.val, hj⟩ ⟨n_b, by omega⟩ t).val) :
        ZMod q)
      else 0
    have ht₂ := bdlopSystematic_sisMap_word key.A₂ fun j t =>
      if hj : j.val < n_b then (centerLiftNat q ((key.A₁ ⟨j.val, hj⟩ ⟨n_b, by omega⟩ t).val) :
        ZMod q)
      else 0
    have hr₂ : ((List.range (n_b + (l + k_s))).map fun j => if j = n_b then
        (List.range d).map fun t => if t = 0 then (1 : ℤ) else 0 else List.replicate d 0) =
        List.ofFn fun j : Fin (n_b + (l + k_s)) => List.ofFn fun t : Fin d =>
          if j.val = n_b ∧ t.val = 0 then (1 : ℤ) else 0 :=
      List.ext_getElem (by simp) fun j _ _ => by
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        split_ifs with hjn
        · exact List.ext_getElem (by simp) fun t _ _ => by simp [hjn]
        · simp [hjn, List.ofFn_const]
    have hm₁ : List.replicate l (List.replicate d 0) =
        List.ofFn fun (_ : Fin l) => List.ofFn fun (_ : Fin d) => (0 : ZMod q).val := by
      simp [List.ofFn_const]
    have hm₂ : ((List.range l).map fun i => if i = 0 then (List.range d).map fun t =>
          if t = 0 then (q - 1) % q else 0 else List.replicate d 0) =
        List.ofFn fun i : Fin l => List.ofFn fun t : Fin d =>
          ((if i.val = 0 ∧ t.val = 0 then (-1 : ZMod q) else 0).val) :=
      List.ext_getElem (by simp) fun i _ _ => by
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        split_ifs with hi0
        · apply List.ext_getElem (by simp) fun t _ _ => ?_
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hi0, true_and]
          split_ifs with ht0
          · rw [← ZMod.val_natCast q (q - 1), Nat.cast_sub (NeZero.pos q), ZMod.natCast_self,
              Nat.cast_one, zero_sub]
          · simp
        · simp [hi0, List.ofFn_const]
    rw [hr₁Mod, hr₁Int, ht₁, ht₂, hrCast, hr₂, hfOne, hm₁, hm₂]
    simp only [encodeBDLOPBindingOutput, encodeBDLOPCom, encodeBDLOPRelaxedOpening, bdlopCommit,
      Pi.zero_apply, add_zero]
  · have hl0 : l = 0 := Nat.eq_zero_of_not_pos hl; subst hl0
    simp [encodeBDLOPBindingOutput, encodeBDLOPCom, encodeBDLOPRelaxedOpening, Pi.zero_def,
      List.ofFn_const]

/-- `bdlopSystematicKeyBindingAdversary` runs in uniform strict polynomial time whenever the
parameter schedules `n_b, l, k_s, d` (unary) and `q` (binary) are poly-time. -/
theorem isPPT_bdlopSystematicKeyBindingAdversary (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    (bdlopSystematicKeyBindingAdversary n_b l k_s d q).IsPPT := by
  have hcomp : ComputableInPolyTime
      (fun x : BDLOPBindingInput n_b l k_s d q =>
        bdlopSystematicKeyBindingWord (n_b x.secParam) (l x.secParam) (k_s x.secParam)
          (d x.secParam) (q x.secParam) (encodeBDLOPKey x.key))
      (BDLOPBindingInput.encInput n_b l k_s d q) encBits := by
    have hsec : ComputableInPolyTime
        (fun x : BDLOPBindingInput n_b l k_s d q => x.secParam)
        (BDLOPBindingInput.encInput n_b l k_s d q) encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp'
        (ComputableInPolyTime.of_eq (f := BDLOPBindingInput.words) fun _ => rfl)
    have hkey : ComputableInPolyTime
        (fun x : BDLOPBindingInput n_b l k_s d q => encodeBDLOPKey x.key)
        (BDLOPBindingInput.encInput n_b l k_s d q) encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp'
        (ComputableInPolyTime.of_eq (f := BDLOPBindingInput.words) fun _ => rfl)
    have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
    have _ : ComputableInPolyTime (fun p : ℕ × ℕ => centerLiftNat p.1 p.2)
        (encProd encNat encNat) encIntBin := by
      unfold centerLiftNat; polytime
    realize_ppt [bdlopSystematicKeyBindingWord]
  refine hcomp.isPPTOn.congr fun x => ?_
  rw [bdlopSystematicKeyBindingWord_eq (n_b x.secParam) (l x.secParam) (k_s x.secParam)
    (d x.secParam) (q x.secParam) x.key]
  simp [bdlopSystematicKeyBindingAdversary, centerLiftNat]

private lemma bdlopSystematicKey_binding_eq {n_b l k_s d q : ℕ} [NeZero q] (hl : 0 < l)
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    let key := bdlopSystematicKey A₁_right A₂_right
    let colNb : Fin (n_b + (l + k_s)) := ⟨n_b, by omega⟩
    let r₁ : Fin (n_b + (l + k_s)) → Fin d → ℤ := fun j t =>
      if hj : j.val < n_b then centerLiftNat q ((key.A₁ ⟨j.val, hj⟩ colNb t).val) else 0
    let r₂ : Fin (n_b + (l + k_s)) → Fin d → ℤ := fun j t =>
      if j.val = n_b ∧ t.val = 0 then 1 else 0
    moduleSISMap key.A₁ (fun j i => (r₂ j i : ZMod q)) =
        moduleSISMap key.A₁ (fun j i => (r₁ j i : ZMod q)) ∧
      moduleSISMap key.A₂ (fun j i => (r₁ j i : ZMod q)) = 0 ∧
      moduleSISMap key.A₂ (fun j i => (r₂ j i : ZMod q)) =
        fun i t => if i.val = 0 ∧ t.val = 0 then (1 : ZMod q) else 0 := by
  intro key colNb r₁ r₂
  have hr2Cast (j : Fin (n_b + (l + k_s))) : (fun i => (r₂ j i : ZMod q)) =
      if j = colNb then (1 : Negacyclic (ZMod q) d).coeffs else 0 := by
    funext t
    by_cases hjn : j.val = n_b <;> by_cases ht0 : t.val = 0 <;>
      simp [r₂, Negacyclic.coeffs_one, Fin.ext_iff, colNb, hjn, ht0]
  have hR (M : Matrix (Fin l) (Fin (n_b + (l + k_s))) (Fin d → ZMod q)) (i : Fin l) :
      (∑ j : Fin (l + k_s), negacyclicMul (M i (Fin.natAdd n_b j))
        fun s => (r₁ (Fin.natAdd n_b j) s : ZMod q)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hj : ¬ (Fin.natAdd n_b j).val < n_b := by simp
      simp only [r₁, hj, ↓reduceDIte, Int.cast_zero]
      exact negacyclicMul_zero _
  have hR1 (i : Fin n_b) : (∑ j : Fin (l + k_s), negacyclicMul (key.A₁ i (Fin.natAdd n_b j))
      fun s => (r₁ (Fin.natAdd n_b j) s : ZMod q)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hj : ¬ (Fin.natAdd n_b j).val < n_b := by simp
      simp only [r₁, hj, ↓reduceDIte, Int.cast_zero]
      exact negacyclicMul_zero _
  have hA1r1 : moduleSISMap key.A₁ (fun j i => (r₁ j i : ZMod q)) = fun i => key.A₁ i colNb := by
    funext i
    rw [moduleSISMap, Fin.sum_univ_add, hR1, add_zero, Finset.sum_eq_single i]
    · have hAii : key.A₁ i (Fin.castAdd (l + k_s) i) = (1 : Negacyclic (ZMod q) d).coeffs := by
        simp [key, bdlopSystematicKey, ModuleSIS.hermiteMatrix]
      rw [hAii, Negacyclic.one_negacyclicMul]
      funext t
      simp [r₁, cast_centerLiftNat]
    · intro j _ hji
      simp [key, bdlopSystematicKey, ModuleSIS.hermiteMatrix, hji, zero_negacyclicMul]
    · simp
  refine ⟨?_, ?_, ?_⟩
  · funext i t
    rw [hA1r1, moduleSISMap]
    simp_rw [hr2Cast]
    rw [Finset.sum_eq_single colNb]
    · simp [Negacyclic.negacyclicMul_one]
    · intro j _ hj
      simp [hj, negacyclicMul_zero]
    · simp
  · funext i
    rw [moduleSISMap, Fin.sum_univ_add, hR, add_zero]
    exact Finset.sum_eq_zero fun j _ => by simp [key, bdlopSystematicKey, Fin.append_left]
  · funext i t
    rw [moduleSISMap]
    simp_rw [hr2Cast]
    rw [Finset.sum_eq_single colNb]
    · simp only [↓reduceIte, Negacyclic.negacyclicMul_one]
      have hcol : colNb = Fin.natAdd n_b (Fin.castAdd k_s ⟨0, hl⟩) := by ext; simp [colNb]
      rw [hcol]
      simp only [key, bdlopSystematicKey, Fin.append_right, Fin.append_left]
      by_cases hi0 : i.val = 0
      · have heq : (⟨0, hl⟩ : Fin l) = i := Fin.ext hi0.symm
        simp [hi0, heq]
      · have hne : (⟨0, hl⟩ : Fin l) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
        simp [hi0, hne]
    · intro j _ hj
      simp [hj, negacyclicMul_zero]
    · simp

private lemma bdlopSystematicKey_opening₂ {n_b l k_s d q β_f β_r : ℕ} [NeZero q]
    (hl : 0 < l) (hbf : 1 ≤ β_f) (hbr : 1 ≤ β_r)
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    let key := bdlopSystematicKey A₁_right A₂_right
    let r₁ : Fin (n_b + (l + k_s)) → Fin d → ℤ := fun j t =>
      if hj : j.val < n_b then centerLiftNat q ((key.A₁ ⟨j.val, hj⟩ ⟨n_b, by omega⟩ t).val) else 0
    let r₂ : Fin (n_b + (l + k_s)) → Fin d → ℤ := fun j t =>
      if j.val = n_b ∧ t.val = 0 then 1 else 0
    let m₂ : Fin l → Fin d → ZMod q := fun i t => if i.val = 0 ∧ t.val = 0 then -1 else 0
    IsBDLOPRelaxedOpening key (bdlopCommit key (fun j i => (r₁ j i : ZMod q)) 0)
      ⟨(1 : Negacyclic ℤ d).coeffs, r₂, m₂⟩ β_f β_r := by
  obtain ⟨hb_eq, ht2_zero, hA2r2⟩ := bdlopSystematicKey_binding_eq hl A₁_right A₂_right
  have h1 : (fun t : Fin d => ((1 : Negacyclic ℤ d).coeffs t : ZMod q)) =
      (1 : Negacyclic (ZMod q) d).coeffs := by
    funext t; simp [Negacyclic.coeffs_one]
  exact
    { isUnit_fBar := by
        change IsUnit (Negacyclic.castPoly (q := q) (1 : Negacyclic ℤ d))
        rw [map_one]; exact isUnit_one
      fBar_bound := fun i => by
        simp only [Negacyclic.coeffs_one]; split_ifs <;> [exact Int.ofNat_le.mpr hbf; simp]
      r_bound := fun j i => by dsimp; split_ifs <;> [exact Int.ofNat_le.mpr hbr; simp]
      binding_eq := by simp only [bdlopCommit, h1, Negacyclic.one_negacyclicMul]; exact hb_eq
      message_eq := by
        simp only [bdlopCommit, ht2_zero, add_zero, h1, Negacyclic.one_negacyclicMul, hA2r2]
        funext i t; by_cases h : i.val = 0 ∧ t.val = 0 <;> simp [h] }

/-- **Probability-`1` systematic-key BDLOP binding break**: whenever `0 < l κ`, `0 < d κ`,
`2 ≤ q κ`, `1 ≤ β_f κ`, `1 ≤ β_r κ`, and `(0 < n_b κ → q κ / 2 ≤ β_r κ)`,
`bdlopSystematicKeyBindingAdversary` wins `bdlopBindingExperiment` with probability `1`. -/
theorem succProbability_bdlopBindingExperiment_systematicBreak
    (n_b l k_s d q β_f β_r : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ)
    (hl : 0 < l κ) (hd : 0 < d κ) (hq2 : 2 ≤ q κ) (hbf : 1 ≤ β_f κ) (hbr : 1 ≤ β_r κ)
    (hslk : 0 < n_b κ → q κ / 2 ≤ β_r κ) :
    Game.succProbability (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ)
      (bdlopSystematicKeyBindingAdversary n_b l k_s d q κ))) = 1 := by
  unfold bdlopBindingExperiment
  simp only [bdlopSystematicKeyBindingAdversary, hl, ↓reduceDIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind]
  refine Game.succProbability_bind_eq_of_support _ fun A₁_right _ =>
    Game.succProbability_bind_eq_of_support _ fun A₂_right _ =>
      Game.succProbability_eq_one_iff.mpr ?_
  let key := bdlopSystematicKey A₁_right A₂_right
  let r₁ : Fin (n_b κ + (l κ + k_s κ)) → Fin (d κ) → ℤ := fun j t =>
    if hj : j.val < n_b κ then centerLiftNat (q κ) ((key.A₁ ⟨j.val, hj⟩ ⟨n_b κ, by omega⟩ t).val)
    else 0
  let m₂ : Fin (l κ) → Fin (d κ) → ZMod (q κ) := fun i t => if i.val = 0 ∧ t.val = 0 then -1 else 0
  have hr₁_bd : ∀ j i, |r₁ j i| ≤ (β_r κ : ℤ) := fun j i => by
    dsimp only [r₁]
    split_ifs with hj
    · exact (abs_centerLiftNat_le (q κ) _ (ZMod.val_lt _)).trans
        (Int.ofNat_le.mpr (hslk (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)))
    · simp
  have ho₁ : IsBDLOPRelaxedOpening key (bdlopCommit key (fun j i => (r₁ j i : ZMod (q κ))) 0)
      ⟨(1 : Negacyclic ℤ (d κ)).coeffs, r₁, 0⟩ (β_f κ) (β_r κ) :=
    bdlopCommit_isBDLOPRelaxedOpening key r₁ 0 hbf hr₁_bd
  have ho₂ := bdlopSystematicKey_opening₂ hl hbf hbr A₁_right A₂_right
  have hm : (0 : Fin (l κ) → Fin (d κ) → ZMod (q κ)) ≠ m₂ := by
    intro h
    have hv := congrFun (congrFun h ⟨0, hl⟩) ⟨0, hd⟩
    simp only [m₂, Pi.zero_apply] at hv
    have hv' : (0 : ZMod (q κ)) = -1 := by simpa using hv
    have : Fact (1 < q κ) := ⟨by omega⟩
    have h10 : (1 : ZMod (q κ)) = 0 := calc
      (1 : ZMod (q κ)) = 1 + 0 := (add_zero 1).symm
      _ = 1 + -1 := congrArg (1 + ·) hv'
      _ = 0 := add_neg_cancel 1
    have h10' := congrArg ZMod.val h10
    rw [ZMod.val_one, ZMod.val_zero] at h10'; omega
  refine congrArg PMF.pure ?_
  classical exact decide_eq_true ⟨hm, ho₁, ho₂⟩

/-- Concrete `Game.SuccWithin` refutation of BDLOP binding whenever `0 < l κ`, `0 < d κ`,
`2 ≤ q κ`, `1 ≤ β_f κ`, `1 ≤ β_r κ`, and `(0 < n_b κ → q κ / 2 ≤ β_r κ)`. -/
theorem not_bdlopBinding_succWithin_of_systematicBreak
    {n_b l k_s d q β_f β_r : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Resource : Type*}
    {Within : ℕ → Resource → BDLOPBindingAdversary n_b l k_s d q → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hl : 0 < l κ) (hd : 0 < d κ) (hq2 : 2 ≤ q κ) (hbf : 1 ≤ β_f κ) (hbr : 1 ≤ β_r κ)
    (hslk : 0 < n_b κ → q κ / 2 ≤ β_r κ)
    (hadmit : Within κ r (bdlopSystematicKeyBindingAdversary n_b l k_s d q))
    (hε : ε κ r < 1) :
    ¬ Game.SuccWithin
      (fun 𝒜 k => ProbComp.eval (bdlopBindingExperiment (β_f k) (β_r k) (𝒜 k))) Within ε := by
  intro h
  have hle := h κ r (bdlopSystematicKeyBindingAdversary n_b l k_s d q) hadmit
  rw [succProbability_bdlopBindingExperiment_systematicBreak n_b l k_s d q β_f β_r κ hl hd hq2
    hbf hbr hslk] at hle
  exact not_lt_of_ge hle hε

/-- Asymptotic BDLOP binding refutation: when poly-time parameters infinitely often satisfy
`0 < l κ ∧ 0 < d κ ∧ 2 ≤ q κ ∧ 1 ≤ β_f κ ∧ 1 ≤ β_r κ ∧ (0 < n_b κ → q κ / 2 ≤ β_r κ)`, no uniform
strict-PPT binding security holds. -/
theorem not_bdlopBinding_of_systematicBreak
    (n_b l k_s d q β_f β_r : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hfreq : ∃ᶠ κ in Filter.atTop,
      0 < l κ ∧ 0 < d κ ∧ 2 ≤ q κ ∧ 1 ≤ β_f κ ∧ 1 ≤ β_r κ ∧ (0 < n_b κ → q κ / 2 ≤ β_r κ)) :
    ¬ ∀ 𝒜 : BDLOPBindingAdversary n_b l k_s d q, 𝒜.IsPPT →
      Negligible fun κ =>
        Game.succProbability (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ) (𝒜 κ))) := by
  intro hsec
  have hppt := isPPT_bdlopSystematicKeyBindingAdversary n_b l k_s d q hn_b hl hks hd hq
  have hev : ∀ᶠ κ in Filter.atTop,
      Game.succProbability (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ)
        (bdlopSystematicKeyBindingAdversary n_b l k_s d q κ))) < 1 := by
    simpa using (hsec _ hppt 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨κ, ⟨hlκ, hdκ, hq2, hbf, hbr, hslk⟩, hlt⟩ := (hfreq.and_eventually hev).exists
  rw [succProbability_bdlopBindingExperiment_systematicBreak n_b l k_s d q β_f β_r κ hlκ hdκ
    hq2 hbf hbr hslk] at hlt
  exact lt_irrefl 1 hlt

/-- Deterministic uniform strict-PPT Hermite Module-SIS solver returning `q · e₀` (all entries
zero except constant coefficient `q` at coordinate `(0, 0)`). -/
@[expose] def hermiteBasisSolver (M : ModuleSISParams) : M.HermiteSolver :=
  fun κ _ => pure fun j t => if j.val = 0 ∧ t.val = 0 then (M.q κ : ℤ) else 0

/-- `hermiteBasisSolver M` is uniform strict PPT whenever `M.d, M.k, M.n` (unary) and `M.q`
(binary) are poly-time. -/
theorem isPPT_hermiteBasisSolver (M : ModuleSISParams)
    (hd : ComputableInPolyTime M.d encUnary encUnary)
    (hk : ComputableInPolyTime M.k encUnary encUnary)
    (hn : ComputableInPolyTime M.n encUnary encUnary)
    (hq : ComputableInPolyTime M.q encUnary encNat) :
    ModuleSISParams.HermiteSolver.IsPPT (hermiteBasisSolver M) := by
  have hsec : ComputableInPolyTime (fun x : M.Input => x.secParam) M.encInput encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp'
      (ComputableInPolyTime.of_eq (f := ModuleSISParams.Input.words) fun _ => rfl)
  have hlist : ComputableInPolyTime
      (fun x : M.Input =>
        (List.range ((M.d x.secParam + M.k x.secParam) * M.n x.secParam)).map fun c =>
          if c = 0 then (M.q x.secParam : ℤ) else 0)
      M.encInput (encList encIntBin) := by
    have _ := ((hd.comp' hsec).unary_add' (hk.comp' hsec)).unary_mul' (hn.comp' hsec)
    have _ := hq.comp' hsec
    realize_ppt
  have hcomp : ComputableInPolyTime
      (fun x : M.Input => ModuleSIS.encodeVec
        (fun (j : Fin (M.d x.secParam + M.k x.secParam)) (t : Fin (M.n x.secParam)) =>
          if j.val = 0 ∧ t.val = 0 then (M.q x.secParam : ℤ) else 0))
      M.encInput encBits := by
    refine hlist.of_enc_eq fun x => ?_
    change encList encIntBin _ = encList encIntBin _
    congr 1
    apply List.ext_getElem (by simp) fun c hc _ => ?_
    have hcn : c < (M.d x.secParam + M.k x.secParam) * M.n x.secParam := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, flattenPolyVec,
      Function.comp_apply, Function.uncurry, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    congr 1
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hne : ¬ (c / M.n x.secParam = 0 ∧ c % M.n x.secParam = 0) := fun ⟨h1, h2⟩ =>
        hc0 (by rw [← Nat.div_add_mod c (M.n x.secParam), h1, h2]; ring)
      simp only [hc0, hne]
  simpa [ModuleSISParams.HermiteSolver.IsPPT, hermiteBasisSolver] using hcomp.isPPTOn

/-- Asymptotic Hermite Module-SIS refutation: whenever `0 < M.d κ + M.k κ`, `0 < M.n κ`, and
`M.q κ ≤ M.β κ` hold infinitely often with poly-time parameters, `HermiteModuleSIS M` fails. -/
theorem not_hermiteModuleSIS_of_q_le_beta (M : ModuleSISParams)
    (hd : ComputableInPolyTime M.d encUnary encUnary)
    (hk : ComputableInPolyTime M.k encUnary encUnary)
    (hn : ComputableInPolyTime M.n encUnary encUnary)
    (hq : ComputableInPolyTime M.q encUnary encNat)
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < M.d κ + M.k κ ∧ 0 < M.n κ ∧ M.q κ ≤ M.β κ) :
    ¬ HermiteModuleSIS M := by
  intro hSIS
  have hev : ∀ᶠ κ in Filter.atTop,
      ModuleSIS.hermiteAdvantage (M.β κ) (hermiteBasisSolver M κ) < 1 := by
    simpa using (hSIS (hermiteBasisSolver M) (isPPT_hermiteBasisSolver M hd hk hn hq) 0).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨κ, ⟨hdk, hnκ, hqb⟩, hlt⟩ := (hfreq.and_eventually hev).exists
  have h1 : ModuleSIS.hermiteAdvantage (M.β κ) (hermiteBasisSolver M κ) = 1 := by
    rw [ModuleSIS.hermiteAdvantage, ModuleSIS.hermiteExperiment]
    simp only [hermiteBasisSolver, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    refine Game.succProbability_bind_eq_of_support _ fun A _ =>
      Game.succProbability_eq_one_iff.mpr ?_
    have hsol : ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) (M.β κ)
        (fun j t => if j.val = 0 ∧ t.val = 0 then (M.q κ : ℤ) else 0) := by
      refine ⟨?_, ?_, ?_⟩
      · intro hz
        have h0 := congrFun (congrFun hz ⟨0, hdk⟩) ⟨0, hnκ⟩
        exact NeZero.ne (M.q κ) (by simpa using Int.natCast_eq_zero.mp h0)
      · intro j t; dsimp only; split_ifs
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact Int.ofNat_le.mpr hqb
        · simp
      · funext i
        simp only [moduleSISMap, Pi.zero_apply]
        exact Finset.sum_eq_zero fun j _ => by
          have hz : (fun s : Fin (M.n κ) => ((if j.val = 0 ∧ s.val = 0 then (M.q κ : ℤ) else 0 :
              ℤ) : ZMod (M.q κ))) = 0 := by funext s; simp
          rw [hz, negacyclicMul_zero]
    exact congrArg PMF.pure (decide_eq_true_iff.mpr hsol)
  rw [h1] at hlt
  exact lt_irrefl 1 hlt

/-! #### 3B. Degenerate-Randomness and Even-Modulus Unmasked Hiding Breakers -/

private def bdlopDecodeT2 (w : List Bool) : List (List ℕ) :=
  let outer := (Decoder.pair Decoder.bits Decoder.bits).decode w
  let comPair := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list (Decoder.list Decoder.nat))).decode outer.2
  comPair.2

@[fun_prop]
private theorem computableInPolyTime_bdlopDecodeT2 :
    ComputableInPolyTime bdlopDecodeT2 encBits (encList (encList encNat)) := by
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have _ := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list (Decoder.list Decoder.nat))).computableInPolyTime
  realize_ppt [bdlopDecodeT2]

private lemma bdlopDecodeT2_encode {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l) :
    bdlopDecodeT2 (encProd encBits encBits (encodeBDLOPKey key, encodeBDLOPCom com)) =
      List.ofFn fun j => List.ofFn fun i => (com.t₂ j i).val := by
  unfold bdlopDecodeT2
  rw [Decoder.decode_enc]
  dsimp only
  unfold encodeBDLOPCom
  rw [Decoder.decode_enc]

/-- Uniform strict-PPT distinguisher reading `com.t₂[0][0] == 0` from encoded `(key, com)` BDLOP
samples. -/
@[expose] def bdlopT2ZeroDistinguisher : Distinguisher := fun _ w =>
  let outer := (Decoder.pair Decoder.bits Decoder.bits).decode w
  let comPair := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list (Decoder.list Decoder.nat))).decode outer.2
  pure (decide ((comPair.2.headD []).headD 0 = 0))

/-- `bdlopT2ZeroDistinguisher` runs in uniform strict polynomial time. -/
theorem isPPT_bdlopT2ZeroDistinguisher : IsPPT encBool bdlopT2ZeroDistinguisher := by
  have hfn : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let outer := (Decoder.pair Decoder.bits Decoder.bits).decode p.2
        let comPair := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
          (Decoder.list (Decoder.list Decoder.nat))).decode outer.2
        decide ((comPair.2.headD []).headD 0 = 0))
      (encProd encUnary encBits) encBool := by
    have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have _ := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
      (Decoder.list (Decoder.list Decoder.nat))).computableInPolyTime
    polytime
  exact hfn.isPPTOn

private lemma bdlop_commit_t2_eq {n_b l k_s d q : ℕ}
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))
    (r₁ : Fin n_b → Fin d → ZMod q) (r₂ : Fin l → Fin d → ZMod q)
    (r₃ : Fin k_s → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q) :
    (bdlopCommit (bdlopSystematicKey A₁_right A₂_right)
      (Fin.append r₁ (Fin.append r₂ r₃)) m).t₂ =
      r₂ + moduleSISMap A₂_right r₃ + m := by
  funext i
  simp only [bdlopCommit, bdlopSystematicKey, moduleSISMap, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Pi.add_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji, zero_negacyclicMul]
  · simp

private lemma headD_headD_ofFn {l d q : ℕ} (hl : 0 < l) (hd : 0 < d)
    (M : Fin l → Fin d → ZMod q) :
    ((List.ofFn fun j : Fin l => List.ofFn fun i : Fin d => (M j i).val).headD []).headD 0 =
      (M ⟨0, hl⟩ ⟨0, hd⟩).val := by
  have hl' : (List.ofFn fun j : Fin l =>
      List.ofFn fun i : Fin d => (M j i).val).headD [] =
      List.ofFn fun i : Fin d => (M ⟨0, hl⟩ i).val := by
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [hl]
  rw [hl', List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_ofFn]
  simp [hd]

private lemma bdlop_uniform_t2_zero_prob {n_b l d q : ℕ} [NeZero q] (hl : 0 < l) (hd : 0 < d) :
    ((PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).toOuterMeasure
      {com | com.t₂ ⟨0, hl⟩ ⟨0, hd⟩ = 0}) = (q : ℝ≥0∞)⁻¹ := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let e : BDLOPCommitment (d' + 1) q n_b (l' + 1) ≃
      ZMod q × ((Fin d' → ZMod q) × (Fin l' → Fin (d' + 1) → ZMod q) ×
        (Fin n_b → Fin (d' + 1) → ZMod q)) :=
    (({ toFun := fun c => (c.t₂, c.t₁), invFun := fun p => ⟨p.2, p.1⟩,
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl :
        BDLOPCommitment (d' + 1) q n_b (l' + 1) ≃
          (Fin (l' + 1) → Fin (d' + 1) → ZMod q) × (Fin n_b → Fin (d' + 1) → ZMod q) }.trans
        ((Fin.insertNthEquiv (fun _ => Fin (d' + 1) → ZMod q) 0).symm.prodCongr
          (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)).trans
      (((Fin.insertNthEquiv (fun _ => ZMod q) 0).symm.prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))
  have hset : {com : BDLOPCommitment (d' + 1) q n_b (l' + 1) | com.t₂ ⟨0, hl⟩ ⟨0, hd⟩ = 0} =
      {com | (e com).1 = 0} := by
    ext com
    rfl
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e (fun x => x = 0),
    PMF.toOuterMeasure_apply, tsum_eq_single (0 : ZMod q)]
  · simp [PMF.uniformOfFintype_apply, ZMod.card]
  · intro x hx
    simp [hx]

private lemma bdlopT2ZeroDistinguisher_eval_uniform
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) :
    distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ)
      (bdlopT2ZeroDistinguisher κ) true = (q κ : ℝ≥0∞)⁻¹ := by
  have hev (w : List Bool) :
      bdlopT2ZeroDistinguisher κ w = pure (decide (((bdlopDecodeT2 w).headD []).headD 0 = 0)) :=
    rfl
  simp only [distinguishingGame_eq_bind, bdlopUniformEnsemble, pmf_norm, Function.comp_def, hev,
    ProbComp.eval_pure]
  have hinner (key : BDLOPKey (d κ) (q κ) (n_b κ) (l κ) (n_b κ + (l κ + k_s κ))) :
      ((PMF.uniformOfFintype (BDLOPCommitment (d κ) (q κ) (n_b κ) (l κ))).bind fun com =>
        PMF.pure (decide (((bdlopDecodeT2 (encProd encBits encBits
          (encodeBDLOPKey key, encodeBDLOPCom com))).headD []).headD 0 = 0))) true =
        (q κ : ℝ≥0∞)⁻¹ := by
    have heq : (fun com : BDLOPCommitment (d κ) (q κ) (n_b κ) (l κ) =>
        PMF.pure (decide (((bdlopDecodeT2 (encProd encBits encBits
          (encodeBDLOPKey key, encodeBDLOPCom com))).headD []).headD 0 = 0))) =
        fun com => PMF.pure (decide (com.t₂ ⟨0, hl⟩ ⟨0, hd⟩ = 0)) := by
      funext com
      simp only [bdlopDecodeT2_encode, headD_headD_ofFn hl hd com.t₂, ZMod.val_eq_zero]
    rw [heq, Cslib.Probability.PMF.bind_pure_decide_apply_true]
    exact bdlop_uniform_t2_zero_prob hl hd
  rw [PMF.bind_apply]
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma moduleSISMap_eq_zero_of_zero_or_empty {l k_s d q : ℕ}
    (A : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))
    (r : Fin k_s → Fin d → ZMod q) (hr : k_s = 0 ∨ r = 0) :
    moduleSISMap A r = 0 := by
  rcases hr with rfl | rfl
  · funext i t; simp [moduleSISMap]
  · funext i t; simp [moduleSISMap]

private lemma bdlopT2ZeroDistinguisher_eval_hiding
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ)
    (hr₁ : r₁Law κ = PMF.pure 0) (hr₂ : r₂Law κ = PMF.pure 0)
    (hdeg : k_s κ = 0 ∨ r₃Law κ = PMF.pure 0) :
    distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ)
      (bdlopT2ZeroDistinguisher κ) true =
      if m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0 then 1 else 0 := by
  have hev (A₁_r : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ)))
      (A₂_r : Matrix (Fin (l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)))
      (r₃ : Fin (k_s κ) → Fin (d κ) → ZMod (q κ)) (hz : k_s κ = 0 ∨ r₃ = 0) :
      bdlopT2ZeroDistinguisher κ (encProd encBits encBits
        (encodeBDLOPKey (bdlopSystematicKey A₁_r A₂_r),
          encodeBDLOPCom (bdlopCommit (bdlopSystematicKey A₁_r A₂_r)
            (Fin.append 0 (Fin.append 0 r₃)) (m κ)))) =
        pure (decide (m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0)) := by
    have hev' (w : List Bool) :
        bdlopT2ZeroDistinguisher κ w =
          pure (decide (((bdlopDecodeT2 w).headD []).headD 0 = 0)) := rfl
    simp only [hev', bdlopDecodeT2_encode, bdlop_commit_t2_eq,
      moduleSISMap_eq_zero_of_zero_or_empty _ _ hz, zero_add, headD_headD_ofFn hl hd,
      ZMod.val_eq_zero]
  simp only [distinguishingGame_eq_bind, bdlopHidingEnsemble, bdlopSystematicKeyLaw, hr₁, hr₂,
    PMF.monad_bind_eq_bind, PMF.pure_bind]
  have hconst (A₁_r : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ)))
      (A₂_r : Matrix (Fin (l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ))) :
      ((r₃Law κ).bind fun r₃ => ProbComp.eval (bdlopT2ZeroDistinguisher κ
        (encProd encBits encBits (encodeBDLOPKey (bdlopSystematicKey A₁_r A₂_r),
          encodeBDLOPCom (bdlopCommit (bdlopSystematicKey A₁_r A₂_r)
            (Fin.append 0 (Fin.append 0 r₃)) (m κ)))))) =
      PMF.pure (decide (m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0)) := by
    rcases hdeg with hk0 | hr3
    · simp_rw [hev A₁_r A₂_r _ (Or.inl hk0), ProbComp.eval_pure, PMF.bind_const]
    · rw [hr3, PMF.pure_bind, hev A₁_r A₂_r 0 (Or.inr rfl), ProbComp.eval_pure]
  simp only [pmf_norm, Function.comp_def, hconst, PMF.bind_const, PMF.pure_apply,
    eq_comm (a := true)]
  by_cases hm0 : m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0 <;> simp [hm0]

/-- Exact uniform-vs-real advantage `1 - (q κ)⁻¹` of `bdlopT2ZeroDistinguisher` when hiding
randomness `r₁ = r₂ = 0`, `(k_s = 0 ∨ r₃ = 0)`, and `m ⟨0, hl⟩ ⟨0, hd⟩ = 0`. -/
theorem advantage_bdlopT2ZeroDistinguisher_eq
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) (hq : 1 < q κ)
    (hr₁ : r₁Law κ = PMF.pure 0) (hr₂ : r₂Law κ = PMF.pure 0)
    (hdeg : k_s κ = 0 ∨ r₃Law κ = PMF.pure 0)
    (hm : m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0) :
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ)
          (bdlopT2ZeroDistinguisher κ))
        (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ)
          (bdlopT2ZeroDistinguisher κ)) =
      1 - (q κ : ℝ≥0)⁻¹ := by
  have hhh := bdlopT2ZeroDistinguisher_eval_hiding n_b l k_s d q r₁Law r₂Law r₃Law m κ hl hd hr₁ hr₂
    hdeg
  simp only [hm, ↓reduceIte] at hhh
  have hu := bdlopT2ZeroDistinguisher_eval_uniform n_b l k_s d q κ hl hd
  have hhn : (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ)
      (bdlopT2ZeroDistinguisher κ) true).toNNReal = 1 := by rw [hhh]; simp
  have hun : (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ)
      (bdlopT2ZeroDistinguisher κ) true).toNNReal = (q κ : ℝ≥0)⁻¹ := by rw [hu]; simp
  have hqle : (q κ : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q κ))
  rw [Game.advantage, Game.succProbability, Game.succProbability, hhn, hun, NNReal.nnDist_eq,
    tsub_eq_zero_of_le hqle, max_eq_left (by simp)]

/-- Exact message-pair advantage `1` of `bdlopT2ZeroDistinguisher` between messages differing on
`(0, 0)` when `r₁ = r₂ = 0` and `(k_s = 0 ∨ r₃ = 0)`. -/
theorem advantage_bdlopT2ZeroDistinguisher_pair_eq_one
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) (hr₁ : r₁Law κ = PMF.pure 0)
    (hr₂ : r₂Law κ = PMF.pure 0) (hdeg : k_s κ = 0 ∨ r₃Law κ = PMF.pure 0)
    (hm₀ : m₀ κ ⟨0, hl⟩ ⟨0, hd⟩ = 0) (hm₁ : m₁ κ ⟨0, hl⟩ ⟨0, hd⟩ ≠ 0) :
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ)
          (bdlopT2ZeroDistinguisher κ))
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ)
          (bdlopT2ZeroDistinguisher κ)) = 1 := by
  have h0 := bdlopT2ZeroDistinguisher_eval_hiding n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ hl hd hr₁
    hr₂ hdeg
  have h1 := bdlopT2ZeroDistinguisher_eval_hiding n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ hl hd hr₁
    hr₂ hdeg
  simp only [hm₀, ↓reduceIte] at h0; simp only [hm₁, ↓reduceIte] at h1
  rw [Game.advantage, Game.succProbability, Game.succProbability, h0, h1]; simp

/-- Explicit `WithinDistinguisherControl` witness for `bdlopT2ZeroDistinguisher`. -/
theorem exists_withinControlProfile_bdlopT2Zero :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, WithinDistinguisherControl κ B bdlopT2ZeroDistinguisher :=
  exists_withinControlProfile_of_isPPTOn isPPT_bdlopT2ZeroDistinguisher

/-- Concrete finite-control refutation of uniform BDLOP hiding when `r₁ = r₂ = 0`,
`(k_s = 0 ∨ r₃ = 0)`, `m κ 0 0 = 0`, and `ε < 1 - (q κ)⁻¹`. -/
theorem not_bdlopHidingControlWithin_of_zeroHidingRand
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) (hq : 1 < q κ)
    (hr₁ : r₁Law κ = PMF.pure 0) (hr₂ : r₂Law κ = PMF.pure 0)
    (hdeg : k_s κ = 0 ∨ r₃Law κ = PMF.pure 0) (hm : m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hε : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      WithinDistinguisherControl κ B bdlopT2ZeroDistinguisher → ε κ B < 1 - (q κ : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun W k => distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m k)
        (W k))
      (fun W k => distinguishingGame (bdlopUniformEnsemble n_b l k_s d q k) (W k))
      WithinDistinguisherControl ε := by
  intro hind; obtain ⟨B, hpoly, hctrl⟩ := exists_withinControlProfile_bdlopT2Zero
  have hadv := (hind κ B bdlopT2ZeroDistinguisher (hctrl κ)).trans_lt (hε B hpoly (hctrl κ))
  rw [advantage_bdlopT2ZeroDistinguisher_eq n_b l k_s d q r₁Law r₂Law r₃Law m κ hl hd hq hr₁ hr₂
    hdeg hm] at hadv; exact lt_irrefl _ hadv

/-- Refutes asymptotic uniform BDLOP hiding when `r₁ = r₂ = 0`, `(k_s = 0 ∨ r₃ = 0)`,
`0 < l κ`, `0 < d κ`, `2 ≤ q κ`, and `m κ 0 0 = 0`. -/
theorem not_bdlopHiding_indistinguishable_of_zeroHidingRand
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hl : ∀ κ, 0 < l κ) (hd : ∀ κ, 0 < d κ) (hq : ∀ κ, 2 ≤ q κ)
    (hr₁ : ∀ κ, r₁Law κ = PMF.pure 0) (hr₂ : ∀ κ, r₂Law κ = PMF.pure 0)
    (hdeg : ∀ κ, k_s κ = 0 ∨ r₃Law κ = PMF.pure 0) (hm : ∀ κ, m κ ⟨0, hl κ⟩ ⟨0, hd κ⟩ = 0) :
    ¬ ComputationallyIndistinguishable
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m)
      (bdlopUniformEnsemble n_b l k_s d q) := by
  intro hind
  have hev : ∀ᶠ κ in Filter.atTop, Game.advantage
      (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ)
        (bdlopT2ZeroDistinguisher κ))
      (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ)
        (bdlopT2ZeroDistinguisher κ)) < 1 / 2 := by
    simpa using (hind bdlopT2ZeroDistinguisher isPPT_bdlopT2ZeroDistinguisher 0).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))
  obtain ⟨κ, hlt⟩ := hev.exists
  rw [advantage_bdlopT2ZeroDistinguisher_eq n_b l k_s d q r₁Law r₂Law r₃Law m κ (hl κ) (hd κ)
    (by have := hq κ; omega) (hr₁ κ) (hr₂ κ) (hdeg κ) (hm κ)] at hlt
  have hinv : (q κ : ℝ≥0)⁻¹ ≤ 1 / 2 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ≥0) < 2) (by exact_mod_cast hq κ)
  have h1 : (1 / 2 : ℝ≥0) + (q κ : ℝ≥0)⁻¹ ≤ 1 := by
    rw [add_comm]
    exact (add_le_add_left hinv (1 / 2)).trans_eq (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
  exact not_lt_of_ge (le_tsub_of_add_le_right h1) hlt

/-- Refutes asymptotic message-pair BDLOP hiding between `m₀` and `m₁` differing at `(0, 0)` when
`r₁ = r₂ = 0` and `(k_s = 0 ∨ r₃ = 0)`. -/
theorem not_bdlopHiding_pair_indistinguishable_of_zeroHidingRand
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hl : ∀ κ, 0 < l κ) (hd : ∀ κ, 0 < d κ)
    (hr₁ : ∀ κ, r₁Law κ = PMF.pure 0) (hr₂ : ∀ κ, r₂Law κ = PMF.pure 0)
    (hdeg : ∀ κ, k_s κ = 0 ∨ r₃Law κ = PMF.pure 0)
    (hm₀ : ∀ κ, m₀ κ ⟨0, hl κ⟩ ⟨0, hd κ⟩ = 0) (hm₁ : ∀ κ, m₁ κ ⟨0, hl κ⟩ ⟨0, hd κ⟩ ≠ 0) :
    ¬ ComputationallyIndistinguishable
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀)
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁) := by
  intro hind
  refine not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero ?_
  convert hind bdlopT2ZeroDistinguisher isPPT_bdlopT2ZeroDistinguisher using 2
  exact (advantage_bdlopT2ZeroDistinguisher_pair_eq_one n_b l k_s d q r₁Law r₂Law r₃Law
    m₀ m₁ _ (hl _) (hd _) (hr₁ _) (hr₂ _) (hdeg _) (hm₀ _) (hm₁ _)).symm

private def bdlopNatListParity (xs : List ℕ) : Bool :=
  xs.foldl (fun acc x => xor acc ((Nat.bits x).headD false)) false

@[fun_prop]
private theorem computableInPolyTime_bdlopNatListParity :
    ComputableInPolyTime bdlopNatListParity (encList encNat) encBool := by
  let step : Unit → Bool → ℕ → Bool := fun _ acc x => xor acc ((Nat.bits x).headD false)
  have hstep : ComputableInPolyTime (fun p : (Unit × Bool) × ℕ => step p.1.1 p.1.2 p.2)
      (encProd (encProd encUnit encBool) encNat) encBool := by
    have hbit : ComputableInPolyTime (fun n : ℕ => (Nat.bits n).headD false) encNat encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        (ComputableInPolyTime.of_eq fun _ => rfl)
    dsimp only [step]; polytime
  exact ComputableInPolyTime.foldlWith (encIn := encList encNat) (encA := encNat)
    (encB := encBool) (encL := encList encNat) (encP := encUnit)
    (ComputableInPolyTime.const ()) ComputableInPolyTime.id' (ComputableInPolyTime.const false)
    hstep (B := fun _ => 1) (by growth_poly) fun _ _ _ => by simp

/-- Parity-at-`1` word recognizer for encoded systematic BDLOP samples `(key, com)`: checks
whether both `key.A₂ 0 (n_b + l)` and `com.t₂ 0` evaluate to `0 (mod 2)` at `X = 1`. -/
def bdlopParityAtOneWord (n_b l d : ℕ) (w : List Bool) : Bool :=
  let outer := (Decoder.pair Decoder.bits Decoder.bits).decode w
  let keyPair := (Decoder.pair Decoder.bits Decoder.bits).decode outer.1
  let a₂Rows := (Decoder.list (Decoder.list Decoder.nat)).decode keyPair.2
  let comPair := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list (Decoder.list Decoder.nat))).decode outer.2
  let aPoly := (List.range d).map fun t => (a₂Rows.getD t []).getD ((n_b + l) * d) 0
  let tPoly := comPair.2.headD []
  !bdlopNatListParity aPoly && !bdlopNatListParity tPoly

/-- Uniform strict-PPT even-modulus parity-at-`1` BDLOP distinguisher reading `key.A₂[0][n_b + l]`
and `com.t₂[0]`. -/
@[expose] def bdlopParityAtOneDistinguisher (n_b l d : ℕ → ℕ) : Distinguisher :=
  fun κ w => pure (bdlopParityAtOneWord (n_b κ) (l κ) (d κ) w)

private theorem computableInPolyTime_bdlopParityAtOneWord (n_b l d : ℕ → ℕ)
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => bdlopParityAtOneWord (n_b p.1) (l p.1) (d p.1) p.2)
      (encProd encUnary encBits) encBool := by
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have _ := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list (Decoder.list Decoder.nat))).computableInPolyTime
  realize_ppt [bdlopParityAtOneWord]

/-- When parameter schedules `n_b`, `l`, and `d` are poly-time computable,
`bdlopParityAtOneDistinguisher` runs in uniform strict polynomial time. -/
theorem isPPT_bdlopParityAtOneDistinguisher (n_b l d : ℕ → ℕ)
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    IsPPT encBool (bdlopParityAtOneDistinguisher n_b l d) :=
  (computableInPolyTime_bdlopParityAtOneWord n_b l d hn_b hl hd).isPPTOn

private lemma bdlop_foldl_parity_ofFn (d q : ℕ) [NeZero q] (h2 : 2 ∣ q)
    (v : Fin d → ZMod q) :
    (bdlopNatListParity (List.ofFn fun i : Fin d => (v i).val)).toNat =
      (ModuleLWE.evalMod2 q d h2 (Negacyclic.ofCoeffs v)).val := by
  have hbits (n : ℕ) : (((Nat.bits n).headD false).toNat : ZMod 2) = (n : ZMod 2) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hne : n.div2 = 0 → n.bodd = true := fun hdiv => by
        have h2d := Nat.bodd_add_div2 n; rw [hdiv, mul_zero, add_zero] at h2d
        cases hb : n.bodd <;> simp_all
      have hnb : Nat.bits n = n.bodd :: Nat.bits n.div2 := by
        conv_lhs => rw [← Nat.bit_bodd_div2 n, Nat.bits_append_bit n.div2 n.bodd hne]
      rw [hnb, List.headD_cons, ← ZMod.natCast_mod n 2, Nat.mod_two_of_bodd]
  have hfold : ∀ (xs : List ℕ) (init : Bool),
      ((xs.foldl (fun acc x => xor acc ((Nat.bits x).headD false)) init).toNat : ZMod 2) =
        (init.toNat : ZMod 2) + (xs.map (Nat.cast : ℕ → ZMod 2)).sum := fun xs => by
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; rw [List.foldl_cons, ih]
      have hxor : ((xor init ((Nat.bits x).headD false)).toNat : ZMod 2) =
          (init.toNat : ZMod 2) + (x : ZMod 2) := by
        rw [← hbits x]; cases init <;> cases (Nat.bits x).headD false <;> decide
      rw [hxor, List.map_cons, List.sum_cons, add_assoc]
  have hmod : ((bdlopNatListParity (List.ofFn fun i : Fin d => (v i).val)).toNat : ZMod 2) =
      ModuleLWE.evalMod2 q d h2 (Negacyclic.ofCoeffs v) := by
    unfold bdlopNatListParity; rw [hfold, List.map_ofFn, List.sum_ofFn]
    simp only [Bool.toNat_false, Nat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((v i).val : ZMod 2) = ZMod.castHom h2 (ZMod 2) (Negacyclic.ofCoeffs v |>.coeffs i)
    rw [← map_natCast (ZMod.castHom h2 (ZMod 2)) (v i).val, ZMod.natCast_zmod_val]
  cases hfl : bdlopNatListParity (List.ofFn fun i : Fin d => (v i).val) <;>
    · rw [hfl] at hmod; rw [← hmod]; decide

private lemma bdlopParityAtOneWord_encode {n_b l k_s d q : ℕ} [NeZero q]
    (hl : 0 < l) (hd : 0 < d) (hk : 0 < k_s) (h2 : 2 ∣ q)
    (key : BDLOPKey d q n_b l (n_b + (l + k_s))) (com : BDLOPCommitment d q n_b l) :
    bdlopParityAtOneWord n_b l d
        (encProd encBits encBits (encodeBDLOPKey key, encodeBDLOPCom com)) =
      (decide (ModuleLWE.evalMod2 q d h2
          (Negacyclic.ofCoeffs (key.A₂ ⟨0, hl⟩ ⟨n_b + l, by omega⟩)) = 0) &&
        decide (ModuleLWE.evalMod2 q d h2
          (Negacyclic.ofCoeffs (com.t₂ ⟨0, hl⟩)) = 0)) := by
  have haPoly : (List.range d).map (fun t => (Decoder.nat.list.list.decode
      (ModuleSIS.encodeMatrix key.A₂) |>.getD t []).getD ((n_b + l) * d) 0) =
      List.ofFn fun t : Fin d => (key.A₂ ⟨0, hl⟩ ⟨n_b + l, by omega⟩ t).val := by
    rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.nat.list.list.decode_enc,
      List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun t => ?_)
    have hrow : finProdFinEquiv ((⟨0, hl⟩ : Fin l), t) = ⟨t.val, by nlinarith [t.isLt]⟩ := by
      ext; simp [finProdFinEquiv]
    have hcol : finProdFinEquiv ((⟨n_b + l, by omega⟩ : Fin (n_b + (l + k_s))), ⟨0, hd⟩) =
        ⟨(n_b + l) * d, Nat.mul_lt_mul_of_pos_right (by omega : n_b + l < n_b + (l + k_s)) hd⟩ := by
      ext; simp [finProdFinEquiv]; ring
    rw [List.getD_ofFn_of_lt _ (by nlinarith [t.isLt]), List.getD_ofFn_of_lt _
      (Nat.mul_lt_mul_of_pos_right (by omega : n_b + l < n_b + (l + k_s)) hd)]
    rw [← hrow, ← hcol, expandModuleMatrix_apply]
    simp [Cslib.rotMatrix, show (⟨0, hd⟩ : Fin d) ≤ t from Nat.zero_le _]
  have htPoly : (List.ofFn fun j : Fin l => List.ofFn fun i : Fin d => (com.t₂ j i).val).headD [] =
      List.ofFn fun i : Fin d => (com.t₂ ⟨0, hl⟩ i).val := by
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [hl]
  have hbool (flag : Bool) (z : ZMod 2) (h : flag.toNat = z.val) : (!flag) = decide (z = 0) := by
    fin_cases z <;> cases flag <;> first | exact absurd h (by decide) | rfl
  unfold bdlopParityAtOneWord
  simp only [encodeBDLOPKey, encodeBDLOPCom, Decoder.decode_enc]
  rw [haPoly, htPoly]
  exact congrArg₂ (· && ·)
    (hbool _ _ (bdlop_foldl_parity_ofFn d q h2 _))
    (hbool _ _ (bdlop_foldl_parity_ofFn d q h2 _))

private lemma bind_uniform_mat_col {l k_s d q : ℕ} [NeZero q] (hl : 0 < l) (hk : 0 < k_s)
    {α : Type} (f : Negacyclic (ZMod q) d → PMF α) :
    (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).bind
        (fun A => f (Negacyclic.ofCoeffs (A ⟨0, hl⟩ ⟨0, hk⟩))) =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind f := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let e : Matrix (Fin (l' + 1)) (Fin (k' + 1)) (Fin d → ZMod q) ≃
      Negacyclic (ZMod q) d × ((Fin k' → Fin d → ZMod q) ×
        (Fin l' → Fin (k' + 1) → Fin d → ZMod q)) :=
    ((Matrix.of.symm.trans
      (Fin.insertNthEquiv (fun _ => Fin (k' + 1) → Fin d → ZMod q) 0).symm).trans
      ((Fin.insertNthEquiv (fun _ => Fin d → ZMod q) 0).symm.prodCongr (Equiv.refl _))).trans
        ((Equiv.prodAssoc _ _ _).trans (Negacyclic.coeffsEquiv.symm.prodCongr (Equiv.refl _)))
  have hm : (PMF.uniformOfFintype (Matrix (Fin (l' + 1)) (Fin (k' + 1)) (Fin d → ZMod q))).map
      (fun A => Negacyclic.ofCoeffs (A ⟨0, hl⟩ ⟨0, hk⟩)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) := by
    have hcomp : (fun A : Matrix (Fin (l' + 1)) (Fin (k' + 1)) (Fin d → ZMod q) =>
        Negacyclic.ofCoeffs (A ⟨0, hl⟩ ⟨0, hk⟩)) = Prod.fst ∘ e := rfl
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_prod_map_fst]
  rw [← hm, PMF.bind_map]
  rfl

private lemma bind_uniform_com_t2_row0 {n_b l d q : ℕ} [NeZero q] (hl : 0 < l) {α : Type}
    (f : Negacyclic (ZMod q) d → PMF α) :
    (PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).bind
        (fun com => f (Negacyclic.ofCoeffs (com.t₂ ⟨0, hl⟩))) =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind f := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  let e1 : BDLOPCommitment d q n_b (l' + 1) ≃
      (Fin (l' + 1) → Fin d → ZMod q) × (Fin n_b → Fin d → ZMod q) :=
    { toFun := fun c => (c.t₂, c.t₁)
      invFun := fun p => ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let e : BDLOPCommitment d q n_b (l' + 1) ≃
      Negacyclic (ZMod q) d × ((Fin l' → Fin d → ZMod q) × (Fin n_b → Fin d → ZMod q)) :=
    ((e1.trans ((Fin.insertNthEquiv (fun _ => Fin d → ZMod q) 0).symm.prodCongr
      (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)).trans
      (Negacyclic.coeffsEquiv.symm.prodCongr (Equiv.refl _))
  have hm : (PMF.uniformOfFintype (BDLOPCommitment d q n_b (l' + 1))).map
      (fun com => Negacyclic.ofCoeffs (com.t₂ ⟨0, hl⟩)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) := by
    have hcomp : (fun com : BDLOPCommitment d q n_b (l' + 1) =>
        Negacyclic.ofCoeffs (com.t₂ ⟨0, hl⟩)) = Prod.fst ∘ e := rfl
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_prod_map_fst]
  rw [← hm, PMF.bind_map]
  rfl

private lemma bdlopSystematicKey_A2_col0 {n_b l k_s d q : ℕ} (hl : 0 < l) (hk : 0 < k_s)
    (A₁_r : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_r : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    (bdlopSystematicKey A₁_r A₂_r).A₂ ⟨0, hl⟩ ⟨n_b + l, by omega⟩ = A₂_r ⟨0, hl⟩ ⟨0, hk⟩ := by
  rw [show (⟨n_b + l, by omega⟩ : Fin (n_b + (l + k_s))) =
    Fin.natAdd n_b (Fin.natAdd l ⟨0, hk⟩) from by ext; rfl]
  simp only [bdlopSystematicKey, Fin.append_right]

private lemma bdlopParityAtOneDistinguisher_eval_hiding
    (n_b l d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) (h2 : 2 ∣ q κ) :
    distinguishingGame (bdlopHidingEnsemble n_b l (fun _ => 1) d q r₁Law (fun _ => PMF.pure 0)
      r₃Law 0 κ) (bdlopParityAtOneDistinguisher n_b l d κ) true = (1 / 2 : ℝ≥0∞) := by
  have hev (A₁_right : Matrix (Fin (n_b κ)) (Fin (l κ + 1)) (Fin (d κ) → ZMod (q κ)))
      (A₂_right : Matrix (Fin (l κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)))
      (r₁ : Fin (n_b κ) → Fin (d κ) → ZMod (q κ))
      (r₃ : Fin 1 → Fin (d κ) → ZMod (q κ)) :
      bdlopParityAtOneWord (n_b κ) (l κ) (d κ)
        (encProd encBits encBits
          (encodeBDLOPKey (bdlopSystematicKey A₁_right A₂_right),
            encodeBDLOPCom (bdlopCommit (bdlopSystematicKey A₁_right A₂_right)
              (Fin.append r₁ (Fin.append 0 r₃)) 0))) =
        decide (ModuleLWE.evalMod2 (q κ) (d κ) h2
          (Negacyclic.ofCoeffs (A₂_right ⟨0, hl⟩ 0)) = 0) := by
    rw [bdlopParityAtOneWord_encode hl hd Nat.zero_lt_one h2]
    have ht₂ : Negacyclic.ofCoeffs ((bdlopCommit (bdlopSystematicKey A₁_right A₂_right)
        (Fin.append r₁ (Fin.append 0 r₃)) 0).t₂ ⟨0, hl⟩) =
        Negacyclic.ofCoeffs (A₂_right ⟨0, hl⟩ 0) * Negacyclic.ofCoeffs (r₃ 0) := by
      rw [bdlop_commit_t2_eq]
      change Negacyclic.ofCoeffs
        (0 + ∑ j : Fin 1, negacyclicMul (A₂_right ⟨0, hl⟩ j) (r₃ j) + 0) = _
      rw [zero_add, add_zero, Fin.sum_univ_one, Negacyclic.ofCoeffs_negacyclicMul]
    rw [bdlopSystematicKey_A2_col0 hl Nat.zero_lt_one, ht₂, ModuleLWE.evalMod2_mul]
    by_cases ha :
        ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (A₂_right ⟨0, hl⟩ 0)) = 0 <;>
      simp [ha]
  simp only [distinguishingGame_eq_bind, bdlopHidingEnsemble, bdlopSystematicKeyLaw, pmf_norm,
    Function.comp_def, bdlopParityAtOneDistinguisher, ProbComp.eval_pure, Pi.zero_apply]
  simp_rw [hev, PMF.bind_const]
  change ((PMF.uniformOfFintype (Matrix (Fin (l κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)))).bind
      fun A => PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2
        (Negacyclic.ofCoeffs (A ⟨0, hl⟩ ⟨0, Nat.zero_lt_one⟩)) = 0))) true = _
  rw [bind_uniform_mat_col hl Nat.zero_lt_one
    (fun a => PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 a = 0)))]
  exact ModuleLWE.uniform_evalMod2_zero_prob (d κ) (q κ) hd h2

private lemma bdlopParityAtOneDistinguisher_eval_uniform
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) (hk : 0 < k_s κ) (h2 : 2 ∣ q κ) :
    distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ)
      (bdlopParityAtOneDistinguisher n_b l d κ) true = (1 / 4 : ℝ≥0∞) := by
  simp only [distinguishingGame_eq_bind, bdlopUniformEnsemble, bdlopSystematicKeyLaw, pmf_norm,
    Function.comp_def, bdlopParityAtOneDistinguisher, ProbComp.eval_pure,
    bdlopParityAtOneWord_encode hl hd hk h2]
  have hcom (A₂_r : Matrix (Fin (l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ))) :
      ((PMF.uniformOfFintype (BDLOPCommitment (d κ) (q κ) (n_b κ) (l κ))).bind fun com =>
        PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2
            (Negacyclic.ofCoeffs (A₂_r ⟨0, hl⟩ ⟨0, hk⟩)) = 0) &&
          decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (com.t₂ ⟨0, hl⟩)) = 0))) =
      (PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun b =>
        PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2
            (Negacyclic.ofCoeffs (A₂_r ⟨0, hl⟩ ⟨0, hk⟩)) = 0) &&
          decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 b = 0)) :=
    bind_uniform_com_t2_row0 hl fun b => PMF.pure
      (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2
          (Negacyclic.ofCoeffs (A₂_r ⟨0, hl⟩ ⟨0, hk⟩)) = 0) &&
        decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 b = 0))
  simp_rw [bdlopSystematicKey_A2_col0 hl hk, hcom, PMF.bind_const]
  rw [bind_uniform_mat_col hl hk (fun a => (PMF.uniformOfFintype _).bind fun b =>
      PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 a = 0) &&
        decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 b = 0))), PMF.bind_apply]
  have hstep (a : Negacyclic (ZMod (q κ)) (d κ)) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun b =>
        PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 a = 0) &&
          decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 b = 0))) true =
        PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 a = 0)) true * (1 / 2 : ℝ≥0∞) := by
    by_cases ha : ModuleLWE.evalMod2 (q κ) (d κ) h2 a = 0
    · simp only [ha, decide_true, Bool.true_and, PMF.pure_apply, ↓reduceIte, one_mul]
      exact ModuleLWE.uniform_evalMod2_zero_prob (d κ) (q κ) hd h2
    · simp [ha]
  simp_rw [hstep, ← mul_assoc, ENNReal.tsum_mul_right, ← PMF.bind_apply,
    ModuleLWE.uniform_evalMod2_zero_prob (d κ) (q κ) hd h2, one_div]
  rw [← ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-- Exact `1 / 4` hiding advantage of `bdlopParityAtOneDistinguisher` when `k_s = 1`, `2 ∣ q`,
`0 < l κ`, `0 < d κ`, `r₂Law = PMF.pure 0`, `m = 0`, and `r₁Law, r₃Law` are arbitrary. -/
theorem advantage_bdlopParityAtOneDistinguisher_eq_quarter
    (n_b l d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) (h2 : 2 ∣ q κ) :
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble n_b l (fun _ => 1) d q r₁Law
          (fun _ => PMF.pure 0) r₃Law 0 κ) (bdlopParityAtOneDistinguisher n_b l d κ))
        (distinguishingGame (bdlopUniformEnsemble n_b l (fun _ => 1) d q κ)
          (bdlopParityAtOneDistinguisher n_b l d κ)) =
      1 / 4 := by
  have hh := bdlopParityAtOneDistinguisher_eval_hiding n_b l d q r₁Law r₃Law κ hl hd h2
  have hu := bdlopParityAtOneDistinguisher_eval_uniform n_b l (fun _ => 1) d q κ hl hd
    Nat.zero_lt_one h2
  have hle : (1 / 4 : ℝ≥0) ≤ 1 / 2 := NNReal.coe_le_coe.mp (by norm_num)
  rw [Game.advantage, Game.succProbability, Game.succProbability, hh, hu,
    show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.toNNReal_coe,
    show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.toNNReal_coe,
    NNReal.nnDist_eq, tsub_eq_zero_of_le hle, max_eq_left (by simp)]
  exact NNReal.coe_injective (by simp only [NNReal.coe_sub hle]; norm_num)

/-- Concrete finite-control refutation of uniform BDLOP hiding when `k_s = 1`, `2 ∣ q`,
`r₂ = 0`, `m = 0`, and `ε < 1 / 4`, even for arbitrary `r₁` and `r₃`. -/
theorem not_bdlopHidingControlWithin_of_evenMod_zeroR2
    (n_b l d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hlp : ComputableInPolyTime l encUnary encUnary)
    (hdp : ComputableInPolyTime d encUnary encUnary)
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) (h2 : 2 ∣ q κ) {ε : ℕ → ControlProfile → ℝ≥0}
    (hε : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      WithinDistinguisherControl κ B (bdlopParityAtOneDistinguisher n_b l d) → ε κ B < 1 / 4) :
    ¬ Game.IndistinguishableWithin
      (fun W k => distinguishingGame (bdlopHidingEnsemble n_b l (fun _ => 1) d q r₁Law
        (fun _ => PMF.pure 0) r₃Law 0 k) (W k))
      (fun W k => distinguishingGame (bdlopUniformEnsemble n_b l (fun _ => 1) d q k) (W k))
      WithinDistinguisherControl ε := by
  intro hind
  obtain ⟨B, hpoly, hctrl⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_bdlopParityAtOneDistinguisher n_b l d hn_b hlp hdp)
  have hadv := (hind κ B (bdlopParityAtOneDistinguisher n_b l d) (hctrl κ)).trans_lt
    (hε B hpoly (hctrl κ))
  rw [advantage_bdlopParityAtOneDistinguisher_eq_quarter n_b l d q r₁Law r₃Law κ hl hd h2] at hadv
  exact lt_irrefl _ hadv

/-- Refutes asymptotic uniform BDLOP hiding when `k_s = 1`, `2 ∣ q κ`, `r₂ = 0`, `m = 0`, and
`n_b, l, d` are poly-time schedules, even for arbitrary `r₁` and `r₃`. -/
theorem not_bdlopHiding_indistinguishable_of_evenMod_zeroR2
    (n_b l d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hlp : ComputableInPolyTime l encUnary encUnary)
    (hdp : ComputableInPolyTime d encUnary encUnary)
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (hl : ∀ κ, 0 < l κ) (hd : ∀ κ, 0 < d κ) (h2 : ∀ κ, 2 ∣ q κ) :
    ¬ ComputationallyIndistinguishable
      (bdlopHidingEnsemble n_b l (fun _ => 1) d q r₁Law (fun _ => PMF.pure 0) r₃Law 0)
      (bdlopUniformEnsemble n_b l (fun _ => 1) d q) := by
  intro hind; refine not_negligible_const (c := (1 / 4 : ℝ≥0)) (by norm_num) ?_
  convert hind (bdlopParityAtOneDistinguisher n_b l d)
    (isPPT_bdlopParityAtOneDistinguisher n_b l d hn_b hlp hdp) using 2
  exact (advantage_bdlopParityAtOneDistinguisher_eq_quarter n_b l d q r₁Law r₃Law _ (hl _)
    (hd _) (h2 _)).symm

end ConcreteBreaks

end Cslib.Crypto
