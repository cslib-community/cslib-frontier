/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable.ControlConcrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.SelfReduction.Family
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-Control Concrete Bounds and Refutations for Diffie–Hellman Self-Reductions

Provides concrete finite-control (`ControlTime.ControlProfile`) certificates, quantitative
worst-case-to-average-case `Game.SuccWithin` transfers, non-vacuous `< 1` parameter regimes,
asymptotic recovery, and concrete sharpness/necessity refutations for the word-level discrete
logarithm and typed CDH self-reductions of
`CslibFrontier/Crypto/Computational/DiffieHellman/SelfReduction/Family.lean`:

1. **Finite-control `ControlProfile` lifts:**
   * `selfReduceSteps`, `selfReduceControlProfile`, and `polynomiallyBounded_selfReduceSteps`
     record the exact explicit sequential step schedule and finite-control overhead profile for
     one-call sample-prepare-call-post self-reductions.
   * `exists_withinDiscreteLogControl_dlSelfReduceAdversary` and
     `exists_withinCDHControl_cdhSelfReduceAdversary` prove adversary-independent `(kGlue, sGlue,
     c, d)` finite-control lifts for `F.dlSelfReduceAdversary` (under `WithinDiscreteLogControl`)
     and `F.cdhSelfReduceAdversary` (under `WithinCDHControl`).
   * `exists_withinDiscreteLogControl_dlSelfReduceRetryAdversary` lifts any uniform strict PPT
     discrete-logarithm solver and unary polytime `invEps` schedule into `WithinDiscreteLogControl`
     for the amplified retry loop `F.dlSelfReduceRetryAdversary`.
2. **Concrete worst-case-to-average-case transfers and `< 1` regimes:**
   * `dlSelfReduceError`, `dlSelfReduceError_lt_one`, `discreteLog_succWithin_of_dlWorstCase`, and
     `discreteLog_of_dlWorstCase_controlWithin` transfer concrete `Game.SuccWithin` bounds on
     `F.dlWorstCaseGame` to `F.discreteLogGame` with `1 / 2 ^ n` sampling loss (`< 1` whenever
     `ε < 1 - 1 / 2 ^ n`), and recover `PrimeOrderGroupFamily.DiscreteLog`.
   * `cdhSelfReduceError`, `cdhSelfReduceError_lt_one`, `cdh_succWithin_of_cdhWorstCase`, and
     `cdh_of_cdhWorstCase_controlWithin` transfer concrete `Game.SuccWithin` bounds on
     `F.cdhWorstCaseGame` to `F.cdhGame` with `2 / 2 ^ n` sampling loss (`< 1` whenever
     `ε < 1 - 2 / 2 ^ n`), and recover `PrimeOrderGroupFamily.CDH`.
   * `dlSelfReduceRetry_error_lt_one` exhibits the non-vacuous `< 1` operating regime
     `2 * invEps n ≤ 2 ^ n` (`0 < invEps n`) for `dlSelfReduceRetryAdversary_error_le_pow`.
3. **Small-order worst-case refutations:**
   * `inv_le_succProbability_dlWorstCase_zeroGuesser`, `not_dlWorstCaseControlWithin_of_order_le`,
     and `not_dlWorstCase_of_order_le` show that when `(setup n).support` has order bounded by `M`,
     `F.dlSelfReduceAdversary F.dlogZeroGuesser` achieves worst-case success at least
     `(M : ℝ≥0)⁻¹ - 1 / 2 ^ n` on every instance choice `α`, refuting both finite-control
     `Game.SuccWithin` below `(M : ℝ≥0)⁻¹ - 1 / 2 ^ n` and asymptotic worst-case hardness.
   * `inv_le_succProbability_cdhGame_zeroGuesser`,
     `inv_le_succProbability_cdhWorstCase_zeroGuesser`, `not_cdhWorstCaseControlWithin_of_order_le`,
     and `not_cdhWorstCase_of_order_le` give the corresponding `(M : ℝ≥0)⁻¹ - 2 / 2 ^ n` refutations
     for `F.cdhWorstCaseGame`.
4. **Sharpness and necessity separations:**
   * `cdhLeftMaskAdversary`, `isPPT_cdhLeftMaskAdversary`, `cdhGenSpikeAdversary`,
     `isPPT_cdhGenSpikeAdversary`, `inv_le_succProbability_cdhGame_cdhGenSpikeAdversary`, and
     `succProbability_cdhWorstCase_cdhLeftMask_zeroRight` separate one-sided CDH masking
     (worst-case success `0` on `β = 0`) from two-sided `cdhSelfReduceAdversary` (worst-case
     success at least `(M : ℝ≥0)⁻¹ - 2 / 2 ^ n`).
   * `dlSelfReduceRetryAdversary_zero_eq_pure_nil`,
     `toOuterMeasure_dlSelfReduceRetryAdversary_zero_eq_zero`, and
     `succProbability_dlWorstCaseGame_retry_zero_at_zero` certify why the retry loop separates the
     nonempty-word event (`0` at `k = 0`) from the `α = 0` game event (`1` at `k = 0`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.selfReduceSteps`,
  `Cslib.Crypto.PrimeOrderGroupFamily.selfReduceControlProfile`: explicit step schedule and
  lifted `ControlProfile` for one-call sample-prepare-call-post self-reductions.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlSelfReduceError`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cdhSelfReduceError`: concrete worst-case-to-average-case
  error expressions with `1 / 2 ^ n` and `2 / 2 ^ n` sampling losses.
* `Cslib.Crypto.PrimeOrderGroupFamily.cdhLeftMaskAdversary`: one-sided CDH masking reduction
  (masking only the left input).
* `Cslib.Crypto.PrimeOrderGroupFamily.cdhGenSpikeAdversary`: explicit PPT CDH solver outputting
  `u` when `v = g` and `g` otherwise, separating one-sided from two-sided masking.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.polynomiallyBounded_selfReduceSteps`: polynomial closure of
  `selfReduceSteps`.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinDiscreteLogControl_dlSelfReduceAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinCDHControl_cdhSelfReduceAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinDiscreteLogControl_dlSelfReduceRetryAdversary`:
  finite-control `ControlProfile` certificates for the DL, CDH, and retry self-reductions.
* `Cslib.Crypto.PrimeOrderGroupFamily.discreteLog_succWithin_of_dlWorstCase`,
  `Cslib.Crypto.PrimeOrderGroupFamily.discreteLog_of_dlWorstCase_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cdh_succWithin_of_cdhWorstCase`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cdh_of_cdhWorstCase_controlWithin`: concrete `SuccWithin`
  transfers and asymptotic recovery from finite-control worst-case hardness.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlSelfReduceRetry_error_lt_one`: explicit `< 1`
  operating regime for amplified discrete-logarithm self-reduction.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_dlWorstCaseControlWithin_of_order_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_dlWorstCase_of_order_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_cdhWorstCaseControlWithin_of_order_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_cdhWorstCase_of_order_le`: small-order finite-control
  and asymptotic worst-case refutations.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_cdhWorstCase_cdhLeftMask_zeroRight`,
  `Cslib.Crypto.PrimeOrderGroupFamily.toOuterMeasure_dlSelfReduceRetryAdversary_zero_eq_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_dlWorstCaseGame_retry_zero_at_zero`:
  sharpness and necessity separations for two-sided CDH masking and nonempty-word retry accounting.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5.1 (Theorem 10.2 and Exercises 10.5–10.6, pp. 411–412, 424–425).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Crypto.Encryption Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_rightPublic_polyTime

/-! ### 1. Finite-control `ControlTime` lifts for DL and CDH self-reductions -/

/-- Step schedule achieved by sampling an exponent tuple (`2 * gluePoly c d`), keeping the input
and sample while preparing and running an oracle/subroutine (`twoStageStep1 c d t`), and
computing a deterministic postprocessing step (`gluePoly c d`). -/
@[expose] def selfReduceSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => 2 * gluePoly c d m) (seqTime (twoStageStep1 c d t) (gluePoly c d))

/-- Finite-control `ControlProfile` achieved by wrapping a subroutine at profile `B` with fixed
reduction overheads `(kGlue, sGlue, c, d)` inside `selfReduceSteps`. -/
@[expose] def selfReduceControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := selfReduceSteps c d B.profile

/-- `selfReduceSteps` preserves `PolynomiallyBounded` schedules. -/
theorem polynomiallyBounded_selfReduceSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (selfReduceSteps c d t) :=
  polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d))
    (polynomiallyBounded_seqTime (polynomiallyBounded_twoStageStep1 ht)
      (polynomiallyBounded_gluePoly c d))

/-- Generic adversary-independent finite-control composition for `sample` / `prepare` / `call` /
`post`. -/
private theorem exists_withinControlProfile_samplePrepPost
    {X S G R Out : Type}
    {encX : X ↪ List Bool} {encS : S ↪ List Bool} {encG : G ↪ List Bool}
    {encR : R ↪ List Bool} {encOut : Out ↪ List Bool}
    {samp : X → ProbComp S} {prep : X × S → G} {post : (X × S) × R → Out}
    (hsamp : IsPPTOn encX encS samp)
    (hprep : ComputableInPolyTime prep (encProd encX encS) encG)
    (hpost : ComputableInPolyTime post (encProd (encProd encX encS) encR) encOut) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (prog : G → ProbComp R),
        WithinControlProfile encG encR n B prog →
        WithinControlProfile encX encOut n (selfReduceControlProfile kGlue sGlue c d B)
          fun a => do
            let s ← samp a
            let r ← prog (prep (a, s))
            return post ((a, s), r) := by
  obtain ⟨t₁, s₁, c₁, d₁, _, _, hs⟩ := exists_keep_ppt_controlTime hsamp
  obtain ⟨t₂, s₂, c₂, d₂, _, _, hp⟩ := exists_keep_prep_controlTime hprep
  obtain ⟨t₃, s₃, c₃, d₃, _, _, hq⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  refine ⟨t₁ + t₂ + t₃ + 6, s₁ + s₂ + s₃ + compOverheadStates + compOverheadStates +
      compOverheadStates, c, d, by omega, by omega, fun n B prog hP => ?_⟩
  have hfirst : ComputesInControlTimeOn encX (encProd encX encS) t₁ s₁
      (fun a => 2 * gluePoly c d (encX a).length) (fun a => (fun s => (a, s)) <$> samp a) :=
    hs.mono le_rfl le_rfl fun _ =>
      Nat.mul_le_mul_left 2 (gluePoly_mono (by omega) (by omega) le_rfl)
  have hmid : ComputesInControlTimeOn (encProd encX encS) (encProd (encProd encX encS) encR)
      (B.tapes + t₂) (B.states + s₂)
      (fun z => twoStageStep1 c d B.profile (encProd encX encS z).length)
      (fun z => (fun r => (z, r)) <$> prog (prep z)) :=
    (hp hP).mono le_rfl le_rfl fun _ =>
      twoStageStep1_le (by omega) (by omega) (fun _ => le_rfl) _
  have hlast : ComputesInControlTimeOn (encProd (encProd encX encS) encR) encOut t₃ s₃
      (fun w => gluePoly c d (encProd (encProd encX encS) encR w).length)
      (fun w => pure (post w)) :=
    hq.mono le_rfl le_rfl fun _ => gluePoly_mono (by omega) (by omega) le_rfl
  have hinner := hmid.bind_seqTime (gluePoly_mono_right c d) hlast
  have hinner_mono : Monotone (seqTime (twoStageStep1 c d B.profile) (gluePoly c d)) :=
    seqTime_mono (twoStageStep1_mono c d B.profile) (gluePoly_mono_right c d)
  have hcomb := hfirst.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m) hinner_mono hinner
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun a => ?_
  · dsimp only [selfReduceControlProfile]; omega
  · dsimp only [selfReduceControlProfile]; omega
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
    Function.comp_def]

/-- **Adversary-independent finite-control lift for `dlSelfReduceAdversary`:** fixed overheads
`(kGlue, sGlue, c, d)` lift any `WithinDiscreteLogControl` bound on `adversary` to
`selfReduceControlProfile kGlue sGlue c d B` for `F.dlSelfReduceAdversary adversary`. -/
theorem exists_withinDiscreteLogControl_dlSelfReduceAdversary (F : PrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)),
        F.WithinDiscreteLogControl n B adversary →
        F.WithinDiscreteLogControl n (selfReduceControlProfile kGlue sGlue c d B)
          (F.dlSelfReduceAdversary adversary) := by
  let samp (x : ℕ × F.Desc × List Bool) : ProbComp ℕ := F.sampleExp x.1 x.2.1
  let prep (z : (ℕ × F.Desc × List Bool) × ℕ) : ℕ × F.Desc × List Bool :=
    (z.1.1, z.1.2.1,
      F.add (z.1.2.1, z.1.2.2, F.smul (z.1.2.1, z.2, F.encode z.1.2.1 (F.generator z.1.2.1))))
  let post (w : ((ℕ × F.Desc × List Bool) × ℕ) × List Bool) : List Bool :=
    Nat.bits (ofBits w.2 + (F.order w.1.1.2.1 - w.1.2 % F.order w.1.1.2.1))
  have hsamp : IsPPTOn F.encDiscreteLogInput encNat samp :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hprep : ComputableInPolyTime prep (encProd F.encDiscreteLogInput encNat)
      F.encDiscreteLogInput := by
    polytime [prep]
  have hpost : ComputableInPolyTime post
      (encProd (encProd F.encDiscreteLogInput encNat) encBits) encBits := by
    have _ : ComputableInPolyTime Nat.bits encNat encBits := .of_eq fun _ => rfl
    polytime [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_samplePrepPost hsamp hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA => ?_⟩
  exact (hmap n B (fun p => adversary p.1 p.2) hA).congr fun _ => rfl

/-- **Adversary-independent finite-control lift for `cdhSelfReduceAdversary`:** fixed overheads
`(kGlue, sGlue, c, d)` lift any `WithinCDHControl` bound on `adversary` to
`selfReduceControlProfile kGlue sGlue c d B` for `F.cdhSelfReduceAdversary adversary`. -/
theorem exists_withinCDHControl_cdhSelfReduceAdversary (F : PrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : F.CDHAdversary),
        F.WithinCDHControl n B adversary →
        F.WithinCDHControl n (selfReduceControlProfile kGlue sGlue c d B)
          (F.cdhSelfReduceAdversary adversary) := by
  let samp (x : F.CDHInput) : ProbComp (ℕ × ℕ) := do
    let ρ ← F.sampleExp x.secParam x.groupParameters
    let τ ← F.sampleExp x.secParam x.groupParameters
    return (ρ, τ)
  let prep (z : F.CDHInput × (ℕ × ℕ)) : F.CDHInput :=
    ⟨z.1.secParam, z.1.groupParameters,
      z.1.leftPublic + (z.2.1 : ZMod (F.order z.1.groupParameters)) •
        F.generator z.1.groupParameters,
      z.1.rightPublic + (z.2.2 : ZMod (F.order z.1.groupParameters)) •
        F.generator z.1.groupParameters⟩
  let post (w : (F.CDHInput × (ℕ × ℕ)) × List Bool) : List Bool :=
    F.add (w.1.1.groupParameters, w.2,
      F.encode w.1.1.groupParameters
        (-((w.1.2.2 : ZMod (F.order w.1.1.groupParameters)) • w.1.1.leftPublic) -
          (w.1.2.1 : ZMod (F.order w.1.1.groupParameters)) • w.1.1.rightPublic -
          ((w.1.2.1 * w.1.2.2 : ℕ) : ZMod (F.order w.1.1.groupParameters)) •
            F.generator w.1.1.groupParameters))
  have hsamp : IsPPTOn F.encCDHInput (encProd encNat encNat) samp := by
    have _ : IsPPTOn F.encCDHInput encNat
        (fun x : F.CDHInput => F.sampleExp x.secParam x.groupParameters) :=
      F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep (encProd F.encCDHInput (encProd encNat encNat))
      F.encCDHInput := by
    realize_ppt [prep]
  have hpost : ComputableInPolyTime post
      (encProd (encProd F.encCDHInput (encProd encNat encNat)) encBits) encBits := by
    have _ := F.computableInPolyTime_add
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_samplePrepPost hsamp hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA => ?_⟩
  refine (hmap n B (fun x => F.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.leftPublic x.rightPublic) hA).congr fun x => ?_
  simp only [cdhSelfReduceAdversary, samp, prep, post, pmf_norm, F.add_encode]
  refine congrArg (PMF.bind _) (funext fun ρ => congrArg (PMF.bind _) (funext fun τ =>
    congrArg (PMF.bind _) (funext fun w => congrArg PMF.pure (congrArg (F.encode _) ?_))))
  push_cast
  abel

/-- Any uniform strict PPT discrete-logarithm solver and unary polynomial-time `invEps` schedule
yield a fixed polynomially bounded `ControlProfile` for `F.dlSelfReduceRetryAdversary` under
`WithinDiscreteLogControl`. -/
theorem exists_withinDiscreteLogControl_dlSelfReduceRetryAdversary (F : PrimeOrderGroupFamily)
    {adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)} {invEps : ℕ → ℕ}
    (hA : IsPPTOn F.encDiscreteLogInput encBits fun input => adversary input.1 input.2)
    (hinvEps : ComputableInPolyTime invEps encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinDiscreteLogControl n B
        (F.dlSelfReduceRetryAdversary adversary fun n => n * (2 * invEps n)) :=
  exists_withinControlProfile_of_isPPTOn (F.isPPTOn_dlSelfReduceRetryAdversary_invEps hA hinvEps)

/-! ### 2. Concrete worst-case-to-average-case `SuccWithin` transfers and `< 1` regimes -/

/-- Concrete worst-case-to-average-case discrete-logarithm error bound: worst-case error at
lifted profile `selfReduceControlProfile kGlue sGlue c d B` plus `1 / 2 ^ n` sampling loss. -/
@[expose] noncomputable def dlSelfReduceError (ε : ℕ → ControlProfile → ℝ≥0)
    (kGlue sGlue c d n : ℕ) (B : ControlProfile) : ℝ≥0 :=
  ε n (selfReduceControlProfile kGlue sGlue c d B) + 1 / 2 ^ n

/-- Concrete `< 1` operating regime for `dlSelfReduceError`: whenever the lifted worst-case bound
satisfies `ε n (selfReduceControlProfile kGlue sGlue c d B) < 1 - 1 / 2 ^ n`, the total concrete
average-case bound is strictly below `1`. -/
theorem dlSelfReduceError_lt_one (ε : ℕ → ControlProfile → ℝ≥0) (kGlue sGlue c d n : ℕ)
    (B : ControlProfile)
    (hε : ε n (selfReduceControlProfile kGlue sGlue c d B) < 1 - 1 / 2 ^ n) :
    dlSelfReduceError ε kGlue sGlue c d n B < 1 :=
  lt_tsub_iff_right.mp hε

/-- **Concrete finite-control worst-case-to-average-case DL transfer:** any `Game.SuccWithin`
bound `ε` on `F.dlWorstCaseGame setup α` under `WithinDiscreteLogControl` yields fixed reduction
overheads `(kGlue, sGlue, c, d)` and a concrete `Game.SuccWithin` bound `dlSelfReduceError` on
`F.discreteLogGame setup`. -/
theorem discreteLog_succWithin_of_dlWorstCase (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (α : ∀ d : F.Desc, ZMod (F.order d))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hWC : Game.SuccWithin (F.dlWorstCaseGame setup α) (WithinDiscreteLogControl F) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F)
        (dlSelfReduceError ε kGlue sGlue c d) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    F.exists_withinDiscreteLogControl_dlSelfReduceAdversary
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adv hA => ?_⟩
  exact (F.succProbability_discreteLogGame_le_dlWorstCaseGame setup α adv n).trans
    (add_le_add (hWC n (selfReduceControlProfile kGlue sGlue c d B)
      (F.dlSelfReduceAdversary adv) (hmap n B adv hA)) le_rfl)

/-- Recover asymptotic `PrimeOrderGroupFamily.DiscreteLog` from a finite-control
`WithinDiscreteLogControl` bound on `F.dlWorstCaseGame setup α` that is negligible along every
polynomially bounded step profile. -/
theorem discreteLog_of_dlWorstCase_controlWithin (F : PrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} {α : ∀ d : F.Desc, ZMod (F.order d)}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hWC : Game.SuccWithin (F.dlWorstCaseGame setup α) (WithinDiscreteLogControl F) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.DiscreteLog setup := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hDL⟩ := F.discreteLog_succWithin_of_dlWorstCase setup α hWC
  refine F.discreteLog_of_controlWithin hDL fun B hB => ?_
  have h1 : Negligible fun n => ε n (selfReduceControlProfile kGlue sGlue c d B) :=
    hneg _ (polynomiallyBounded_selfReduceSteps hB)
  have h2 : Negligible fun n => (1 / 2 ^ n : ℝ≥0) := by
    simpa only [one_div, inv_pow] using negligible_geometric (ratio := 2⁻¹) (by norm_num)
  exact h1.add h2

/-- Concrete worst-case-to-average-case CDH error bound: worst-case error at lifted profile
`selfReduceControlProfile kGlue sGlue c d B` plus `2 / 2 ^ n` two-mask sampling loss. -/
@[expose] noncomputable def cdhSelfReduceError (ε : ℕ → ControlProfile → ℝ≥0)
    (kGlue sGlue c d n : ℕ) (B : ControlProfile) : ℝ≥0 :=
  ε n (selfReduceControlProfile kGlue sGlue c d B) + 2 / 2 ^ n

/-- Concrete `< 1` operating regime for `cdhSelfReduceError`: whenever
`ε n (selfReduceControlProfile kGlue sGlue c d B) < 1 - 2 / 2 ^ n`, the total concrete CDH error
bound is strictly below `1`. -/
theorem cdhSelfReduceError_lt_one (ε : ℕ → ControlProfile → ℝ≥0) (kGlue sGlue c d n : ℕ)
    (B : ControlProfile)
    (hε : ε n (selfReduceControlProfile kGlue sGlue c d B) < 1 - 2 / 2 ^ n) :
    cdhSelfReduceError ε kGlue sGlue c d n B < 1 :=
  lt_tsub_iff_right.mp hε

/-- **Concrete finite-control worst-case-to-average-case CDH transfer:** any `Game.SuccWithin`
bound `ε` on `F.cdhWorstCaseGame setup α β` under `WithinCDHControl` yields fixed reduction
overheads `(kGlue, sGlue, c, d)` and a concrete `Game.SuccWithin` bound `cdhSelfReduceError` on
`F.cdhGame setup`. -/
theorem cdh_succWithin_of_cdhWorstCase (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (α β : ∀ d : F.Desc, ZMod (F.order d))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hWC : Game.SuccWithin (F.cdhWorstCaseGame setup α β) (WithinCDHControl F) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (F.cdhGame setup) (WithinCDHControl F)
        (cdhSelfReduceError ε kGlue sGlue c d) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := F.exists_withinCDHControl_cdhSelfReduceAdversary
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adv hA => ?_⟩
  exact (F.succProbability_cdhGame_le_cdhWorstCaseGame setup α β adv n).trans
    (add_le_add (hWC n (selfReduceControlProfile kGlue sGlue c d B)
      (F.cdhSelfReduceAdversary adv) (hmap n B adv hA)) le_rfl)

/-- Recover asymptotic `PrimeOrderGroupFamily.CDH` from a finite-control `WithinCDHControl` bound on
`F.cdhWorstCaseGame setup α β` that is negligible along every polynomially bounded step profile. -/
theorem cdh_of_cdhWorstCase_controlWithin (F : PrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} {α β : ∀ d : F.Desc, ZMod (F.order d)}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hWC : Game.SuccWithin (F.cdhWorstCaseGame setup α β) (WithinCDHControl F) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.CDH setup := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hCDH⟩ := F.cdh_succWithin_of_cdhWorstCase setup α β hWC
  refine cdh_of_controlWithin hCDH fun B hB => ?_
  have h1 : Negligible fun n => ε n (selfReduceControlProfile kGlue sGlue c d B) :=
    hneg _ (polynomiallyBounded_selfReduceSteps hB)
  exact h1.add (by negligible)

/-- Concrete `< 1` operating regime for amplified DL self-reduction (`dlSelfReduceRetryAdversary`):
whenever `invEps n` is positive with `2 * invEps n ≤ 2 ^ n` (so `1 ≤ n`), and the base adversary
wins with probability at least `1 / invEps n` on `d`, the error probability of `n * (2 * invEps n)`
attempts is at most `(1 / 2) ^ n < 1` on every instance `α • g`. -/
theorem dlSelfReduceRetry_error_lt_one (F : PrimeOrderGroupFamily)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (invEps : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) (α : ZMod (F.order d)) (hpos : 0 < invEps n)
    (hmod : 2 * invEps n ≤ 2 ^ n)
    (hadv : 1 / (invEps n : ℝ) ≤
      Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d) adversary n)) :
    ((ProbComp.eval (F.dlSelfReduceRetryAdversary adversary (fun k => k * (2 * invEps k)) n
        (d, F.encode d (α • F.generator d)))).toOuterMeasure
        {out | out = [] ∨ (ofBits out : ZMod (F.order d)) ≠ α}).toReal < 1 := by
  have hle := F.dlSelfReduceRetryAdversary_error_le_pow adversary invEps n d α hadv
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmod))
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hmod
    omega
  have hpow : (1 / 2 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn
  exact hle.trans_lt hpow

/-! ### 3. Small-order concrete and asymptotic worst-case refutations -/

/-- Whenever every group in `(setup n).support` has order at most `M`, wrapping `F.dlogZeroGuesser`
with `F.dlSelfReduceAdversary` succeeds in `F.dlWorstCaseGame setup α` with probability at least
`(M : ℝ≥0)⁻¹ - 1 / 2 ^ n` for every worst-case instance family `α`. -/
theorem inv_le_succProbability_dlWorstCase_zeroGuesser (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (α : ∀ d : F.Desc, ZMod (F.order d)) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ - 1 / 2 ^ n ≤
      Game.succProbability
        (F.dlWorstCaseGame setup α (F.dlSelfReduceAdversary F.dlogZeroGuesser) n) := by
  have havg := F.inv_le_succProbability_discreteLogGame_zeroGuesser setup hM
  have hwc := F.succProbability_discreteLogGame_le_dlWorstCaseGame setup α F.dlogZeroGuesser n
  exact tsub_le_iff_right.mpr (havg.trans hwc)

/-- **Concrete small-order finite-control refutation for `dlWorstCaseGame`:** there exists a single
setup-independent polynomially bounded `ControlProfile` `B₀` such that whenever every group in
`(setup n).support` has order at most `M`, no `Game.SuccWithin (F.dlWorstCaseGame setup α)
(WithinDiscreteLogControl F) ε` bound with `ε n B₀ < (M : ℝ≥0)⁻¹ - 1 / 2 ^ n` can hold — for any
choice of worst-case instance family `α`. -/
theorem not_dlWorstCaseControlWithin_of_order_le (F : PrimeOrderGroupFamily) :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ (setup : ℕ → PMF F.Desc) (α : ∀ d : F.Desc, ZMod (F.order d))
        {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (∀ d ∈ (setup n).support, F.order d ≤ M) →
        ε n B₀ < (M : ℝ≥0)⁻¹ - 1 / 2 ^ n →
        ¬ Game.SuccWithin (F.dlWorstCaseGame setup α) (WithinDiscreteLogControl F) ε := by
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn F.isPPTOn_dlogZeroGuesser
  obtain ⟨kGlue, sGlue, c, d, _, _, hmap⟩ := F.exists_withinDiscreteLogControl_dlSelfReduceAdversary
  refine ⟨selfReduceControlProfile kGlue sGlue c d B, polynomiallyBounded_selfReduceSteps hB,
    fun setup α ε n M hM hlt hsec => ?_⟩
  have hle := hsec n (selfReduceControlProfile kGlue sGlue c d B)
    (F.dlSelfReduceAdversary F.dlogZeroGuesser) (hmap n B F.dlogZeroGuesser (hwB n))
  have hlb := F.inv_le_succProbability_dlWorstCase_zeroGuesser setup α hM
  exact not_lt_of_ge (hlb.trans hle) hlt

/-- **Asymptotic small-order refutation for `dlWorstCaseGame`:** whenever `(setup n).support`
contains only groups of order at most `M` for infinitely many `n`, a single uniform strict PPT
word-level solver achieves non-negligible success against `F.dlWorstCaseGame setup α` for every
worst-case instance choice `α`. -/
theorem not_dlWorstCase_of_order_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {M : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, F.order d ≤ M) :
    ∃ adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool),
      IsPPTOn F.encDiscreteLogInput encBits (fun input => adversary input.1 input.2) ∧
      ∀ α : ∀ d : F.Desc, ZMod (F.order d),
        ¬ Negligible fun n => Game.succProbability (F.dlWorstCaseGame setup α adversary n) := by
  refine ⟨F.dlSelfReduceAdversary F.dlogZeroGuesser,
    F.isPPTOn_dlSelfReduceAdversary F.isPPTOn_dlogZeroGuesser, fun α hneg => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hfreq.exists
  obtain ⟨d₀, hd₀⟩ := (setup n₀).support_nonempty
  have hM : 1 ≤ M := le_trans (F.prime_order d₀).pos (hn₀ d₀ hd₀)
  have hMpos : (0 : ℝ≥0) < (M : ℝ≥0)⁻¹ := by positivity
  have hten : Filter.Tendsto (fun n => (1 / 2 ^ n : ℝ≥0)) Filter.atTop (nhds 0) := by
    simpa only [one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat, pow_zero, one_mul] using
      (negligible_geometric (ratio := 2⁻¹) (by norm_num) 0)
  have hev1 : ∀ᶠ n in Filter.atTop, (1 / 2 ^ n : ℝ≥0) < (M : ℝ≥0)⁻¹ / 2 :=
    hten.eventually (gt_mem_nhds (by positivity))
  have hev2 : ∀ᶠ n in Filter.atTop,
      Game.succProbability (F.dlWorstCaseGame setup α
        (F.dlSelfReduceAdversary F.dlogZeroGuesser) n) < (M : ℝ≥0)⁻¹ / 2 := by
    simpa using (hneg 0).eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hnM, h1, h2⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
  have hlb := F.inv_le_succProbability_dlWorstCase_zeroGuesser setup α hnM
  have hbad : (M : ℝ≥0)⁻¹ ≤
      Game.succProbability (F.dlWorstCaseGame setup α
        (F.dlSelfReduceAdversary F.dlogZeroGuesser) n) + 1 / 2 ^ n :=
    tsub_le_iff_right.mp hlb
  exact not_lt_of_ge hbad ((add_lt_add h2 h1).trans_eq (add_halves _))

/-- Whenever every group in `(setup n).support` has order at most `M`, `F.dlToCDHAdversary
F.dlogZeroGuesser` wins `F.cdhGame setup` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_cdhGame_zeroGuesser (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability (F.cdhGame setup (F.dlToCDHAdversary F.dlogZeroGuesser) n) :=
  (F.inv_le_succProbability_discreteLogGame_zeroGuesser setup hM).trans
    (F.succProbability_discreteLogGame_le_cdhGame setup F.dlogZeroGuesser n)

/-- Whenever every group in `(setup n).support` has order at most `M`, wrapping `F.dlToCDHAdversary
F.dlogZeroGuesser` with `F.cdhSelfReduceAdversary` succeeds in `F.cdhWorstCaseGame setup α β` with
probability at least `(M : ℝ≥0)⁻¹ - 2 / 2 ^ n` for every `(α, β)`. -/
theorem inv_le_succProbability_cdhWorstCase_zeroGuesser (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (α β : ∀ d : F.Desc, ZMod (F.order d)) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ - 2 / 2 ^ n ≤
      Game.succProbability (F.cdhWorstCaseGame setup α β
        (F.cdhSelfReduceAdversary (F.dlToCDHAdversary F.dlogZeroGuesser)) n) := by
  have havg := F.inv_le_succProbability_cdhGame_zeroGuesser setup hM
  have hwc := F.succProbability_cdhGame_le_cdhWorstCaseGame setup α β
    (F.dlToCDHAdversary F.dlogZeroGuesser) n
  exact tsub_le_iff_right.mpr (havg.trans hwc)

/-- **Concrete small-order finite-control refutation for `cdhWorstCaseGame`:** there exists a
single setup-independent polynomially bounded `ControlProfile` `B₀` such that whenever every group
in `(setup n).support` has order at most `M`, no `Game.SuccWithin (F.cdhWorstCaseGame setup α β)
(WithinCDHControl F) ε` bound with `ε n B₀ < (M : ℝ≥0)⁻¹ - 2 / 2 ^ n` can hold — for any
choice of worst-case instance families `α, β`. -/
theorem not_cdhWorstCaseControlWithin_of_order_le (F : PrimeOrderGroupFamily) :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ (setup : ℕ → PMF F.Desc) (α β : ∀ d : F.Desc, ZMod (F.order d))
        {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (∀ d ∈ (setup n).support, F.order d ≤ M) →
        ε n B₀ < (M : ℝ≥0)⁻¹ - 2 / 2 ^ n →
        ¬ Game.SuccWithin (F.cdhWorstCaseGame setup α β) (WithinCDHControl F) ε := by
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn
    (F.isPPT_dlToCDHAdversary F.isPPTOn_dlogZeroGuesser)
  obtain ⟨kGlue, sGlue, c, d, _, _, hmap⟩ := F.exists_withinCDHControl_cdhSelfReduceAdversary
  refine ⟨selfReduceControlProfile kGlue sGlue c d B, polynomiallyBounded_selfReduceSteps hB,
    fun setup α β ε n M hM hlt hsec => ?_⟩
  have hle := hsec n (selfReduceControlProfile kGlue sGlue c d B)
    (F.cdhSelfReduceAdversary (F.dlToCDHAdversary F.dlogZeroGuesser))
    (hmap n B (F.dlToCDHAdversary F.dlogZeroGuesser) (hwB n))
  have hlb := F.inv_le_succProbability_cdhWorstCase_zeroGuesser setup α β hM
  exact not_lt_of_ge (hlb.trans hle) hlt

/-- **Asymptotic small-order refutation for `cdhWorstCaseGame`:** whenever `(setup n).support`
contains only groups of order at most `M` for infinitely many `n`, a single uniform strict PPT CDH
adversary achieves non-negligible success against `F.cdhWorstCaseGame setup α β` for every
worst-case instance choice `(α, β)`. -/
theorem not_cdhWorstCase_of_order_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {M : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, F.order d ≤ M) :
    ∃ adversary : F.CDHAdversary, adversary.IsPPT ∧
      ∀ α β : ∀ d : F.Desc, ZMod (F.order d),
        ¬ Negligible fun n => Game.succProbability (F.cdhWorstCaseGame setup α β adversary n) := by
  refine ⟨F.cdhSelfReduceAdversary (F.dlToCDHAdversary F.dlogZeroGuesser),
    F.isPPT_cdhSelfReduceAdversary (F.isPPT_dlToCDHAdversary F.isPPTOn_dlogZeroGuesser),
    fun α β hneg => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hfreq.exists
  obtain ⟨d₀, hd₀⟩ := (setup n₀).support_nonempty
  have hM : 1 ≤ M := le_trans (F.prime_order d₀).pos (hn₀ d₀ hd₀)
  have hMpos : (0 : ℝ≥0) < (M : ℝ≥0)⁻¹ := by positivity
  have hneg2 : Negligible fun n => (2 / 2 ^ n : ℝ≥0) := by negligible
  have hten : Filter.Tendsto (fun n => (2 / 2 ^ n : ℝ≥0)) Filter.atTop (nhds 0) := by
    simpa using hneg2 0
  have hev1 : ∀ᶠ n in Filter.atTop, (2 / 2 ^ n : ℝ≥0) < (M : ℝ≥0)⁻¹ / 2 :=
    hten.eventually (gt_mem_nhds (by positivity))
  have hev2 : ∀ᶠ n in Filter.atTop,
      Game.succProbability (F.cdhWorstCaseGame setup α β
        (F.cdhSelfReduceAdversary (F.dlToCDHAdversary F.dlogZeroGuesser)) n) <
        (M : ℝ≥0)⁻¹ / 2 := by
    simpa using (hneg 0).eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hnM, h1, h2⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
  have hlb := F.inv_le_succProbability_cdhWorstCase_zeroGuesser setup α β hnM
  have hbad : (M : ℝ≥0)⁻¹ ≤
      Game.succProbability (F.cdhWorstCaseGame setup α β
        (F.cdhSelfReduceAdversary (F.dlToCDHAdversary F.dlogZeroGuesser)) n) + 2 / 2 ^ n :=
    tsub_le_iff_right.mp hlb
  exact not_lt_of_ge hbad ((add_lt_add h2 h1).trans_eq (add_halves _))

/-! ### 4. Sharpness and necessity separations -/

/-- One-sided CDH masking reduction ([BonehShoup2023], Exercise 10.5): masks only the first
coordinate `u` with `σ • g` (`F.sampleExp`), calls `adversary` on `(u + σ • g, v)`, and subtracts
`σ • v`. Unlike two-sided `cdhSelfReduceAdversary`, leaving `v` unmasked fails on worst-case
instances with `v = 0` (`succProbability_cdhWorstCase_cdhLeftMask_zeroRight`). -/
@[expose] noncomputable def cdhLeftMaskAdversary (F : PrimeOrderGroupFamily)
    (adversary : F.CDHAdversary) : F.CDHAdversary :=
  fun n d u v => do
    let σ ← F.sampleExp n d
    let w ← adversary n d (u + (σ : ZMod (F.order d)) • F.generator d) v
    return w - (σ : ZMod (F.order d)) • v

/-- `F.cdhLeftMaskAdversary adversary` is uniform strict PPT whenever `adversary` is. -/
theorem isPPT_cdhLeftMaskAdversary (F : PrimeOrderGroupFamily) {adversary : F.CDHAdversary}
    (hA : adversary.IsPPT) : (F.cdhLeftMaskAdversary adversary).IsPPT := by
  have hcall : IsPPTOn (encProd F.encCDHInput encNat) encBits
      (fun p : F.CDHInput × ℕ => F.encode p.1.groupParameters <$>
        adversary p.1.secParam p.1.groupParameters
          (p.1.leftPublic + (p.2 : ZMod (F.order p.1.groupParameters)) •
            F.generator p.1.groupParameters)
          p.1.rightPublic) :=
    hA.preprocess (prepare := fun p : F.CDHInput × ℕ =>
      ⟨p.1.secParam, p.1.groupParameters,
        p.1.leftPublic + (p.2 : ZMod (F.order p.1.groupParameters)) •
          F.generator p.1.groupParameters,
        p.1.rightPublic⟩) (by realize_ppt)
  have key : IsPPTOn F.encCDHInput encBits fun x : F.CDHInput => do
      let σ ← F.sampleExp x.secParam x.groupParameters
      let z ← F.encode x.groupParameters <$> adversary x.secParam x.groupParameters
        (x.leftPublic + (σ : ZMod (F.order x.groupParameters)) • F.generator x.groupParameters)
        x.rightPublic
      return F.add (x.groupParameters, z, F.encode x.groupParameters
        (-((σ : ZMod (F.order x.groupParameters)) • x.rightPublic))) := by
    have _ := F.computableInPolyTime_add
    have _ : IsPPTOn F.encCDHInput encNat
        (fun x : F.CDHInput => F.sampleExp x.secParam x.groupParameters) :=
      F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
    realize_ppt
  refine key.congr fun x => ?_
  simp [cdhLeftMaskAdversary, F.add_encode, sub_eq_add_neg]

/-- Explicit PPT CDH adversary separating one-sided from two-sided masking: on `(u, v)`, it
returns `u` when `v = g` (solving `(a • g, g)` with probability `1`), and returns `g` otherwise
(wrong on every instance with `v = 0`). -/
@[expose] noncomputable def cdhGenSpikeAdversary (F : PrimeOrderGroupFamily) : F.CDHAdversary :=
  fun _ d u v =>
    pure (if F.encode d v = F.encode d (F.generator d) then u else F.generator d)

/-- `F.cdhGenSpikeAdversary` is uniform strict PPT. -/
theorem isPPT_cdhGenSpikeAdversary (F : PrimeOrderGroupFamily) : F.cdhGenSpikeAdversary.IsPPT := by
  have key : IsPPTOn F.encCDHInput encBits fun x : F.CDHInput =>
      pure (F.encode x.groupParameters
        (cond (decide (F.encode x.groupParameters x.rightPublic =
            F.encode x.groupParameters (F.generator x.groupParameters)))
          x.leftPublic (F.generator x.groupParameters))) :=
    ComputableInPolyTime.isPPTOn (by polytime)
  refine key.congr fun x => ?_
  simp only [cdhGenSpikeAdversary, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  congr 1
  by_cases h : F.encode x.groupParameters x.rightPublic =
      F.encode x.groupParameters (F.generator x.groupParameters) <;> simp [h]

/-- On any setup producing groups of order at most `M`, `F.cdhGenSpikeAdversary` wins `F.cdhGame
setup` with probability at least `(M : ℝ≥0)⁻¹` (indeed it solves every pair with `b = 1` with
probability `1`). -/
theorem inv_le_succProbability_cdhGame_cdhGenSpikeAdversary (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (F.cdhGame setup F.cdhGenSpikeAdversary n) := by
  classical
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [cdhGame, cdhExperiment, cdhGenSpikeAdversary, Game.withSetup, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, ENNReal.coe_natCast]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  have h1 : ∀ a : ZMod (F.order d),
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        PMF.pure (decide ((if F.encode d (b • F.generator d) = F.encode d (F.generator d)
          then a • F.generator d else F.generator d) = (a * b) • F.generator d))) true ≥
        (F.order d : ℝ≥0∞)⁻¹ := by
    intro a
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (1 : ZMod (F.order d)))
    simp [PMF.uniformOfFintype_apply, ZMod.card]
  calc (M : ℝ≥0∞)⁻¹
      ≤ (F.order d : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))
    _ = ∑ _ : ZMod (F.order d), (F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ ∑ a : ZMod (F.order d), (F.order d : ℝ≥0∞)⁻¹ *
          ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            PMF.pure (decide ((if F.encode d (b • F.generator d) = F.encode d (F.generator d)
              then a • F.generator d else F.generator d) = (a * b) • F.generator d))) true :=
      Finset.sum_le_sum fun a _ => by gcongr; exact h1 a
    _ = ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            PMF.pure (decide ((if F.encode d (b • F.generator d) = F.encode d (F.generator d)
              then a • F.generator d else F.generator d) = (a * b) • F.generator d))) true := by
      rw [PMF.bind_apply, tsum_fintype]
      simp [PMF.uniformOfFintype_apply, ZMod.card]

/-- **Failure of one-sided CDH masking:** leaving the second coordinate `v = 0` unmasked,
`F.cdhLeftMaskAdversary F.cdhGenSpikeAdversary` succeeds with probability `0` on
`F.cdhWorstCaseGame setup α (fun _ => 0)` for every `setup`, `α`, and `n` — whereas two-sided
`F.cdhSelfReduceAdversary F.cdhGenSpikeAdversary` succeeds with probability at least
`(M : ℝ≥0)⁻¹ - 2 / 2 ^ n` whenever `F.order d ≤ M` on `(setup n).support`. -/
theorem succProbability_cdhWorstCase_cdhLeftMask_zeroRight
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (α : ∀ d : F.Desc, ZMod (F.order d)) (n : ℕ) :
    Game.succProbability (F.cdhWorstCaseGame setup α (fun _ => 0)
      (F.cdhLeftMaskAdversary F.cdhGenSpikeAdversary) n) = 0 := by
  have heq : F.cdhWorstCaseGame setup α (fun _ => 0)
      (F.cdhLeftMaskAdversary F.cdhGenSpikeAdversary) n = PMF.pure false := by
    simp only [cdhWorstCaseGame, cdhLeftMaskAdversary, cdhGenSpikeAdversary, Game.withSetup,
      zero_smul, smul_zero, sub_zero, mul_zero]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun d _ => ?_).trans
      (PMF.bind_const _ _)
    have hne : F.encode d (0 : F.Carrier d) ≠ F.encode d (F.generator d) :=
      fun h => F.generator_ne_zero d (F.encode_injective d h).symm
    have hneq : F.generator d ≠ 0 := F.generator_ne_zero d
    simp only [hne, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_const, ProbComp.eval_map, PMF.pure_map, hneq, decide_false]
  rw [heq, Game.succProbability, PMF.pure_apply]
  simp

/-- Two-sided `cdhSelfReduceAdversary` on `F.cdhGenSpikeAdversary` succeeds on every worst-case
family `(α, β)` with probability at least `(M : ℝ≥0)⁻¹ - 2 / 2 ^ n` whenever every group in
`(setup n).support` has order at most `M`. -/
theorem inv_le_succProbability_cdhWorstCase_cdhGenSpikeAdversary (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (α β : ∀ d : F.Desc, ZMod (F.order d)) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ - 2 / 2 ^ n ≤
      Game.succProbability (F.cdhWorstCaseGame setup α β
        (F.cdhSelfReduceAdversary F.cdhGenSpikeAdversary) n) :=
  tsub_le_iff_right.mpr ((F.inv_le_succProbability_cdhGame_cdhGenSpikeAdversary setup hM).trans
    (F.succProbability_cdhGame_le_cdhWorstCaseGame setup α β
      F.cdhGenSpikeAdversary n))

/-- With `0` retry attempts (`k n = 0`), `F.dlSelfReduceRetryAdversary` reduces to the empty word
`PMF.pure []`. -/
theorem dlSelfReduceRetryAdversary_zero_eq_pure_nil (F : PrimeOrderGroupFamily)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) {k : ℕ → ℕ} {n : ℕ}
    (hk : k n = 0) (x : F.Desc × List Bool) :
    ProbComp.eval (F.dlSelfReduceRetryAdversary adversary k n x) = PMF.pure [] := by
  simp [dlSelfReduceRetryAdversary, hk, OracleComp.retry_zero]

/-- Sharpness of the nonempty-word event in `le_toOuterMeasure_dlSelfReduceRetryAdversary_one`:
when `k n = 0`, the nonempty-word probability `{out | out ≠ [] ∧ ...}` is `0` on every input. -/
theorem toOuterMeasure_dlSelfReduceRetryAdversary_zero_eq_zero (F : PrimeOrderGroupFamily)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) {k : ℕ → ℕ} {n : ℕ}
    (hk : k n = 0) (d : F.Desc) (α : ZMod (F.order d)) :
    (ProbComp.eval (F.dlSelfReduceRetryAdversary adversary k n
        (d, F.encode d (α • F.generator d)))).toOuterMeasure
        {out | out ≠ [] ∧ (ofBits out : ZMod (F.order d)) = α} = 0 := by
  rw [F.dlSelfReduceRetryAdversary_zero_eq_pure_nil adversary hk]
  simp [PMF.toOuterMeasure_pure_apply]

/-- Conversely, on the worst-case instance `α = 0`, `discreteLogGame` / `dlWorstCaseGame` reads the
empty failure word `[]` as exponent `0`, giving exact success probability `1` even when `k n = 0`
(making `0` attempts). -/
theorem succProbability_dlWorstCaseGame_retry_zero_at_zero (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool))
    {k : ℕ → ℕ} {n : ℕ} (hk : k n = 0) :
    Game.succProbability (F.dlWorstCaseGame setup (fun _ => 0)
      (F.dlSelfReduceRetryAdversary adversary k) n) = 1 := by
  have heq : F.dlWorstCaseGame setup (fun _ => 0)
      (F.dlSelfReduceRetryAdversary adversary k) n = PMF.pure true := by
    simp only [dlWorstCaseGame, discreteLogAdversary, Game.withSetup, ProbComp.eval_map,
      F.dlSelfReduceRetryAdversary_zero_eq_pure_nil adversary hk,
      PMF.pure_map, show (ofBits [] : ℕ) = 0 from rfl, Nat.cast_zero, decide_true,
      PMF.bind_const]
  rw [heq, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

end Cslib.Crypto.PrimeOrderGroupFamily
