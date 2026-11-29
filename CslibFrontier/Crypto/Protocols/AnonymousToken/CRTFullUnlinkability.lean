/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Additive divergence and the CRT batch simulation step for VOLE-ACT

This module extracts a distinguishing bound from one-sided multi-hiding comparisons, removes
private opening inputs from the sampled CRT fields after `G8.5`, and gives a conditional
composition step for the existing adaptive unlinkability experiment (`#7068`).

The batch games use key-fixed messages, independent openings per batch entry, and a shared `H5`.
The unlinkability experiment instead generates commitments adaptively, can reuse openings across
proofs, and does not expose a shared `H5` through its proof-oracle interface. The endpoint
comparisons of the composition step are obligations, not established FAEST reductions.

## Main definitions

* `voleCommitHidingFactor`: the multiplier from Lemma 10.24 for a 128-bit IV domain.
* `sampleDecoupledCRTBatch`, `g85SimulatorGame`: opening-free CRT field sampler and its batch game.
* `crtDecouplingCost`: the existing batch reduction's hiding, binding and IV-collision terms.
* `correctionOnlyBatchGame`: replacing the correction without dropping `H5` programming.

## Main results

* `advantage_le_of_multiplicative_comparisons`: additive distinguishing loss from accept/reject
  comparisons, including ideal-world programming failure.
* `voleCommitHidingFactor_sub_one_le`: a quadratic error bound for the small exponent.
* `multiplicative_two_has_constant_advantage`: a fair-bit counterexample to negligible loss.
* `g85Game_eq_simulator`: the `BadH5` and IV flags can be erased without changing the output law.
* `correctionOnlyBatchGame_can_change_advantage`: a counterexample to the raw batch ordering.
* `unlinkabilityExperiment_le_of_batch_comparisons`: conditional finite-game composition step.

## References

* [Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], §10.5.2, Lemma 10.24
  (pp. 90–95), and §10.10, Theorem 10.42 (pp. 115–120).
* [*VOLE-ACT*][VOLEACT2026], Initial Issuance, Spending, and Proof Status.
-/

public section

namespace Cslib.Crypto.AnonymousToken.CRTFullUnlinkability

open CRTDecoupling CRTHazard Unlinkability
open Probability
open scoped ENNReal NNReal

/-- Multiplicative term in [BaumEtAl2026FAEST] §10.5.2, Lemma 10.24 (p. 91), with `sHide` the
coefficient of `Q / 2^128` in the exponent. -/
@[expose] noncomputable def voleCommitHidingFactor (Q sHide : ℕ) : ℝ :=
  Real.exp ((Q : ℝ) * sHide / (2 : ℝ) ^ 128)

private theorem one_le_voleCommitHidingFactor (Q sHide : ℕ) :
    1 ≤ voleCommitHidingFactor Q sHide := by
  rw [voleCommitHidingFactor, Real.one_le_exp_iff]
  positivity

/-- For small `x = Q sHide / 2^128`, the divergence is bounded by `x + x²`, not by `x`. -/
theorem voleCommitHidingFactor_sub_one_le (Q sHide : ℕ)
    (hx : (Q : ℝ) * sHide / (2 : ℝ) ^ 128 ≤ 1) :
    let x := (Q : ℝ) * sHide / (2 : ℝ) ^ 128
    voleCommitHidingFactor Q sHide - 1 ≤ x + x ^ 2 := by
  intro x
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hx_abs : |x| ≤ 1 := by rwa [abs_of_nonneg hx_nonneg]
  have h := Real.abs_exp_sub_one_sub_id_le hx_abs
  change Real.exp x - 1 ≤ x + x ^ 2
  linarith only [h, le_abs_self (Real.exp x - 1 - x)]

private theorem advantage_le_of_output_comparisons (real ideal : Game) {ρ ε : ℝ}
    (hρ : 1 ≤ ρ)
    (hYes : (real.succProbability : ℝ) ≤ ρ * (ideal.succProbability : ℝ) + ε)
    (hNo : (real.failProbability : ℝ) ≤ ρ * (ideal.failProbability : ℝ) + ε) :
    (Game.advantage real ideal : ℝ) ≤ ρ - 1 + ε := by
  have total (g : Game) : (g.succProbability : ℝ) + (g.failProbability : ℝ) = 1 := by
    exact_mod_cast g.succProbability_add_failProbability
  have yesBound : (ideal.succProbability : ℝ) ≤ 1 := by
    exact_mod_cast ideal.succProbability_le_one
  have noBound : (ideal.failProbability : ℝ) ≤ 1 := by
    linarith [total ideal, NNReal.coe_nonneg ideal.succProbability]
  have hy := mul_le_mul_of_nonneg_left yesBound (sub_nonneg.mpr hρ)
  have hn := mul_le_mul_of_nonneg_left noBound (sub_nonneg.mpr hρ)
  rw [Game.coe_advantage, abs_le]
  constructor <;> nlinarith only [hYes, hNo, hy, hn, total real, total ideal]

/-- Additive conversion step for the one-sided comparisons in [BaumEtAl2026FAEST] §10.5.2,
Lemma 10.24, not a proof of the VOLECommit replacements. The real game does not have the ideal
programming failure: `ideal` returns `none` on that event. The comparison for the negated test
measures `some false`, not all outcomes other than `some true`. Both inequalities together imply
a two-world bound for the output in which failure is treated as rejection. -/
theorem advantage_le_of_multiplicative_comparisons (real : Game) (ideal : PMF (Option Bool))
    {ρ ε : ℝ} (hρ : 1 ≤ ρ)
    (hYes : (real.succProbability : ℝ) ≤
      ρ * (Game.succProbability (ideal.map (· == some true)) : ℝ) + ε)
    (hNo : (real.failProbability : ℝ) ≤
      ρ * (Game.succProbability (ideal.map (· == some false)) : ℝ) + ε) :
    (Game.advantage real (ideal.map (· == some true)) : ℝ) ≤ ρ - 1 + ε := by
  apply advantage_le_of_output_comparisons real _ hρ hYes
  have subset : (ideal.map (· == some false)) true ≤ (ideal.map (· == some true)) false := by
    simp only [PMF.map_apply]
    refine tsum_le_tsum fun x => ?_
    cases x with
    | none => simp
    | some b => cases b <;> simp
  have hsubset : (Game.succProbability (ideal.map (· == some false)) : ℝ) ≤
      (Game.failProbability (ideal.map (· == some true)) : ℝ) :=
    NNReal.coe_le_coe.mpr (ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) subset)
  exact hNo.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsubset (zero_le_one.trans hρ)) ε)

/-- A factor of two permits constant distinguishing advantage even with both tests and zero
additive error. The always-accept test on the left is compared to the uniform Boolean game. -/
theorem multiplicative_two_has_constant_advantage :
    let real : Game := PMF.pure true
    let ideal : Game := Probability.PMF.uniformOfFintype Bool
    (real.succProbability : ℝ) ≤ 2 * (ideal.succProbability : ℝ) ∧
    (real.failProbability : ℝ) ≤ 2 * (ideal.failProbability : ℝ) ∧
    (Game.advantage real ideal : ℝ) = 1 / 2 := by
  dsimp only
  rw [Game.coe_advantage]
  simp [Game.succProbability, Game.failProbability, Probability.PMF.uniformOfFintype_apply]
  norm_num [ENNReal.toNNReal_ofNat]

section Batch

variable {CommitKey C Nullifier Context IV : Type} {nMult lam nMask qTok : ℕ}

/-- Sample the masked correction and CRT gate table independently of openings, given the
public commitments and IV samplers. -/
@[expose] noncomputable def sampleDecoupledCRTBatch
    (com : Fin qTok → C) (ivGen : Fin qTok → ProbComp IV) :
    ProbComp (Fin qTok → CRTProofToken C IV nMult lam nMask) := do
  let d ← ProbComp.uniform (Fin qTok → Fin lam → ZMod 2)
  let iv ← samplePi qTok ivGen
  let cmult ← ProbComp.uniform (Fin qTok → Fin nMult → Fin nMask → ZMod 2)
  return fun j => ⟨com j, iv j, d j, cmult j⟩

/-- Run the batch CRT simulator. Openings are used to generate the commitments, not supplied to
`sampleDecoupledCRTBatch` or the unprogrammed `H5` handler. -/
@[expose] noncomputable def g85SimulatorGame [Fintype IV] [DecidableEq IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) : Game :=
  ProbComp.eval do
    let ck ← setup.Com.keyGen
    let h5 ← ProbComp.uniform (H5Query IV nMult lam → Fin nMask → ZMod 2)
    let r ← samplePi qTok (fun _ => setup.Com.openSample)
    let tokens ← sampleDecoupledCRTBatch (fun j => setup.Com.eval ck (setup.msgs ck j) (r j))
      (setup.ivGen ck)
    (setup.adv ck tokens).run (fun q => pure (h5 q))

private theorem g85_run_forget_bad [DecidableEq IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    (A : ProbOracleComp (H5Spec IV nMult lam nMask) Bool)
    (ck : CommitKey) (iv : Fin qTok → IV) (d r : Fin qTok → Fin lam → ZMod 2)
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) :
    (ProbComp.eval ((A.runState (g85HandlerP setup ck iv d r h5)).run false)).map Prod.fst =
      ProbComp.eval (A.run (fun q => pure (h5 q))) := by
  simp only [ProbOracleComp.eval_runState, g85HandlerP, ProbComp.eval_pure]
  have erase := ProbOracleComp.runWith_map_state
    (fun q bad => PMF.pure (h5 q, bad || isBadH5Query setup ck iv d r q))
    (fun q (s : Unit) => (PMF.pure (h5 q)).map (·, s))
    (fun _ => ()) (fun _ _ => by rw [PMF.pure_map, PMF.pure_map]) A false
  have h := congrArg (PMF.map Prod.fst) erase
  rw [ProbOracleComp.runWith_readOnly] at h
  have hmap (g : Game) : g.map (fun b => b) = g := PMF.map_id g
  simpa only [OracleComp.evalWith_eq_interpret, ProbOracleComp.eval_run, ProbComp.eval_pure,
    PMF.map_comp, Function.comp_def, hmap] using h

/-- Erasing the ghost events in `g85FullRun` gives exactly the opening-free CRT simulator on
public commitments, including adaptive `H5` queries made after the batch is delivered. -/
theorem g85Game_eq_simulator [Fintype IV] [DecidableEq IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) :
    g85Game setup = g85SimulatorGame setup := by
  simp only [g85Game, g85FullRun, g85SimulatorGame, sampleDecoupledCRTBatch, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun ck => ?_)
  refine congrArg (PMF.bind _) (funext fun h5 => ?_)
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  refine congrArg (PMF.bind _) (funext fun iv => ?_)
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact g85_run_forget_bad setup _ ck iv d r h5

/-- Concrete batch cost from `crtDecouple_advantage_le`; not a runtime or PPT certificate
(`#7068`). The hiding and binding experiments use the respective explicit `BadH5` reductions. -/
@[expose] noncomputable def crtDecouplingCost [Fintype IV] [DecidableEq IV] [DecidableEq C]
    [DecidableEq Nullifier] [DecidableEq Context] [NeZero qTok]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) : ℝ :=
  (qTok : ℝ) *
    ((Experiment.advantage
      (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) false)
      (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) true) : ℝ) +
      (Experiment.succProbability
        (setup.Com.toScheme.bindingExperiment (badH5BindingReduction setup)) : ℝ)) +
    g85IvCollisionProb setup

/-- The correction-only `G9` operation on the batch model: use a fresh uniform `d` in each
visible bundle while retaining the old table and `H5` correlation. This is not a model of the full
FAEST signature game ([BaumEtAl2026FAEST], §10.10, p. 118). -/
@[expose] noncomputable def correctionOnlyBatchGame [Fintype IV] [DecidableEq IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) : Game :=
  g8Game { setup with adv := fun ck tokens => do
    let d ← ProbOracleComp.sample (ProbComp.uniform (Fin qTok → Fin lam → ZMod 2))
    setup.adv ck (fun j => { tokens j with d := d j }) }

private noncomputable def knownOpeningSetup :
    G85Setup Unit (Fin 1 → ZMod 2) Unit Unit Unit 1 1 1 1 where
  Com := {
    keyGen := pure ()
    openSample := ProbComp.uniform (Fin 1 → ZMod 2)
    eval := fun _ _ r => r
  }
  msgs _ _ := ⟨(), (), 1⟩
  ivGen _ _ := pure ()
  baseLabel _ _ _ := 0
  adv _ tokens := do
    let t := tokens 0
    let h ← ProbOracleComp.query ⟨t.iv, 0, t.d + t.com⟩
    return decide (t.cmult 0 = h)

/-- In the raw-`H5` batch model, replacing just `d` need not preserve the joint law. With a known
opening, the `r`-first complementary-label query (`candidateLabel` at zero active label) always
recovers its table entry in `G8`, but not after independent resampling. The same label dependency
is used by `rFirst_breaks_witnessKnowingZK` for honest CRT tables and parity checks. The raw-table
separation below is a one-gate counterexample in the batch model, not an EUF-CMA attack. -/
theorem correctionOnlyBatchGame_can_change_advantage :
    ∃ setup : G85Setup Unit (Fin 1 → ZMod 2) Unit Unit Unit 1 1 1 1,
      0 < Game.advantage (g8Game setup) (correctionOnlyBatchGame setup) := by
  refine ⟨knownOpeningSetup, ?_⟩
  have cancel (r u : Fin 1 → ZMod 2) : (r + u) + r = u := by
    funext i
    exact (by decide : ∀ a b : ZMod 2, a + b + a = b) (r i) (u i)
  have hg8 : g8Game knownOpeningSetup = PMF.pure true := by
    let ivLaw := ProbComp.eval (samplePi 1 (fun _ => pure ()))
    have hmap : ivLaw.map (fun _ => true) = PMF.pure true := PMF.map_const _ _
    simpa [g8Game, knownOpeningSetup, cancel, PMF.bind_const, ivLaw] using hmap
  have rejected : false ∈ (correctionOnlyBatchGame knownOpeningSetup).support := by
    simp only [correctionOnlyBatchGame, g8Game, knownOpeningSetup, samplePi,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.pure_bind]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨fun q _ => q.label 0,
      Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨Fin.cases (0 : Fin 1 → ZMod 2) Fin.elim0, ?_, ?_⟩
    · exact (PMF.mem_support_bind_iff _ _ _).mpr
        ⟨0, Probability.PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
    -- Use a nonzero real offset: the active and complementary labels are distinct.
    refine (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨fun _ _ => 1, Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨0, Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    simp only [Pi.zero_apply, Fin.isValue, Pi.add_apply, add_zero, Nat.reduceAdd, Fin.cases_zero,
      PMF.support_pure, Set.mem_singleton_iff, false_eq_decide_iff]
    decide
  have hpos : 0 < (correctionOnlyBatchGame knownOpeningSetup false).toReal := by
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp rejected) (PMF.apply_ne_top _ _)
  rw [hg8, Game.advantage_pure_true_left]
  exact NNReal.coe_pos.mp (by simpa only [Game.coe_failProbability] using hpos)

private theorem advantage_triangle_real (g₀ g₁ g₂ : Game) :
    (Game.advantage g₀ g₂ : ℝ) ≤ Game.advantage g₀ g₁ + Game.advantage g₁ g₂ := by
  exact_mod_cast Game.advantage_triangle g₀ g₁ g₂

/-- Conditional composition step, not an adaptive FAEST simulation theorem (`#7068`).
`hStart` compares the adaptive real proof game to the real multi-hiding endpoint;
`hYes` and `hNo` supply Lemma 10.24-style accepting and rejecting comparisons there;
`hSetup` compares the ideal endpoint with the batch `G8`; and `hFinish` compares the
opening-free batch sampler with the adaptive simulated proof game for this issuer.
Only the batch CRT hop and additive conversion are discharged here. The commitment-hiding
factor uses the library's normalized two-world advantage and counts every commitment slot. -/
theorem unlinkabilityExperiment_le_of_batch_comparisons
    {PK Sig Target SK Proof State : Type} {preRounds challengeSpends : ℕ}
    [Fintype IV] [DecidableEq IV] [DecidableEq C] [DecidableEq Nullifier] [DecidableEq Context]
    [NeZero qTok]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    (nfGen : ProbComp Nullifier) (tag : C → ℕ → Target) (S : Signature.Scheme PK SK Target Sig)
    (bound : ℕ) (sys : ProverSystem CommitKey PK C Context Nullifier (Fin lam → ZMod 2) Sig Proof)
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends)
    (Q sHide : ℕ) (beforeHide : Game) (afterHide : PMF (Option Bool))
    {εStart εHide εSetup εFinish : ℝ}
    (hStart : (Game.advantage
      (multiProofZKRealGame setup.Com tag S bound sys
        (zkDistinguisher setup.Com nfGen tag S bound adv)) beforeHide : ℝ) ≤ εStart)
    (hYes : (beforeHide.succProbability : ℝ) ≤ voleCommitHidingFactor Q sHide *
      (Game.succProbability (afterHide.map (· == some true)) : ℝ) + εHide)
    (hNo : (beforeHide.failProbability : ℝ) ≤ voleCommitHidingFactor Q sHide *
      (Game.succProbability (afterHide.map (· == some false)) : ℝ) + εHide)
    (hSetup : (Game.advantage (afterHide.map (· == some true)) (g8Game setup) : ℝ) ≤ εSetup)
    (hFinish : (Game.advantage (g85SimulatorGame setup)
      (multiProofZKSimGame setup.Com tag S bound sys
        (zkDistinguisher setup.Com nfGen tag S bound adv)) : ℝ) ≤ εFinish) :
    (Game.advantage
      (unlinkabilityExperiment setup.Com nfGen tag S bound sys adv false)
      (unlinkabilityExperiment setup.Com nfGen tag S bound sys adv true) : ℝ) ≤
      2 * (εStart + (voleCommitHidingFactor Q sHide - 1 + εHide) + εSetup +
        crtDecouplingCost setup + εFinish) +
      2 * ((2 + preRounds + challengeSpends : ℕ) : ℝ) *
        (Experiment.advantage
          (setup.Com.toScheme.hidingExperiment
            (unlinkHidingReduction setup.Com nfGen tag S bound sys adv) false)
          (setup.Com.toScheme.hidingExperiment
            (unlinkHidingReduction setup.Com nfGen tag S bound sys adv) true) : ℝ) := by
  let dist := zkDistinguisher setup.Com nfGen tag S bound adv
  let real := multiProofZKRealGame setup.Com tag S bound sys dist
  let sim := multiProofZKSimGame setup.Com tag S bound sys dist
  let ideal := afterHide.map (· == some true)
  have hide := advantage_le_of_multiplicative_comparisons beforeHide afterHide
    (one_le_voleCommitHidingFactor Q sHide) hYes hNo
  have crt : (Game.advantage (g8Game setup) (g85SimulatorGame setup) : ℝ) ≤
      crtDecouplingCost setup := by
    rw [← g85Game_eq_simulator setup]
    exact crtDecouple_advantage_le setup
  have proofGap : (Game.advantage real sim : ℝ) ≤
      εStart + (voleCommitHidingFactor Q sHide - 1 + εHide) + εSetup +
        crtDecouplingCost setup + εFinish := by
    have step₁ := advantage_triangle_real real beforeHide sim
    have step₂ := advantage_triangle_real beforeHide ideal sim
    have step₃ := advantage_triangle_real ideal (g8Game setup) sim
    have step₄ := advantage_triangle_real (g8Game setup) (g85SimulatorGame setup) sim
    change (Game.advantage real beforeHide : ℝ) ≤ εStart at hStart
    change (Game.advantage beforeHide ideal : ℝ) ≤ _ at hide
    change (Game.advantage ideal (g8Game setup) : ℝ) ≤ εSetup at hSetup
    change (Game.advantage (g85SimulatorGame setup) sim : ℝ) ≤ εFinish at hFinish
    linarith only [step₁, step₂, step₃, step₄, hStart, hide, hSetup, crt, hFinish]
  exact (unlinkabilityExperiment_advantage_le setup.Com nfGen tag S bound sys adv).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left proofGap (show (0 : ℝ) ≤ 2 by norm_num)) _)

end Batch

end Cslib.Crypto.AnonymousToken.CRTFullUnlinkability
