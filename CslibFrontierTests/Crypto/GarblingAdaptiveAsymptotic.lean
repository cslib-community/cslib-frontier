/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Primitives.Garbling.AdaptiveAsymptotic
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PMFSwap

/-!
# Tests for uniform strict-PPT adaptive `Prv1` garbling reductions

Positive instantiations (`constAdaptiveScheme` satisfying `Prv1` simulation indistinguishability
with uniform strict-PPT `constAdaptiveSim`, gaining `PrvSimSecureUniversal`, `PrvSimSecure`, and
`PrvIndSecure` via `prvSimSecureUniversal_of_prv1`, `prvSimSecure_of_prv1`, and
`prvIndSecure_of_prv1`, plus concrete `isPPT_prvSimToPrv1` and `isPPTOn_prv1SimulatorToPrv`
checks) and a negative nonvacuity counterexample (`leakyAdaptiveScheme` broken by the lifted
uniform strict-PPT selective distinguisher `prvSimToPrv1 ∘ leakySelectiveDistinguisher` with
advantage at least `1 / 2` against every stateful `Prv1Simulator`).
-/

public section

namespace CslibFrontierTests.Crypto.GarblingAdaptiveAsymptotic

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ## Positive instance: constant empty garbling -/

/-- A valid, efficient garbling scheme over `ℕ` whose garbled outputs are always empty and whose
semantics is constant `[false]`. -/
def constAdaptiveScheme : Scheme ℕ where
  inLen := id
  outLen _ := 1
  size := id
  ev _ _ := [false]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode _ _ := []
  evalGarbled _ _ := []
  decode _ Y := if Y == [] then some [false] else none

/-- Efficiency witness for `constAdaptiveScheme`. -/
theorem constAdaptiveScheme_isEfficient : constAdaptiveScheme.IsEfficient encUnary where
  inLen := ComputableInPolyTime.id'
  outLen := ComputableInPolyTime.const 1
  coins := ComputableInPolyTime.const 0
  gb := ComputableInPolyTime.const (⟨[], [], []⟩ : Scheme.Garbled)
  encode := ComputableInPolyTime.const []
  evalGarbled := ComputableInPolyTime.const []
  decode := by polytime [constAdaptiveScheme]
  ev := ComputableInPolyTime.const [false]

/-- Constant-output stateful `Prv1Simulator` returning empty garblings `(⟨[], []⟩, ())` and `[]`. -/
def constAdaptiveSim : ℕ → Prv1Simulator ℕ Unit := fun _ =>
  { garble := fun _ => pure (⟨[], []⟩, ())
    input := fun _ _ => pure [] }

/-- Uniform strict-PPT witness for `constAdaptiveSim`. -/
theorem isPPT_constAdaptiveSim : Prv1Simulator.IsPPT encUnary encUnit constAdaptiveSim where
  garble := by ppt [constAdaptiveSim]
  input := by ppt [constAdaptiveSim]

/-- For every adaptive adversary `A`, `constAdaptiveScheme` and `constAdaptiveSim` have identical
real and simulated `Prv1` distributions, hence advantage `0`. -/
theorem constAdaptive_advantage_zero {σ τ : Type} (k : ℕ) (A : Prv1Adversary ℕ σ τ) :
    prv1Advantage constAdaptiveScheme (SideInfo.circ constAdaptiveScheme) k
      (constAdaptiveSim k) A = 0 := by
  have hexp :
      ProbComp.eval (prv1Experiment constAdaptiveScheme (SideInfo.circ constAdaptiveScheme) k
        (constAdaptiveSim k) A false) =
      ProbComp.eval (prv1Experiment constAdaptiveScheme (SideInfo.circ constAdaptiveScheme) k
        (constAdaptiveSim k) A true) := by
    simp [prv1Experiment, constAdaptiveSim, Scheme.garble, Scheme.coins,
      constAdaptiveScheme]
  rw [prv1Advantage, Experiment.advantage, hexp, Game.advantage_self]

/-- `constAdaptiveScheme` gains `PrvSimSecureUniversal` via `prvSimSecureUniversal_of_prv1`. -/
theorem constAdaptiveScheme_prvSimSecureUniversal :
    constAdaptiveScheme.PrvSimSecureUniversal (SideInfo.circ constAdaptiveScheme)
      encUnary encUnary :=
  prvSimSecureUniversal_of_prv1 isPPT_constAdaptiveSim fun _ _ _ _ A _ =>
    negligible_of_le negligible_zero fun k => (constAdaptive_advantage_zero k (A k)).le

/-- `constAdaptiveScheme` gains `PrvSimSecure` via `prvSimSecure_of_prv1`. -/
theorem constAdaptiveScheme_prvSimSecure :
    constAdaptiveScheme.PrvSimSecure (SideInfo.circ constAdaptiveScheme) encUnary encUnary :=
  prvSimSecure_of_prv1 fun _ _ _ _ A _ =>
    ⟨Unit, encUnit, constAdaptiveSim, isPPT_constAdaptiveSim,
      negligible_of_le negligible_zero fun k => (constAdaptive_advantage_zero k (A k)).le⟩

/-- `constAdaptiveScheme` gains `PrvIndSecure` via `prvIndSecure_of_prv1`. -/
theorem constAdaptiveScheme_prvIndSecure :
    constAdaptiveScheme.PrvIndSecure (SideInfo.circ constAdaptiveScheme) encUnary :=
  prvIndSecure_of_prv1 (SideInfo.circ_compatible _) constAdaptiveScheme_isEfficient .id'
    fun _ _ _ _ A _ =>
      ⟨Unit, constAdaptiveSim,
        negligible_of_le negligible_zero fun k => (constAdaptive_advantage_zero k (A k)).le⟩

/-- Concrete nontrivial selective adversary querying `⟨k, List.replicate k true⟩`. -/
def sampleSelectiveAdversary : ℕ → PrvSimAdversary ℕ Unit := fun k =>
  { choose := fun _ => pure (⟨k, List.replicate k true⟩, ())
    guess := fun _ V => pure (V.isSome) }

/-- Uniform strict-PPT certificate for `sampleSelectiveAdversary`. -/
theorem isPPT_sampleSelectiveAdversary :
    TwoStage.IsPPT encUnit (encQuery ℕ encUnary) (encSilentOption encPrvView) encBool encUnit
      sampleSelectiveAdversary where
  choose := by ppt [sampleSelectiveAdversary]
  guess := by ppt [sampleSelectiveAdversary]

/-- Direct instantiation of `isPPT_prvSimToPrv1` and `isPPTOn_prv1SimulatorToPrv`. -/
theorem sampleSelective_prv1_check (k : ℕ) :
    Prv1Adversary.IsPPT encUnary (encProd encBits encUnit) (encPrvSimToPrv1State Unit encUnit)
      (fun m => prvSimToPrv1 (sampleSelectiveAdversary m)) ∧
    IsPPTOn (encProd encUnary (encProd encBits encUnary)) encPrvView
      (fun ⟨m, y, φ⟩ => prv1SimulatorToPrv (constAdaptiveSim m) y φ) ∧
    prvSimAdvantage constAdaptiveScheme (SideInfo.circ constAdaptiveScheme) k
        (prv1SimulatorToPrv (constAdaptiveSim k)) (sampleSelectiveAdversary k) =
      prv1Advantage constAdaptiveScheme (SideInfo.circ constAdaptiveScheme) k
        (constAdaptiveSim k) (prvSimToPrv1 (sampleSelectiveAdversary k)) :=
  ⟨isPPT_prvSimToPrv1 isPPT_sampleSelectiveAdversary,
    isPPTOn_prv1SimulatorToPrv isPPT_constAdaptiveSim,
    prvSimAdvantage_prv1SimulatorToPrv_eq _ _ k _ _⟩

/-! ## Non-vacuity counterexample: leaky scheme broken via `prvSimToPrv1` -/

/-- A scheme over `ℕ` whose `ev` outputs `[]` while `encode` reveals the plaintext `x` verbatim. -/
def leakyAdaptiveScheme : Scheme ℕ where
  inLen := id
  outLen _ := 0
  size := id
  ev _ _ := []
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode _ x := x
  evalGarbled _ _ := []
  decode _ _ := some []

/-- Efficiency witness for `leakyAdaptiveScheme`. -/
theorem leakyAdaptiveScheme_isEfficient : leakyAdaptiveScheme.IsEfficient encUnary where
  inLen := ComputableInPolyTime.id'
  outLen := ComputableInPolyTime.const 0
  coins := ComputableInPolyTime.const 0
  gb := ComputableInPolyTime.const (⟨[], [], []⟩ : Scheme.Garbled)
  encode := ComputableInPolyTime.snd encBits encBits
  evalGarbled := ComputableInPolyTime.const []
  decode := ComputableInPolyTime.const (some ([] : List Bool))
  ev := ComputableInPolyTime.const []

/-- A selective `prv.sim` adversary choosing a uniform random bit `b`, querying `(1, [b])`, and
testing whether the first bit of the garbled input (defaulting to `!b`) matches `b`. -/
noncomputable def leakySelectiveDistinguisher : ℕ → PrvSimAdversary ℕ Bool := fun _ =>
  { choose := fun _ => do
      let b ← ProbComp.uniform Bool
      pure (⟨1, [b]⟩, b)
    guess := fun b V => pure ((V.elim (!b) fun v => v.input.getD 0 (!b)) == b) }

/-- Uniform strict-PPT witness for `leakySelectiveDistinguisher`. -/
theorem isPPT_leakySelectiveDistinguisher :
    TwoStage.IsPPT encUnit (encQuery ℕ encUnary) (encSilentOption encPrvView) encBool encBool
      leakySelectiveDistinguisher where
  choose := by ppt [leakySelectiveDistinguisher]
  guess := by ppt [leakySelectiveDistinguisher]

/-- Lifting `leakySelectiveDistinguisher` via `prvSimToPrv1` yields a uniform strict three-stage
PPT adaptive adversary via `isPPT_prvSimToPrv1`. -/
theorem isPPT_prvSimToPrv1_leaky :
    Prv1Adversary.IsPPT encUnary (encProd encBits encBool) (encPrvSimToPrv1State Bool encBool)
      (fun k => prvSimToPrv1 (leakySelectiveDistinguisher k)) :=
  isPPT_prvSimToPrv1 isPPT_leakySelectiveDistinguisher

private theorem leaky_guess_uniform_le_half (v : Option PrvView) :
    Game.succProbability
        ((ProbComp.eval (ProbComp.uniform Bool)).bind fun b : Bool =>
          PMF.pure ((v.elim (!b) fun view => view.input.getD 0 (!b)) == b)) ≤
      (1 / 2 : ℝ≥0) := by
  have hle : ∀ (c : Bool),
      Game.succProbability ((ProbComp.eval (ProbComp.uniform Bool)).bind fun b : Bool =>
        PMF.pure (c == b)) ≤ (1 / 2 : ℝ≥0) := by
    intro c
    cases c <;> simp [Game.succProbability, ProbComp.eval_uniform, ENNReal.toNNReal_ofNat]
  cases v with
  | none =>
    simp [Game.succProbability, ProbComp.eval_uniform]
  | some view =>
    cases hxs : view.input with
    | nil =>
      simp [Game.succProbability, ProbComp.eval_uniform, hxs]
    | cons c cs =>
      simpa [hxs, List.getD_cons_zero] using hle c

/-- Against every stateful `Prv1Simulator` `S` (even unbounded), `prvSimToPrv1` applied to
`leakySelectiveDistinguisher` achieves `prv1Advantage` at least `1 / 2`. -/
theorem leakyAdaptive_prv1Advantage_ge_half {ρ : Type} (k : ℕ) (S : Prv1Simulator ℕ ρ) :
    (1 / 2 : ℝ≥0) ≤
      prv1Advantage leakyAdaptiveScheme (SideInfo.circ leakyAdaptiveScheme) k S
        (prvSimToPrv1 (leakySelectiveDistinguisher k)) := by
  have hreal :
      ProbComp.eval (prv1Experiment leakyAdaptiveScheme (SideInfo.circ leakyAdaptiveScheme) k S
        (prvSimToPrv1 (leakySelectiveDistinguisher k)) true) = PMF.pure true := by
    rw [eval_prv1Experiment_prvSimToPrv1]
    simp only [prvSimExperiment, leakySelectiveDistinguisher, leakyAdaptiveScheme,
      Scheme.prvView, Scheme.garble, Scheme.coins, ProbComp.eval_bind,
      ProbComp.eval_uniform, bind_assoc, pure_bind]
    refine .trans ?_ (PMF.bind_const (PMF.uniformOfFintype Bool) (PMF.pure true))
    congr 1 with b
    cases b <;> simp [BitString.eval_sampleList, BitString.uniformList_zero]
  have hsim_dist :
      ProbComp.eval (prv1Experiment leakyAdaptiveScheme (SideInfo.circ leakyAdaptiveScheme) k S
        (prvSimToPrv1 (leakySelectiveDistinguisher k)) false) =
      (ProbComp.eval (prv1SimulatorToPrv S [] 1)).bind fun view =>
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun b : Bool =>
          PMF.pure (view.input.getD 0 (!b) == b) := by
    rw [eval_prv1Experiment_prvSimToPrv1]
    simp only [prvSimExperiment, leakySelectiveDistinguisher, leakyAdaptiveScheme,
      SideInfo.circ, ProbComp.eval_bind, bind_assoc, pure_bind, List.length_singleton,
      id_eq, ↓reduceIte, Bool.false_eq_true, Option.elim_some, ProbComp.eval_pure]
    exact PMF.bind_comm _ _ _
  have hsim_le :
      Game.succProbability
        (ProbComp.eval (prv1Experiment leakyAdaptiveScheme (SideInfo.circ leakyAdaptiveScheme) k S
          (prvSimToPrv1 (leakySelectiveDistinguisher k)) false)) ≤ (1 / 2 : ℝ≥0) := by
    rw [hsim_dist, Game.succProbability, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    have hsum :
        (((ProbComp.eval (prv1SimulatorToPrv S [] 1)).bind fun view =>
          (ProbComp.eval (ProbComp.uniform Bool)).bind fun b : Bool =>
            PMF.pure (view.input.getD 0 (!b) == b)) true) =
          ∑' view, (ProbComp.eval (prv1SimulatorToPrv S [] 1)) view *
            ((ProbComp.eval (ProbComp.uniform Bool)).bind fun b : Bool =>
              PMF.pure (view.input.getD 0 (!b) == b)) true := by
      simp [PMF.bind_apply]
    rw [hsum]
    calc ∑' view, (ProbComp.eval (prv1SimulatorToPrv S [] 1)) view *
          ((ProbComp.eval (ProbComp.uniform Bool)).bind fun b : Bool =>
            PMF.pure (view.input.getD 0 (!b) == b)) true
        ≤ ∑' view, (ProbComp.eval (prv1SimulatorToPrv S [] 1)) view * (1 / 2 : ENNReal) := by
          refine tsum_le_tsum fun view => ?_
          refine mul_le_mul_right ?_ _
          have hv := ENNReal.coe_le_coe.mpr (leaky_guess_uniform_le_half (some view))
          rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hv
          exact hv.trans_eq (by norm_num)
      _ = (∑' view, (ProbComp.eval (prv1SimulatorToPrv S [] 1)) view) * (1 / 2 : ENNReal) :=
          ENNReal.tsum_mul_right
      _ = ((1 / 2 : ℝ≥0) : ENNReal) := by rw [PMF.tsum_coe, one_mul]; norm_num
  rw [← NNReal.coe_le_coe, prv1Advantage, Experiment.advantage, Game.coe_advantage, hreal]
  have h1 : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
    simp [Game.succProbability]
  have hs : (Game.succProbability (ProbComp.eval (prv1Experiment leakyAdaptiveScheme
      (SideInfo.circ leakyAdaptiveScheme) k S
      (prvSimToPrv1 (leakySelectiveDistinguisher k)) false)) : ℝ) ≤ 1 / 2 :=
    NNReal.coe_le_coe.mpr hsim_le
  rw [h1, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  linarith

/-- Non-vacuity: the uniform strict-PPT `Prv1` hypothesis of `prvSimSecure_of_prv1` fails for
`leakyAdaptiveScheme`, witnessed directly by `prvSimToPrv1 ∘ leakySelectiveDistinguisher`. -/
theorem not_prv1Secure_leakyAdaptiveScheme :
    ¬ (∀ (σ τ : Type) (encσ : σ ↪ List Bool) (encτ : τ ↪ List Bool)
        (A : ℕ → Prv1Adversary ℕ σ τ),
      Prv1Adversary.IsPPT encUnary encσ encτ A →
      ∃ (ρ : Type) (S : ℕ → Prv1Simulator ℕ ρ),
        Negligible fun k =>
          prv1Advantage leakyAdaptiveScheme (SideInfo.circ leakyAdaptiveScheme) k (S k) (A k)) := by
  intro hsec
  obtain ⟨ρ, S, hneg⟩ := hsec _ _ _ _ _ isPPT_prvSimToPrv1_leaky
  exact not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_le hneg fun k => leakyAdaptive_prv1Advantage_ge_half k (S k))

end CslibFrontierTests.Crypto.GarblingAdaptiveAsymptotic
