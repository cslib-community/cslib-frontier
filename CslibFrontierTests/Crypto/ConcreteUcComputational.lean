/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.UniformNat

set_option linter.privateModule false

/-!
# Concrete tests for `ComputationalConcrete`, `ConcreteSecurity`, and `RuntimeConcrete`

Exercises concrete `WithinAuxLen` budgets on `BitString.sampleList`, empty-word `sampled`
collapse on a head-sensitive concrete run, length-monotone `CloseTo` and concrete-to-asymptotic
lifts (`Close`, `Witness`, `EmulatesOn`) on a concrete dyadic coin run and `silentProto`,
parameterized `1 / 4` and `3 / 8` sharpness bounds from `exists_sampled_exec_sharpness` and
`exists_runtime_concreteWitness_sharpness`, finite-control zero-state rejection, `WithinAuxLen` and
`Game.AttackResources` concrete-to-asymptotic lifts, `ConcreteWitness.hybrid` and
`ConcreteWitness.of_game_reduction`, and concrete `ROCommitment` / `CoinTossing` runtime bounds.
-/

namespace ConcreteUcComputationalTests

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Computational
open Turing.MultiTapeTM
open scoped ENNReal NNReal

private noncomputable def falseRun : Run := fun _ _ => pure false

private noncomputable def headBoolRun : Run := fun _ z => pure (decide (z.length > 0))

private noncomputable def emptySampler : Sampler := fun _ => pure []

private noncomputable def auxCoinRun : Run := fun k z =>
  if z = [] then pure false
  else (fun x => decide (x < 1)) <$> ProbComp.sampleBinaryNat k

private theorem closeTo_falseRun_auxCoinRun (k : ℕ) (z : List Bool) :
    CloseTo (falseRun k z).eval (auxCoinRun k z).eval
      ((((z.length : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞)) := by
  rw [Game.closeTo_iff_advantage_le]
  by_cases hz : z = []
  · simp [falseRun, auxCoinRun, hz]
  · have hpos_len : (1 : ℝ≥0) ≤ z.length := by
      exact_mod_cast Nat.pos_of_ne_zero (List.length_pos_iff.mpr hz).ne'
    have hpow_ne : NeZero (2 ^ k) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
    have htrue :
        ProbComp.eval ((fun x => decide (x < 1)) <$> ProbComp.sampleBinaryNat k) true =
          ((1 : ℝ≥0∞) / (2 ^ k : ℕ)) := by
      rw [ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp]
      simp [Function.comp_def]
    have hadv :
        Game.advantage (falseRun k z).eval (auxCoinRun k z).eval =
          (1 : ℝ≥0) / (2 : ℝ≥0) ^ k := by
      simp only [falseRun, auxCoinRun, hz, ↓reduceIte, ProbComp.eval_pure,
        Game.advantage_pure_false_left, Game.succProbability, htrue]
      have hdiv :
          (1 : ℝ≥0∞) / (2 ^ k : ℕ) = (((1 : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div (pow_ne_zero k two_ne_zero)]
        push_cast
        rfl
      rw [hdiv, ENNReal.toNNReal_coe]
    rw [hadv]
    exact div_le_div_of_nonneg_right hpos_len (pow_nonneg two_pos.le k)

example (k : ℕ) : WithinAuxLen k k BitString.sampleList := fun _ hz =>
  (BitString.length_of_mem_support_uniformList
    (by simpa only [BitString.eval_sampleList] using hz)).le

example : ∃ L : ℕ → ℕ, PolynomiallyBounded L ∧ ∀ k, WithinAuxLen k (L k) BitString.sampleList :=
  withinAuxLen_of_isPPTOn isPPTOn_sampleList

example (k : ℕ) : sampled headBoolRun emptySampler k = PMF.pure false := by
  have h0 : WithinAuxLen k 0 emptySampler := fun z hz => by
    simp only [emptySampler, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    simp [hz]
  rw [sampled_eq_eval_empty_of_withinAuxLen_zero headBoolRun h0]
  simp [headBoolRun]

example :
    Game.IndistinguishableWithin (sampled falseRun) (sampled auxCoinRun)
      WithinAuxLen (fun k len => (len : ℝ≥0) / (2 : ℝ≥0) ^ k) :=
  indistinguishableWithin_sampled_of_closeTo fun k _ _ hw z hz =>
    (closeTo_falseRun_auxCoinRun k z).mono
      (ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hw z hz))
        (pow_nonneg (zero_le : (0 : ℝ≥0) ≤ 2) k)))

example :
    Game.IndistinguishableWithin (sampled falseRun) (sampled auxCoinRun)
      WithinAuxLen (fun k len => (len : ℝ≥0) / (2 : ℝ≥0) ^ k) :=
  indistinguishableWithin_sampled_auxLen_of_closeTo
    (fun k _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
      (pow_nonneg (zero_le : (0 : ℝ≥0) ≤ 2) k))
    closeTo_falseRun_auxCoinRun

example : Close falseRun auxCoinRun :=
  Close.of_indistinguishableWithin_auxLen
    (ε := fun k len => (len : ℝ≥0) / (2 : ℝ≥0) ^ k)
    (indistinguishableWithin_sampled_auxLen_of_closeTo
      (fun k _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
        (pow_nonneg (zero_le : (0 : ℝ≥0) ≤ 2) k))
      closeTo_falseRun_auxCoinRun)
    (fun _ hL => hL.negligible_div_two_pow)

private def unitPort : WordPort Unit Unit := ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩

private def boolPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private def bitPartyPort : WordPort (Fin 1 × Bool) (Option Bool) := WordPort.party boolPort

private def bitNetPort : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) :=
  WordPort.sum bitPartyPort unitPort

private def silentProto : Protocol 1 Bool Bool Unit Unit := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun q s => match q with
    | .inl _ => pure (some false, s)
    | .inr _ => pure ((), s)
}

example :
    Witness bitPartyPort bitNetPort (Profile.all bitNetPort) (Profile.all bitNetPort)
      silentProto silentProto
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) :=
  Witness.of_indistinguishableWithin_auxLen
    (ε := fun _ _ _ _ => (0 : ℝ≥0))
    (by simpa using Adversary.isPPT_dummyAdversary 1 bitNetPort)
    (fun _ _ hz => hz)
    (fun _ _ _ => indistinguishableWithin_sampled_auxLen_of_closeTo
      (fun _ _ _ _ => le_rfl) fun _ _ => CloseTo.refl _)
    (fun _ _ _ _ _ => negligible_zero)

example :
    EmulatesOn bitPartyPort bitNetPort (Profile.all bitNetPort) (Profile.all bitNetPort)
      silentProto silentProto :=
  EmulatesOn.of_indistinguishableWithin_auxLen
    (ε := fun _ _ _ _ _ => (0 : ℝ≥0))
    (fun A hA => ⟨A, hA, fun _ _ hz => hz, fun _ _ _ =>
      indistinguishableWithin_sampled_auxLen_of_closeTo
        (fun _ _ _ _ => le_rfl) fun _ _ => CloseTo.refl _⟩)
    (fun _ _ _ _ _ _ _ => negligible_zero)

example :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (C : Finset (Fin 1))
      (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ len => if len = 0 then 0 else (1 : ℝ≥0) / 4) ∧
      (∃ draw : Sampler, IsPPTOn encUnary encBits draw ∧
        (∀ k, Game.advantage (sampled (exec X A C Z) draw k)
          (sampled (exec Y A C Z) draw k) = (1 : ℝ≥0) / 4)) ∧
      ¬ Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ _ => (1 : ℝ≥0) / 5) ∧
      ¬ Close (exec X A C Z) (exec Y A C Z) := by
  obtain ⟨X, Y, A, C, Z, _, hconc, draw, hppt, _, _, hadv, _, hnot, hnotClose⟩ :=
    exists_sampled_exec_sharpness 2 1 (by decide) (by decide)
  have hquarter : ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 = (1 : ℝ≥0) / 4 := by norm_num
  have hlt : ((1 : ℝ≥0) / 5) < ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 := by norm_num
  refine ⟨X, Y, A, C, Z, ?_, ⟨draw, hppt, fun k => (hadv k).trans hquarter⟩,
    hnot (fun _ _ => (1 : ℝ≥0) / 5) ⟨0, hlt⟩, hnotClose⟩
  simpa only [hquarter] using hconc

example :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (C : Finset (Fin 1))
      (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ len => if len = 0 then 0 else (3 : ℝ≥0) / 8) ∧
      (∃ draw : Sampler, IsPPTOn encUnary encBits draw ∧
        (∀ k, Game.advantage (sampled (exec X A C Z) draw k)
          (sampled (exec Y A C Z) draw k) = (3 : ℝ≥0) / 8)) ∧
      ¬ Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ _ => (1 : ℝ≥0) / 3) ∧
      ¬ Close (exec X A C Z) (exec Y A C Z) := by
  obtain ⟨X, Y, A, C, Z, _, hconc, draw, hppt, _, _, hadv, _, hnot, hnotClose⟩ :=
    exists_sampled_exec_sharpness 3 3 (by decide) (by decide)
  have heigth : ((3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 3 = (3 : ℝ≥0) / 8 := by norm_num
  have hlt : ((1 : ℝ≥0) / 3) < ((3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 3 := by norm_num
  refine ⟨X, Y, A, C, Z, ?_, ⟨draw, hppt, fun k => (hadv k).trans heigth⟩,
    hnot (fun _ _ => (1 : ℝ≥0) / 3) ⟨0, hlt⟩, hnotClose⟩
  simpa only [heigth] using hconc

/-! ### Concrete runtime sharpness, zero-state rejection, hybrids, and real UC clients -/

example : ¬ WithinSamplerControlTime 0 ⟨1, 0, 10⟩ BitString.sampleList :=
  not_withinSamplerControlTime_zero_states

example :
    ¬ WithinEnvControlTime bitPartyPort bitNetPort 0 3 1 ⟨1, 0, 10⟩
      (fun _ _ => pure false) :=
  not_withinEnvControlTime_zero_states

example :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (party : WordPort (Fin 1 × Bool) (Option Bool))
      (net : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      let A := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
      let p := ConcreteProfile.ofRuntime party net (Profile.all net) (fun _ => 3)
      ConcreteWitness p p X Y A A (fun _ r => r)
        (fun _ r => (r.env.steps : ℝ≥0) * ((1 : ℝ≥0) / 4)) ∧
      ∃ (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
        (draw : Sampler) (budget : ℕ → RuntimeBudget),
        Z.IsPPT party net ∧
        IsPPTOn encUnary encBits draw ∧
        RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, WithinRuntime party net κ (budget κ) Z draw) ∧
        (∀ κ, Game.advantage (sampled (exec X A ∅ Z) draw κ)
          (sampled (exec Y A ∅ Z) draw κ) = (1 : ℝ≥0) / 4) ∧
        (∀ Φ, ¬ ConcreteWitness p p X Y A A Φ (fun _ _ => (1 : ℝ≥0) / 5)) ∧
        ¬ Witness party net (Profile.all net) (Profile.all net) X Y A A := by
  obtain ⟨X, Y, party, net, hW, Z, draw, budget, hZ, hdraw, hpoly, _, hrun, hadv, _, hnot,
    hnotW⟩ := exists_runtime_concreteWitness_sharpness 2 1 (by decide) (by decide)
  have hquarter : ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 = (1 : ℝ≥0) / 4 := by norm_num
  have hlt : ((1 : ℝ≥0) / 5) < ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 := by norm_num
  refine ⟨X, Y, party, net, ?_, Z, draw, budget, hZ, hdraw, hpoly, hrun,
    fun κ => (hadv κ).trans hquarter, fun Φ => hnot Φ (fun _ _ => (1 : ℝ≥0) / 5) ⟨0, hlt⟩, hnotW⟩
  simpa only [hquarter] using hW

example :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (party : WordPort (Fin 1 × Bool) (Option Bool))
      (net : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      let A := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
      let p := ConcreteProfile.ofRuntime party net (Profile.all net) (fun _ => 3)
      ConcreteWitness p p X Y A A (fun _ r => r)
        (fun _ r => (r.env.steps : ℝ≥0) * ((3 : ℝ≥0) / 8)) ∧
      ∃ (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
        (draw : Sampler) (budget : ℕ → RuntimeBudget),
        Z.IsPPT party net ∧
        IsPPTOn encUnary encBits draw ∧
        RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, WithinRuntime party net κ (budget κ) Z draw) ∧
        (∀ κ, Game.advantage (sampled (exec X A ∅ Z) draw κ)
          (sampled (exec Y A ∅ Z) draw κ) = (3 : ℝ≥0) / 8) ∧
        (∀ Φ, ¬ ConcreteWitness p p X Y A A Φ (fun _ _ => (1 : ℝ≥0) / 3)) ∧
        ¬ Witness party net (Profile.all net) (Profile.all net) X Y A A := by
  obtain ⟨X, Y, party, net, hW, Z, draw, budget, hZ, hdraw, hpoly, _, hrun, hadv, _, hnot,
    hnotW⟩ := exists_runtime_concreteWitness_sharpness 3 3 (by decide) (by decide)
  have heigth : ((3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 3 = (3 : ℝ≥0) / 8 := by norm_num
  have hlt : ((1 : ℝ≥0) / 3) < ((3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 3 := by norm_num
  refine ⟨X, Y, party, net, ?_, Z, draw, budget, hZ, hdraw, hpoly, hrun,
    fun κ => (hadv κ).trans heigth, fun Φ => hnot Φ (fun _ _ => (1 : ℝ≥0) / 3) ⟨0, hlt⟩, hnotW⟩
  simpa only [heigth] using hW

private def zeroPhase : Game.OnlinePhaseResources := ⟨0, 0⟩

private def zeroLedger : Game.OnlinePhaseLedger :=
  ⟨zeroPhase, zeroPhase, zeroPhase, zeroPhase, zeroPhase, zeroPhase, zeroPhase,
    zeroPhase, zeroPhase, zeroPhase, zeroPhase, zeroPhase, zeroPhase⟩

private def zeroExecRes : Game.AttackExecutionResources :=
  ⟨0, 0, 0, zeroLedger, ⟨0, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def zeroAttackRes : Game.AttackResources := ⟨[], zeroExecRes⟩

private theorem isPolynomial_constZeroAttackRes :
    Game.AttackResources.IsPolynomial (fun _ => zeroAttackRes) := by
  have hz : Game.OnlinePhaseResources.IsPolynomial (fun _ => zeroPhase) :=
    ⟨PolynomiallyBounded.const 0, PolynomiallyBounded.const 0⟩
  exact ⟨.const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0,
    .const 0, .const 0, .const 0, .const 0,
    ⟨hz, hz, hz, hz, hz, hz, hz, hz, hz, hz, hz, hz, hz⟩,
    .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0,
    .const 0⟩

example :
    EmulatesOn bitPartyPort bitNetPort (Profile.all bitNetPort) (Profile.all bitNetPort)
      silentProto silentProto := by
  let pA := ConcreteProfile.ofAttackResources bitPartyPort bitNetPort (Profile.all bitNetPort)
    (fun _ used _ _ _ _ => used = zeroAttackRes)
  have hE : ConcreteEmulates pA pA silentProto silentProto (fun _ r => r) (fun _ _ => 0) :=
    ConcreteEmulates.refl pA silentProto
  exact hE.toEmulatesOn_attackResources (fun _ h => h) (fun _ h => h)
    (fun _ _ _ _ _ _ _ ⟨_, _, _, ht⟩ => ht.1)
    (fun _ _ _ _ hz _ _ => ⟨fun _ => zeroAttackRes, isPolynomial_constZeroAttackRes,
      fun _ => ⟨hz, zeroAttackRes, rfl, Game.AttackResources.fits_refl zeroAttackRes⟩⟩)
    fun _ _ => negligible_zero

example :
    EmulatesOn bitPartyPort bitNetPort (Profile.all bitNetPort) (Profile.all bitNetPort)
      silentProto silentProto :=
  (ConcreteEmulates.refl (ConcreteProfile.ofAuxLen bitPartyPort bitNetPort
    (Profile.all bitNetPort)) silentProto).toEmulatesOn_auxLen fun _ _ => negligible_zero

example :
    ConcreteWitness
      (ConcreteProfile.ofAuxLen bitPartyPort bitNetPort (Profile.all bitNetPort))
      (ConcreteProfile.ofAuxLen bitPartyPort bitNetPort (Profile.all bitNetPort))
      silentProto silentProto
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (fun _ n => n + 2) (fun κ n => ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
        ((n + 2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
  let p := ConcreteProfile.ofAuxLen bitPartyPort bitNetPort (Profile.all bitNetPort)
  let D := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
  have hD : p.adversary D := ⟨Adversary.isPPT_dummyAdversary 1 bitNetPort, trivial⟩
  have hstep : ∀ i < 2,
      ConcreteWitness p p silentProto silentProto D D
        (fun _ n => n + 1) (fun κ n => ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := fun _ _ =>
    (ConcreteWitness.refl (p := p) (X := silentProto) hD).mono (fun _ n => n) (fun _ n => n + 1)
      (fun κ n => ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) id (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ h => ⟨h.1, fun z hz => (h.2 z hz).trans (Nat.le_succ _)⟩)
      fun _ _ => zero_le
  have hhyb := ConcreteWitness.hybrid (prof := fun _ => p) (hyb := fun _ => silentProto)
    (sim := fun _ => D) (Φ := fun _ _ n => n + 1)
    (δ := fun _ κ n => ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) hD 2 hstep
  simpa only [iterCost, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.add_assoc] using hhyb

example :
    ConcreteWitness
      (ConcreteProfile.ofAuxLen bitPartyPort bitNetPort (Profile.all bitNetPort))
      (ConcreteProfile.ofAuxLen bitPartyPort bitNetPort (Profile.all bitNetPort))
      silentProto silentProto
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (fun _ n => n) (fun _ n => 2 * (0 : ℝ≥0) + (n : ℝ≥0) / 4) := by
  let p := ConcreteProfile.ofAuxLen bitPartyPort bitNetPort (Profile.all bitNetPort)
  let D := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
  have hD : p.adversary D := ⟨Adversary.isPPT_dummyAdversary 1 bitNetPort, trivial⟩
  exact ConcreteWitness.of_game_reduction (p := p) (t := p)
    (Game.IndistinguishableWithin.refl (sampledGame silentProto D) (fun _ _ _ => True))
    (fun _ n => n) id (fun _ n => n) (fun _ _ => 2) (fun _ (n : ℕ) => (n : ℝ≥0) / 4)
    hD (fun _ _ _ _ _ h => h) (fun _ _ _ _ => trivial)
    fun _ _ test _ => by simp only [Game.advantage_self, mul_zero, zero_add, zero_le]

example :
    roCommitConcreteDummyError id id 10 (2 * 4) < 1 ∧
    ConcreteWitness
      (roCommitRuntimeSource id id roCommitRealNetPort)
      (roCommitRuntimeTarget roCommitRealNetPort)
      (roCommitProtocol id id) fcom.toProtocol
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) (roCommitSim id id)
      (fun _ b => b)
      (fun κ b => roCommitConcreteDummyError id id κ (2 * b.env.steps)) := by
  refine ⟨?_, roCommit_dummy_concreteWitness ⟨.id', .id'⟩⟩
  have hch : Nat.choose 8 2 = 28 := by decide
  simp only [roCommitConcreteDummyError, id_eq, hch]
  norm_num

example :
    ConcreteEmulates (coinTossRuntimeSource coinTossRealNetPort)
      (coinTossRuntimeTarget coinTossRealNetPort)
      coinTossProtocol fcoin.toProtocol (fun _ b => b) (fun _ _ => 0) ∧
    ∀ (p : ConcreteProfile 2 CoinTossInput CoinTossOutput
        (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (CoinTossNetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR) Bool Bool RuntimeBudget)
      (A : ExecAdversary 2 CoinTossInput CoinTossOutput
        (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (CoinTossNetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR) Bool Bool),
      (coinTossSource Bool Bool).Eligible boolPort
        (compSim (hybridSim (roCommitSim id id)) A) →
      (∀ κ r C Z draw, p.tester κ r A C Z draw →
        (roCommitRuntimeSource id id roCommitRealNetPort).tester κ r
          (dummyAdversary 2 _ _) C (innerTester coinTossHybrid C A Z) draw) →
      (∀ κ r C Z draw, p.tester κ r A C Z draw →
        (roCommitRuntimeTarget roCommitRealNetPort).tester κ r
          (roCommitSim id id) C (innerTester coinTossHybrid C A Z) draw →
        (coinTossRuntimeSource boolPort).tester κ r
          (compSim (hybridSim (roCommitSim id id)) A) C Z draw) →
      ConcreteWitness p (coinTossRuntimeTarget boolPort)
        (compose coinTossHybrid (roCommitProtocol id id)) fcoin.toProtocol A
        (compSim coinTossSim (compSim (hybridSim (roCommitSim id id)) A))
        (fun _ b => b)
        (fun κ r => roCommitConcreteDummyError id id κ (2 * r.env.steps)) :=
  ⟨coinToss_concreteEmulates coinTossRealNetPort,
    fun _ A hsim habsorb hcarry =>
      coinToss_compose_concreteWitness boolPort
        (roCommit_dummy_concreteWitness ⟨.id', .id'⟩) A
        (fun _ b => b) (fun _ b => b) hsim habsorb hcarry⟩

end ConcreteUcComputationalTests
