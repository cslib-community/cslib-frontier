/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.ComputationalConcrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.UniformNat

set_option linter.privateModule false

/-!
# Concrete tests for `CslibFrontier.Crypto.Protocols.UC.ComputationalConcrete`

Exercises concrete `WithinAuxLen` budgets on `BitString.sampleList`, empty-word `sampled`
collapse on a head-sensitive concrete run, length-monotone `CloseTo` and concrete-to-asymptotic
lifts (`Close`, `Witness`, `EmulatesOn`) on a concrete dyadic coin run and `silentProto`, and
parameterized `1 / 4` and `3 / 8` sharpness bounds from `exists_sampled_exec_sharpness`.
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

end ConcreteUcComputationalTests
