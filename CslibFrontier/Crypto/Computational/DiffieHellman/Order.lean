/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT

/-!
# The expected inverse group order is negligible under DiscreteLog, CDH, and DDH

If a prime-order group family satisfies `DiscreteLog`, `CDH`, or `DDH` for a setup distribution,
then the expected inverse group order `n ↦ ∑' d, setup n d * (F.order d)⁻¹` is negligible, with no
separate lower-bound hypothesis on the group orders. Under `DiscreteLog`, the adversary always
outputs `[]` (`0`) and succeeds whenever `α = 0` (probability `1 / q`). Under `CDH`, the adversary
always outputs the identity element `0` and succeeds whenever `a = 0` or `b = 0` (so at least when
`a = 0`, which occurs with probability `1 / q`). Under `DDH`, the distinguisher tests whether the
candidate shared element is the identity: it succeeds with probability `1 / q + (q - 1) / q²` on
real triples and `1 / q` on random ones, so the expected inverse order is at most twice its
advantage. The DDH bound is not derived from the CDH bound, because `DDH.cdh`, which turns DDH into
CDH, itself needs a negligible inverse-order bound as a hypothesis.

Clients can use these bounds without importing Naor–Reingold or ElGamal.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.negligible_expected_inv_order`: `F.DiscreteLog
  setup` implies that the expected inverse group order is negligible.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.negligible_inv_order`: deterministic-schedule
  corollary in the `(F.order (d n) : ℝ≥0)⁻¹` form.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`: `F.DDH setup` implies
  that the expected inverse group order is negligible.
* `Cslib.Crypto.PrimeOrderGroupFamily.CDH.negligible_expected_inv_order`: `F.CDH setup` implies
  that the expected inverse group order is negligible.
* `Cslib.Crypto.PrimeOrderGroupFamily.CDH.negligible_inv_order`: deterministic-schedule corollary
  in the `(F.order (d n) : ℝ≥0)⁻¹` form.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_le_expected_inv_order`: averaging a pointwise
  `(F.order d)⁻¹` advantage bound over `setup` yields advantage at most the expected inverse group
  order.
* `Cslib.Crypto.PrimeOrderGroupFamily.expected_inv_order_le_mul_advantage_bind`: bounding the
  expected inverse group order by `c * Game.advantage (setup.bind f) (setup.bind g)` from a
  pointwise `(c * F.order d)⁻¹` acceptance gap on supported group descriptions.

## References

* [BonehShoup2023], Attack Game 10.5 (`CDH`), Attack Game 10.6 (`DDH`), and Section 12.6.2,
  p. 500 (`1 / q` negligible under `CDH`). The expected-order bounds over arbitrary setup laws are
  original.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.PMF Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Test whether the candidate shared element is the identity (original). -/
private def ddhZeroDistinguisher (F : PrimeOrderGroupFamily) : F.DDHDistinguisher :=
  fun _ _ _ _ w => pure (decide (w = 0))

private theorem isPPT_ddhZeroDistinguisher (F : PrimeOrderGroupFamily) :
    (ddhZeroDistinguisher F).IsPPT := by
  refine (ComputableInPolyTime.isPPTOn (f := fun x : F.DDHInput =>
    decide (F.encode x.groupParameters x.candidateShared = F.encode x.groupParameters 0))
    (by fun_prop)).congr fun x => ?_
  simp [ddhZeroDistinguisher, (F.encode_injective _).eq_iff]

private theorem uniform_mul_decide_eq_zero_apply (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        PMF.pure (decide (α * β = 0))) true =
      (F.order d : ℝ≥0∞)⁻¹ +
        ((F.order d - 1 : ℕ) : ℝ≥0∞) * ((F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹) := by
  let _ : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
  have hinner (α : ZMod (F.order d)) :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        PMF.pure (decide (α * β = 0))) true =
        if α = 0 then 1 else (F.order d : ℝ≥0∞)⁻¹ := by
    by_cases hα : α = 0
    · subst hα
      simp [PMF.bind_const]
    · simp only [hα, ↓reduceIte, mul_eq_zero, false_or]
      simpa only [eq_comm, ZMod.card] using uniformOfFintype_bind_decide_eq_apply_true
        (0 : ZMod (F.order d))
  rw [PMF.bind_apply, tsum_fintype]
  simp only [hinner, PMF.uniformOfFintype_apply, ZMod.card]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod (F.order d))),
    Finset.sum_congr (g := fun _ => (F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹) rfl
      fun x hx => by simp [Finset.ne_of_mem_erase hx]]
  simp [Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card, add_comm]

/-- If `f d` accepts with probability exceeding `g d` by at least `(c * F.order d)⁻¹` (written
without division as `(c : ℝ≥0∞) * g d true + (F.order d : ℝ≥0∞)⁻¹ ≤ (c : ℝ≥0∞) * f d true`) on
every supported group description `d`, then the expected inverse group order
`(∑' d, setup d * (F.order d)⁻¹).toNNReal` is at most
`c * Game.advantage (setup.bind f) (setup.bind g)` (original). -/
theorem expected_inv_order_le_mul_advantage_bind (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (f g : F.Desc → Game) (c : ℝ≥0)
    (h : ∀ d ∈ setup.support,
      (c : ℝ≥0∞) * g d true + (F.order d : ℝ≥0∞)⁻¹ ≤ (c : ℝ≥0∞) * f d true) :
    (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      c * Game.advantage (setup.bind f) (setup.bind g) := by
  set E := ∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹
  have hsum : (c : ℝ≥0∞) * (setup.bind g) true + E ≤ (c : ℝ≥0∞) * (setup.bind f) true := by
    simp only [PMF.bind_apply, E, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    by_cases hd : d ∈ setup.support
    · calc (c : ℝ≥0∞) * (setup d * g d true) + setup d * (F.order d : ℝ≥0∞)⁻¹
          = setup d * ((c : ℝ≥0∞) * g d true + (F.order d : ℝ≥0∞)⁻¹) := by ring
        _ ≤ setup d * ((c : ℝ≥0∞) * f d true) := mul_le_mul_of_nonneg_left (h d hd) zero_le
        _ = (c : ℝ≥0∞) * (setup d * f d true) := by ring
    · simp [(PMF.apply_eq_zero_iff setup d).mpr hd]
  have hf_top : (c : ℝ≥0∞) * (setup.bind f) true ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)
  have hg_top : (c : ℝ≥0∞) * (setup.bind g) true ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)
  have hE_top : E ≠ ⊤ := ne_top_of_le_ne_top hf_top (le_add_self.trans hsum)
  have hnn : c * Game.succProbability (setup.bind g) + E.toNNReal ≤
      c * Game.succProbability (setup.bind f) := by
    have hmono := ENNReal.toNNReal_mono hf_top hsum
    rwa [ENNReal.toNNReal_add hg_top hE_top, ENNReal.toNNReal_mul, ENNReal.toNNReal_mul,
      ENNReal.toNNReal_coe] at hmono
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, Game.coe_advantage]
  have hreal : (c : ℝ) * Game.succProbability (setup.bind g) + E.toNNReal ≤
      (c : ℝ) * Game.succProbability (setup.bind f) := by
    simpa only [NNReal.coe_add, NNReal.coe_mul] using NNReal.coe_le_coe.mpr hnn
  refine (le_sub_iff_add_le'.mpr hreal).trans ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (NNReal.coe_nonneg c)

/-- For any setup distribution `setup`, the expected inverse group order
`∑' d, setup n d * (F.order d)⁻¹` is at most twice the DDH advantage of testing whether the
candidate shared element is the identity (original). -/
private theorem expected_inv_order_le_two_mul_advantage_ddh (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (n : ℕ) :
    (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage (F.ddhRealGame setup (ddhZeroDistinguisher F) n)
        (F.ddhRandomGame setup (ddhZeroDistinguisher F) n) := by
  refine F.expected_inv_order_le_mul_advantage_bind (setup n) _ _ 2 fun d _ => ?_
  have hreal : ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
      (ddhZeroDistinguisher F n d)) true =
      (F.order d : ℝ≥0∞)⁻¹ +
        ((F.order d - 1 : ℕ) : ℝ≥0∞) * ((F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹) := by
    simp only [ddhRealExperiment, ddhZeroDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, smul_eq_zero, F.generator_ne_zero, or_false]
    exact uniform_mul_decide_eq_zero_apply F d
  have hideal : ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
      (ddhZeroDistinguisher F n d)) true = (F.order d : ℝ≥0∞)⁻¹ := by
    simp only [ddhRandomExperiment, ddhZeroDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, smul_eq_zero, F.generator_ne_zero, or_false, PMF.bind_const]
    simpa only [eq_comm, ZMod.card] using uniformOfFintype_bind_decide_eq_apply_true
      (0 : ZMod (F.order d))
  rw [hreal, hideal]
  have hq2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hnat : (F.order d : ℝ≥0∞) ≤ 2 * ((F.order d - 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show F.order d ≤ 2 * (F.order d - 1) by omega)
  have hgap : (F.order d : ℝ≥0∞)⁻¹ ≤
      2 * (((F.order d - 1 : ℕ) : ℝ≥0∞) * ((F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹)) := by
    calc (F.order d : ℝ≥0∞)⁻¹
        = ((F.order d : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) * (F.order d : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _),
            one_mul]
      _ ≤ (2 * ((F.order d - 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) * (F.order d : ℝ≥0∞)⁻¹ := by
          gcongr
      _ = 2 * (((F.order d - 1 : ℕ) : ℝ≥0∞) * ((F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹)) := by
          ring
  simpa only [ENNReal.coe_ofNat, mul_add] using add_le_add_right hgap (2 * (F.order d : ℝ≥0∞)⁻¹)

/-- **Expected inverse group order is negligible under `DDH`** (original): if `F.DDH setup` holds,
then `n ↦ (∑' d, setup n d * (F.order d)⁻¹).toNNReal` is negligible. -/
theorem DDH.negligible_expected_inv_order {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) :
    Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
  negligible_of_le
    ((hDDH (ddhZeroDistinguisher F) (isPPT_ddhZeroDistinguisher F)).const_mul 2)
    (expected_inv_order_le_two_mul_advantage_ddh F setup)

/-- Constant-identity CDH adversary that always outputs `0 : F.Carrier d` (original). -/
private def cdhZeroAdversary (F : PrimeOrderGroupFamily) : F.CDHAdversary :=
  fun _ _ _ _ => pure 0

private theorem isPPT_cdhZeroAdversary (F : PrimeOrderGroupFamily) :
    (cdhZeroAdversary F).IsPPT := by
  refine (ComputableInPolyTime.isPPTOn (f := fun x : F.CDHInput =>
    F.encode x.groupParameters 0) (by fun_prop)).congr fun x => ?_
  simp [cdhZeroAdversary]

/-- For any setup distribution `setup`, the expected inverse group order
`∑' d, setup n d * (F.order d)⁻¹` is at most the CDH success probability of `cdhZeroAdversary`
(original). -/
private theorem expected_inv_order_le_succProbability_cdhZeroAdversary
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (n : ℕ) :
    (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      Game.succProbability (F.cdhGame setup (cdhZeroAdversary F) n) := by
  have hcdh (d : F.Desc) :
      (F.order d : ℝ≥0∞)⁻¹ ≤
        (ProbComp.eval (cdhExperiment (F.order d) (F.generator d)
          (cdhZeroAdversary F n d))) true := by
    simp only [cdhExperiment, cdhZeroAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : ZMod (F.order d)))
    simp [PMF.bind_const, PMF.uniformOfFintype_apply, PMF.pure_apply, ZMod.card]
  have hsum :
      ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤
        (F.cdhGame setup (cdhZeroAdversary F) n) true := by
    simp only [cdhGame, Game.withSetup, PMF.bind_apply]
    exact tsum_le_tsum fun d => mul_le_mul_of_nonneg_left (hcdh d) zero_le
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hsum

/-- **Expected inverse group order is negligible under `CDH`** (original): if `F.CDH setup` holds,
then `n ↦ (∑' d, setup n d * (F.order d)⁻¹).toNNReal` is negligible. -/
theorem CDH.negligible_expected_inv_order {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hCDH : F.CDH setup) :
    Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
  negligible_of_le (hCDH (cdhZeroAdversary F) (isPPT_cdhZeroAdversary F))
    (expected_inv_order_le_succProbability_cdhZeroAdversary F setup)

/-- Along a deterministic group-parameter schedule `d : ℕ → F.Desc`, `F.CDH` at
`fun n => PMF.pure (d n)` implies that `(F.order (d n) : ℝ≥0)⁻¹` is negligible
([BonehShoup2023], §12.6.2, p. 500). -/
theorem CDH.negligible_inv_order {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hCDH : F.CDH (fun n => PMF.pure (d n))) :
    Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹ := by
  refine hCDH.negligible_expected_inv_order.congr fun n => ?_
  simp [PMF.pure_apply]

/-- Constant-zero discrete-logarithm adversary outputting `[]` (`ofBits [] = 0`). -/
private def dlZeroAdversary (F : PrimeOrderGroupFamily) :
    ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
  fun _ _ => pure []

private theorem isPPTOn_dlZeroAdversary (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => dlZeroAdversary F input.1 input.2) :=
  (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

/-- **Expected inverse group order is negligible under `DiscreteLog`** (original): if
`F.DiscreteLog setup` holds, then `n ↦ (∑' d, setup n d * (F.order d)⁻¹).toNNReal` is negligible. -/
theorem DiscreteLog.negligible_expected_inv_order {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) :
    Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  refine (hDL (dlZeroAdversary F) (isPPTOn_dlZeroAdversary F)).congr fun n => ?_
  have heq : (F.discreteLogGame setup (dlZeroAdversary F) n) true =
      ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
    simp only [discreteLogGame, dlZeroAdversary, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind]
    rw [PMF.bind_apply]
    refine tsum_congr fun d => congrArg (setup n d * ·) ?_
    simpa only [ZMod.card, ofBits, List.foldr_nil, Nat.cast_zero] using
      uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (F.order d))
  simp [Game.succProbability, heq]

/-- Along a deterministic group-parameter schedule `d : ℕ → F.Desc`, `F.DiscreteLog` at
`fun n => PMF.pure (d n)` implies that `(F.order (d n) : ℝ≥0)⁻¹` is negligible. -/
theorem DiscreteLog.negligible_inv_order {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDL : F.DiscreteLog (fun n => PMF.pure (d n))) :
    Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹ := by
  refine hDL.negligible_expected_inv_order.congr fun n => ?_
  simp [PMF.pure_apply]

/-- If `Game.advantage (f d) (g d) ≤ (F.order d)⁻¹` for every group description `d`, then
averaging over `setup` yields advantage at most `(∑' d, setup d * (F.order d)⁻¹).toNNReal`. -/
theorem advantage_bind_le_expected_inv_order (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (f g : F.Desc → Game)
    (h : ∀ d, Game.advantage (f d) (g d) ≤ (F.order d : ℝ≥0)⁻¹) :
    Game.advantage (setup.bind f) (setup.bind g) ≤
      (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let errPMF : F.Desc → Game := fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x => PMF.pure (decide (x = 0))
  have herr_true (d : F.Desc) : errPMF d true = (F.order d : ℝ≥0∞)⁻¹ := by
    simpa only [errPMF, ZMod.card, eq_comm (a := (0 : ZMod (F.order d)))] using
      uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (F.order d))
  have herr_succ : Game.succProbability (setup.bind errPMF) =
      (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    simp [Game.succProbability, PMF.bind_apply, herr_true]
  rw [← herr_succ]
  refine Game.advantage_bind_le_succProbability_bind setup f g errPMF fun d => ?_
  rw [herr_true, ← ENNReal.coe_natCast,
    ← ENNReal.coe_inv (by exact_mod_cast (F.prime_order d).ne_zero)]
  exact Game.apply_true_le_of_advantage_le (h d)

end Cslib.Crypto.PrimeOrderGroupFamily
