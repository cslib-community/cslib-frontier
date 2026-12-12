/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Uniform

/-!
# Bounded interval smudging on finite-dimensional integer boxes

This module provides the bounded uniform integer box sampler `sampleBox` on `[-B, B]^ι`, its
power-of-two dyadic counterpart `sampleDyadicBox` on `[-2^b, 2^b - 1]^ι` (exact uniform over
`2 ^ (b + 1)` points per coordinate, directly realizable by fair-coin strict PPT machines), their
support bounds (`mem_support_eval_sampleBox_iff`, `natAbs_le_of_mem_support_sampleBox`,
`natAbs_le_of_mem_support_sampleDyadicBox`), and the statistical distance smudging bounds
`smudging_closeTo` and `dyadicSmudging_closeTo` (extracted from trapdoor LWE `#13172` for shared
use across lattice PKE and threshold FHE).

Sampling `e ← sampleBox ι B` draws each coordinate uniformly in `[-B, B]` (`(x p).val - B` for
uniform `x : ι → ZMod (2 * B + 1)`), so every supported outcome satisfies `|e p| ≤ B`. Shifting `e`
by an integer vector `t` with `∀ p, (t p).natAbs ≤ T` moves the distribution within
total-variation / `CloseTo` distance `|ι| * T / (2 * B + 1)` via wrap-around coupling on
`ZMod (2 * B + 1)` (`smudging_closeTo`). Similarly, `sampleDyadicBox ι b` draws each coordinate
uniformly in `[-2^b, 2^b - 1]` via `ZMod (2 ^ (b + 1))`, with support bound `|e p| ≤ 2 ^ b` and
smudging distance `|ι| * T / 2 ^ (b + 1)` (`dyadicSmudging_closeTo`).

## Main definitions

* `Cslib.Probability.sampleBox`: uniform integer vector with coordinates in `[-B, B]`.
* `Cslib.Probability.sampleDyadicBox`: uniform integer vector with coordinates in
  `[-2 ^ b, 2 ^ b - 1]`.

## Main results

* `Cslib.Probability.eval_sampleBox_apply`, `Cslib.Probability.mem_support_eval_sampleBox_iff`,
  `Cslib.Probability.natAbs_le_of_mem_support_sampleBox`: exact uniform mass
  `((2 * B + 1) ^ |ι|)⁻¹` and coordinate support bound `[-B, B]`.
* `Cslib.Probability.natAbs_le_of_mem_support_sampleDyadicBox`: coordinate support bound
  `|e p| ≤ 2 ^ b` for `sampleDyadicBox ι b`.
* `Cslib.Probability.smudging_closeTo`, `Cslib.Probability.dyadicSmudging_closeTo`: shifting a box
  sample by `t` with `‖t‖∞ ≤ T` moves it by distance at most `|ι| * T / (2 * B + 1)` or
  `|ι| * T / 2 ^ (b + 1)`.
-/

public section

namespace Cslib.Probability

open Cslib MeasureTheory
open scoped NNReal ENNReal

/-- Uniform integer vector with every coordinate in `[-B, B]`. -/
@[expose] noncomputable def sampleBox (ι : Type*) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ProbComp (ι → ℤ) :=
  (fun x p => ((x p).val : ℤ) - B) <$> ProbComp.uniform (ι → ZMod (2 * B + 1))

/-- Uniform integer vector with every coordinate in `[-2 ^ b, 2 ^ b - 1]` (exact power-of-two
cardinality `2 ^ (b + 1)` per coordinate). -/
@[expose] noncomputable def sampleDyadicBox (ι : Type*) [Fintype ι] [DecidableEq ι] (b : ℕ) :
    ProbComp (ι → ℤ) :=
  (fun x p => ((x p).val : ℤ) - (2 ^ b : ℕ)) <$> ProbComp.uniform (ι → ZMod (2 ^ (b + 1)))

/-- Exact pointwise probability mass of `ProbComp.eval (sampleBox ι B)`: uniform over `[-B, B]^ι`
of cardinality `(2 * B + 1) ^ |ι|`. -/
theorem eval_sampleBox_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ) (e : ι → ℤ) :
    (ProbComp.eval (sampleBox ι B)) e =
      if ∀ p, |e p| ≤ (B : ℤ) then (((2 * B + 1 : ℕ) ^ Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  set N := 2 * B + 1 with hN
  have : NeZero N := ⟨by omega⟩
  let c : (ι → ZMod N) → ι → ℤ := fun x p => ((x p).val : ℤ) - B
  have hbox : ProbComp.eval (sampleBox ι B) = (PMF.uniformOfFintype (ι → ZMod N)).map c := by
    simp only [sampleBox, ProbComp.eval_map, ProbComp.eval_uniform]
    rfl
  rw [hbox]
  split_ifs with he
  · let x₀ : ι → ZMod N := fun p => ((e p + B : ℤ) : ZMod N)
    have hx₀_val (p : ι) : ((x₀ p).val : ℤ) = e p + B := by
      have hp := abs_le.mp (he p)
      have h0 : 0 ≤ e p + B := by omega
      have h1 : e p + B < (N : ℤ) := by omega
      simp only [x₀, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]
    have hx₀ : c x₀ = e := funext fun p => by simp only [c, hx₀_val]; ring
    have huniq : ∀ x : ι → ZMod N,
        x ∈ (PMF.uniformOfFintype (ι → ZMod N)).support → c x = e → x = x₀ :=
      fun x _ hcx => funext fun p => by
        have hxp : ((x p).val : ℤ) = ((x₀ p).val : ℤ) := by
          have h1 := congrFun hcx p
          have h2 := hx₀_val p
          simp only [c] at h1
          omega
        exact ZMod.val_injective N (Int.natCast_inj.mp hxp)
    rw [PMF.map_apply_eq_of_unique _ hx₀ huniq, PMF.uniformOfFintype_apply,
      Fintype.card_fun, ZMod.card, hN]
  · rw [PMF.map_apply, tsum_eq_zero_iff]
    intro x
    refine ite_eq_right fun hcx => False.elim <| he fun p => ?_
    have hval := ZMod.val_lt (x p)
    have h1 := congrFun hcx p
    simp only [c] at h1
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- Exact support characterization of `sampleBox ι B`: `e ∈ supp ↔ ∀ p, |e p| ≤ B`. -/
theorem mem_support_eval_sampleBox_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}
    {e : ι → ℤ} :
    e ∈ (ProbComp.eval (sampleBox ι B)).support ↔ ∀ p, |e p| ≤ (B : ℤ) := by
  rw [_root_.PMF.mem_support_iff, eval_sampleBox_apply]
  split_ifs with he
  · exact iff_of_true (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) he
  · simp [he]

/-- Every coordinate of a box sample lies in `[-B, B]`. -/
theorem natAbs_le_of_mem_support_sampleBox {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}
    {e : ι → ℤ} (he : e ∈ (ProbComp.eval (sampleBox ι B)).support) (p : ι) :
    (e p).natAbs ≤ B := by
  have hp := abs_le.mp ((mem_support_eval_sampleBox_iff.mp he) p)
  omega

/-- Every coordinate of a dyadic box sample lies in `[-2 ^ b, 2 ^ b - 1]`, hence has magnitude at
most `2 ^ b`. -/
theorem natAbs_le_of_mem_support_sampleDyadicBox {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {e : ι → ℤ} (he : e ∈ (ProbComp.eval (sampleDyadicBox ι b)).support) (p : ι) :
    (e p).natAbs ≤ 2 ^ b := by
  simp only [sampleDyadicBox, ProbComp.eval_map, ProbComp.eval_uniform,
    _root_.PMF.mem_support_map_iff] at he
  obtain ⟨x, -, rfl⟩ := he
  have hlt : (x p).val < 2 ^ (b + 1) := ZMod.val_lt (x p)
  have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
  dsimp only
  omega

private theorem closeTo_map_of_eq_off {α β : Type*} (μ : _root_.PMF α) {f g : α → β} (s : Set α)
    (h : ∀ x ∉ s, f x = g x) : CloseTo (μ.map f) (μ.map g) (μ.toOuterMeasure s) := by
  intro E
  rw [_root_.PMF.toOuterMeasure_map_apply, _root_.PMF.toOuterMeasure_map_apply]
  refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  by_cases hs : x ∈ s
  · exact Or.inr hs
  · left
    change g x ∈ E
    rw [← h x hs]
    exact hx

private theorem card_shift_out_le (N : ℕ) [NeZero N] (t : ℤ) :
    (Finset.univ.filter fun a : ZMod N => ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < N)).card
      ≤ t.natAbs := by
  have hinj : Set.InjOn (fun a : ZMod N => (a.val : ℤ)) Set.univ := fun a _ b _ hab =>
    ZMod.val_injective N (Int.natCast_inj.mp hab)
  rcases le_or_gt 0 t with ht | ht
  · calc _ ≤ (Finset.Ico ((N : ℤ) - t) N).card :=
          Finset.card_le_card_of_injOn (fun a => (a.val : ℤ)) ?_ (hinj.mono (by simp))
      _ = t.natAbs := by
          simp [Int.card_Ico]
          omega
    intro a ha
    have := ZMod.val_lt a
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.coe_Ico, Set.mem_Ico] at ha ⊢
    omega
  · calc _ ≤ (Finset.Ico (0 : ℤ) (-t)).card :=
          Finset.card_le_card_of_injOn (fun a => (a.val : ℤ)) ?_ (hinj.mono (by simp))
      _ = t.natAbs := by
          simp [Int.card_Ico]
          omega
    intro a ha
    have := ZMod.val_lt a
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.coe_Ico, Set.mem_Ico] at ha ⊢
    omega

private theorem val_add_intCast {N : ℕ} [NeZero N] (a : ZMod N) (t : ℤ)
    (h0 : 0 ≤ (a.val : ℤ) + t) (h1 : (a.val : ℤ) + t < N) :
    ((a + t).val : ℤ) = a.val + t := by
  have : a + (t : ZMod N) = (((a.val : ℤ) + t : ℤ) : ZMod N) := by
    push_cast
    simp
  rw [this, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

private theorem smudging_shift_closeTo {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    (offset : ℤ) (t : ι → ℤ) {T : ℕ} (ht : ∀ p, (t p).natAbs ≤ T) :
    CloseTo
      (((PMF.uniformOfFintype (ι → ZMod N)).map fun x p => ((x p).val : ℤ) - offset).map (· + t))
      ((PMF.uniformOfFintype (ι → ZMod N)).map fun x p => ((x p).val : ℤ) - offset)
      (((Fintype.card ι * T : ℕ) : ℝ≥0) / (N : ℝ≥0) : ℝ≥0) := by
  set μ := PMF.uniformOfFintype (ι → ZMod N)
  let c : (ι → ZMod N) → ι → ℤ := fun x p => ((x p).val : ℤ) - offset
  let tZ : ι → ZMod N := fun p => (t p : ZMod N)
  have hμ : μ.map (· + tZ) = μ := PMF.uniformOfFintype_map_equiv (Equiv.addRight tZ)
  let bad : Set (ι → ZMod N) := ⋃ p, (fun x => x p) ⁻¹'
    {a | ¬ (0 ≤ (a.val : ℤ) + t p ∧ (a.val : ℤ) + t p < N)}
  have key : CloseTo (μ.map ((· + t) ∘ c)) (μ.map (c ∘ (· + tZ))) (μ.toOuterMeasure bad) := by
    refine closeTo_map_of_eq_off μ bad fun x hx => funext fun p => ?_
    simp only [bad, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists,
      not_not] at hx
    simp only [Function.comp_apply, Pi.add_apply, c, tZ, val_add_intCast _ _ (hx p).1 (hx p).2]
    ring
  have hbad : μ.toOuterMeasure bad ≤ ∑ _p : ι, (T : ℝ≥0∞) / N := by
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [← _root_.PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_pi_map_eval]
    classical
    rw [PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv]
    gcongr
    exact (card_shift_out_le N (t p)).trans (ht p)
  have h2 : μ.map c = μ.map (c ∘ (· + tZ)) := by rw [← _root_.PMF.map_comp, hμ]
  rw [_root_.PMF.map_comp, h2]
  refine key.mono (hbad.trans_eq ?_)
  have hN0 : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [ENNReal.coe_div hN0]
  simp [Finset.sum_const, mul_div_assoc]

/-- Interval smudging: shifting a box sample of radius `B` by `t` with `∀ p, (t p).natAbs ≤ T`
moves it within statistical distance `|ι| * T / (2 * B + 1)`. -/
theorem smudging_closeTo {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ) (t : ι → ℤ) {T : ℕ}
    (ht : ∀ p, (t p).natAbs ≤ T) :
    CloseTo ((ProbComp.eval (sampleBox ι B)).map (· + t)) (ProbComp.eval (sampleBox ι B))
      (((Fintype.card ι * T : ℕ) : ℝ≥0) / (2 * B + 1) : ℝ≥0) := by
  have : NeZero (2 * B + 1) := ⟨by omega⟩
  simpa only [sampleBox, ProbComp.eval_map, ProbComp.eval_uniform, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] using
    smudging_shift_closeTo (ι := ι) (2 * B + 1) B t ht

/-- Dyadic interval smudging: shifting a dyadic box sample on `[-2 ^ b, 2 ^ b - 1]^ι` by `t` with
`∀ p, (t p).natAbs ≤ T` moves it within statistical distance `|ι| * T / 2 ^ (b + 1)`. -/
theorem dyadicSmudging_closeTo {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℕ) (t : ι → ℤ) {T : ℕ}
    (ht : ∀ p, (t p).natAbs ≤ T) :
    CloseTo ((ProbComp.eval (sampleDyadicBox ι b)).map (· + t))
      (ProbComp.eval (sampleDyadicBox ι b))
      (((Fintype.card ι * T : ℕ) : ℝ≥0) / (2 ^ (b + 1) : ℕ) : ℝ≥0) := by
  have : NeZero (2 ^ (b + 1)) := ⟨by positivity⟩
  simpa only [sampleDyadicBox, ProbComp.eval_map, ProbComp.eval_uniform] using
    smudging_shift_closeTo (ι := ι) (2 ^ (b + 1)) (2 ^ b : ℕ) t ht

end Cslib.Probability
