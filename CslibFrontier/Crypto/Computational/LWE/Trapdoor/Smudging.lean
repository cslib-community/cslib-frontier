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

import CslibFrontier.Probability.PMF.Uniform

/-!
# Bounded interval smudging for lattice trapdoor encryption

This module provides the bounded uniform integer box sampler `sampleBox` and the statistical
distance smudging bound `smudging_closeTo` used as a Gaussian-free noise drowning step in
Micciancio–Peikert trapdoor encryption (`#13172`).

Sampling `e ← sampleBox ι B` draws each coordinate uniformly in `[-B, B]` (`(x p).val - B` for
uniform `x : ι → ZMod (2 * B + 1)`), so every supported outcome satisfies `(e p).natAbs ≤ B`
(`natAbs_le_of_mem_support_sampleBox`). Shifting `e` by an integer vector `t` with
`∀ p, (t p).natAbs ≤ T` moves the distribution within total-variation / `CloseTo` distance
`|ι| * T / (2 * B + 1)` via wrap-around coupling on `ZMod (2 * B + 1)` (`smudging_closeTo`).

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.sampleBox`: uniform integer vector with coordinates in `[-B, B]`.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.natAbs_le_of_mem_support_sampleBox`: every coordinate of a box
  sample has absolute value at most `B`.
* `Cslib.Crypto.LWE.Trapdoor.smudging_closeTo`: shifting a box sample of radius `B` by `t` with
  `‖t‖∞ ≤ T` moves it by distance at most `|ι| * T / (2 * B + 1)`.
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.Probability MeasureTheory
open scoped NNReal ENNReal

/-- Uniform integer vector with every coordinate in `[-B, B]`. -/
@[expose] noncomputable def sampleBox (ι : Type*) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ProbComp (ι → ℤ) :=
  (fun x p => ((x p).val : ℤ) - B) <$> ProbComp.uniform (ι → ZMod (2 * B + 1))

/-- Every coordinate of a box sample lies in `[-B, B]`. -/
theorem natAbs_le_of_mem_support_sampleBox {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}
    {e : ι → ℤ} (he : e ∈ (ProbComp.eval (sampleBox ι B)).support) (p : ι) :
    (e p).natAbs ≤ B := by
  simp only [sampleBox, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
  obtain ⟨x, -, rfl⟩ := he
  have := ZMod.val_lt (x p)
  dsimp only
  omega

private theorem closeTo_map_of_eq_off {α β : Type*} (μ : PMF α) {f g : α → β} (s : Set α)
    (h : ∀ x ∉ s, f x = g x) : CloseTo (μ.map f) (μ.map g) (μ.toOuterMeasure s) := by
  intro E
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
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

/-- Interval smudging: shifting a box sample of radius `B` by `t` with `∀ p, (t p).natAbs ≤ T`
moves it within statistical distance `|ι| * T / (2 * B + 1)`. -/
theorem smudging_closeTo {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ) (t : ι → ℤ) {T : ℕ}
    (ht : ∀ p, (t p).natAbs ≤ T) :
    CloseTo ((ProbComp.eval (sampleBox ι B)).map (· + t)) (ProbComp.eval (sampleBox ι B))
      (((Fintype.card ι * T : ℕ) : ℝ≥0) / (2 * B + 1) : ℝ≥0) := by
  set N := 2 * B + 1 with hN
  set μ := Cslib.Probability.PMF.uniformOfFintype (ι → ZMod N)
  let c : (ι → ZMod N) → ι → ℤ := fun x p => ((x p).val : ℤ) - B
  let tZ : ι → ZMod N := fun p => (t p : ZMod N)
  have hμ : μ.map (· + tZ) = μ :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight tZ)
  have hbox : ProbComp.eval (sampleBox ι B) = μ.map c := by
    simp only [sampleBox, ProbComp.eval_map, ProbComp.eval_uniform]
    rfl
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
    rw [← PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.uniformOfFintype_pi_map_eval]
    classical
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv]
    gcongr
    exact (card_shift_out_le N (t p)).trans (ht p)
  have h2 : μ.map c = μ.map (c ∘ (· + tZ)) := by rw [← PMF.map_comp, hμ]
  rw [hbox, PMF.map_comp, h2]
  refine key.mono (hbad.trans_eq ?_)
  rw [ENNReal.coe_div (by positivity)]
  simp [Finset.sum_const, hN, mul_div_assoc]

end Cslib.Crypto.LWE.Trapdoor
