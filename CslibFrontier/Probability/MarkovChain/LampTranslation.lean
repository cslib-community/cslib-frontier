/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.LampChain
public import CslibFrontier.Probability.MarkovChain.TranslationEntropy

/-!
# Spreading the lamps forces entropy

The steps (5.4)–(5.6) of the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1]: from the
lamp comparison (`Cslib.LampComparison.demand_le`), smoothing a walk (Lemma 4.1,
`Cslib.Probability.MarkovChain.energy_comparison_lazy_average`) with `T = ⌈30 r m β⌉` turns the
comparison of the demand move with one physical step into a comparison with the Cesàro average of
the lazy physical walk up to time `2T`. On placements of the lamps alone, the demand move spreads
the lamps uniformly at the good starts, and the averaged walk translates them by an independent
random `Z` (`Cslib.Probability.MarkovChain.Lamp.crossEnergy_lamps`). In a family of spaces without
ports this bounds the size of the lamp group by the entropy of `Z`
(`Cslib.Probability.MarkovChain.Lamp.card_lt_of_lamps`): `log |A^m| = O(1 + H(Z))`.

## Main results

* `Cslib.Probability.MarkovChain.Lamp.card_lt_of_lamps`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real
open scoped BigOperators

namespace Cslib.Probability.MarkovChain.Lamp

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompleteCAT0Space (X i)]
  {V A : Type} [Fintype V] [Fintype A] [AddCommGroup A] [DecidableEq A] {r m : ℕ}

/-- The law of the translation of the lamps by the Cesàro average of the lazy physical walk up to
time `2T`, as weights. -/
@[expose] noncomputable def cesaroZ [NeZero r] [NeZero m] (ρ : PMF V) (P : V → PMF V)
    (hash : (Fin r → V) → A) (T : ℕ) (z : Fin m → A) : ℝ :=
  (∑ j ∈ range (T + T), (zLaw (PMF.pi fun _ : Fin r => ρ)
    ((physWalk P hash).lazy ^ (j + 1)) z).toReal) / (2 * T)

/-- **Spreading the lamps forces entropy** [OpenAI2026HamiltonianPermanent, proof of Theorem 5.1,
(5.4)–(5.6)]. -/
theorem card_lt_of_lamps (hno : ¬RotationMap.HasPorts X) (h2 : ∀ a : A, a + a = 0) (ρ : PMF V)
    (P : V → PMF V) (hPstat : ρ.bind P = ρ) (D : V → V → ℝ) (hD0 : ∀ a b, 0 ≤ D a b)
    (hD1 : ∀ a, ∑ b, D a b = 1)
    (hDsym : ∀ a b, (ρ a).toReal * D a b = (ρ b).toReal * D b a) {β : ℝ} (hβ : 1 ≤ β)
    (hcomp : ∀ k (g : V → X k), ∑ a, ∑ b, (ρ a).toReal * D a b * dist (g a) (g b) ^ 2 ≤
      β * ∑ a, ∑ b, (ρ a).toReal * (P a b).toReal * dist (g a) (g b) ^ 2)
    [NeZero r] [NeZero m] (hr : 2 ≤ r) (hash : (Fin r → V) → A) (B : Finset (Fin r → V))
    (hB : ∀ u ∈ B, ∀ z : A, 1 / (4 * Fintype.card A) ≤
      ∑ u', (∏ i, D (u i) (u' i)) * (if hash u' = z then 1 else 0))
    (hBmass : 1 / 2 ≤ ∑ u ∈ B, LampComparison.πr (fun a => (ρ a).toReal) u)
    (hG : 2 ≤ Fintype.card (Fin m → A)) :
    (Fintype.card (Fin m → A) : ℝ) <
      (16 * (2 ^ (8 * 192 * (∑ z, -(cesaroZ (m := m) ρ P hash ⌈30 * r * m * β⌉₊ z *
        logb 2 (cesaroZ (m := m) ρ P hash ⌈30 * r * m * β⌉₊ z)) + 1)) + 1)) ^
        (2 * ⌈(7000 : ℝ) * (1 + 4 * 192)⌉₊) := by
  classical
  set T := ⌈30 * r * m * β⌉₊ with hTdef
  have hr0 : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hT30 : 30 * r * m * β ≤ (T : ℝ) := Nat.le_ceil _
  have hTpos : 0 < T := by
    have : (0 : ℝ) < 30 * r * m * β := by positivity
    exact_mod_cast this.trans_le hT30
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hTpos
  set w := cesaroZ (m := m) ρ P hash T with hw
  -- The weights form a law.
  have hw0 : ∀ z, 0 ≤ w z := fun z =>
    div_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
  have hwsum : ∑ z, w z = 1 := by
    simp only [hw, cesaroZ, ← sum_div]
    rw [sum_comm]
    simp only [Cslib.Probability.PMF.sum_toReal, sum_const, card_range, nsmul_eq_mul, mul_one]
    field_simp
    push_cast
    ring
  refine RotationMap.card_lt_of_translation hno (fun g => funext fun i => h2 (g i)) hG hw0 hwsum
    (K := 192) (by norm_num) fun k f => ?_
  -- The comparison for the placement of the lamps.
  set F : (Fin r → V) × (Fin m → A) → X k := fun p => f p.2 with hF
  set μ := withLamps (Λ := Fin m → A) (PMF.pi fun _ : Fin r => ρ)
  have hcompG : ∀ y : (Fin r → V) × (Fin m → A) → X k,
      crossEnergy μ (demandWalk B) y y ≤
        (60 * r * m * β) * crossEnergy μ (physWalk P hash) y y := by
    intro y
    rw [crossEnergy_demandWalk, crossEnergy_physWalk]
    exact LampComparison.demand_le _ (fun a => ENNReal.toReal_nonneg) _ D
      (fun a b => ENNReal.toReal_nonneg) hD0 hD1 hDsym hβ (hcomp k) hr (NeZero.one_le) hash B hB y
  have h41 := energy_comparison_lazy_average (isStationary_physWalk ρ P hPstat hash)
    (isStationary_demandWalk ρ B) hcompG hTpos F
  -- The demand side.
  set V := 𝔼 s, 𝔼 t, dist (f s) (f t) ^ 2 with hV
  have hV0 : 0 ≤ V := expect_nonneg fun s _ => expect_nonneg fun t _ => sq_nonneg _
  have hdem : crossEnergy μ (demandWalk B) F F =
      (∑ u ∈ B, LampComparison.πr (fun a => (ρ a).toReal) u) * V := by
    rw [crossEnergy_demandWalk, LampComparison.demandEnergy, sum_mul]
  -- The physical side: translations of the lamps.
  have hphys : ∀ j : ℕ, crossEnergy μ ((physWalk P hash).lazy ^ (j + 1)) F F =
      𝔼 s, ∑ z, (zLaw (PMF.pi fun _ : Fin r => ρ) ((physWalk P hash).lazy ^ (j + 1)) z).toReal *
        dist (f s) (f (s + z)) ^ 2 :=
    fun j => crossEnergy_lamps ((isEquivariant_physWalk P hash).lazy.pow (j + 1)) _ f
  have hmax : max 2 (60 * r * m * β / (2 * T)) = 2 := by
    refine max_eq_left ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [hdem, hmax] at h41
  rw [Finset.sum_congr rfl fun j _ => hphys j] at h41
  have havg : (∑ j ∈ range (T + T), 𝔼 s, ∑ z, (zLaw (PMF.pi fun _ : Fin r => ρ)
      ((physWalk P hash).lazy ^ (j + 1)) z).toReal * dist (f s) (f (s + z)) ^ 2) / (2 * T) =
      𝔼 s, ∑ z, w z * dist (f s) (f (s + z)) ^ 2 := by
    simp only [hw, cesaroZ, sum_div, ← expect_sum_comm, div_mul_eq_mul_div, sum_mul]
    rw [expect_div]
    congr 1
    funext s
    rw [sum_div, sum_comm]
    exact sum_congr rfl fun z _ => by rw [sum_div]
  rw [havg] at h41
  set E := 𝔼 s, ∑ z, w z * dist (f s) (f (s + z)) ^ 2
  have hE0 : 0 ≤ E :=
    expect_nonneg fun s _ => sum_nonneg fun z _ => mul_nonneg (hw0 z) (sq_nonneg _)
  nlinarith

end Cslib.Probability.MarkovChain.Lamp
