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
import CslibFrontier.Probability.PMF.Expect

/-!
# Spreading the lamps forces entropy

The steps (5.4)–(5.5) of the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1]: from the
lamp comparison (`Cslib.LampComparison.demand_le`), smoothing a walk (Lemma 4.1,
`Cslib.Probability.MarkovChain.energy_comparison_lazy_average`) with `T = ⌈30 r m β⌉` turns the
comparison of the demand move with one physical step into a comparison with the Cesàro average of
the lazy physical walk up to time `2T`. On placements of the lamps alone, the demand move spreads
the lamps uniformly at the good starts, and the averaged walk translates them by an independent
random `Z` (`Cslib.Probability.MarkovChain.Lamp.crossEnergy_lamps`). In a family of spaces without
ports this bounds the size of the lamp group by the entropy of `Z`
(`Cslib.Probability.MarkovChain.Lamp.card_lt_of_lamps`): `log |A^m| = O(1 + H(Z))`.

## Main definitions

* `Cslib.Probability.MarkovChain.Lamp.cesaroZ`: the time-averaged lamp displacement law.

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
time `2T`. -/
noncomputable def cesaroZ [NeZero r] [NeZero m] (ρ : PMF V) (P : V → PMF V)
    (hash : (Fin r → V) → A) {T : ℕ} (hT : 0 < T) : PMF (Fin m → A) :=
  letI : NeZero (T + T) := ⟨by omega⟩
  (PMF.uniformOfFintype (Fin (T + T))).bind fun j =>
    zLaw (PMF.pi fun _ : Fin r => ρ) ((physWalk P hash).lazy ^ (j.val + 1))

/-- **Spreading the lamps forces entropy** [OpenAI2026HamiltonianPermanent, proof of Theorem 5.1,
(5.4)–(5.5)]. -/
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
      (16 * (2 ^ (8 * 192 * (Cslib.Probability.PMF.entropy
        (cesaroZ (m := m) ρ P hash (T := ⌈30 * r * m * β⌉₊) (Nat.ceil_pos.mpr (by
          have : 0 < β := zero_lt_one.trans_le hβ
          have : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
          have : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
          positivity))) + 1)) + 1)) ^ (2 * ⌈(7000 : ℝ) * (1 + 4 * 192)⌉₊) := by
  classical
  let T := ⌈30 * r * m * β⌉₊
  have hT30 : 30 * r * m * β ≤ (T : ℝ) := Nat.le_ceil _
  have hβpos : 0 < β := zero_lt_one.trans_le hβ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hTpos : 0 < T := Nat.ceil_pos.mpr (by positivity)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hTpos
  refine RotationMap.card_lt_of_translation hno (fun g => funext fun i => h2 (g i)) hG
    (cesaroZ (m := m) ρ P hash hTpos) (K := 192) (by norm_num) fun k f => ?_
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
  rw [hdem, max_eq_left (show 60 * r * m * β / (2 * T) ≤ 2 by
    rw [div_le_iff₀ (by positivity)]
    linarith)] at h41
  rw [Finset.sum_congr rfl fun j _ =>
    crossEnergy_lamps ((isEquivariant_physWalk P hash).lazy.pow (j + 1)) _ f] at h41
  have havg : (∑ j ∈ range (T + T), 𝔼 s, ∑ z, (zLaw (PMF.pi fun _ : Fin r => ρ)
      ((physWalk P hash).lazy ^ (j + 1)) z).toReal * dist (f s) (f (s + z)) ^ 2) / (2 * T) =
      𝔼 s, ∑ z, (cesaroZ ρ P hash hTpos z).toReal * dist (f s) (f (s + z)) ^ 2 := by
    have : NeZero (T + T) := ⟨by omega⟩
    have hmass (z : Fin m → A) : (cesaroZ ρ P hash hTpos z).toReal =
        (∑ j ∈ range (T + T), (zLaw (PMF.pi fun _ : Fin r => ρ)
          ((physWalk P hash).lazy ^ (j + 1)) z).toReal) / (2 * T) := by
      rw [cesaroZ, Cslib.Probability.PMF.toReal_uniformOfFintype_bind_apply,
        Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range
          (fun j : ℕ => (zLaw (PMF.pi fun _ : Fin r => ρ)
            ((physWalk P hash).lazy ^ (j + 1)) z).toReal)]
      push_cast
      rw [two_mul]
    simp only [hmass, sum_div, ← expect_sum_comm, div_mul_eq_mul_div, sum_mul]
    rw [expect_div]
    congr 1
    funext s
    rw [sum_div, sum_comm]
    exact sum_congr rfl fun z _ => by rw [sum_div]
  rw [havg] at h41
  nlinarith

end Cslib.Probability.MarkovChain.Lamp
