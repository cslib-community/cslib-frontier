/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.VCDimension
import CslibFrontier.MachineLearning.PACLearning.DualVCDimension
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted Hypercube Edge-Density and Harmonic-Mean Bounds

This module proves Haussler's weighted coordinate-shifting inequality on the Boolean hypercube
[Haussler1995], factored out of `HausslerPacking.lean` so both `HausslerPacking` and
`OneInclusionGraph` share it without depending on Hamming packing or growth-function machinery:

1. **Weighted edge-minimum sum** (`hypercubeEdgeMinSum μ`): sum of
   `min (μ f) (μ (Function.update f i true))` across all edges `(i, f)` with `f i = false`.
2. **Weighted coordinate-shifting inequality** (`sum_min_update_le_mul_sum`): if `μ` is
   nonnegative and its positive support `{f | 0 < μ f}` shatters no finite set of more than `d`
   coordinates, then `hypercubeEdgeMinSum μ ≤ d * ∑ f, μ f`.
3. **Harmonic-mean edge inequality** (`sum_harmonic_update_le_two_mul_sum`): since
   `2 a b / (a + b) ≤ 2 min a b` for `a, b ≥ 0`, the harmonic-mean edge sum is at most
   `2 d * ∑ f, μ f`.

## Main definitions

* `hypercubeEdgeMinSum`: weighted edge-minimum sum over the Boolean hypercube `ι → Bool`.

## Main results

* `arrowCongr_refl_update`: `Function.update` commutes with `Equiv.arrowCongr σ (Equiv.refl β)`.
* `hypercubeEdgeMinSum_eq_sum`: explicit double-sum characterization of `hypercubeEdgeMinSum`.
* `sum_min_update_le_mul_sum`: weighted one-inclusion edge-density bound.
* `sum_harmonic_update_le_two_mul_sum`: harmonic-mean hypercube edge inequality.

## References

* [D. Haussler, *Sphere Packing Numbers for Subsets of the Boolean `n`-Cube with Bounded
  Vapnik-Chervonenkis Dimension*][Haussler1995]
-/

public section

open Finset

namespace Cslib.MachineLearning.PACLearning

variable {ι : Type*}

/-- Reindexing coordinates by `σ : ι ≃ κ` intertwines coordinate updates on `ι → β` and
`κ → β`. -/
theorem arrowCongr_refl_update {ι κ β : Type*} [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) (f : ι → β) (i : ι) (b : β) :
    Equiv.arrowCongr σ (Equiv.refl β) (Function.update f i b) =
      Function.update (Equiv.arrowCongr σ (Equiv.refl β) f) (σ i) b := by
  ext x
  by_cases hx : x = σ i
  · subst hx; simp [Equiv.arrowCongr]
  · have hxi : σ.symm x ≠ i := fun h => hx (by rw [← h, Equiv.apply_symm_apply])
    simp [Equiv.arrowCongr, hx, hxi]

/-- Splitting a sum over `Fin (n + 1) → Bool` along coordinate `0` into `false` and `true`
fibers. -/
theorem sum_fin_succ_bool {n : ℕ} (Φ : (Fin (n + 1) → Bool) → ℝ) :
    (∑ f : Fin (n + 1) → Bool, Φ f) =
      ∑ g : Fin n → Bool, (Φ (Fin.cons false g) + Φ (Fin.cons true g)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, sum_add_distrib]
  exact add_comm _ _

/-- Sum of `min (μ f) (μ (Function.update f i true))` across all undirected hypercube edges
`(i, f)` with `f i = false` (weighted analogue of the hypercube edge count in [Haussler1995]). -/
noncomputable def hypercubeEdgeMinSum [DecidableEq ι] [Fintype ι] (μ : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, ∑ f : ι → Bool,
    if f i = false then min (μ f) (μ (Function.update f i true)) else 0

/-- The edge-minimum sum counts each edge at its endpoint with coordinate `i` equal to `false`. -/
theorem hypercubeEdgeMinSum_eq_sum [DecidableEq ι] [Fintype ι] (μ : (ι → Bool) → ℝ) :
    hypercubeEdgeMinSum μ = ∑ i : ι, ∑ f : ι → Bool,
      if f i = false then min (μ f) (μ (Function.update f i true)) else 0 := by
  rw [hypercubeEdgeMinSum]

private theorem min_add_min_le_min_max_add_min_min (a₀ a₁ b₀ b₁ : ℝ) :
    min a₀ b₀ + min a₁ b₁ ≤ min (max a₀ a₁) (max b₀ b₁) + min (min a₀ a₁) (min b₀ b₁) := by
  wlog ha : a₀ ≤ a₁ generalizing a₀ a₁ b₀ b₁
  · rw [add_comm (min a₀ b₀), max_comm a₀ a₁, min_comm a₀ a₁, max_comm b₀ b₁, min_comm b₀ b₁]
    exact this a₁ a₀ b₁ b₀ (le_of_not_ge ha)
  rcases le_total b₀ b₁ with hb | hb
  · rw [max_eq_right ha, min_eq_left ha, max_eq_right hb, min_eq_left hb, add_comm]
  · rw [max_eq_right ha, min_eq_left ha, max_eq_left hb, min_eq_right hb]
    simp only [min_def]
    split_ifs <;> linarith

private theorem setShatters_cons_both {n : ℕ} {S : Set (Fin (n + 1) → Bool)} {W : Set (Fin n)}
    (hW : SetShatters {g | Fin.cons false g ∈ S ∧ Fin.cons true g ∈ S} W) :
    SetShatters S (insert 0 (Fin.succ '' W)) := by
  classical
  intro T hT
  obtain ⟨g, ⟨hg0, hg1⟩, hgT⟩ := hW (W ∩ Fin.succ ⁻¹' T) Set.inter_subset_left
  let b : Bool := decide ((0 : Fin (n + 1)) ∈ T)
  refine ⟨Fin.cons b g, by cases hb : b <;> [exact hg0; exact hg1], Set.ext fun x => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
  · simp [b]
  · constructor
    · rintro ⟨hgi, hxins⟩
      simp only [Fin.cons_succ] at hgi
      have hiW : i ∈ W := by
        rcases hxins with h0 | ⟨j, hj, hji⟩
        · exact absurd h0 (Fin.succ_ne_zero i)
        · rwa [Fin.succ_inj.mp hji] at hj
      have hmem : i ∈ g ⁻¹' {true} ∩ W := ⟨hgi, hiW⟩
      rw [hgT] at hmem
      exact hmem.2
    · intro hiT
      have hiW : i ∈ W := by
        rcases hT hiT with h0 | ⟨j, hj, hji⟩
        · exact absurd h0 (Fin.succ_ne_zero i)
        · rwa [Fin.succ_inj.mp hji] at hj
      have hmem : i ∈ g ⁻¹' {true} ∩ W := hgT ▸ ⟨hiW, hiT⟩
      exact ⟨by simpa only [Fin.cons_succ, Set.mem_preimage, Set.mem_singleton_iff] using hmem.1,
        Or.inr ⟨i, hiW, rfl⟩⟩

private theorem setShatters_support_max_le {n d : ℕ} {μ : (Fin (n + 1) → Bool) → ℝ}
    (hsh : ∀ W : Finset (Fin (n + 1)), SetShatters {f | 0 < μ f} ↑W → W.card ≤ d)
    (W : Finset (Fin n))
    (hW : SetShatters
      {g : Fin n → Bool | 0 < max (μ (Fin.cons false g)) (μ (Fin.cons true g))} ↑W) :
    W.card ≤ d := by
  have hsub :
      {g : Fin n → Bool | 0 < max (μ (Fin.cons false g)) (μ (Fin.cons true g))} ⊆
        Fin.tail '' {f : Fin (n + 1) → Bool | 0 < μ f} := by
    intro g hg
    rcases lt_max_iff.mp (show 0 < max (μ (Fin.cons false g)) (μ (Fin.cons true g)) from hg) with
        hg0 | hg1
    · exact ⟨Fin.cons false g, hg0, by simp [Fin.tail_cons]⟩
    · exact ⟨Fin.cons true g, hg1, by simp [Fin.tail_cons]⟩
  exact (hW.superset hsub).card_le_of_comp hsh

private theorem setShatters_support_min_add_one_le {n d : ℕ} {μ : (Fin (n + 1) → Bool) → ℝ}
    (hsh : ∀ W : Finset (Fin (n + 1)), SetShatters {f | 0 < μ f} ↑W → W.card ≤ d)
    (W : Finset (Fin n))
    (hW : SetShatters
      {g : Fin n → Bool | 0 < min (μ (Fin.cons false g)) (μ (Fin.cons true g))} ↑W) :
    W.card + 1 ≤ d := by
  have hsub :
      {g : Fin n → Bool | 0 < min (μ (Fin.cons false g)) (μ (Fin.cons true g))} ⊆
        {g | Fin.cons false g ∈ {f : Fin (n + 1) → Bool | 0 < μ f} ∧
          Fin.cons true g ∈ {f : Fin (n + 1) → Bool | 0 < μ f}} :=
    fun _ hg => lt_min_iff.mp (show 0 < min (μ (Fin.cons false _)) (μ (Fin.cons true _)) from hg)
  have h0not : (0 : Fin (n + 1)) ∉ W.map (Fin.succEmb n) := by
    simp only [mem_map, Fin.coe_succEmb, not_exists, not_and]
    exact fun i _ => Fin.succ_ne_zero i
  have hsh' : SetShatters {f : Fin (n + 1) → Bool | 0 < μ f}
      ↑(insert 0 (W.map (Fin.succEmb n))) := by
    rw [coe_insert, coe_map]
    exact setShatters_cons_both (hW.superset hsub)
  have hcard := hsh _ hsh'
  rwa [card_insert_of_notMem h0not, card_map] at hcard

private theorem sum_min_update_fin_step_le {n : ℕ} (μ : (Fin (n + 1) → Bool) → ℝ) :
    let μ_max : (Fin n → Bool) → ℝ := fun g => max (μ (Fin.cons false g)) (μ (Fin.cons true g))
    let μ_min : (Fin n → Bool) → ℝ := fun g => min (μ (Fin.cons false g)) (μ (Fin.cons true g))
    hypercubeEdgeMinSum μ ≤
      (∑ g : Fin n → Bool, μ_min g) + hypercubeEdgeMinSum μ_max + hypercubeEdgeMinSum μ_min := by
  intro μ_max μ_min
  have hedge0 : (∑ f : Fin (n + 1) → Bool,
      if f 0 = false then min (μ f) (μ (Function.update f 0 true)) else 0) =
      ∑ g : Fin n → Bool, μ_min g := by
    rw [sum_fin_succ_bool]
    refine sum_congr rfl fun g _ => ?_
    simp only [Fin.cons_zero, Fin.update_cons_zero, ↓reduceIte, Bool.true_eq_false, add_zero, μ_min]
  have hedges_succ : (∑ j : Fin n, ∑ f : Fin (n + 1) → Bool,
      if f j.succ = false then min (μ f) (μ (Function.update f j.succ true)) else 0) ≤
      hypercubeEdgeMinSum μ_max + hypercubeEdgeMinSum μ_min := by
    unfold hypercubeEdgeMinSum
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [sum_fin_succ_bool, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    simp only [Fin.cons_succ, ← Fin.cons_update]
    by_cases hgj : g j = false
    · simp only [hgj, ↓reduceIte, μ_max, μ_min]
      exact min_add_min_le_min_max_add_min_min _ _ _ _
    · simp [hgj]
  have hsplit : hypercubeEdgeMinSum μ =
      (∑ f : Fin (n + 1) → Bool,
        if f 0 = false then min (μ f) (μ (Function.update f 0 true)) else 0) +
      ∑ j : Fin n, ∑ f : Fin (n + 1) → Bool,
        if f j.succ = false then min (μ f) (μ (Function.update f j.succ true)) else 0 := by
    unfold hypercubeEdgeMinSum
    exact Fin.sum_univ_succ _
  linarith [hsplit, hedge0, hedges_succ]

private theorem sum_min_update_fin_le :
    ∀ {n d : ℕ} {μ : (Fin n → Bool) → ℝ},
      (∀ f, 0 ≤ μ f) →
      (∀ W : Finset (Fin n), SetShatters {f : Fin n → Bool | 0 < μ f} ↑W → W.card ≤ d) →
      hypercubeEdgeMinSum μ ≤ d * ∑ f : Fin n → Bool, μ f
  | 0, d, μ, hμ, _ => by
    have h0 : hypercubeEdgeMinSum μ = 0 := by simp [hypercubeEdgeMinSum]
    rw [h0]
    exact mul_nonneg (Nat.cast_nonneg d) (sum_nonneg fun f _ => hμ f)
  | n + 1, d, μ, hμ, hsh => by
    let μ_max : (Fin n → Bool) → ℝ := fun g => max (μ (Fin.cons false g)) (μ (Fin.cons true g))
    let μ_min : (Fin n → Bool) → ℝ := fun g => min (μ (Fin.cons false g)) (μ (Fin.cons true g))
    have hmax_nonneg : ∀ g, 0 ≤ μ_max g := fun g => le_max_of_le_left (hμ _)
    have hmin_nonneg : ∀ g, 0 ≤ μ_min g := fun g => le_min (hμ _) (hμ _)
    have hsum_total : (∑ f : Fin (n + 1) → Bool, μ f) =
        (∑ g : Fin n → Bool, μ_max g) + ∑ g : Fin n → Bool, μ_min g := by
      rw [sum_fin_succ_bool, ← sum_add_distrib]
      exact sum_congr rfl fun g _ => (max_add_min _ _).symm
    have hstep := sum_min_update_fin_step_le μ
    have hsh_max : ∀ W : Finset (Fin n), SetShatters {g | 0 < μ_max g} ↑W → W.card ≤ d :=
      setShatters_support_max_le hsh
    have hsh_min : ∀ W : Finset (Fin n),
        SetShatters {g | 0 < μ_min g} ↑W → W.card + 1 ≤ d :=
      setShatters_support_min_add_one_le hsh
    rcases d with _ | d
    · have hmin_zero : ∀ g : Fin n → Bool, μ_min g = 0 := fun g => by
        by_contra hne
        have hpos : 0 < μ_min g := lt_of_le_of_ne (hmin_nonneg g) (Ne.symm hne)
        have hsh0 : SetShatters {g' : Fin n → Bool | 0 < μ_min g'} ↑(∅ : Finset (Fin n)) := by
          intro T hT
          have hTeq : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
          subst hTeq
          exact ⟨g, hpos, by simp⟩
        have := hsh_min ∅ hsh0; omega
      have ih_max := sum_min_update_fin_le (d := 0) hmax_nonneg hsh_max
      have he_min : hypercubeEdgeMinSum μ_min = 0 := by simp [hypercubeEdgeMinSum, hmin_zero]
      have hs_min : (∑ g : Fin n → Bool, μ_min g) = 0 := by simp [hmin_zero]
      cast_linarith [hstep, ih_max, he_min, hs_min]
    · have ih_max := sum_min_update_fin_le (d := d + 1) hmax_nonneg hsh_max
      have ih_min := sum_min_update_fin_le (d := d) hmin_nonneg fun W hW => by
        have := hsh_min W hW; omega
      cast_nlinarith [hstep, hsum_total, ih_max, ih_min]

/-- **Weighted hypercube edge-density inequality** (a weighted coordinate-shifting strengthening of
the edge-density lemma in [Haussler1995]): if `μ : (ι → Bool) → ℝ` is nonnegative and its support
`{f | 0 < μ f}` shatters no finite set of more than `d` coordinates, then
`hypercubeEdgeMinSum μ ≤ d * ∑ f, μ f`. -/
theorem sum_min_update_le_mul_sum [DecidableEq ι] [Fintype ι] {d : ℕ} {μ : (ι → Bool) → ℝ}
    (hμ : ∀ f, 0 ≤ μ f)
    (hsh : ∀ W : Finset ι, SetShatters {f : ι → Bool | 0 < μ f} ↑W → W.card ≤ d) :
    hypercubeEdgeMinSum μ ≤ d * ∑ f : ι → Bool, μ f := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ef : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let μ' : (Fin (Fintype.card ι) → Bool) → ℝ := fun g => μ (ef g)
  have hsum_eq : (∑ g : Fin (Fintype.card ι) → Bool, μ' g) = ∑ f : ι → Bool, μ f := ef.sum_comp μ
  have hedge_eq : hypercubeEdgeMinSum μ' = hypercubeEdgeMinSum μ := by
    unfold hypercubeEdgeMinSum
    rw [← e.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    rw [← ef.sum_comp]
    refine sum_congr rfl fun g _ => ?_
    have hgj : (ef g) (e j) = g j := by simp [ef, Equiv.arrowCongr]
    simp only [hgj, μ', ef, arrowCongr_refl_update e g j true]
  have hsh' : ∀ W : Finset (Fin (Fintype.card ι)),
      SetShatters {g : Fin (Fintype.card ι) → Bool | 0 < μ' g} ↑W → W.card ≤ d := by
    intro W hW
    have hsub : {g : Fin (Fintype.card ι) → Bool | 0 < μ' g} ⊆
        (fun f : ι → Bool => f ∘ e) '' {f : ι → Bool | 0 < μ f} := fun g hg =>
      ⟨ef g, hg, funext fun j => by simp [ef, Equiv.arrowCongr]⟩
    exact (hW.superset hsub).card_le_of_comp hsh
  rw [← hedge_eq, ← hsum_eq]
  exact sum_min_update_fin_le (fun g => hμ (ef g)) hsh'

/-- Harmonic-mean hypercube edge inequality: under the hypotheses of `sum_min_update_le_mul_sum`,
`∑ i, ∑ f, (if f i = false then 2 μ(f) μ(f⊕e_i) / (μ(f) + μ(f⊕e_i)) else 0) ≤ 2 d ∑ f, μ(f)`. -/
theorem sum_harmonic_update_le_two_mul_sum [DecidableEq ι] [Fintype ι] {d : ℕ}
    {μ : (ι → Bool) → ℝ} (hμ : ∀ f, 0 ≤ μ f)
    (hsh : ∀ W : Finset ι, SetShatters {f : ι → Bool | 0 < μ f} ↑W → W.card ≤ d) :
    (∑ i : ι, ∑ f : ι → Bool,
      if f i = false then
        2 * μ f * μ (Function.update f i true) / (μ f + μ (Function.update f i true))
      else 0) ≤ 2 * d * ∑ f : ι → Bool, μ f := by
  have hle : (∑ i : ι, ∑ f : ι → Bool,
      if f i = false then
        2 * μ f * μ (Function.update f i true) / (μ f + μ (Function.update f i true))
      else 0) ≤ 2 * hypercubeEdgeMinSum μ := by
    unfold hypercubeEdgeMinSum
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun f _ => ?_
    by_cases hfi : f i = false
    · simp only [hfi, ↓reduceIte]
      set a := μ f
      set b := μ (Function.update f i true)
      have ha : 0 ≤ a := hμ f
      have hb : 0 ≤ b := hμ (Function.update f i true)
      rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
      · have ha0 : a = 0 := by linarith
        rw [ha0]; simp [hb]
      · rw [div_le_iff₀ hab_pos]
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab]; nlinarith
        · rw [min_eq_right hba]; nlinarith
    · simp [hfi]
  have hmin := sum_min_update_le_mul_sum hμ hsh
  linarith

end Cslib.MachineLearning.PACLearning
