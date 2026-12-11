/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.StochasticDomination.Basic
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-!
# Monotone couplings on finite preorders

Stochastic domination on a finite preorder is equivalent to existence of a joint PMF with the
dominating law as second marginal and support on ordered pairs.

The proof uses separation of a compact convex hull. In the separating dual potentials `u, v`,
the score `g x = min {v y | x ≤ y}` is monotone, lies below `v`, and satisfies `c ≤ u x + g x`.
Comparison of its expectations contradicts strict separation of the prescribed marginals.

## Main results

* `exists_monotone_coupling`: stochastic domination produces an ordered joint PMF.
* `stochasticallyDominates_of_monotone_coupling`: the converse on arbitrary preorders.
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators

variable {α : Type*} [Preorder α]

/-- The mass vectors of stochastically ordered PMFs lie in the convex hull of ordered point
masses. -/
private theorem mem_convexHull_ordered [Finite α] [DecidableEq α] (μ ν : PMF α)
    (hdom : StochasticallyDominates ν μ) :
    ((fun x => (μ x).toReal), (fun x => (ν x).toReal)) ∈
      convexHull ℝ (Set.range (fun z : {z : α × α // z.1 ≤ z.2} =>
        ((Pi.single z.val.1 1 : α → ℝ), (Pi.single z.val.2 1 : α → ℝ)))) := by
  classical
  let := Fintype.ofFinite α
  let vertex := fun z : {z : α × α // z.1 ≤ z.2} =>
    ((Pi.single z.val.1 1 : α → ℝ), (Pi.single z.val.2 1 : α → ℝ))
  by_contra hn
  obtain ⟨L, c, hLc, hc⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (Set.range vertex))
    ((Set.finite_range vertex).isCompact_convexHull ℝ).isClosed hn
  let u := fun x => L (Pi.single x (1 : ℝ), 0)
  let v := fun x => L (0, Pi.single x (1 : ℝ))
  have huv (x y : α) (hxy : x ≤ y) : c ≤ u x + v y := by
    have hh := hc (vertex ⟨(x, y), hxy⟩) (subset_convexHull ℝ _ (Set.mem_range_self _))
    have he : vertex ⟨(x, y), hxy⟩ =
        (Pi.single x (1 : ℝ), 0) + (0, Pi.single y (1 : ℝ)) := by ext <;> simp [vertex]
    rw [he, map_add] at hh
    exact hh.le
  let upper := fun x : α => univ.filter (fun y => x ≤ y)
  have hne (x : α) : (upper x).Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  let g := fun x => (upper x).inf' (hne x) v
  have hgv (x : α) : g x ≤ v x := inf'_le _ (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)
  have hmono : Monotone g := by
    intro x y hxy
    apply le_inf'
    intro z hz
    exact inf'_le _ (mem_filter.mpr ⟨mem_univ _, hxy.trans (mem_filter.mp hz).2⟩)
  have hug (x : α) : c ≤ u x + g x := by
    have hh : c - u x ≤ g x := by
      apply le_inf'
      intro y hy
      linarith [huv x y (mem_filter.mp hy).2]
    linarith
  have hcompare := hdom.sum_toReal_mul_le hmono
  have hlow : c ≤ (∑ x, (μ x).toReal * u x) + ∑ x, (ν x).toReal * v x := by
    calc
      c = ∑ x, (μ x).toReal * c := by rw [← sum_mul, sum_toReal, one_mul]
      _ ≤ ∑ x, (μ x).toReal * (u x + g x) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hug x) ENNReal.toReal_nonneg
      _ = (∑ x, (μ x).toReal * u x) + ∑ x, (μ x).toReal * g x := by
        simp [mul_add, sum_add_distrib]
      _ ≤ (∑ x, (μ x).toReal * u x) + ∑ x, (ν x).toReal * g x := add_le_add le_rfl hcompare
      _ ≤ _ := add_le_add le_rfl
        (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hgv x) ENNReal.toReal_nonneg)
  have hexpand : ((fun x => (μ x).toReal), (fun x => (ν x).toReal)) =
      (∑ x, (μ x).toReal • (Pi.single x (1 : ℝ), (0 : α → ℝ))) +
        ∑ x, (ν x).toReal • ((0 : α → ℝ), Pi.single x (1 : ℝ)) := by
    ext x <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  rw [hexpand, map_add, map_sum, map_sum] at hLc
  simp only [map_smul, smul_eq_mul] at hLc
  exact (not_lt_of_ge hlow) hLc

/-- **Finite monotone coupling theorem.** Stochastic domination gives a joint PMF
with the prescribed marginals and almost-sure order, with the dominating law second. -/
theorem exists_monotone_coupling [Finite α] {μ ν : PMF α}
    (hdom : StochasticallyDominates ν μ) :
    ∃ γ : PMF (α × α), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      ∀ z ∈ γ.support, z.1 ≤ z.2 := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨κ, _, w, z, hw, hsum, hz, heq⟩ :=
    (mem_convexHull_iff_exists_fintype).mp (mem_convexHull_ordered μ ν hdom)
  choose pair hpair using hz
  let r : PMF κ := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one])
  let γ := r.map (fun i => (pair i).val)
  have hr (i : κ) : (r i).toReal = w i := ENNReal.toReal_ofReal (hw i)
  have hmarg (f : α × α → α) (law : PMF α)
      (hcoord : ∀ x, (∑ i, w i * (if x = f (pair i).val then 1 else 0)) = (law x).toReal) :
      γ.map f = law := by
    apply PMF.ext
    intro x
    apply (ENNReal.toReal_eq_toReal_iff' ((γ.map f).apply_ne_top x) (law.apply_ne_top x)).mp
    rw [show γ.map f = r.map (fun i => f (pair i).val) from PMF.map_comp _ _ _]
    rw [map_apply_toReal]
    simp only [hr]
    convert hcoord x using 1
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  refine ⟨γ, hmarg Prod.fst μ ?_, hmarg Prod.snd ν ?_, ?_⟩
  · intro x
    have hh := congrArg (fun p : (α → ℝ) × (α → ℝ) => p.1 x) heq
    simp only [← hpair, Prod.fst_sum, Prod.smul_fst] at hh
    simpa only [Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply] using hh
  · intro x
    have hh := congrArg (fun p : (α → ℝ) × (α → ℝ) => p.2 x) heq
    simp only [← hpair, Prod.snd_sum, Prod.smul_snd] at hh
    simpa only [Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply] using hh
  · intro p hp
    obtain ⟨i, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact (pair i).property

/-- The second marginal of a joint PMF supported on ordered pairs stochastically
dominates the first. -/
theorem stochasticallyDominates_of_monotone_coupling {μ ν : PMF α} (γ : PMF (α × α))
    (hleft : γ.map Prod.fst = μ) (hright : γ.map Prod.snd = ν)
    (horder : ∀ z ∈ γ.support, z.1 ≤ z.2) : StochasticallyDominates ν μ := by
  intro U hU
  rw [← hleft, ← hright, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact γ.toOuterMeasure_mono fun z ⟨hx, hz⟩ => hU (horder z hz) hx

end Cslib.Probability.PMF
