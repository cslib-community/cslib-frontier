/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.PigouBound
public import Mathlib.Topology.ContinuousOn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of the Pigou bound for inhomogeneous latency classes

In `CslibFrontier.GameTheory.Congestion.PigouBound`, the lower-bound tightness theorem
(`NonatomicCongestionGame.exists_lt_cost_of_lt_pigouBound`, corresponding to
[Roughgarden2007Routing], Proposition 18.19, p. 473) assumes that the latency class `C` contains
every nonnegative constant function so that a two-link Pigou network can place the constant latency
`c(r)` on the upper link.

Roughgarden ([Roughgarden2003], Section 4.3, Lemma 4.8 and Theorem 4.9, pp. 16–17;
[Roughgarden2007Routing], Section 18.4.1, p. 473, and Exercise 18.5, p. 485) observed that the
exact same worst-case price of anarchy `α(C)` persists without assuming any constant functions in
`C`, provided `C` is **inhomogeneous**: it contains at least one latency `c₀ ∈ C` with `c₀ 0 > 0`.
Given any `c ∈ C` and `0 ≤ x < r` approximating `α(C)`, a single-commodity union of disjoint paths
(`NonatomicCongestionGame.inhomogeneousPigouNetwork q n p c c₀ r`) replaces the single `c`-edge
by `q` copies of `c` in series and simulates the constant `c(r)` edge by `n` parallel disjoint
paths, each consisting of `p` copies of `c₀` in series. Choosing `p = ⌈q · c(r) / c₀(0)⌉` makes
routing all traffic `r` on the `c`-path a Wardrop equilibrium (`q · c(r) ≤ p · c₀(0)`), while
choosing `q` and `n` large drives `(p / q) · c₀((r - x) / n) → c(r)` by continuity of `c₀` at `0`.

## Main definitions

* `Cslib.GameTheory.IsInhomogeneous`: a latency class `C` contains some `c₀ ∈ C` with `0 < c₀ 0`.
* `Cslib.GameTheory.NonatomicCongestionGame.inhomogeneousPigouNetwork`: single-commodity union of
  one `q`-edge `c`-path and `n` disjoint `p`-edge `c₀`-paths.

## Main results

* `Cslib.GameTheory.NonatomicCongestionGame.exists_lt_cost_of_lt_pigouBound_of_inhomogeneous`
  ([Roughgarden2007Routing], Exercise 18.5, p. 485; [Roughgarden2003], Theorem 4.9): for any
  inhomogeneous class `C` of nonnegative, nondecreasing, continuous latencies on `[0, ∞)`, every
  `β` strictly below `pigouBound C` is exceeded by the price of anarchy of a single-commodity
  `inhomogeneousPigouNetwork` with all latencies in `C`.
* `Cslib.GameTheory.NonatomicCongestionGame.pigouBound_le_ofReal_iff_of_inhomogeneous`
  ([Roughgarden2007Routing], Exercise 18.5, p. 485; [Roughgarden2003], Theorem 4.9): exact `iff`
  characterization of the worst-case price of anarchy for inhomogeneous latency classes.

## References

* [Roughgarden2003]
* [Roughgarden2007Routing]
-/

public section

namespace Cslib.GameTheory

open Filter Set
open scoped ENNReal Topology

/-- A class `C` of latency functions is **inhomogeneous** if it contains at least one function
`c₀ ∈ C` with `0 < c₀ 0` ([Roughgarden2007Routing], Exercise 18.5, p. 485). -/
@[expose] def IsInhomogeneous (C : Set (ℝ → ℝ)) : Prop :=
  ∃ c₀ ∈ C, 0 < c₀ 0

namespace NonatomicCongestionGame

/-- Single-commodity **inhomogeneous Pigou network** ([Roughgarden2003], Section 4.3, p. 16;
[Roughgarden2007Routing], Exercise 18.5, p. 485): path `0` has `q` edges in series with latency
`c`, and each of the `n` parallel alternative paths `1, ..., n` has `p` edges in series with
latency `c₀`, all pairwise edge-disjoint, with total demand rate `r`. -/
@[expose] def inhomogeneousPigouNetwork (q n p : ℕ) (c c₀ : ℝ → ℝ) (r : ℝ) :
    NonatomicCongestionGame Unit (Fin (n + 1)) (Fin q ⊕ Fin n × Fin p) where
  commodity _ := ()
  resources x :=
    Fin.cases (Finset.univ.image Sum.inl)
      (fun k => Finset.univ.image fun j : Fin p => Sum.inr (k, j)) x
  rate _ := r
  latency e := Sum.elim (fun _ => c) (fun _ => c₀) e

/-- Every edge latency of `inhomogeneousPigouNetwork q n p c c₀ r` lies in `C` when `c, c₀ ∈ C`. -/
theorem inhomogeneousPigouNetwork_latency_mem {C : Set (ℝ → ℝ)} {q n p : ℕ} {c c₀ : ℝ → ℝ} {r : ℝ}
    (hc : c ∈ C) (hc₀ : c₀ ∈ C) (e : Fin q ⊕ Fin n × Fin p) :
    (inhomogeneousPigouNetwork q n p c c₀ r).latency e ∈ C := by
  cases e <;> simpa [inhomogeneousPigouNetwork]

/-- Path latencies in `inhomogeneousPigouNetwork`: path `0` has latency `q * c (f 0)` and each
alternative path `k.succ` has latency `p * c₀ (f k.succ)`. -/
theorem inhomogeneousPigouNetwork_pathLatency (q n p : ℕ) (c c₀ : ℝ → ℝ) (r : ℝ)
    (f : Fin (n + 1) → ℝ) :
    (inhomogeneousPigouNetwork q n p c c₀ r).pathLatency f 0 = q * c (f 0) ∧
      ∀ k : Fin n,
        (inhomogeneousPigouNetwork q n p c c₀ r).pathLatency f k.succ = p * c₀ (f k.succ) := by
  have hef_inl (j : Fin q) :
      (inhomogeneousPigouNetwork q n p c c₀ r).edgeFlow f (Sum.inl j) = f 0 := by
    have hfilt : (Finset.univ.filter fun x : Fin (n + 1) =>
        Sum.inl j ∈ (inhomogeneousPigouNetwork q n p c c₀ r).resources x) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.cases ?_ (fun k => ?_) x <;> simp [inhomogeneousPigouNetwork]
    simp only [edgeFlow, hfilt, Finset.sum_singleton]
  have hef_inr (k : Fin n) (j : Fin p) :
      (inhomogeneousPigouNetwork q n p c c₀ r).edgeFlow f (Sum.inr (k, j)) = f k.succ := by
    have hfilt : (Finset.univ.filter fun x : Fin (n + 1) =>
        Sum.inr (k, j) ∈ (inhomogeneousPigouNetwork q n p c c₀ r).resources x) = {k.succ} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.cases ?_ (fun m => ?_) x
      · simp [inhomogeneousPigouNetwork, Ne.symm (Fin.succ_ne_zero k)]
      · simp [inhomogeneousPigouNetwork]
    simp only [edgeFlow, hfilt, Finset.sum_singleton]
  refine ⟨?_, fun k => ?_⟩
  · change ∑ e ∈ Finset.univ.image Sum.inl,
      (inhomogeneousPigouNetwork q n p c c₀ r).latency e
        ((inhomogeneousPigouNetwork q n p c c₀ r).edgeFlow f e) = _
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    simp_rw [hef_inl]
    simp [inhomogeneousPigouNetwork]
  · change ∑ e ∈ Finset.univ.image (fun j : Fin p => Sum.inr (k, j)),
      (inhomogeneousPigouNetwork q n p c c₀ r).latency e
        ((inhomogeneousPigouNetwork q n p c c₀ r).edgeFlow f e) = _
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)]
    simp_rw [hef_inr]
    simp [inhomogeneousPigouNetwork]

/-- Routing all traffic `r ≥ 0` on path `0` is a Wardrop equilibrium of
`inhomogeneousPigouNetwork q n p c c₀ r` whenever `q * c r ≤ p * c₀ 0`. -/
theorem inhomogeneousPigouNetwork_isWardrop {q n p : ℕ} {c c₀ : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hlat : (q : ℝ) * c r ≤ (p : ℝ) * c₀ 0) :
    (inhomogeneousPigouNetwork q n p c c₀ r).IsWardrop (Fin.cases r (fun _ => 0)) := by
  let f : Fin (n + 1) → ℝ := Fin.cases r (fun _ => 0)
  have hfeas : (inhomogeneousPigouNetwork q n p c c₀ r).IsFeasible f := by
    refine ⟨fun x => Fin.cases hr (fun _ => le_rfl) x, fun _ => ?_⟩
    simp [inhomogeneousPigouNetwork, Fin.sum_univ_succ, f]
  refine ⟨hfeas, fun x y _ hpos => ?_⟩
  have hx0 : x = 0 := by
    revert hpos
    refine Fin.cases (fun _ => rfl) (fun k hpos => ?_) x
    simp only [Fin.cases_succ] at hpos
    exact absurd hpos (lt_irrefl 0)
  subst hx0
  obtain ⟨hl0, hlS⟩ := inhomogeneousPigouNetwork_pathLatency q n p c c₀ r f
  rw [hl0]
  refine Fin.cases (by rw [hl0]) (fun k => ?_) y
  rw [hlS k]
  simpa [f] using hlat

/-- Routing `x` on path `0` and `(r - x) / n` on each of the `n > 0` alternative paths is feasible
when `0 ≤ x ≤ r`. -/
theorem inhomogeneousPigouNetwork_isFeasible_split {q n p : ℕ} {c c₀ : ℝ → ℝ} {r x : ℝ}
    (hn : 0 < n) (hx : 0 ≤ x) (hxr : x ≤ r) :
    (inhomogeneousPigouNetwork q n p c c₀ r).IsFeasible
      (Fin.cases x (fun _ => (r - x) / (n : ℝ))) := by
  refine ⟨fun u => Fin.cases hx (fun _ => div_nonneg (sub_nonneg.2 hxr) (Nat.cast_nonneg n)) u,
    fun _ => ?_⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [inhomogeneousPigouNetwork, Finset.filter_true, Fin.sum_univ_succ, Fin.cases_zero,
    Fin.cases_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnR]
  ring

/-- Cost of the split flow `Fin.cases x (fun _ => (r - x) / n)` in `inhomogeneousPigouNetwork`. -/
theorem inhomogeneousPigouNetwork_cost_split {q n p : ℕ} {c c₀ : ℝ → ℝ} {r x : ℝ} (hn : 0 < n) :
    (inhomogeneousPigouNetwork q n p c c₀ r).cost (Fin.cases x (fun _ => (r - x) / (n : ℝ))) =
      x * ((q : ℝ) * c x) + (r - x) * ((p : ℝ) * c₀ ((r - x) / (n : ℝ))) := by
  let g : Fin (n + 1) → ℝ := Fin.cases x (fun _ => (r - x) / (n : ℝ))
  obtain ⟨hl0, hlS⟩ := inhomogeneousPigouNetwork_pathLatency q n p c c₀ r g
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [cost, Fin.sum_univ_succ, hl0, hlS, g, Fin.cases_zero, Fin.cases_succ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnR]

/-- **Tightness of the Pigou bound for inhomogeneous latency classes** ([Roughgarden2007Routing],
Exercise 18.5, p. 485; [Roughgarden2003], Theorem 4.9, p. 17): if `C` is an inhomogeneous class of
nonnegative, nondecreasing, continuous latency functions on `[0, ∞)`, then every `β` strictly
below `pigouBound C` is exceeded by the price of anarchy of a single-commodity
`inhomogeneousPigouNetwork` whose latencies all belong to `C` (without requiring constant functions
in `C`). -/
theorem exists_lt_cost_of_lt_pigouBound_of_inhomogeneous {C : Set (ℝ → ℝ)}
    (hC : ∀ c ∈ C, ∀ x, 0 ≤ x → 0 ≤ c x)
    (hCm : ∀ c ∈ C, MonotoneOn c (Ici 0))
    (hCc : ∀ c ∈ C, ContinuousOn c (Ici 0))
    (hinhom : IsInhomogeneous C)
    {β : ℝ} (hβ : ENNReal.ofReal β < pigouBound C) :
    ∃ (q n p : ℕ) (G : NonatomicCongestionGame Unit (Fin (n + 1)) (Fin q ⊕ Fin n × Fin p))
      (f g : Fin (n + 1) → ℝ),
      (∀ e, G.latency e ∈ C) ∧ G.IsWardrop f ∧ G.IsFeasible g ∧ 0 < G.cost g ∧
        β * G.cost g < G.cost f := by
  obtain ⟨c₀, hc₀, hc₀0⟩ := hinhom
  rcases lt_or_ge β 1 with hβ1 | hβ1
  · let G := inhomogeneousPigouNetwork 1 0 0 c₀ c₀ 1
    let f : Fin 1 → ℝ := Fin.cases 1 (fun _ => 0)
    have hf : G.IsWardrop f := by
      refine ⟨⟨fun u => Fin.cases zero_le_one (fun k => k.elim0) u, fun _ => ?_⟩,
        fun u v _ _ => ?_⟩
      · simp [G, inhomogeneousPigouNetwork, f]
      · rw [Fin.eq_zero u, Fin.eq_zero v]
    have hcost_f : G.cost f = c₀ 1 := by
      obtain ⟨hl0, _⟩ := inhomogeneousPigouNetwork_pathLatency 1 0 0 c₀ c₀ 1 f
      simp [cost, G, hl0, f]
    have hc₀1 : 0 < c₀ 1 := lt_of_lt_of_le hc₀0 (hCm c₀ hc₀ le_rfl zero_le_one zero_le_one)
    refine ⟨1, 0, 0, G, f, f, inhomogeneousPigouNetwork_latency_mem hc₀ hc₀, hf, hf.1,
      hcost_f.symm ▸ hc₀1, ?_⟩
    rw [hcost_f]
    nlinarith
  · obtain ⟨c, hc, r, x, hr, hx, hlt⟩ := lt_pigouBound_iff.1 hβ
    rw [pigouRatio, ENNReal.ofReal_lt_ofReal_iff'] at hlt
    obtain ⟨hlt, hpos⟩ := hlt
    have hcr : 0 ≤ c r := hC c hc r hr
    have hcx : 0 ≤ c x := hC c hc x hx
    set D : ℝ := x * c x + (r - x) * c r
    have hN0 : 0 ≤ r * c r := mul_nonneg hr hcr
    have hD : 0 < D := by
      rcases lt_or_ge 0 D with h | h
      · exact h
      · exact absurd (div_nonpos_of_nonneg_of_nonpos hN0 h) (not_le.2 hpos)
    have hβD_lt : β * D < r * c r := (lt_div_iff₀ hD).1 hlt
    have hN_pos : 0 < r * c r := lt_of_le_of_lt (mul_nonneg (by linarith) hD.le) hβD_lt
    have hcr_pos : 0 < c r := pos_of_mul_pos_right hN_pos hr
    have hxr : x < r := by
      by_contra hrx
      have hle : c r ≤ c x := hCm c hc hr hx (not_lt.1 hrx)
      have hD_ge : r * c r ≤ D := by
        dsimp only [D]
        nlinarith [mul_nonneg hx (sub_nonneg.2 hle)]
      nlinarith
    have hrx_pos : 0 < r - x := sub_pos.2 hxr
    have hβ_pos : 0 < β := by linarith
    set δ : ℝ := (r * c r - β * D) / (2 * β * (r - x))
    have hδ_pos : 0 < δ := div_pos (sub_pos.2 hβD_lt) (by positivity)
    obtain ⟨Q, hQ⟩ := exists_nat_gt (2 * c₀ 0 / δ)
    set q : ℕ := max Q 1
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (le_max_right Q 1)
    have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
    have hq_bound : c₀ 0 / (q : ℝ) < δ / 2 := by
      have hQ_le : (Q : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 (le_max_left Q 1)
      have h1 : 2 * c₀ 0 / δ < (q : ℝ) := lt_of_lt_of_le hQ hQ_le
      rw [div_lt_iff₀ hδ_pos] at h1
      rw [div_lt_div_iff₀ hqR_pos zero_lt_two]
      linarith
    set p : ℕ := Nat.ceil ((q : ℝ) * c r / c₀ 0)
    have hp_ge : (q : ℝ) * c r / c₀ 0 ≤ (p : ℝ) := Nat.le_ceil _
    have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le (by positivity) hp_ge
    have hp_lt : (p : ℝ) < (q : ℝ) * c r / c₀ 0 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlat : (q : ℝ) * c r ≤ (p : ℝ) * c₀ 0 := (div_le_iff₀ hc₀0).1 hp_ge
    have hpq_c₀0 : ((p : ℝ) / (q : ℝ)) * c₀ 0 < c r + δ / 2 := by
      have h1 : (p : ℝ) * c₀ 0 < (q : ℝ) * c r + c₀ 0 := by
        have := (mul_lt_mul_of_pos_right hp_lt hc₀0)
        rw [add_mul, one_mul, div_mul_cancel₀ _ hc₀0.ne'] at this
        exact this
      have h2 : ((p : ℝ) / (q : ℝ)) * c₀ 0 < c r + c₀ 0 / (q : ℝ) := by
        rw [div_mul_eq_mul_div, ← mul_div_cancel_left₀ (c r) hqR_pos.ne', ← add_div]
        exact div_lt_div_of_pos_right h1 hqR_pos
      linarith
    have hcont0 : ContinuousWithinAt c₀ (Ici 0) 0 := hCc c₀ hc₀ 0 le_rfl
    have htend_seq : Tendsto (fun m : ℕ => (r - x) / ((m : ℝ) + 1)) atTop (𝓝[Ici 0] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [div_eq_mul_inv, mul_zero] using h1.const_mul (r - x)
      · exact Eventually.of_forall fun m => div_nonneg hrx_pos.le (by positivity)
    have htend_c₀ : Tendsto (fun m : ℕ => c₀ ((r - x) / ((m : ℝ) + 1))) atTop (𝓝 (c₀ 0)) :=
      hcont0.tendsto.comp htend_seq
    have hε_pos : 0 < (δ / 2) * ((q : ℝ) / (p : ℝ)) := by positivity
    have hev : ∀ᶠ m : ℕ in atTop,
        c₀ ((r - x) / ((m : ℝ) + 1)) < c₀ 0 + (δ / 2) * ((q : ℝ) / (p : ℝ)) :=
      (tendsto_order.1 htend_c₀).2 _ (lt_add_of_pos_right (c₀ 0) hε_pos)
    obtain ⟨m, hm⟩ := hev.exists
    set n : ℕ := m + 1
    have hn_pos : 0 < n := Nat.succ_pos m
    have hn_cast : (n : ℝ) = (m : ℝ) + 1 := by simp [n]
    have hc₀_step : ((p : ℝ) / (q : ℝ)) * c₀ ((r - x) / (n : ℝ)) < c r + δ := by
      rw [hn_cast]
      have hmul : ((p : ℝ) / (q : ℝ)) * c₀ ((r - x) / ((m : ℝ) + 1)) <
          ((p : ℝ) / (q : ℝ)) * (c₀ 0 + (δ / 2) * ((q : ℝ) / (p : ℝ))) :=
        mul_lt_mul_of_pos_left hm (by positivity)
      have hcancel : ((p : ℝ) / (q : ℝ)) * ((δ / 2) * ((q : ℝ) / (p : ℝ))) = δ / 2 := by
        field_simp [hp_pos.ne', hqR_pos.ne']
      linarith [mul_add ((p : ℝ) / (q : ℝ)) (c₀ 0) ((δ / 2) * ((q : ℝ) / (p : ℝ)))]
    let G := inhomogeneousPigouNetwork q n p c c₀ r
    let f : Fin (n + 1) → ℝ := Fin.cases r (fun _ => 0)
    let g : Fin (n + 1) → ℝ := Fin.cases x (fun _ => (r - x) / (n : ℝ))
    have hcost_f : G.cost f = (q : ℝ) * (r * c r) := by
      obtain ⟨hl0, _⟩ := inhomogeneousPigouNetwork_pathLatency q n p c c₀ r f
      simp only [cost, G, Fin.sum_univ_succ, hl0, f, Fin.cases_zero, Fin.cases_succ, zero_mul,
        Finset.sum_const_zero, add_zero]
      ring
    have hcost_g : G.cost g =
        (q : ℝ) * (x * c x + (r - x) * (((p : ℝ) / (q : ℝ)) * c₀ ((r - x) / (n : ℝ)))) := by
      rw [inhomogeneousPigouNetwork_cost_split hn_pos]
      field_simp [hqR_pos.ne']
    have hcost_g_pos : 0 < G.cost g := by
      have hc₀_mono : c₀ 0 ≤ c₀ ((r - x) / (n : ℝ)) :=
        hCm c₀ hc₀ le_rfl (div_nonneg hrx_pos.le (Nat.cast_nonneg n))
          (div_nonneg hrx_pos.le (Nat.cast_nonneg n))
      have hge_cr : c r ≤ ((p : ℝ) / (q : ℝ)) * c₀ ((r - x) / (n : ℝ)) := by
        have h1 : c r ≤ ((p : ℝ) / (q : ℝ)) * c₀ 0 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hqR_pos]
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hc₀_mono (by positivity))
      have hD_le : D ≤ x * c x + (r - x) * (((p : ℝ) / (q : ℝ)) * c₀ ((r - x) / (n : ℝ))) := by
        dsimp only [D]
        nlinarith
      rw [hcost_g]
      exact mul_pos hqR_pos (lt_of_lt_of_le hD hD_le)
    have hratio : β * G.cost g < G.cost f := by
      rw [hcost_g, hcost_f]
      have h1 : x * c x + (r - x) * (((p : ℝ) / (q : ℝ)) * c₀ ((r - x) / (n : ℝ))) <
          D + (r - x) * δ := by
        dsimp only [D]
        nlinarith
      have h2 : β * (D + (r - x) * δ) < r * c r := by
        have hδ_eq : β * ((r - x) * δ) = (r * c r - β * D) / 2 := by
          dsimp only [δ]
          field_simp [hβ_pos.ne', hrx_pos.ne']
        linarith [mul_add β D ((r - x) * δ)]
      have h3 : β * (x * c x + (r - x) * (((p : ℝ) / (q : ℝ)) * c₀ ((r - x) / (n : ℝ)))) <
          r * c r :=
        lt_trans (mul_lt_mul_of_pos_left h1 hβ_pos) h2
      nlinarith
    exact ⟨q, n, p, G, f, g, inhomogeneousPigouNetwork_latency_mem hc hc₀,
      inhomogeneousPigouNetwork_isWardrop hr hlat,
      inhomogeneousPigouNetwork_isFeasible_split hn_pos hx hxr.le, hcost_g_pos, hratio⟩

/-- **The Pigou bound is the exact worst-case price of anarchy for every inhomogeneous class**
([Roughgarden2007Routing], Exercise 18.5, p. 485; [Roughgarden2003], Theorem 4.9, p. 17): for an
inhomogeneous class `C` of nonnegative, nondecreasing, continuous latencies on `[0, ∞)`,
`pigouBound C ≤ ENNReal.ofReal β` if and only if every nonatomic congestion game with latencies
in `C` has price of anarchy at most `β`. -/
theorem pigouBound_le_ofReal_iff_of_inhomogeneous {C : Set (ℝ → ℝ)}
    (hC : ∀ c ∈ C, ∀ x, 0 ≤ x → 0 ≤ c x)
    (hCm : ∀ c ∈ C, MonotoneOn c (Ici 0))
    (hCc : ∀ c ∈ C, ContinuousOn c (Ici 0))
    (hinhom : IsInhomogeneous C) {β : ℝ} :
    pigouBound C ≤ ENNReal.ofReal β ↔
      ∀ (K P E : Type) [Fintype P] [Finite E] [DecidableEq K] [DecidableEq E]
        (G : NonatomicCongestionGame K P E) (f g : P → ℝ), (∀ e, G.latency e ∈ C) →
          G.IsWardrop f → G.IsFeasible g → G.cost f ≤ β * G.cost g := by
  refine ⟨fun h K P E _ _ _ _ G f g hG hf hg => ?_, fun h => by_contra fun hlt => ?_⟩
  · obtain ⟨c₀, hc₀, hc₀0⟩ := hinhom
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal β :=
      (one_le_pigouBound hc₀ zero_le_one <| by
        have := lt_of_lt_of_le hc₀0 (hCm c₀ hc₀ le_rfl zero_le_one zero_le_one)
        linarith).trans h
    have hβ : 0 ≤ β := by
      by_contra hneg
      rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hneg)] at h1
      exact absurd h1 (by norm_num)
    exact (hf.cost_le_toReal_pigouBound_mul (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) hG
      (fun e => hC _ (hG e)) (fun e => hCm _ (hG e)) hg).trans <|
      mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hβ h)
        (G.cost_nonneg (fun e => hC _ (hG e)) hg.1)
  · obtain ⟨q, n, p, G, f, g, hG, hf, hg, -, hlt'⟩ :=
      exists_lt_cost_of_lt_pigouBound_of_inhomogeneous hC hCm hCc hinhom (not_le.1 hlt)
    exact (not_le.2 hlt') (h Unit (Fin (n + 1)) (Fin q ⊕ Fin n × Fin p) G f g hG hf hg)

end NonatomicCongestionGame

end Cslib.GameTheory
