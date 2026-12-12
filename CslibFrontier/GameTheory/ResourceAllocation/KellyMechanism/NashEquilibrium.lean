/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Price-anticipating Kelly Nash equilibria, `GAME`, and variational inequality

Develops the potential optimization problem `GAME` (`KellyGame.modifiedUtility`, `modifiedWelfare`,
`IsGameOptimum`), single-user payoff concavity and continuous differentiability, the first-order
KKT characterization of price-anticipating Nash equilibria, existence and uniqueness of the Nash
equilibrium and `GAME` maximizer, and the Nash variational inequality ([Johari2007], §21.2,
Theorem 21.2 & Corollary 21.3; [JohariTsitsiklis2004]; [RoughgardenTardos2007], §17.2.4 &
Exercises 17.4–17.5).

## Main definitions

* `Cslib.GameTheory.KellyGame.modifiedUtility`, `modifiedWelfare`, `IsGameOptimum`: the `GAME`
  optimization problem ([Johari2007], Eqs. (21.14)–(21.17), p. 548).

## Main results

* `Cslib.GameTheory.KellyGame.strictConcaveOn_payoff`,
  `Cslib.GameTheory.KellyGame.hasDerivWithinAt_payoff`,
  `Cslib.GameTheory.KellyGame.continuousOn_derivWithin_payoff`: strict concavity and continuous
  differentiability of a user's payoff in its own bid when competing bids are positive.
* `Cslib.GameTheory.KellyGame.IsNashEquilibrium.exists_two_pos_bids`: every Nash equilibrium has
  at least two strictly positive bids.
* `Cslib.GameTheory.KellyGame.isNashEquilibrium_iff_kkt`: first-order KKT characterization of
  price-anticipating Nash equilibria.
* `Cslib.GameTheory.KellyGame.existsUnique_isNashEquilibrium`: existence and uniqueness of the
  price-anticipating Nash equilibrium and equivalence with the unique maximizer of `GAME`.
* `Cslib.GameTheory.KellyGame.IsNashEquilibrium.variational_inequality`: variational inequality
  characterizing the Nash allocation.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory.KellyGame

variable {ι : Type*} (G : KellyGame ι)

/-- The modified utility `Û_i(x) = (1 - x / C) U_i(x) + (1 / C) ∫_0^x U_i(z) dz` defining the
potential optimization problem `GAME` ([Johari2007], §21.2, Theorem 21.2). -/
@[expose] noncomputable def modifiedUtility (i : ι) (x : ℝ) : ℝ :=
  (1 - x / G.capacity) * G.utility i x + (1 / G.capacity) * ∫ z in (0 : ℝ)..x, G.utility i z

/-- Aggregate modified welfare `∑_i Û_i(d_i)` (the objective of `GAME`). -/
@[expose] noncomputable def modifiedWelfare [Fintype ι] (d : ι → ℝ) : ℝ :=
  ∑ i, G.modifiedUtility i (d i)

/-- A feasible allocation `d` solves `GAME` if it maximizes aggregate modified welfare over all
feasible allocations ([Johari2007], §21.2, Theorem 21.2). -/
@[expose] def IsGameOptimum [Fintype ι] (d : ι → ℝ) : Prop :=
  G.IsFeasibleAllocation d ∧
    ∀ x, G.IsFeasibleAllocation x → G.modifiedWelfare x ≤ G.modifiedWelfare d

/-! ### Properties of the modified utility `Û_i` -/

section ModifiedUtility

/-- Derivative of `modifiedUtility G i` on `[0, C]`: `Û_i'(x) = (1 - x / C) U_i'(x)`. -/
theorem hasDerivWithinAt_modifiedUtility {G : KellyGame ι} {i : ι}
    (hu : IsAdmissibleUtility (G.utility i)) {x : ℝ} (hx : x ∈ Icc 0 G.capacity) :
    HasDerivWithinAt (G.modifiedUtility i)
      ((1 - x / G.capacity) * derivWithin (G.utility i) (Ici 0) x) (Icc 0 G.capacity) x := by
  have h1 : HasDerivWithinAt (fun t : ℝ => 1 - t / G.capacity) (-(1 / G.capacity))
      (Icc 0 G.capacity) x :=
    (((hasDerivAt_id' x).div_const G.capacity).const_sub (1 : ℝ)).hasDerivWithinAt
  exact (((h1.mul ((hu.hasDerivWithinAt hx.1).mono fun _ hz => hz.1)).add
    (((hasDerivWithinAt_integral_Ici_of_continuousOn hu.continuousOn hx.1).mono
      (Icc_subset_Ici_self : Icc 0 G.capacity ⊆ Ici 0)).const_mul
      (1 / G.capacity))).congr (fun _ _ => rfl) rfl).congr_deriv (by ring)

/-- Each modified utility `Û_i` is strictly concave on `[0, C]` whenever `U_i` is concave and
strictly increasing (even when `U_i` is linear). -/
theorem modifiedUtility_strictConcaveOn {G : KellyGame ι} (hC : 0 < G.capacity) {i : ι}
    (hu : IsAdmissibleUtility (G.utility i)) :
    StrictConcaveOn ℝ (Icc 0 G.capacity) (G.modifiedUtility i) := by
  have hcont : ContinuousOn (G.modifiedUtility i) (Icc 0 G.capacity) :=
    fun x hx => (hasDerivWithinAt_modifiedUtility hu hx).continuousWithinAt
  have hderiv_Ioo : ∀ x ∈ Ioo 0 G.capacity,
      deriv (G.modifiedUtility i) x =
        (1 - x / G.capacity) * derivWithin (G.utility i) (Ici 0) x := fun x hx =>
    ((hasDerivWithinAt_modifiedUtility hu (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).deriv
  have hanti : StrictAntiOn (deriv (G.modifiedUtility i)) (interior (Icc 0 G.capacity)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [hderiv_Ioo x hx, hderiv_Ioo y hy]
    have hux : 0 < derivWithin (G.utility i) (Ici 0) x := hu.derivWithin_pos hx.1.le
    have huy : derivWithin (G.utility i) (Ici 0) y ≤ derivWithin (G.utility i) (Ici 0) x :=
      hu.derivWithin_antitoneOn hx.1.le hy.1.le hxy.le
    have h1y : 0 < 1 - y / G.capacity := sub_pos.mpr ((div_lt_one hC).mpr hy.2)
    have h1lt : 1 - y / G.capacity < 1 - x / G.capacity :=
      sub_lt_sub_left (div_lt_div_of_pos_right hxy hC) 1
    calc (1 - y / G.capacity) * derivWithin (G.utility i) (Ici 0) y
        ≤ (1 - y / G.capacity) * derivWithin (G.utility i) (Ici 0) x :=
          mul_le_mul_of_nonneg_left huy h1y.le
      _ < (1 - x / G.capacity) * derivWithin (G.utility i) (Ici 0) x :=
          mul_lt_mul_of_pos_right h1lt hux
  exact hanti.strictConcaveOn_of_deriv (convex_Icc 0 G.capacity) hcont

theorem modifiedUtility_strictMonoOn {G : KellyGame ι} (hC : 0 < G.capacity) {i : ι}
    (hu : IsAdmissibleUtility (G.utility i)) :
    StrictMonoOn (G.modifiedUtility i) (Icc 0 G.capacity) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 G.capacity)
    (fun x hx => (hasDerivWithinAt_modifiedUtility hu hx).continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [((hasDerivWithinAt_modifiedUtility hu (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv]
  exact mul_pos (sub_pos.mpr ((div_lt_one hC).mpr hx.2)) (hu.derivWithin_pos hx.1.le)

end ModifiedUtility

/-! ### Price-anticipating Nash equilibrium, `GAME`, and variational inequality -/

section NashEquilibrium

variable [Fintype ι] [DecidableEq ι]

/-- At any Nash equilibrium with strictly increasing utilities and positive capacity, the sum of
all *other* users' bids is strictly positive for every user `i` (so at least two users bid
strictly positively; in particular, no Nash equilibrium exists with a single user). -/
theorem IsNashEquilibrium.sum_erase_pos {G : KellyGame ι} (hC : 0 < G.capacity)
    (hmono : ∀ i, StrictMonoOn (G.utility i) (Ici 0)) {w : ι → ℝ} (hne : G.IsNashEquilibrium w)
    (i : ι) : 0 < ∑ j ∈ Finset.univ.erase i, w j := by
  obtain ⟨hw, hbr⟩ := hne
  refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hw j) (Ne.symm fun hzero => ?_)
  have hsum_w : ∑ j, w j = w i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero, add_zero]
  have hupd_alloc : ∀ t : ℝ, 0 < t → G.allocation (Function.update w i t) i = G.capacity :=
    fun t ht => by
      have hsum : ∑ j, Function.update w i t j = t := by
        rw [sum_comp_update_eq (fun _ z => z), hsum_w]
        ring
      simp only [allocation, Function.update_self, hsum, mul_div_cancel_right₀ _ ht.ne']
  rcases eq_or_lt_of_le (hw i) with hwi0 | hwi_pos
  · have hsum0 : ∑ j, w j = 0 := hsum_w.trans hwi0.symm
    have hult := hmono i le_rfl hC.le hC
    set t := (G.utility i G.capacity - G.utility i 0) / 2
    have ht : 0 < t := half_pos (sub_pos.mpr hult)
    have hle := hbr i t ht.le
    simp only [payoff, Function.update_self, hupd_alloc t ht,
      G.allocation_eq_zero_of_sum_eq_zero hsum0, ← hwi0, sub_zero] at hle
    dsimp only [t] at hle
    linarith
  · have halloc_wi : G.allocation w i = G.capacity := by
      simp only [allocation, hsum_w, mul_div_cancel_right₀ _ hwi_pos.ne']
    have hle := hbr i (w i / 2) (half_pos hwi_pos).le
    simp only [payoff, Function.update_self, hupd_alloc _ (half_pos hwi_pos), halloc_wi] at hle
    linarith

/-- **At least two positive equilibrium bids** ([RoughgardenTardos2007], Exercise 17.5, p. 459;
[Johari2007], Theorem 21.2, p. 548): in any Nash equilibrium of a resource allocation game with
positive capacity and strictly increasing utilities, at least two distinct users submit strictly
positive bids. -/
theorem IsNashEquilibrium.exists_two_pos_bids [Nonempty ι] {G : KellyGame ι}
    (hC : 0 < G.capacity) (hmono : ∀ i, StrictMonoOn (G.utility i) (Ici 0)) {w : ι → ℝ}
    (hne : G.IsNashEquilibrium w) :
    ∃ i j, i ≠ j ∧ 0 < w i ∧ 0 < w j := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨i, _, hi⟩ := Finset.exists_pos_of_sum_pos (hne.sum_erase_pos hC hmono i₀)
  obtain ⟨j, hj_mem, hj⟩ := Finset.exists_pos_of_sum_pos (hne.sum_erase_pos hC hmono i)
  exact ⟨i, j, (Finset.ne_of_mem_erase hj_mem).symm, hi, hj⟩

theorem IsNashEquilibrium.price_pos [Nonempty ι] {G : KellyGame ι} (hC : 0 < G.capacity)
    (hmono : ∀ i, StrictMonoOn (G.utility i) (Ici 0)) {w : ι → ℝ} (hne : G.IsNashEquilibrium w) :
    0 < G.price w := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine div_pos ?_ hC
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  linarith [hne.1 i₀, hne.sum_erase_pos hC hmono i₀]

/-- At any Nash equilibrium with strictly increasing utilities, total equilibrium allocation equals
the resource capacity. -/
theorem IsNashEquilibrium.sum_allocation_eq_capacity [Nonempty ι] {G : KellyGame ι}
    (hC : 0 < G.capacity) (hmono : ∀ i, StrictMonoOn (G.utility i) (Ici 0)) {w : ι → ℝ}
    (hne : G.IsNashEquilibrium w) : ∑ i, G.allocation w i = G.capacity :=
  G.sum_allocation_eq_capacity fun h0 =>
    (hne.price_pos hC hmono).ne' (by simp only [price, h0, zero_div])

theorem IsNashEquilibrium.allocation_lt_capacity {G : KellyGame ι} (hC : 0 < G.capacity)
    (hmono : ∀ i, StrictMonoOn (G.utility i) (Ici 0)) {w : ι → ℝ} (hne : G.IsNashEquilibrium w)
    (i : ι) : G.allocation w i < G.capacity := by
  have herase := hne.sum_erase_pos hC hmono i
  have hsum := (Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)).symm
  rw [allocation, div_lt_iff₀ (by linarith [hne.1 i])]
  nlinarith

/-- Strict concavity of a user's single-variable allocation response `t ↦ C · t / (t + s)` on
`[0, ∞)` when other users' aggregate bid `s` is strictly positive. -/
private theorem strictConcaveOn_propAlloc {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun t => C * t / (t + s)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hxs : 0 < x + s := by linarith [mem_Ici.mp hx]
  have hys : 0 < y + s := by linarith [mem_Ici.mp hy]
  have habs : 0 < a * x + b * y + s := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
  simp only [smul_eq_mul]
  have hdiff :
      C * (a * x + b * y) / (a * x + b * y + s) -
        (a * (C * x / (x + s)) + b * (C * y / (y + s))) =
      C * s * a * b * (x - y) ^ 2 / ((a * x + b * y + s) * (x + s) * (y + s)) := by
    field_simp
    rw [eq_sub_of_add_eq hab]
    ring
  have hpos : 0 < C * s * a * b * (x - y) ^ 2 / ((a * x + b * y + s) * (x + s) * (y + s)) :=
    div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) (by positivity)
  linarith

private theorem strictConcaveOn_userPayoff {C s : ℝ} {u : ℝ → ℝ} (hC : 0 < C) (hs : 0 < s)
    (hu : IsAdmissibleUtility u) :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun t => u (C * t / (t + s)) - t) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hmem : ∀ z : ℝ, 0 ≤ z → 0 ≤ C * z / (z + s) :=
    fun z hz => div_nonneg (mul_nonneg hC.le hz) (by linarith)
  have hfx := hmem x hx
  have hfy := hmem y hy
  have hcomb : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)
  have hmono := hu.strictMonoOn
    (add_nonneg (mul_nonneg ha.le hfx) (mul_nonneg hb.le hfy)) (hmem _ hcomb)
    ((strictConcaveOn_propAlloc hC hs).2 hx hy hxy ha hb hab)
  have hconc := hu.concaveOn.2 hfx hfy ha.le hb.le hab
  simp only [smul_eq_mul] at hmono hconc ⊢
  linarith

private theorem payoff_update_eq (G : KellyGame ι) (w : ι → ℝ) (i : ι) (t : ℝ) :
    G.payoff (Function.update w i t) i =
      G.utility i (G.capacity * t / (t + ∑ j ∈ Finset.univ.erase i, w j)) - t := by
  have hsum : ∑ j, Function.update w i t j = t + ∑ j ∈ Finset.univ.erase i, w j := by
    have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    rw [sum_comp_update_eq (fun _ z => z)]
    linarith
  simp only [payoff, allocation, Function.update_self, hsum]

private theorem hasDerivWithinAt_userPayoff {C s t : ℝ} {u : ℝ → ℝ} (hC : 0 < C) (hs : 0 < s)
    (ht : 0 ≤ t) (hu : IsAdmissibleUtility u) :
    HasDerivWithinAt (fun x => u (C * x / (x + s)) - x)
      (derivWithin u (Ici 0) (C * t / (t + s)) * (C * s / (t + s) ^ 2) - 1) (Ici 0) t := by
  have hfrac : HasDerivWithinAt (fun x : ℝ => C * x / (x + s)) (C * s / (t + s) ^ 2) (Ici 0) t := by
    convert (((hasDerivAt_id' t).const_mul C).div ((hasDerivAt_id' t).add_const s)
      (by linarith)).hasDerivWithinAt (s := Ici 0) using 1
    ring
  have hmaps : MapsTo (fun x : ℝ => C * x / (x + s)) (Ici 0) (Ici 0) := fun x hx =>
    div_nonneg (mul_nonneg hC.le hx) (by linarith [mem_Ici.mp hx])
  exact ((hu.hasDerivWithinAt (hmaps ht)).comp t hfrac hmaps).sub
    (hasDerivAt_id' t).hasDerivWithinAt

/-- **Strict concavity of single-user payoff** ([RoughgardenTardos2007], §17.2.4, p. 453 and
Exercise 17.4, p. 459): for `C > 0`, an admissible utility `G.utility i`, and competing bids with
positive total `0 < ∑ j ≠ i, w j` (in particular, any nonnegative `w_{-i}` with at least one
strictly positive component), user `i`'s payoff `t ↦ G.payoff (Function.update w i t) i` is
strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_payoff {G : KellyGame ι} (hC : 0 < G.capacity) {i : ι}
    (hu : IsAdmissibleUtility (G.utility i)) {w : ι → ℝ}
    (hs : 0 < ∑ j ∈ Finset.univ.erase i, w j) :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun t => G.payoff (Function.update w i t) i) :=
  (strictConcaveOn_userPayoff hC hs hu).congr fun t _ => (G.payoff_update_eq w i t).symm

/-- **Derivative of single-user payoff** ([RoughgardenTardos2007], §17.2.4, p. 453 and
Exercise 17.4, p. 459): when `C > 0`, `G.utility i` is admissible, and competing bids satisfy
`0 < ∑ j ≠ i, w j`, user `i`'s payoff is differentiable within `[0, ∞)` at every `t ≥ 0` with
explicit derivative `U_i'(C t / (t + s)) * (C s / (t + s)^2) - 1`. -/
theorem hasDerivWithinAt_payoff {G : KellyGame ι} (hC : 0 < G.capacity) {i : ι}
    (hu : IsAdmissibleUtility (G.utility i)) {w : ι → ℝ}
    (hs : 0 < ∑ j ∈ Finset.univ.erase i, w j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x => G.payoff (Function.update w i x) i)
      (derivWithin (G.utility i) (Ici 0)
          (G.capacity * t / (t + ∑ j ∈ Finset.univ.erase i, w j)) *
        (G.capacity * (∑ j ∈ Finset.univ.erase i, w j) /
          (t + ∑ j ∈ Finset.univ.erase i, w j) ^ 2) - 1)
      (Ici 0) t :=
  (hasDerivWithinAt_userPayoff hC hs ht hu).congr (fun x _ => G.payoff_update_eq w i x)
    (G.payoff_update_eq w i t)

/-- **Continuous differentiability of single-user payoff** ([RoughgardenTardos2007], §17.2.4, p. 453
and Exercise 17.4, p. 459): when `C > 0`, `G.utility i` is admissible, and competing bids satisfy
`0 < ∑ j ≠ i, w j`, the derivative of `t ↦ G.payoff (Function.update w i t) i` within `[0, ∞)` is
continuous on `[0, ∞)`. -/
theorem continuousOn_derivWithin_payoff {G : KellyGame ι} (hC : 0 < G.capacity) {i : ι}
    (hu : IsAdmissibleUtility (G.utility i)) {w : ι → ℝ}
    (hs : 0 < ∑ j ∈ Finset.univ.erase i, w j) :
    ContinuousOn (derivWithin (fun x => G.payoff (Function.update w i x) i) (Ici 0)) (Ici 0) := by
  set s := ∑ j ∈ Finset.univ.erase i, w j
  have hmaps : MapsTo (fun x : ℝ => G.capacity * x / (x + s)) (Ici 0) (Ici 0) := fun x hx =>
    div_nonneg (mul_nonneg hC.le hx) (by linarith [mem_Ici.mp hx])
  have hfrac_cont : ContinuousOn (fun x : ℝ => G.capacity * x / (x + s)) (Ici 0) :=
    (continuousOn_const.mul continuousOn_id).div (continuousOn_id.add continuousOn_const)
      fun x hx => by linarith [mem_Ici.mp hx]
  have hwt_cont : ContinuousOn (fun x : ℝ => G.capacity * s / (x + s) ^ 2) (Ici 0) :=
    continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      fun x hx => pow_ne_zero 2 (by linarith [mem_Ici.mp hx])
  have hcont : ContinuousOn
      (fun x : ℝ => derivWithin (G.utility i) (Ici 0) (G.capacity * x / (x + s)) *
        (G.capacity * s / (x + s) ^ 2) - 1) (Ici 0) :=
    ((hu.continuousOn_derivWithin.comp hfrac_cont hmaps).mul hwt_cont).sub continuousOn_const
  exact hcont.congr fun t ht =>
    (G.hasDerivWithinAt_payoff hC hu hs ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- **First-order KKT characterization of price-anticipating Nash equilibria** ([Johari2007],
§21.2): a nonnegative bid profile `w` is a Nash equilibrium iff every user faces a positive sum
of competing bids and the modified marginal utility `U_i'(d_i) (1 - d_i / C)` is at most the
clearing price `μ = G.price w`, with equality whenever `d_i > 0`. -/
theorem isNashEquilibrium_iff_kkt {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {w : ι → ℝ} :
    G.IsNashEquilibrium w ↔
      (∀ i, 0 ≤ w i) ∧ (∀ i, 0 < ∑ j ∈ Finset.univ.erase i, w j) ∧
        (∀ i, derivWithin (G.utility i) (Ici 0) (G.allocation w i) *
            (1 - G.allocation w i / G.capacity) ≤ G.price w) ∧
        (∀ i, 0 < G.allocation w i →
          derivWithin (G.utility i) (Ici 0) (G.allocation w i) *
            (1 - G.allocation w i / G.capacity) = G.price w) := by
  have hfactor : ∀ (i : ι), 0 ≤ w i → 0 < ∑ j ∈ Finset.univ.erase i, w j →
      let s := ∑ j ∈ Finset.univ.erase i, w j
      0 < G.price w ∧ G.capacity * w i / (w i + s) = G.allocation w i ∧
        G.capacity * s / (w i + s) ^ 2 = (1 - G.allocation w i / G.capacity) / G.price w := by
    intro i hwi hs s
    have hW : w i + s = ∑ j, w j := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    have hWpos : 0 < ∑ j, w j := by linarith
    refine ⟨div_pos hWpos hC, by simp only [allocation, hW], ?_⟩
    simp only [allocation, price]
    rw [hW, show s = ∑ j, w j - w i from by linarith]
    field_simp
  -- For each user `i` facing positive competing bids, the payoff of bidding `t` is concave in `t`
  -- with slope `U_i'(d_i) (1 - d_i / C) / μ - 1` at `w i`.
  have hbr_iff : ∀ i, (∀ j, 0 ≤ w j) → 0 < ∑ j ∈ Finset.univ.erase i, w j →
      ((∀ t, 0 ≤ t → G.payoff (Function.update w i t) i ≤ G.payoff w i) ↔
        derivWithin (G.utility i) (Ici 0) (G.allocation w i) *
            (1 - G.allocation w i / G.capacity) ≤ G.price w ∧
          (0 < G.allocation w i → derivWithin (G.utility i) (Ici 0) (G.allocation w i) *
            (1 - G.allocation w i / G.capacity) = G.price w)) := by
    intro i hw hs
    obtain ⟨hμpos, halloc_eq, hfac⟩ := hfactor i (hw i) hs
    have hd := hasDerivWithinAt_userPayoff hC hs (hw i) (hU i)
    rw [halloc_eq, hfac] at hd
    have hiff := (strictConcaveOn_userPayoff hC hs (hU i)).concaveOn.isMaxOn_Ici_iff (hw i) hd
    have hpos : 0 < w i ↔ 0 < G.allocation w i := by
      have hWpos : 0 < ∑ j, w j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        linarith [hw i]
      rw [allocation, div_pos_iff_of_pos_right hWpos, mul_pos_iff_of_pos_left hC]
    rw [← mul_div_assoc, sub_nonpos, div_le_one hμpos, sub_eq_zero,
      div_eq_one_iff_eq hμpos.ne', hpos] at hiff
    rw [← hiff, isMaxOn_iff]
    have hself := G.payoff_update_eq w i (w i)
    rw [Function.update_eq_self] at hself
    exact forall₂_congr fun t _ => by rw [G.payoff_update_eq w i t, hself]
  constructor
  · intro hne
    have herase : ∀ i, 0 < ∑ j ∈ Finset.univ.erase i, w j :=
      fun i => hne.sum_erase_pos hC (fun j => (hU j).strictMonoOn) i
    have h := fun i => (hbr_iff i hne.1 (herase i)).1 (hne.2 i)
    exact ⟨hne.1, herase, fun i => (h i).1, fun i => (h i).2⟩
  · rintro ⟨hw, herase, hle, heq⟩
    exact ⟨hw, fun i => (hbr_iff i hw (herase i)).2 ⟨hle i, heq i⟩⟩

omit [DecidableEq ι] in
private theorem gameOptimum_lt_capacity {G : KellyGame ι} (hcard : 2 ≤ Fintype.card ι)
    (hC : 0 < G.capacity) (hU : ∀ i, IsAdmissibleUtility (G.utility i))
    {dStar : ι → ℝ} {μStar : ℝ} (hdStar : G.IsFeasibleAllocation dStar)
    (hsumStar : ∑ i, dStar i = G.capacity)
    (hleStar : ∀ i,
      (1 - dStar i / G.capacity) * derivWithin (G.utility i) (Ici 0) (dStar i) ≤ μStar)
    (heqStar : ∀ i, 0 < dStar i →
      (1 - dStar i / G.capacity) * derivWithin (G.utility i) (Ici 0) (dStar i) = μStar)
    (i : ι) : dStar i < G.capacity := by
  classical
  refine lt_of_le_of_ne (G.isFeasibleAllocation_le_capacity hdStar i) fun heqC => ?_
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  have hdj0 : dStar j = 0 := by
    have hrest : ∑ k ∈ Finset.univ.erase i, dStar k = 0 := by
      linarith [Finset.add_sum_erase Finset.univ dStar (Finset.mem_univ i)]
    exact le_antisymm ((Finset.single_le_sum (fun k _ => hdStar.1 k)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).trans hrest.le) (hdStar.1 j)
  have hμ0 : μStar = 0 := by
    simpa only [heqC, div_self hC.ne', sub_self, zero_mul, eq_comm] using heqStar i (by linarith)
  linarith [(hU j).derivWithin_pos le_rfl,
    show derivWithin (G.utility j) (Ici 0) 0 ≤ 0 by simpa [hdj0, hμ0] using hleStar j]

private theorem isGameOptimum_allocation_of_isNashEquilibrium [Nonempty ι] {G : KellyGame ι}
    (hC : 0 < G.capacity) (hU : ∀ i, IsAdmissibleUtility (G.utility i))
    (hstrict : ∀ i, StrictConcaveOn ℝ (Icc 0 G.capacity) (G.modifiedUtility i))
    (hderiv : ∀ i, ∀ x ∈ Icc 0 G.capacity, HasDerivWithinAt (G.modifiedUtility i)
      ((1 - x / G.capacity) * derivWithin (G.utility i) (Ici 0) x) (Icc 0 G.capacity) x)
    (w : ι → ℝ) (hne : G.IsNashEquilibrium w) : G.IsGameOptimum (G.allocation w) := by
  obtain ⟨hw, _, hle, heq⟩ := (isNashEquilibrium_iff_kkt hC hU).mp hne
  have hfeas := G.isFeasibleAllocation_allocation hC.le hw
  refine ⟨hfeas, fun x hx => simplex_maximizer_of_kkt
    (fun i => (hstrict i).concaveOn) hderiv hfeas
    (hne.sum_allocation_eq_capacity hC fun j => (hU j).strictMonoOn)
    (hne.price_pos hC fun j => (hU j).strictMonoOn).le
    (fun i => (mul_comm _ _).trans_le (hle i))
    (fun i hdi => (mul_comm _ _).trans (heq i hdi)) hx⟩

/-- **Existence and uniqueness of the price-anticipating Nash equilibrium and equivalence with
`GAME`** ([Johari2007], §21.2, Theorem 21.2; [JohariTsitsiklis2004]): for `2 ≤ Fintype.card ι`,
positive capacity, and admissible utilities, the Kelly game has a unique Nash equilibrium `w`, and
its allocation `G.allocation w` is the unique maximizer of `GAME`. -/
theorem existsUnique_isNashEquilibrium {G : KellyGame ι} (hcard : 2 ≤ Fintype.card ι)
    (hC : 0 < G.capacity) (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    (∃! w, G.IsNashEquilibrium w) ∧
      (∃! d, G.IsGameOptimum d) ∧
      ∀ w, G.IsNashEquilibrium w → G.IsGameOptimum (G.allocation w) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hstrict : ∀ i, StrictConcaveOn ℝ (Icc 0 G.capacity) (G.modifiedUtility i) :=
    fun i => modifiedUtility_strictConcaveOn hC (hU i)
  have hderiv : ∀ i, ∀ x ∈ Icc 0 G.capacity,
      HasDerivWithinAt (G.modifiedUtility i)
        ((1 - x / G.capacity) * derivWithin (G.utility i) (Ici 0) x) (Icc 0 G.capacity) x :=
    fun i _ hx => hasDerivWithinAt_modifiedUtility (hU i) hx
  obtain ⟨dStar, hdStar, hmaxStar⟩ := exists_simplex_maximizer hC.le fun i x hx =>
    (hderiv i x hx).continuousWithinAt
  have hgameUnique : ∀ d, G.IsGameOptimum d → d = dStar := fun d hd =>
    simplex_maximizer_unique_of_strictConcaveOn hstrict hd.1 hdStar hd.2 hmaxStar
  have hsumStar : ∑ i, dStar i = G.capacity :=
    simplex_maximizer_sum_eq_capacity (fun i => modifiedUtility_strictMonoOn hC (hU i))
      hdStar hmaxStar
  obtain ⟨μStar, hleStar, heqStar⟩ := simplex_kkt_of_maximizer hC hderiv hdStar hsumStar hmaxStar
  have hltCStar := gameOptimum_lt_capacity hcard hC hU hdStar hsumStar hleStar heqStar
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ) (hsumStar.symm ▸ hC)
  have hμStar_pos : 0 < μStar := by
    rw [← heqStar i₀ hi₀]
    exact mul_pos (sub_pos.mpr ((div_lt_one hC).mpr (hltCStar i₀)))
      ((hU i₀).derivWithin_pos (hdStar.1 i₀))
  set wStar : ι → ℝ := fun i => μStar * dStar i
  have hpriceStar : G.price wStar = μStar := by
    simp only [price, wStar, ← Finset.mul_sum, hsumStar, mul_div_cancel_right₀ _ hC.ne']
  have hallocStar : G.allocation wStar = dStar := funext fun i => by
    rw [G.allocation_eq_div_price hC.ne', hpriceStar]
    exact mul_div_cancel_left₀ (dStar i) hμStar_pos.ne'
  have hneStar : G.IsNashEquilibrium wStar := by
    rw [isNashEquilibrium_iff_kkt hC hU]
    refine ⟨fun i => mul_nonneg hμStar_pos.le (hdStar.1 i), fun i => ?_,
      fun i => by simpa only [hallocStar, hpriceStar, mul_comm] using hleStar i,
      fun i hdi => by
        simpa only [hallocStar, hpriceStar, mul_comm] using heqStar i (hallocStar ▸ hdi)⟩
    simp only [wStar, ← Finset.mul_sum, show ∑ j ∈ Finset.univ.erase i, dStar j =
      G.capacity - dStar i from by
        linarith [Finset.add_sum_erase Finset.univ dStar (Finset.mem_univ i)]]
    exact mul_pos hμStar_pos (sub_pos.mpr (hltCStar i))
  have hne_to_game := isGameOptimum_allocation_of_isNashEquilibrium hC hU hstrict hderiv
  have hne_unique : ∀ w, G.IsNashEquilibrium w → w = wStar := by
    intro w hne
    have hd_eq : G.allocation w = dStar := hgameUnique _ (hne_to_game w hne)
    obtain ⟨_, _, _, heq⟩ := (isNashEquilibrium_iff_kkt hC hU).mp hne
    have hprice_eq : G.price w = μStar := by
      have h1 := heq i₀ (hd_eq.symm ▸ hi₀)
      rw [hd_eq, mul_comm] at h1
      linarith [heqStar i₀ hi₀]
    funext i
    have hi := congrFun hd_eq i
    rw [G.allocation_eq_div_price hC.ne', hprice_eq] at hi
    exact (mul_div_cancel₀ (w i) hμStar_pos.ne').symm.trans (congrArg (μStar * ·) hi)
  exact ⟨⟨wStar, hneStar, hne_unique⟩, ⟨dStar, ⟨hdStar, hmaxStar⟩, hgameUnique⟩, hne_to_game⟩

/-- **Variational inequality for Kelly Nash equilibria** ([Johari2007], §21.2, Corollary 21.3):
at any Nash equilibrium `w` with allocation `d = G.allocation w`,
`∑_i U_i'(d_i) (1 - d_i / C) (x_i - d_i) ≤ 0` for every feasible allocation `x`. -/
theorem IsNashEquilibrium.variational_inequality {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {w : ι → ℝ} (hne : G.IsNashEquilibrium w)
    {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    ∑ i, derivWithin (G.utility i) (Ici 0) (G.allocation w i) *
        (1 - G.allocation w i / G.capacity) * (x i - G.allocation w i) ≤ 0 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · obtain ⟨hw, _, hle, heq⟩ := (isNashEquilibrium_iff_kkt hC hU).mp hne
    have hμpos : 0 < G.price w := hne.price_pos hC fun j => (hU j).strictMonoOn
    exact simplex_variational_of_kkt
      (f' := fun i t => derivWithin (G.utility i) (Ici 0) t * (1 - t / G.capacity))
      hμpos.le (hne.sum_allocation_eq_capacity hC fun j => (hU j).strictMonoOn)
      hle heq (G.allocation_nonneg hC.le hw) hx

end NashEquilibrium

end Cslib.GameTheory.KellyGame
