/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LatticeReduction.SampleD
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.Renyi
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rényi Divergence Probability Preservation and Trapdoor Sampler Loss

This module develops Rényi-divergence probability preservation, adaptive multi-query composition,
and quadratic relative-error Rényi bounds atop `CslibFrontier.Probability.Renyi`, and instantiates
them directly on the canonical Klein–GPV nearest-plane lattice sampler
`Cslib.Algorithms.LatticeReduction.sampleD`.

## Scope and Primary-Source Notes

* **Probability preservation** (`toOuterMeasure_rpow_le_renyiMoment_mul`,
  `toReal_toOuterMeasure_le_exp_renyiDiv_mul`, `succProbability_le_of_renyiDiv_le`): formalizes
  the standard Rényi probability-preservation inequality `P(E) ≤ (R_α(P ‖ Q) · Q(E))^{1 - 1/α}`
  for arbitrary discrete distributions `P, Q : PMF X` (no `[Fintype]` assumption) and `1 < α`
  ([Prest2017], locator not verified; cf. [JacksonMiller2026], Section 2, p. 6).
* **Quadratic relative-error bound** (`prestRenyiBound`, `renyiMoment_le_prestRenyiBound`,
  `renyiDiv_le_log_prestRenyiBound`): if `∀ x, (1 - δ) Q(x) ≤ P(x) ≤ (1 + δ) Q(x)` with
  `0 ≤ δ < 1`, then for every `1 < α`,
  `renyiMoment α P Q ≤ 1 + α(α - 1) δ² / (2 (1 - δ)^{α + 1})`, equivalently
  `R_α(P, Q) ≤ (1 + α(α - 1) δ² / (2 (1 - δ)^{α + 1}))^{1 / (α - 1)}`. Note that
  [JacksonMiller2026], Lemma 4 (p. 13, eq. (29)) prints the outer exponent as `1 / (a + 1)`
  instead of `1 / (a - 1)` (at `a = 2`, `1 / (a + 1) = 1 / 3` underestimates the exact Rényi-2
  divergence `1 + δ²` of `Bernoulli((1 + δ) / 2)` vs `Bernoulli(1 / 2)` for small `δ > 0`); we
  prove the exact true exponent `1 / (α - 1)` from [Prest2017].
* **Klein–GPV `SampleD` instantiation** (`sampleD_le_ratio_mul_discreteGaussian`,
  `renyiMoment_sampleD_discreteGaussian_le`, `renyiDiv_sampleD_discreteGaussian_le`): pairs the
  symmetric upper ratio bound with `sampleD_ge_ratio_mul_discreteGaussian` to obtain a direct,
  axiom-free Rényi divergence bound between `sampleD` and `ZLattice.discreteGaussian`.

## Main definitions

* `Cslib.Crypto.Falcon.QROM.prestRenyiBound`: quadratic relative-error Rényi moment upper bound
  `1 + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))`.

## Main results

* `Cslib.Crypto.Falcon.QROM.support_subset_of_renyiMoment_ne_top`,
  `Cslib.Crypto.Falcon.QROM.toOuterMeasure_rpow_le_renyiMoment_mul`,
  `Cslib.Crypto.Falcon.QROM.toReal_toOuterMeasure_le_exp_renyiDiv_mul`,
  `Cslib.Crypto.Falcon.QROM.succProbability_le_of_renyiDiv_le`: Rényi probability preservation on
  events and `Cslib.Crypto.Game`.
* `Cslib.Crypto.Falcon.QROM.renyiDiv_piFin_le_sum`, `Cslib.Crypto.Falcon.QROM.renyiDiv_iid_le`,
  `Cslib.Crypto.Falcon.QROM.succProbability_le_of_renyiDiv_queries`: `Q`-query composition and
  multi-query Rényi game transfer.
* `Cslib.Crypto.Falcon.QROM.renyiMoment_two_le_one_add_sq`,
  `Cslib.Crypto.Falcon.QROM.renyiMoment_le_prestRenyiBound`,
  `Cslib.Crypto.Falcon.QROM.renyiDiv_le_log_prestRenyiBound`: sharp order-2 and general-order
  quadratic relative-error Rényi bounds ([Prest2017]).
* `Cslib.Crypto.Falcon.QROM.sampleD_le_ratio_mul_discreteGaussian`,
  `Cslib.Crypto.Falcon.QROM.renyiMoment_sampleD_discreteGaussian_le`,
  `Cslib.Crypto.Falcon.QROM.renyiDiv_sampleD_discreteGaussian_le`: direct Rényi divergence bounds
  for `Cslib.Algorithms.LatticeReduction.sampleD`.

## References

* [K. A. Jackson and C. A. Miller, *Bounding the security of the FALCON signature scheme in the
  quantum random oracle model*][JacksonMiller2026], IACR ePrint 2026/3034 (`arXiv:2611.33666v2`,
  revised 2026-12-14), Section 2 (p. 6) and Lemma 4 (p. 13).
* [T. Prest, *Sharper Bounds in Lattice-Based Cryptography Using the Rényi Divergence*][Prest2017],
  ASIACRYPT 2017, LNCS 10624, pp. 347–374.
-/

public section

namespace Cslib.Crypto.Falcon.QROM

open Cslib.Probability Cslib.Crypto Cslib.Algorithms.LatticeReduction
open InnerProductSpace ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Rényi Probability Preservation -/

section ProbabilityPreservation

variable {X : Type*}

/-- If `renyiMoment α p q ≠ ⊤` for `1 < α`, then `p.support ⊆ q.support`. -/
theorem support_subset_of_renyiMoment_ne_top {α : ℝ} (hα : 1 < α) {p q : PMF X}
    (hfin : renyiMoment α p q ≠ ⊤) : p.support ⊆ q.support := by
  intro x hx
  by_contra hqx
  have hq0 : q x = 0 := (PMF.apply_eq_zero_iff q x).mpr hqx
  have hp0 : p x ≠ 0 := hx
  have hterm : p x * (p x / q x) ^ (α - 1) = ⊤ := by
    rw [hq0, ENNReal.div_zero hp0, ENNReal.top_rpow_of_pos (sub_pos.mpr hα), ENNReal.mul_top hp0]
  have hle : (⊤ : ℝ≥0∞) ≤ renyiMoment α p q :=
    hterm ▸ le_tsum (fun y => p y * (p y / q y) ^ (α - 1)) x
  exact hfin (top_unique hle)

private theorem toReal_toOuterMeasure_le_rpow_mul {α : ℝ} (hα : 1 < α) {p q : PMF X}
    (hfin : renyiMoment α p q ≠ ⊤) (E : Set X) :
    (p.toOuterMeasure E).toReal ≤
      (renyiMoment α p q).toReal ^ (1 / α) * (q.toOuterMeasure E).toReal ^ ((α - 1) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hsupp : p.support ⊆ q.support := support_subset_of_renyiMoment_ne_top hα hfin
  by_cases hqE : q.toOuterMeasure E = 0
  · have hpE : p.toOuterMeasure E = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff] at hqE ⊢
      exact Set.disjoint_of_subset_left hsupp hqE
    rw [hpE, hqE, ENNReal.toReal_zero, Real.zero_rpow (div_pos hα1 hα0).ne', mul_zero]
  set M : ℝ := (renyiMoment α p q).toReal
  set Q : ℝ := (q.toOuterMeasure E).toReal
  have hMpos : 0 < M :=
    zero_lt_one.trans_le (by
      have h1 := PMF.one_le_renyiMoment hα p q
      ennreal_to_real at h1
      exact h1)
  have hQpos : 0 < Q := ENNReal.toReal_pos hqE (PMF.toOuterMeasure_ne_top q E)
  set C : ℝ := M ^ (1 / α) * Q ^ ((α - 1) / α)
  have hCpos : 0 < C := mul_pos (Real.rpow_pos_of_pos hMpos _) (Real.rpow_pos_of_pos hQpos _)
  let fM : X → ℝ := fun y => (p y * (p y / q y) ^ (α - 1)).toReal
  have hsumP : Summable (E.indicator fun y => (p y).toReal) :=
    (ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)).indicator E
  have hsumQ : Summable (E.indicator fun y => (q y).toReal) :=
    (ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)).indicator E
  have hsumM_all : Summable fM := ENNReal.summable_toReal hfin
  have hsumM : Summable (E.indicator fM) := hsumM_all.indicator E
  have hpt (x : X) :
      E.indicator (fun y => (p y).toReal) x ≤
        C * ((1 / α) * (E.indicator fM x / M) +
          ((α - 1) / α) * (E.indicator (fun y => (q y).toReal) x / Q)) := by
    by_cases hxE : x ∈ E
    · simp only [Set.indicator_of_mem hxE]
      by_cases hpx : p x = 0
      · rw [hpx, ENNReal.toReal_zero]; positivity
      have ha : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have hb : 0 < (q x).toReal := ENNReal.toReal_pos (hsupp hpx) (q.apply_ne_top x)
      have hfM : fM x = (p x).toReal * ((p x).toReal / (q x).toReal) ^ (α - 1) := by
        simp only [fM, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_div]
      set u : ℝ := fM x / M
      set v : ℝ := (q x).toReal / Q
      have hu : 0 ≤ u := by positivity
      have hv : 0 ≤ v := by positivity
      have hyoung := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity) hu hv
        (by field_simp [hα0.ne']; ring : 1 / α + (α - 1) / α = 1)
      have hgeom : u ^ (1 / α) * v ^ ((α - 1) / α) = (p x).toReal / C := by
        refine Real.rpow_left_injOn hα0.ne'
          (show 0 ≤ u ^ (1 / α) * v ^ ((α - 1) / α) by positivity)
          (show 0 ≤ (p x).toReal / C by positivity) ?_
        dsimp only
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu, ← Real.rpow_mul hv,
          one_div_mul_cancel hα0.ne', div_mul_cancel₀ _ hα0.ne', Real.rpow_one,
          Real.div_rpow ha.le hCpos.le, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hMpos.le, ← Real.rpow_mul hQpos.le,
          one_div_mul_cancel hα0.ne', div_mul_cancel₀ _ hα0.ne', Real.rpow_one]
        simp only [u, v, hfM, Real.div_rpow ha.le hb.le, Real.div_rpow hb.le hQpos.le]
        field_simp [hb.ne', hMpos.ne', hQpos.ne']
        rw [← Real.rpow_one_add' ha.le (by linarith), show (1 : ℝ) + (α - 1) = α by ring]
      rw [hgeom] at hyoung
      exact ((div_le_iff₀ hCpos).mp hyoung).trans_eq (mul_comm _ C)
    · simp only [Set.indicator_of_notMem hxE, zero_div, mul_zero, add_zero, le_refl]
  have houter (r : PMF X) :
      (r.toOuterMeasure E).toReal = ∑' x, E.indicator (fun y => (r y).toReal) x := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun x => by
      by_cases hx : x ∈ E <;> simp [hx, r.apply_ne_top]]
    exact tsum_congr fun x => by by_cases hx : x ∈ E <;> simp [hx]
  have hM_ge : (∑' x, E.indicator fM x) ≤ M := by
    have hM_eq : M = ∑' x, fM x := by
      rw [show M = (renyiMoment α p q).toReal from rfl, renyiMoment,
        ENNReal.tsum_toReal_eq fun x htop =>
          hfin (top_unique (htop ▸ le_tsum (fun y => p y * (p y / q y) ^ (α - 1)) x))]
    rw [hM_eq]
    exact hsumM.tsum_le_tsum (fun x => by
      by_cases hx : x ∈ E
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx, fM]
        exact ENNReal.toReal_nonneg) hsumM_all
  have hsumRHS : Summable fun x : X =>
      C * ((1 / α) * (E.indicator fM x / M) +
        ((α - 1) / α) * (E.indicator (fun y => (q y).toReal) x / Q)) :=
    (((hsumM.div_const M).mul_left (1 / α)).add
      ((hsumQ.div_const Q).mul_left ((α - 1) / α))).mul_left C
  calc (p.toOuterMeasure E).toReal
      = ∑' x, E.indicator (fun y => (p y).toReal) x := houter p
    _ ≤ ∑' x, C * ((1 / α) * (E.indicator fM x / M) +
          ((α - 1) / α) * (E.indicator (fun y => (q y).toReal) x / Q)) :=
        hsumP.tsum_le_tsum hpt hsumRHS
    _ = C * ((1 / α) * ((∑' x, E.indicator fM x) / M) + ((α - 1) / α) * (Q / Q)) := by
        rw [tsum_mul_left, Summable.tsum_add ((hsumM.div_const M).mul_left _)
          ((hsumQ.div_const Q).mul_left _), tsum_mul_left, tsum_mul_left, tsum_div_const,
          tsum_div_const, ← houter q]
    _ ≤ C * ((1 / α) * (M / M) + ((α - 1) / α) * (Q / Q)) := by gcongr
    _ = C := by
        rw [div_self hMpos.ne', div_self hQpos.ne']
        field_simp [hα0.ne']
        ring

/-- **Rényi probability preservation (moment form)** ([Prest2017], locator not verified; cf.
[JacksonMiller2026], Section 2, p. 6): for `1 < α`, discrete distributions `p, q : PMF X` with
finite `renyiMoment α p q`, and any event `E : Set X`,
`(p.toOuterMeasure E) ^ α ≤ renyiMoment α p q * (q.toOuterMeasure E) ^ (α - 1)`.
The finiteness guard `hfin` avoids the `ℝ≥0∞` degenerate product `⊤ * 0 = 0` when `q(E) = 0 < p(E)`.
-/
theorem toOuterMeasure_rpow_le_renyiMoment_mul {α : ℝ} (hα : 1 < α) {p q : PMF X}
    (hfin : renyiMoment α p q ≠ ⊤) (E : Set X) :
    (p.toOuterMeasure E) ^ α ≤ renyiMoment α p q * (q.toOuterMeasure E) ^ (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hreal := toReal_toOuterMeasure_le_rpow_mul hα hfin E
  have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hreal hα0.le
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hα0.ne', Real.rpow_one,
    ← Real.rpow_mul ENNReal.toReal_nonneg, div_mul_cancel₀ _ hα0.ne'] at hpow
  have hp_top := PMF.toOuterMeasure_ne_top p E
  have hq_top := PMF.toOuterMeasure_ne_top q E
  have hq_rpow_top : (q.toOuterMeasure E) ^ (α - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hα.le) hq_top
  have hp_rpow_top : (p.toOuterMeasure E) ^ α ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hα0.le hp_top
  ennreal_to_real using hpow

/-- **Rényi probability preservation (`PMF.renyiDiv` real form)** ([Prest2017], locator not
verified; cf. [JacksonMiller2026], Section 2, p. 6): if `1 < α`, `0 ≤ ε`, and
`PMF.renyiDiv α p q ≤ ENNReal.ofReal ε`, then for every event `E : Set X`,
`Pr_p[E] ≤ exp (((α - 1) / α) * ε) * Pr_q[E] ^ (1 - 1 / α)`. -/
theorem toReal_toOuterMeasure_le_exp_renyiDiv_mul {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    {p q : PMF X} (hdiv : PMF.renyiDiv α p q ≤ ENNReal.ofReal ε) (E : Set X) :
    (p.toOuterMeasure E).toReal ≤
      Real.exp (((α - 1) / α) * ε) * (q.toOuterMeasure E).toReal ^ (1 - 1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmom : renyiMoment α p q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) :=
    (PMF.renyiDiv_le_ofReal_iff hα p q hε).mp hdiv
  have hfin : renyiMoment α p q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmom
  have hM : (renyiMoment α p q).toReal ≤ Real.exp ((α - 1) * ε) := by
    ennreal_to_real at hmom
    exact hmom
  have hpres := toReal_toOuterMeasure_le_rpow_mul hα hfin E
  have hexp_eq : (1 - 1 / α : ℝ) = (α - 1) / α := by field_simp [hα0.ne']
  rw [hexp_eq]
  refine hpres.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc (renyiMoment α p q).toReal ^ (1 / α)
      ≤ (Real.exp ((α - 1) * ε)) ^ (1 / α) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hM (by positivity)
    _ = Real.exp (((α - 1) / α) * ε) := by
        rw [← Real.exp_mul]
        congr 1
        ring

/-- **Rényi game transfer on `Cslib.Crypto.Game`**: if `PMF.renyiDiv α G₁ G₂ ≤ ENNReal.ofReal ε`,
then `Pr[G₁] ≤ exp (((α - 1) / α) * ε) * Pr[G₂] ^ (1 - 1 / α)`. -/
theorem succProbability_le_of_renyiDiv_le {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    {G₁ G₂ : Game} (hdiv : PMF.renyiDiv α G₁ G₂ ≤ ENNReal.ofReal ε) :
    (Game.succProbability G₁ : ℝ) ≤
      Real.exp (((α - 1) / α) * ε) * (Game.succProbability G₂ : ℝ) ^ (1 - 1 / α) := by
  have h := toReal_toOuterMeasure_le_exp_renyiDiv_mul hα hε hdiv {true}
  simpa only [PMF.toOuterMeasure_apply_singleton, Game.coe_succProbability] using h

end ProbabilityPreservation

/-! ### Multi-Query Rényi Composition -/

section MultiQueryComposition

/-- Sequential composition of `PMF.renyiDiv` across `PMF.piFin`: the order-`α` Rényi divergence
between `k`-step independent product distributions is at most the sum of coordinate divergences. -/
theorem renyiDiv_piFin_le_sum {α : ℝ} (hα : 1 < α) :
    ∀ {k : ℕ} {β : Fin k → Type*} (p q : ∀ j, PMF (β j)),
      PMF.renyiDiv α (PMF.piFin p) (PMF.piFin q) ≤ ∑ j : Fin k, PMF.renyiDiv α (p j) (q j)
  | 0, _, _, _ => by
    simp only [PMF.piFin, PMF.renyiDiv_self, Finset.univ_eq_empty, Finset.sum_empty, le_rfl]
  | k + 1, β, p, q => by
    rw [Fin.sum_univ_succ]
    have hmap (r : ∀ j : Fin (k + 1), PMF (β j)) :
        PMF.piFin r =
          ((r 0).bind fun a : β 0 =>
            (PMF.piFin fun j : Fin k => r j.succ).bind fun rest : (∀ j : Fin k, β j.succ) =>
              _root_.PMF.pure (a, rest)).map
            (fun z : β 0 × (∀ j : Fin k, β j.succ) => Fin.cons z.1 z.2) := by
      simp only [PMF.piFin, PMF.map, PMF.bind_bind, PMF.pure_bind]
      rfl
    rw [hmap p, hmap q]
    refine (PMF.renyiDiv_map_le hα _ _ _).trans ?_
    refine (PMF.renyiDiv_bind_pair_le hα (p 0) (q 0)
      (B := PMF.renyiDiv α (PMF.piFin fun j => p j.succ) (PMF.piFin fun j => q j.succ))
      (fun _ _ => le_rfl)).trans ?_
    exact add_le_add le_rfl (renyiDiv_piFin_le_sum hα (fun j => p j.succ) (fun j => q j.succ))

/-- `Q`-query independent Rényi divergence additivity on `PMF.iid`. -/
theorem renyiDiv_iid_le {X : Type} {α : ℝ} (hα : 1 < α) (p q : PMF X) (Q : ℕ) :
    PMF.renyiDiv α (PMF.iid p Q) (PMF.iid q Q) ≤ (Q : ℝ≥0∞) * PMF.renyiDiv α p q := by
  rw [← PMF.piFin_const, ← PMF.piFin_const]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    renyiDiv_piFin_le_sum hα (fun _ : Fin Q => p) (fun _ : Fin Q => q)

/-- **`Q`-query Rényi game transfer**: if each of `Q` independent samples shifts from `q` to `p`
with Rényi divergence `≤ ε`, then any post-processing `Game` kernel `G : (Fin Q → X) → Game`
satisfies
`Pr[real] ≤ exp (((α - 1) / α) * (Q * ε)) * Pr[ideal] ^ (1 - 1 / α)`. -/
theorem succProbability_le_of_renyiDiv_queries {X : Type} {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    {p q : PMF X} (hdiv : PMF.renyiDiv α p q ≤ ENNReal.ofReal ε) (Q : ℕ)
    (G : (Fin Q → X) → Game) :
    (Game.succProbability ((PMF.iid p Q).bind G) : ℝ) ≤
      Real.exp (((α - 1) / α) * ((Q : ℝ) * ε)) *
        (Game.succProbability ((PMF.iid q Q).bind G) : ℝ) ^ (1 - 1 / α) := by
  have hQdiv : PMF.renyiDiv α ((PMF.iid p Q).bind G) ((PMF.iid q Q).bind G) ≤
      ENNReal.ofReal ((Q : ℝ) * ε) := by
    refine (PMF.renyiDiv_bind_le hα _ _ G).trans ((renyiDiv_iid_le hα p q Q).trans ?_)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg Q), ENNReal.ofReal_natCast]
    exact mul_le_mul_right hdiv _
  exact succProbability_le_of_renyiDiv_le hα (mul_nonneg (Nat.cast_nonneg Q) hε) hQdiv

end MultiQueryComposition

/-! ### Prest (2017) Relative-Error Quadratic Rényi Bound -/

section RelativeErrorBound

/-- Prest's quadratic relative-error Rényi moment upper bound
`1 + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))` for order `α > 1` and pointwise relative
error `δ ∈ [0, 1)` ([Prest2017], locator not verified; cf. [JacksonMiller2026], Lemma 4, p. 13). -/
@[expose] noncomputable def prestRenyiBound (α δ : ℝ) : ℝ :=
  1 + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))

/-- `prestRenyiBound α δ ≥ 1` whenever `1 < α` and `δ < 1`. -/
theorem one_le_prestRenyiBound {α δ : ℝ} (hα : 1 < α) (hδ1 : δ < 1) :
    1 ≤ prestRenyiBound α δ := by
  unfold prestRenyiBound
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ1
  have h2 : 0 < α - 1 := sub_pos.mpr hα
  have h3 : 0 < α := zero_lt_one.trans hα
  linarith [show 0 ≤ α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1)) by positivity]

/-- **Second-order Taylor upper bound for `t ^ α`** on `[1 - δ, 1 + δ]`:
for `1 < α`, `0 ≤ δ < 1`, and `t ∈ [1 - δ, 1 + δ]`,
`t ^ α ≤ 1 + α * (t - 1) + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))`. -/
theorem rpow_le_linear_add_quad_of_mem_Icc {α δ t : ℝ} (hα : 1 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht1 : 1 - δ ≤ t) (ht2 : t ≤ 1 + δ) :
    t ^ α ≤ 1 + α * (t - 1) + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1)) := by
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ1
  set C : ℝ := α * (α - 1) / (1 - δ) ^ (α + 1)
  let g : ℝ → ℝ := fun x => 1 + α * (x - 1) + C / 2 * (x - 1) ^ 2 - x ^ α
  let g' : ℝ → ℝ := fun x => α + C * (x - 1) - α * x ^ (α - 1)
  have hderiv_g (x : ℝ) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    have hlin : HasDerivAt (fun y => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h1 := ((hlin.const_mul α).const_add 1).add ((hlin.pow 2).const_mul (C / 2))
    convert h1.sub (Real.hasDerivAt_rpow_const (Or.inl hx.ne')) using 1
    dsimp only [g']; ring
  have hderiv_g' (x : ℝ) (hx : 0 < x) :
      HasDerivAt g' (C - α * (α - 1) * x ^ (α - 2)) x := by
    have h1 := (((hasDerivAt_id x).sub_const 1).const_mul C).const_add α
    have h2 := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')).const_mul α
    convert h1.sub h2 using 1
    · ext y; rfl
    · rw [show α - 1 - 1 = α - 2 by ring]; ring
  have hpow2 (x : ℝ) (hx1 : 1 - δ ≤ x) (hx2 : x ≤ 1 + δ) :
      x ^ (α - 2) ≤ ((1 - δ) ^ (α + 1))⁻¹ := by
    rw [← Real.rpow_neg h1m.le]
    rcases le_or_gt 2 α with hα2 | hα2
    · have hinv : x ≤ (1 - δ)⁻¹ := by
        rw [← one_div, le_div_iff₀ h1m]
        nlinarith [mul_le_mul_of_nonneg_left hx2 h1m.le, sq_nonneg δ]
      exact (Real.rpow_le_rpow (h1m.trans_le hx1).le hinv (sub_nonneg.mpr hα2)).trans
        (by rw [Real.inv_rpow h1m.le, ← Real.rpow_neg h1m.le]
            exact Real.rpow_le_rpow_of_exponent_ge h1m (by linarith) (by linarith))
    · exact (Real.rpow_le_rpow_of_nonpos h1m hx1 (sub_nonpos.mpr hα2.le)).trans
        (Real.rpow_le_rpow_of_exponent_ge h1m (by linarith) (by linarith))
  have hg'_mono : MonotoneOn g' (Set.Icc (1 - δ) (1 + δ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hderiv_g' x (h1m.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx =>
        (hderiv_g' x (h1m.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hderiv_g' x (h1m.trans_le hx'.1)).deriv]
    have hmul := mul_le_mul_of_nonneg_left (hpow2 x hx'.1 hx'.2)
      (mul_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hα).le)
    dsimp only [C]; rw [div_eq_mul_inv]; linarith
  have hgt_nonneg : 0 ≤ g t := by
    have hg'1 : g' 1 = 0 := by simp [g']
    have hg1 : g 1 = 0 := by simp [g]
    rcases le_total 1 t with h1t | ht1'
    · have hmono : MonotoneOn g (Set.Icc 1 (1 + δ)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x hx => (hderiv_g x (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hderiv_g x
            (zero_lt_one.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
          fun x hx => by
            have hx' := interior_subset hx
            rw [(hderiv_g x (zero_lt_one.trans_le hx'.1)).deriv, ← hg'1]
            exact hg'_mono ⟨by linarith, by linarith⟩ ⟨by linarith [hx'.1], hx'.2⟩ hx'.1
      simpa only [hg1] using hmono ⟨le_rfl, by linarith⟩ ⟨h1t, ht2⟩ h1t
    · have hanti : AntitoneOn g (Set.Icc (1 - δ) 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun x hx => (hderiv_g x (h1m.trans_le hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hderiv_g x
            (h1m.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
          fun x hx => by
            have hx' := interior_subset hx
            rw [(hderiv_g x (h1m.trans_le hx'.1)).deriv, ← hg'1]
            exact hg'_mono ⟨hx'.1, by linarith [hx'.2]⟩ ⟨by linarith, by linarith⟩ hx'.2
      simpa only [hg1] using hanti ⟨ht1, ht1'⟩ ⟨by linarith, le_rfl⟩ ht1'
  have hstep : C / 2 * (t - 1) ^ 2 ≤ α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1)) :=
    (mul_le_mul_of_nonneg_left (by nlinarith : (t - 1) ^ 2 ≤ δ ^ 2)
      (by positivity : 0 ≤ C / 2)).trans_eq (by dsimp only [C]; ring)
  dsimp only [g] at hgt_nonneg
  linarith

variable {X : Type*}

private theorem toReal_bounds_of_rel_error {δ : ℝ} (hδ0 : 0 ≤ δ) {p q : PMF X} {x : X}
    (hlo : ENNReal.ofReal (1 - δ) * q x ≤ p x)
    (hhi : p x ≤ ENNReal.ofReal (1 + δ) * q x) :
    (1 - δ) * (q x).toReal ≤ (p x).toReal ∧ (p x).toReal ≤ (1 + δ) * (q x).toReal := by
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (1 - δ) with h1 | h1
    · ennreal_to_real at hlo
      exact hlo
    · nlinarith [ENNReal.toReal_nonneg (a := p x), ENNReal.toReal_nonneg (a := q x)]
  · have h1p : 0 ≤ 1 + δ := by linarith
    ennreal_to_real at hhi
    exact hhi

/-- **Sharp order-2 relative-error Rényi bound**: if `∀ x, (1 - δ) * q x ≤ p x ≤ (1 + δ) * q x`
with `0 ≤ δ`, then `renyiMoment 2 p q ≤ ENNReal.ofReal (1 + δ ^ 2)`. -/
theorem renyiMoment_two_le_one_add_sq {δ : ℝ} (hδ0 : 0 ≤ δ) {p q : PMF X}
    (hlo : ∀ x, ENNReal.ofReal (1 - δ) * q x ≤ p x)
    (hhi : ∀ x, p x ≤ ENNReal.ofReal (1 + δ) * q x) :
    renyiMoment 2 p q ≤ ENNReal.ofReal (1 + δ ^ 2) := by
  have hsumP : Summable (fun x : X => (p x).toReal) :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumQ : Summable (fun x : X => (q x).toReal) :=
    ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)
  let f : X → ℝ := fun x => 2 * (p x).toReal - (1 - δ ^ 2) * (q x).toReal
  have hpoint (x : X) : p x * (p x / q x) ^ ((2 : ℝ) - 1) ≤ ENNReal.ofReal (f x) ∧ 0 ≤ f x := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
    by_cases hqx : q x = 0
    · have hpx : p x = 0 := le_antisymm (by simpa [hqx] using hhi x) bot_le
      simp [f, hpx, hqx]
    have hb : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    obtain ⟨ha_lo, ha_hi⟩ := toReal_bounds_of_rel_error hδ0 (hlo x) (hhi x)
    have hreal : (p x).toReal * ((p x).toReal / (q x).toReal) ≤ f x := by
      have hdiv : ((p x).toReal - (q x).toReal) ^ 2 / (q x).toReal ≤ δ ^ 2 * (q x).toReal :=
        (div_le_iff₀ hb).mpr (by nlinarith)
      have hid : (p x).toReal * ((p x).toReal / (q x).toReal) =
          2 * (p x).toReal - (q x).toReal + ((p x).toReal - (q x).toReal) ^ 2 / (q x).toReal := by
        field_simp [hb.ne']
        ring
      dsimp only [f]
      linarith
    have hne : p x * (p x / q x) ≠ ⊤ :=
      ENNReal.mul_ne_top (p.apply_ne_top x) (ENNReal.div_ne_top (p.apply_ne_top x) hqx)
    refine ⟨?_, (by positivity : 0 ≤ (p x).toReal * ((p x).toReal / (q x).toReal)).trans hreal⟩
    rw [← ENNReal.ofReal_toReal hne, ENNReal.toReal_mul, ENNReal.toReal_div]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsumRHS : Summable f := (hsumP.mul_left 2).sub (hsumQ.mul_left (1 - δ ^ 2))
  calc renyiMoment 2 p q
      ≤ ∑' x : X, ENNReal.ofReal (f x) := tsum_le_tsum fun x => (hpoint x).1
    _ = ENNReal.ofReal (∑' x : X, f x) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun x => (hpoint x).2) hsumRHS).symm
    _ = ENNReal.ofReal (1 + δ ^ 2) := by
        rw [Summable.tsum_sub (hsumP.mul_left 2) (hsumQ.mul_left (1 - δ ^ 2)),
          tsum_mul_left, tsum_mul_left, Cslib.Probability.PMF.tsum_toReal,
          Cslib.Probability.PMF.tsum_toReal]
        congr 1
        ring

/-- **Prest (2017) quadratic relative-error Rényi moment bound** ([Prest2017], locator not
verified; cf. [JacksonMiller2026], Lemma 4, p. 13): if `1 < α`, `0 ≤ δ < 1`, and
`∀ x, (1 - δ) * q x ≤ p x ≤ (1 + δ) * q x`, then
`renyiMoment α p q ≤ ENNReal.ofReal (prestRenyiBound α δ)`. -/
theorem renyiMoment_le_prestRenyiBound {α δ : ℝ} (hα : 1 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {p q : PMF X} (hlo : ∀ x, ENNReal.ofReal (1 - δ) * q x ≤ p x)
    (hhi : ∀ x, p x ≤ ENNReal.ofReal (1 + δ) * q x) :
    renyiMoment α p q ≤ ENNReal.ofReal (prestRenyiBound α δ) := by
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ1
  set K : ℝ := α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))
  have hsumP : Summable (fun x : X => (p x).toReal) :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumQ : Summable (fun x : X => (q x).toReal) :=
    ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)
  let f : X → ℝ := fun x => (1 - α + K) * (q x).toReal + α * (p x).toReal
  have hpoint (x : X) : p x * (p x / q x) ^ (α - 1) ≤ ENNReal.ofReal (f x) ∧ 0 ≤ f x := by
    by_cases hqx : q x = 0
    · have hpx : p x = 0 := le_antisymm (by simpa [hqx] using hhi x) bot_le
      simp [f, hpx, hqx]
    have hb : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    obtain ⟨ha_lo, ha_hi⟩ := toReal_bounds_of_rel_error hδ0 (hlo x) (hhi x)
    have ha : 0 < (p x).toReal := (mul_pos h1m hb).trans_le ha_lo
    have hsc := rpow_le_linear_add_quad_of_mem_Icc hα hδ0 hδ1
      ((le_div_iff₀ hb).mpr ha_lo) ((div_le_iff₀ hb).mpr ha_hi)
    have hreal : (p x).toReal * ((p x).toReal / (q x).toReal) ^ (α - 1) ≤ f x := by
      have hlhs : (q x).toReal * ((p x).toReal / (q x).toReal) ^ α =
          (p x).toReal * ((p x).toReal / (q x).toReal) ^ (α - 1) := by
        rw [Real.rpow_sub_one (div_pos ha hb).ne']
        field_simp [ha.ne', hb.ne']
      have hrhs : (q x).toReal * (1 + α * ((p x).toReal / (q x).toReal - 1) + K) = f x := by
        dsimp only [f, K]
        field_simp [hb.ne']
        ring
      rw [← hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_left hsc hb.le
    have hne : p x * (p x / q x) ^ (α - 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (p.apply_ne_top x)
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hα.le)
          (ENNReal.div_ne_top (p.apply_ne_top x) hqx))
    have hnn_f : 0 ≤ f x :=
      (by positivity : 0 ≤ (p x).toReal * ((p x).toReal / (q x).toReal) ^ (α - 1)).trans hreal
    refine ⟨?_, hnn_f⟩
    ennreal_to_real
    exact hreal
  have hsumF : Summable f := (hsumQ.mul_left (1 - α + K)).add (hsumP.mul_left α)
  calc renyiMoment α p q
      ≤ ∑' x : X, ENNReal.ofReal (f x) := tsum_le_tsum fun x => (hpoint x).1
    _ = ENNReal.ofReal (∑' x : X, f x) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun x => (hpoint x).2) hsumF).symm
    _ = ENNReal.ofReal (prestRenyiBound α δ) := by
        rw [show (∑' x : X, f x) = (1 - α + K) * (∑' x, (q x).toReal) +
            α * (∑' x, (p x).toReal) by
          rw [Summable.tsum_add (hsumQ.mul_left _) (hsumP.mul_left _), tsum_mul_left,
            tsum_mul_left], Cslib.Probability.PMF.tsum_toReal, Cslib.Probability.PMF.tsum_toReal]
        congr 1
        dsimp only [prestRenyiBound, K]
        ring

/-- **Prest (2017) quadratic relative-error Rényi divergence bound** ([Prest2017], locator not
verified; cf. [JacksonMiller2026], Lemma 4, p. 13, with exact exponent `1 / (α - 1)`). -/
theorem renyiDiv_le_log_prestRenyiBound {α δ : ℝ} (hα : 1 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {p q : PMF X} (hlo : ∀ x, ENNReal.ofReal (1 - δ) * q x ≤ p x)
    (hhi : ∀ x, p x ≤ ENNReal.ofReal (1 + δ) * q x) :
    PMF.renyiDiv α p q ≤ ENNReal.ofReal (Real.log (prestRenyiBound α δ) / (α - 1)) := by
  have h1 : 1 ≤ prestRenyiBound α δ := one_le_prestRenyiBound hα hδ1
  have hpos : 0 < prestRenyiBound α δ := zero_lt_one.trans_le h1
  have hε : 0 ≤ Real.log (prestRenyiBound α δ) / (α - 1) :=
    div_nonneg (Real.log_nonneg h1) (sub_pos.mpr hα).le
  rw [PMF.renyiDiv_le_ofReal_iff hα p q hε, mul_div_cancel₀ _ (sub_pos.mpr hα).ne',
    Real.exp_log hpos]
  exact renyiMoment_le_prestRenyiBound hα hδ0 hδ1 hlo hhi

end RelativeErrorBound

/-! ### Direct Instantiation on Canonical Klein–GPV `SampleD` -/

section SampleDRenyi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

private theorem discreteGaussian_eq_gramSchmidtProj (B : Fin n → E)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))] (s : ℝ) (hs : 0 < s) (c : E) :
    ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c =
      ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs (gramSchmidtProj B c) := by
  let L := Submodule.span ℤ (Set.range B)
  have hfac (v : L) : gaussianWeight s ((v : E) - c) =
      gaussianWeight s (c - gramSchmidtProj B c) *
        gaussianWeight s ((v : E) - gramSchmidtProj B c) := by
    have hv := Submodule.span_le_restrictScalars ℤ ℝ (Set.range B) v.property
    simp only [gaussianWeight, ← Real.exp_add, norm_sq_sub_eq_gramSchmidtProj_add hv c]
    congr 1
    ring
  ext v
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [ZLattice.discreteGaussian_apply_toReal, ZLattice.discreteGaussian_apply_toReal,
    ZLattice.gaussianMass, tsum_congr hfac, tsum_mul_left, hfac v,
    mul_div_mul_left _ _ (gaussianWeight_pos _ _).ne']
  rfl

/-- Symmetric upper pointwise ratio bound for canonical `sampleD` against
`ZLattice.discreteGaussian`, pairing with `sampleD_ge_ratio_mul_discreteGaussian`. -/
theorem sampleD_le_ratio_mul_discreteGaussian (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) (v : Submodule.span ℤ (Set.range B)) :
    sampleD B hB s hs c v ≤
      ENNReal.ofReal (((1 + ε) / (1 - ε)) ^ n) *
        ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c v := by
  let L := Submodule.span ℤ (Set.range B)
  have hgs_pos (i : Fin n) : 0 < ‖gramSchmidt ℝ B i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i hB)
  have hstep (i : Fin n) (x : ℝ) :
      ZLattice.gaussianMass ZLattice.intLatticeReal (s / ‖gramSchmidt ℝ B i‖) x ∈
        Set.Icc ((s / ‖gramSchmidt ℝ B i‖) * (1 - ε))
          ((s / ‖gramSchmidt ℝ B i‖) * (1 + ε)) := by
    have h := ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le
      ZLattice.intLatticeReal (s / ‖gramSchmidt ℝ B i‖) (div_pos hs (hgs_pos i)) ε hε0 (hη i) x
    simpa only [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] using h
  let A : ℝ := ∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖
  let ZP (w : L) : ℝ := ∏ i : Fin n, ZLattice.gaussianMass ZLattice.intLatticeReal
    (s / ‖gramSchmidt ℝ B i‖) (sampleDCenter B hB c w i)
  have hZP_pos (w : L) : 0 < ZP w := Finset.prod_pos fun i _ =>
    ZLattice.gaussianMass_pos _ _ (div_pos hs (hgs_pos i)) _
  have hZP_mem (w : L) : ZP w ∈ Set.Icc (A * (1 - ε) ^ n) (A * (1 + ε) ^ n) := by
    have hprod_const (r : ℝ) :
        ∏ i : Fin n, (s / ‖gramSchmidt ℝ B i‖) * r = A * r ^ n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ⟨(hprod_const (1 - ε)).symm.le.trans (Finset.prod_le_prod₀
        (fun i _ => mul_nonneg (div_pos hs (hgs_pos i)).le (sub_pos.mpr hε1).le)
        fun i _ => (hstep i _).1),
      (Finset.prod_le_prod₀ (fun i _ => (ZLattice.gaussianMass_pos _ _
        (div_pos hs (hgs_pos i)) _).le) fun i _ => (hstep i _).2).trans_eq (hprod_const (1 + ε))⟩
  let ZQ : ℝ := ZLattice.gaussianMass L s (gramSchmidtProj B c)
  have hZQ_pos : 0 < ZQ := ZLattice.gaussianMass_pos L s hs (gramSchmidtProj B c)
  have hZQ_le : ZQ ≤ A * (1 + ε) ^ n := by
    have hPsum : Summable (fun w : L => (sampleD B hB s hs c w).toReal) :=
      ENNReal.summable_toReal (by rw [(sampleD B hB s hs c).tsum_coe]; exact ENNReal.one_ne_top)
    have hw_eq (w : L) : gaussianWeight s ((w : E) - gramSchmidtProj B c) =
        (sampleD B hB s hs c w).toReal * ZP w := by
      rw [sampleD_apply_toReal_proj B hB s hs c w, div_mul_cancel₀ _ (hZP_pos w).ne']
    calc ZQ = ∑' w : L, (sampleD B hB s hs c w).toReal * ZP w := tsum_congr hw_eq
      _ ≤ ∑' w : L, (sampleD B hB s hs c w).toReal * (A * (1 + ε) ^ n) :=
          Summable.tsum_le_tsum
            (fun w => mul_le_mul_of_nonneg_left (hZP_mem w).2 ENNReal.toReal_nonneg)
            (by simpa only [← hw_eq] using
              ZLattice.summable_gaussianWeight L s hs (gramSchmidtProj B c))
            (hPsum.mul_right _)
      _ = A * (1 + ε) ^ n := by rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal, one_mul]
  have hratio : ZQ / ZP v ≤ ((1 + ε) / (1 - ε)) ^ n := by
    rw [div_pow, div_le_div_iff₀ (hZP_pos v) (pow_pos (sub_pos.mpr hε1) n)]
    linarith [mul_le_mul_of_nonneg_right hZQ_le (pow_nonneg (sub_pos.mpr hε1).le n),
      mul_le_mul_of_nonneg_left (hZP_mem v).1 (pow_nonneg (by linarith : 0 ≤ 1 + ε) n)]
  have hreal : (sampleD B hB s hs c v).toReal ≤
      ((1 + ε) / (1 - ε)) ^ n * (ZLattice.discreteGaussian L s hs c v).toReal := by
    rw [discreteGaussian_eq_gramSchmidtProj B s hs c, ZLattice.discreteGaussian_apply_toReal,
      sampleD_apply_toReal_proj]
    have hmul := mul_le_mul_of_nonneg_right hratio
      (div_pos (gaussianWeight_pos s ((v : E) - gramSchmidtProj B c)) hZQ_pos).le
    exact le_trans (by field_simp [(hZP_pos v).ne', hZQ_pos.ne']; rfl) hmul
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (sampleD B hB s hs c) v),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (ZLattice.discreteGaussian L s hs c) v),
    ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg (by linarith) (sub_pos.mpr hε1).le) n)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Klein–GPV `SampleD` Rényi moment bound** ([Prest2017]; [JacksonMiller2026], Lemma 4, p. 13):
for `δ := ((1 + ε) / (1 - ε)) ^ n - 1 < 1` and `1 < α`,
`renyiMoment α (sampleD B hB s hs c) (ZLattice.discreteGaussian L s hs c) ≤ prestRenyiBound α δ`.
-/
theorem renyiMoment_sampleD_discreteGaussian_le (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    {α : ℝ} (hα : 1 < α)
    (hδ1 : ((1 + ε) / (1 - ε)) ^ n - 1 < 1) (c : E) :
    renyiMoment α (sampleD B hB s hs c)
        (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c) ≤
      ENNReal.ofReal (prestRenyiBound α (((1 + ε) / (1 - ε)) ^ n - 1)) := by
  set r : ℝ := ((1 + ε) / (1 - ε)) ^ n
  have hr1 : 1 ≤ r := one_le_pow₀ ((one_le_div (sub_pos.mpr hε1)).mpr (by linarith))
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hinv_eq : ((1 - ε) / (1 + ε)) ^ n = r⁻¹ := by
    dsimp only [r]
    rw [← inv_pow, inv_div]
  have hlo_ratio : 1 - (r - 1) ≤ ((1 - ε) / (1 + ε)) ^ n := by
    rw [hinv_eq, ← one_div, le_div_iff₀ hr_pos]
    nlinarith [sq_nonneg (r - 1)]
  refine renyiMoment_le_prestRenyiBound hα (sub_nonneg.mpr hr1) hδ1 (fun v => ?_) (fun v => ?_)
  · exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hlo_ratio) _).trans
      (sampleD_ge_ratio_mul_discreteGaussian B hB s hs ε hε0 hε1 hη c v)
  · simpa only [add_sub_cancel] using
      sampleD_le_ratio_mul_discreteGaussian B hB s hs ε hε0 hε1 hη c v

/-- **Klein–GPV `SampleD` Rényi divergence bound** ([Prest2017]; [JacksonMiller2026], Lemma 4,
p. 13, with exact `1 / (α - 1)` normalization). -/
theorem renyiDiv_sampleD_discreteGaussian_le (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    {α : ℝ} (hα : 1 < α)
    (hδ1 : ((1 + ε) / (1 - ε)) ^ n - 1 < 1) (c : E) :
    PMF.renyiDiv α (sampleD B hB s hs c)
        (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c) ≤
      ENNReal.ofReal
        (Real.log (prestRenyiBound α (((1 + ε) / (1 - ε)) ^ n - 1)) / (α - 1)) := by
  set δ : ℝ := ((1 + ε) / (1 - ε)) ^ n - 1
  have hr1 : 1 ≤ ((1 + ε) / (1 - ε)) ^ n :=
    one_le_pow₀ ((one_le_div (sub_pos.mpr hε1)).mpr (by linarith))
  have h1 : 1 ≤ prestRenyiBound α δ := one_le_prestRenyiBound hα hδ1
  have hε_nn : 0 ≤ Real.log (prestRenyiBound α δ) / (α - 1) :=
    div_nonneg (Real.log_nonneg h1) (sub_pos.mpr hα).le
  rw [PMF.renyiDiv_le_ofReal_iff hα _ _ hε_nn, mul_div_cancel₀ _ (sub_pos.mpr hα).ne',
    Real.exp_log (zero_lt_one.trans_le h1)]
  exact renyiMoment_sampleD_discreteGaussian_le B hB s hs ε hε0 hε1 hη hα hδ1 c

end SampleDRenyi

/-! ### Non-Vacuity and Sharpness Witness -/

section Witness

-- Exact sharpness of `renyiMoment_two_le_one_add_sq` at `δ = 1 / 4`: for `p = Bernoulli(5 / 8)`
-- and `q = Bernoulli(1 / 2)`, `renyiMoment 2 p q = 17 / 16 < prestRenyiBound 2 (1 / 4) = 31 / 27`.
private example :
    (1 : ℝ) + (1 / 4 : ℝ) ^ 2 = 17 / 16 ∧
      (17 / 16 : ℝ) < prestRenyiBound 2 (1 / 4) ∧
      prestRenyiBound 2 (1 / 4) = 31 / 27 := by
  unfold prestRenyiBound
  norm_num

end Witness

end Cslib.Crypto.Falcon.QROM
