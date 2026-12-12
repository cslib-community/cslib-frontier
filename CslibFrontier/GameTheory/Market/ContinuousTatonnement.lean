/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Market.EllipsoidWGS
public import CslibFrontier.GameTheory.Market.GaleNikaidoDebreu
public import CslibFrontier.GameTheory.Market.GrossSubstitutes
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import CslibFrontier.Foundations.Analysis.ODE.Lyapunov
import CslibFrontier.GameTheory.Market.Existence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Continuous-time Walrasian tâtonnement and global stability under gross substitutes

Building on `CslibFrontier.GameTheory.Market.EllipsoidWGS` (`IsContinuousTatonnementOn` and
`tatonnementLyapunov`), `CslibFrontier.GameTheory.Market.GrossSubstitutes`
(`IsWeakGrossSubstitutes.expenditure_pos_of_not_isWalrasianEquilibrium`), and
`CslibFrontier.Foundations.Analysis.ODE.Lyapunov`, this module develops the continuous-time
Walrasian tâtonnement dynamical system `dp_g/dt = α_g Z_g(p(t))`:

1. **Core ODE properties:**
   * `posOrthant`, `isOpen_posOrthant`: the strictly positive price orthant.
   * `isContinuousTatonnementOn_unit_iff`, `IsContinuousTatonnementOn.isIntegralCurveOn`:
     equivalence with vector-valued `HasDerivAt` and `IsIntegralCurveOn`.
   * `isWalrasianEquilibrium_iff_const_isContinuousTatonnementOn`,
     `eq_const_of_isContinuousTatonnementOn_isWalrasianEquilibrium`: rest points coincide with
     positive Walrasian equilibria under Walras's law, and locally Lipschitz trajectories meeting
     an equilibrium stay constant thereafter.
   * `tatonnementLyapunov_zero_eq_const`, `sum_sq_eq_of_isContinuousTatonnementOn`: Walras's law
     conservation of the weighted Euclidean norm squared `∑ g, (p t g)^2 / α g`
     (and `∑ g, (p t g)^2` at unit speed).
   * `IsContinuousTatonnementOn.smul_comp_div`: radial time-scaling invariance from degree-`0`
     homogeneity (`q(t) = c • p (t / c)`).
   * `exists_local_isContinuousTatonnementOn`, `eqOn_Ici_of_isContinuousTatonnementOn`,
     `existsUnique_isContinuousTatonnementOn_Ici_of_barrier`: Picard–Lindelöf local existence,
     forward uniqueness, and global forward existence under a positive lower-barrier condition.
2. **Global stability under gross substitutes ([ArrowBlockHurwicz1959]; [ArrowHurwicz1960a];
   [CodenottiVaradarajan2007], Sections 6.1.2 & 6.3.1):**
   * `hasDerivAt_sum_sq_sub_of_isContinuousTatonnementOn` and
     `hasDerivAt_sum_sq_sub_neg_of_not_isWalrasianEquilibrium`: exact Euclidean Lyapunov identity
     `d/dt ∑ g, (p t g - pHat g)^2 = -2 * expenditure pHat (Z (p t)) < 0` off equilibrium.
   * `exists_tendsto_equilibrium_of_isWeakGrossSubstitutes`: every positive forward WGS
     tâtonnement trajectory bounded away from the boundary converges to a Walrasian equilibrium.
   * `exists_tendsto_smul_of_isGrossSubstitutes`: under strict gross substitutability, every such
     trajectory converges to a positive multiple of any given equilibrium `pHat`.
   * `CobbDouglasExchangeMarket.existsUnique_tatonnement_and_tendsto`: complete end-to-end
     instantiation on positive Cobb–Douglas exchange economies (global forward existence,
     uniqueness, and convergence to the unique equilibrium ray from every `p₀ > 0`).

## Main definitions

* `Cslib.GameTheory.Market.posOrthant`: the strictly positive price orthant `{p | ∀ g, 0 < p g}`.

## Main results

* `Cslib.GameTheory.Market.isWalrasianEquilibrium_iff_const_isContinuousTatonnementOn`,
  `Cslib.GameTheory.Market.tatonnementLyapunov_zero_eq_const`,
  `Cslib.GameTheory.Market.sum_sq_eq_of_isContinuousTatonnementOn`,
  `Cslib.GameTheory.Market.IsContinuousTatonnementOn.smul_comp_div`: rest-point characterization,
  Walras's law norm conservation, and radial homogeneity invariance.
* `Cslib.GameTheory.Market.exists_local_isContinuousTatonnementOn`,
  `Cslib.GameTheory.Market.eqOn_Ici_of_isContinuousTatonnementOn`,
  `Cslib.GameTheory.Market.existsUnique_isContinuousTatonnementOn_Ici_of_barrier`: local
  Picard–Lindelöf existence, forward uniqueness, and barrier-based global existence.
* `Cslib.GameTheory.Market.exists_tendsto_equilibrium_of_isWeakGrossSubstitutes`,
  `Cslib.GameTheory.Market.exists_tendsto_smul_of_isGrossSubstitutes`,
  `Cslib.GameTheory.Market.CobbDouglasExchangeMarket.existsUnique_tatonnement_and_tendsto`: global
  convergence under weak/strict gross substitutes and Cobb–Douglas instantiation.

## References

* [ArrowBlockHurwicz1959] (primary PDF unverified; cited via [CodenottiVaradarajan2007])
* [ArrowHurwicz1960a] (primary PDF unverified; cited via [CodenottiVaradarajan2007])
* [CodenottiVaradarajan2007], Sections 6.1.2 and 6.3.1, pp. 137–138, 143–144
-/

public section

namespace Cslib.GameTheory.Market

open Finset Filter Metric Set Topology
open scoped BigOperators NNReal

section OrthantAndEquivalences

variable {G : Type*}

/-- The strictly positive price orthant `{p : G → ℝ | ∀ g, 0 < p g}`. -/
@[expose] def posOrthant (G : Type*) : Set (G → ℝ) :=
  {p | ∀ g, 0 < p g}

theorem isOpen_posOrthant [Finite G] : IsOpen (posOrthant G) := by
  have h : posOrthant G = ⋂ g : G, (fun p : G → ℝ => p g) ⁻¹' Ioi 0 := by
    ext p
    simp [posOrthant]
  rw [h]
  exact isOpen_iInter_of_finite fun g => isOpen_Ioi.preimage (continuous_apply g)

/-- Unit-speed continuous tâtonnement `IsContinuousTatonnementOn Z (fun _ z => z) s p` is
equivalent to `HasDerivAt p (Z (p t)) t` for all `t ∈ s`. -/
theorem isContinuousTatonnementOn_unit_iff [Fintype G] {Z : (G → ℝ) → G → ℝ} {s : Set ℝ}
    {p : ℝ → G → ℝ} :
    IsContinuousTatonnementOn Z (fun _ z => z) s p ↔ ∀ t ∈ s, HasDerivAt p (Z (p t)) t :=
  forall₂_congr fun _ _ => hasDerivAt_pi.symm

/-- Weighted continuous tâtonnement `IsContinuousTatonnementOn Z (fun g z => α g * z) s p` is
equivalent to `HasDerivAt p (fun g => α g * Z (p t) g) t` for all `t ∈ s`. -/
theorem isContinuousTatonnementOn_iff_hasDerivAt_smul [Fintype G] {Z : (G → ℝ) → G → ℝ}
    {α : G → ℝ} {s : Set ℝ} {p : ℝ → G → ℝ} :
    IsContinuousTatonnementOn Z (fun g z => α g * z) s p ↔
      ∀ t ∈ s, HasDerivAt p (fun g => α g * Z (p t) g) t :=
  forall₂_congr fun _ _ => hasDerivAt_pi.symm

theorem IsContinuousTatonnementOn.isIntegralCurveOn [Fintype G] {Z : (G → ℝ) → G → ℝ}
    {α : G → ℝ} {s : Set ℝ} {p : ℝ → G → ℝ}
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) s p) :
    IsIntegralCurveOn p (fun _ q g => α g * Z q g) s := fun t ht =>
  (hasDerivAt_pi.2 (hode t ht)).hasDerivWithinAt

/-- Under Walras's law and positive adjustment speeds `α > 0`, a strictly positive price vector
`p₀` is a Walrasian equilibrium if and only if the constant curve `fun _ => p₀` solves
continuous tâtonnement on `univ`. -/
theorem isWalrasianEquilibrium_iff_const_isContinuousTatonnementOn [Fintype G]
    {Z : (G → ℝ) → G → ℝ} {α : G → ℝ} (hW : SatisfiesWalrasLaw Z) (hα : ∀ g, 0 < α g)
    {p₀ : G → ℝ} (hp₀ : p₀ ∈ posOrthant G) :
    IsWalrasianEquilibrium Z p₀ ↔
      IsContinuousTatonnementOn Z (fun g z => α g * z) univ (fun _ => p₀) := by
  have hp₀' : ∀ g, 0 < p₀ g := hp₀
  rw [hW.isWalrasianEquilibrium_iff_eq_zero, and_iff_right hp₀']
  constructor
  · intro hz t _ g
    rw [hz, Pi.zero_apply]
    dsimp only
    rw [mul_zero]
    exact hasDerivAt_const (x := t) (c := p₀ g)
  · intro hode
    funext g
    have h0 := (hode 0 (mem_univ 0) g).unique (hasDerivAt_const (x := (0 : ℝ)) (c := p₀ g))
    exact (mul_eq_zero.1 h0).resolve_left (hα g).ne'

end OrthantAndEquivalences

section ConservationAndInvariance

variable {G : Type*} [Fintype G]

/-- **Walras's law conservation** for continuous tâtonnement on `Ici 0`:
`∑ g, (p t g)^2 / α g = ∑ g, (p 0 g)^2 / α g` for all `t ≥ 0`. -/
theorem tatonnementLyapunov_zero_eq_const {Z : (G → ℝ) → G → ℝ} {α : G → ℝ} {p : ℝ → G → ℝ}
    (hW : SatisfiesWalrasLaw Z) (hα : ∀ g, 0 < α g)
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p)
    (hp : ∀ t ≥ 0, p t ∈ posOrthant G) {t : ℝ} (ht : 0 ≤ t) :
    ∑ g : G, p t g ^ 2 / α g = ∑ g : G, p 0 g ^ 2 / α g := by
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun τ => tatonnementLyapunov α 0 (p τ)) 0 s :=
    fun s hs => by
      simpa only [expenditure_zero_left, neg_zero] using
        hasDerivAt_tatonnementLyapunov (pHat := 0) hode hα hW hs.1 (hp s hs.1)
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [tatonnementLyapunov_eq, Pi.zero_apply, sub_zero] at hconst
  linarith

/-- At unit adjustment speed, Walras's law conserves the Euclidean norm squared
`∑ g, (p t g)^2 = ∑ g, (p 0 g)^2` along every positive trajectory. -/
theorem sum_sq_eq_of_isContinuousTatonnementOn {Z : (G → ℝ) → G → ℝ} {p : ℝ → G → ℝ}
    (hW : SatisfiesWalrasLaw Z) (hode : IsContinuousTatonnementOn Z (fun _ z => z) (Ici 0) p)
    (hp : ∀ t ≥ 0, p t ∈ posOrthant G) {t : ℝ} (ht : 0 ≤ t) :
    ∑ g : G, p t g ^ 2 = ∑ g : G, p 0 g ^ 2 := by
  have h := tatonnementLyapunov_zero_eq_const hW (fun _ => one_pos)
    (fun s hs g => by simpa only [one_mul] using hode s hs g) hp ht
  simpa only [div_one] using h

omit [Fintype G] in
/-- **Radial scaling invariance** from degree-`0` homogeneity: if `p` solves continuous
tâtonnement on `s` in `posOrthant G`, then for any `c > 0`, `t ↦ c • p (t / c)` solves
continuous tâtonnement on `{t | t / c ∈ s}`. -/
theorem IsContinuousTatonnementOn.smul_comp_div {Z : (G → ℝ) → G → ℝ} {α : G → ℝ}
    {s : Set ℝ} {p : ℝ → G → ℝ} (hH : IsHomogeneousDegZero Z)
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) s p)
    (hp : ∀ t ∈ s, p t ∈ posOrthant G) {c : ℝ} (hc : 0 < c) :
    IsContinuousTatonnementOn Z (fun g z => α g * z) {t | t / c ∈ s}
      (fun t => c • p (t / c)) := by
  intro t ht g
  have hdiv : HasDerivAt (fun τ : ℝ => τ / c) (1 / c) t := by
    simpa only [one_div] using (hasDerivAt_id' t).div_const c
  have hcomp : HasDerivAt (fun τ => p (τ / c) g) ((1 / c) * (α g * Z (p (t / c)) g)) t := by
    simpa only [Function.comp_def, smul_eq_mul] using (hode (t / c) ht g).scomp t hdiv
  have hmul := hcomp.const_mul c
  have hH_eq : Z (c • p (t / c)) g = Z (p (t / c)) g := by
    rw [hH hc (hp (t / c) ht)]
  have hderiv_eq : c * ((1 / c) * (α g * Z (p (t / c)) g)) = α g * Z (c • p (t / c)) g := by
    rw [hH_eq]
    field_simp [hc.ne']
  simpa only [Pi.smul_apply, smul_eq_mul, hderiv_eq] using hmul

end ConservationAndInvariance

section LocalExistenceUniquenessAndBarrier

variable {G : Type*} [Fintype G]

/-- Scaling coordinates of a locally Lipschitz field by fixed speeds `α` preserves local
Lipschitz continuity on `posOrthant G`. -/
theorem locallyLipschitzOn_smul_speed {Z : (G → ℝ) → G → ℝ} (α : G → ℝ)
    (hLip : LocallyLipschitzOn (posOrthant G) Z) :
    LocallyLipschitzOn (posOrthant G) (fun p g => α g * Z p g) := by
  intro p₀ hp₀
  obtain ⟨K, s, hs, hlip⟩ := hLip hp₀
  set M : ℝ≥0 := Finset.univ.sup fun g : G => ‖α g‖₊
  refine ⟨M * K, s, hs, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  refine (dist_pi_le_iff (by positivity)).2 fun g => ?_
  have hMg : ‖α g‖ ≤ (M : ℝ) := by
    simpa only [← coe_nnNorm, NNReal.coe_le_coe] using
      Finset.le_sup (f := fun k : G => ‖α k‖₊) (mem_univ g)
  have hdist : dist (Z x g) (Z y g) ≤ (K : ℝ) * dist x y :=
    (dist_le_pi_dist (Z x) (Z y) g).trans (hlip.dist_le_mul x hx y hy)
  calc dist (α g * Z x g) (α g * Z y g)
      = ‖α g‖ * dist (Z x g) (Z y g) := by
          rw [Real.dist_eq, ← mul_sub, abs_mul, Real.norm_eq_abs, Real.dist_eq]
    _ ≤ (M : ℝ) * ((K : ℝ) * dist x y) :=
          mul_le_mul hMg hdist dist_nonneg (by positivity)
    _ = ((M * K : ℝ≥0) : ℝ) * dist x y := by
          push_cast
          ring

/-- **Local Picard–Lindelöf existence** for continuous tâtonnement starting at any
`p₀ ∈ posOrthant G`. -/
theorem exists_local_isContinuousTatonnementOn {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (α : G → ℝ)
    {p₀ : G → ℝ} (hp₀ : p₀ ∈ posOrthant G) :
    ∃ ε > (0 : ℝ), ∃ p : ℝ → G → ℝ, p 0 = p₀ ∧
      IsContinuousTatonnementOn Z (fun g z => α g * z) (Ioo (-ε) ε) p ∧
      ∀ t ∈ Ioo (-ε) ε, p t ∈ posOrthant G := by
  obtain ⟨r, hr, ε, hε, _, _, hsubU, _, _, hpl⟩ :=
    exists_isIntegralCurveOn_Icc_of_locallyLipschitzOn isOpen_posOrthant
      (locallyLipschitzOn_smul_speed α hLip) hp₀ 0
  obtain ⟨p, hp0, hpd, hpball⟩ := hpl p₀ (mem_closedBall_self (half_pos hr).le)
  refine ⟨ε, hε, p, hp0, fun t ht => ?_, fun t ht => ?_⟩
  · have hmem : t ∈ Icc (0 - ε) (0 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnhd : Icc (0 - ε) (0 + ε) ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    exact hasDerivAt_pi.1 ((hpd t hmem).hasDerivAt hnhd)
  · exact hsubU (hpball t ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- **Forward uniqueness** of continuous tâtonnement trajectories inside `posOrthant G`. -/
theorem eqOn_Ici_of_isContinuousTatonnementOn {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) {α : G → ℝ} {p q : ℝ → G → ℝ}
    (hp_ode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p)
    (hp_pos : ∀ t ≥ 0, p t ∈ posOrthant G)
    (hq_ode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) q)
    (h0 : p 0 = q 0) : EqOn p q (Ici 0) :=
  IsIntegralCurveOn.eqOn_Ici_of_locallyLipschitzOn isOpen_posOrthant
    (locallyLipschitzOn_smul_speed α hLip) hp_ode.isIntegralCurveOn hp_pos
    hq_ode.isIntegralCurveOn h0

/-- Any forward continuous tâtonnement trajectory visiting an equilibrium at `t₀ ≥ 0` stays
constant for all `t ≥ t₀`. -/
theorem eq_const_of_isContinuousTatonnementOn_isWalrasianEquilibrium {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hW : SatisfiesWalrasLaw Z) {α : G → ℝ}
    {p : ℝ → G → ℝ}
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p)
    (hp : ∀ t ≥ 0, p t ∈ posOrthant G) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (heq : IsWalrasianEquilibrium Z (p t₀)) : ∀ t ≥ t₀, p t = p t₀ := by
  have hconst : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici t₀) (fun _ => p t₀) :=
    fun t _ g => by
      have hz : Z (p t₀) = 0 := hW.eq_zero_of_isWalrasianEquilibrium heq
      rw [hz, Pi.zero_apply]
      dsimp only
      rw [mul_zero]
      exact hasDerivAt_const (x := t) (c := p t₀ g)
  have hsub : Ici t₀ ⊆ Ici 0 := Ici_subset_Ici.2 ht₀
  exact fun t ht => IsIntegralCurveOn.eqOn_Ici_of_locallyLipschitzOn isOpen_posOrthant
    (locallyLipschitzOn_smul_speed α hLip) (hode.isIntegralCurveOn.mono hsub)
    (fun s hs => hp s (hsub hs)) hconst.isIntegralCurveOn rfl ht

/-- **Lower-barrier invariance**: if a solution on `[a, b]` starts at `∀ g, δ ≤ p a g` and
whenever `p t g = δ` the excess demand `Z (p t) g` is strictly positive, then `δ ≤ p t g`
throughout `[a, b]`. -/
theorem forall_le_of_isIntegralCurveOn_barrier {Z : (G → ℝ) → G → ℝ} {α : G → ℝ}
    {p : ℝ → G → ℝ} {a b δ : ℝ} (hα : ∀ g, 0 < α g)
    (hode : IsIntegralCurveOn p (fun _ q g => α g * Z q g) (Icc a b))
    (hpa : ∀ g, δ ≤ p a g) (hbarr : ∀ t ∈ Icc a b, ∀ g, p t g = δ → 0 < Z (p t) g) :
    ∀ t ∈ Icc a b, ∀ g, δ ≤ p t g := by
  by_contra! hnot
  obtain ⟨t, ht, g, htg⟩ := hnot
  let S : Set ℝ := Icc a t ∩ (fun τ => p τ g) ⁻¹' Ici δ
  have hcont : ContinuousOn (fun τ => p τ g) (Icc a t) :=
    ((continuous_apply g).comp_continuousOn hode.continuousOn).mono
      (fun u hu => ⟨hu.1, hu.2.trans ht.2⟩)
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s, hs_mem, hs_max⟩ := hS_comp.exists_isGreatest ⟨a, ⟨le_rfl, ht.1⟩, hpa g⟩
  have hst : s < t := lt_of_le_of_ne hs_mem.1.2 fun h => by
    rw [h] at hs_mem
    have h1 : δ ≤ p t g := hs_mem.2
    linarith
  have hlt_after : ∀ u ∈ Ioc s t, p u g < δ := fun u hu => by
    have hu_nmem : u ∉ S := fun h => hu.1.not_ge (hs_max h)
    exact not_le.1 fun hge => hu_nmem ⟨⟨hs_mem.1.1.trans hu.1.le, hu.2⟩, hge⟩
  have hIoc_nhd : Ioc s t ∈ 𝓝[>] s := Ioc_mem_nhdsGT hst
  have hps_eq : p s g = δ := by
    refine le_antisymm ?_ hs_mem.2
    by_contra! hgt
    have hcont_s : ContinuousWithinAt (fun τ => p τ g) (Icc a b) s :=
      ((continuous_apply g).comp_continuousOn hode.continuousOn) s
        ⟨hs_mem.1.1, hs_mem.1.2.trans ht.2⟩
    have hIcc_nhd : Icc a b ∈ 𝓝[>] s :=
      mem_of_superset hIoc_nhd fun u hu => ⟨hs_mem.1.1.trans hu.1.le, hu.2.trans ht.2⟩
    have hev : ∀ᶠ u in 𝓝[>] s, δ < p u g :=
      (hcont_s.mono_of_mem_nhdsWithin hIcc_nhd).tendsto (Ioi_mem_nhds hgt)
    obtain ⟨u, hu_gt, hu_mem⟩ := (hev.and hIoc_nhd).exists
    exact absurd hu_gt (hlt_after u hu_mem).not_gt
  have hderiv : HasDerivWithinAt (fun τ => p τ g) (α g * Z (p s) g) (Ici s) s := by
    have hd_g := (hasDerivWithinAt_pi.1 (hode s ⟨hs_mem.1.1, hs_mem.1.2.trans ht.2⟩)) g
    exact hd_g.mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hs_mem.1.1, hst.trans_le ht.2⟩)
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hderiv
  have hdiff_set : Ici s \ {s} = Ioi s := by
    ext u
    simp [lt_iff_le_and_ne]
  rw [hdiff_set] at hslope
  have hpos : 0 < α g * Z (p s) g :=
    mul_pos (hα g) (hbarr s ⟨hs_mem.1.1, hs_mem.1.2.trans ht.2⟩ g hps_eq)
  have hslope_ev : ∀ᶠ u in 𝓝[>] s, 0 < slope (fun τ => p τ g) s u :=
    hslope.eventually (Ioi_mem_nhds hpos)
  obtain ⟨u, hu_slope, hu_mem⟩ := (hslope_ev.and hIoc_nhd).exists
  have hus : 0 < u - s := sub_pos.2 hu_mem.1
  have hlt_u : p u g < δ := hlt_after u hu_mem
  have hslope_eq : slope (fun τ => p τ g) s u = (u - s)⁻¹ * (p u g - p s g) := by
    rw [slope_def_module, smul_eq_mul]
  rw [hslope_eq, mul_pos_iff_of_pos_left (inv_pos.2 hus)] at hu_slope
  linarith

/-- Under Walras's law, `∑ g, γ t g ^ 2 / α g` is constant along any positive integral curve of
continuous tâtonnement on `[a, b]`. -/
theorem tatonnementLyapunov_zero_const_on_Icc {Z : (G → ℝ) → G → ℝ} {α : G → ℝ}
    {γ : ℝ → G → ℝ} {a b C₀ : ℝ} (hW : SatisfiesWalrasLaw Z) (hα : ∀ g, 0 < α g)
    (hγd : IsIntegralCurveOn γ (fun _ q g => α g * Z q g) (Icc a b))
    (hγU : ∀ t ∈ Icc a b, γ t ∈ posOrthant G) (ha : ∑ g : G, γ a g ^ 2 / α g = C₀) :
    ∀ t ∈ Icc a b, ∑ g : G, γ t g ^ 2 / α g = C₀ := by
  have hd : ∀ t ∈ Ico a b, HasDerivWithinAt (fun τ => tatonnementLyapunov α 0 (γ τ)) 0 (Ici t) t :=
    fun t ht => by
      have hd_pi := hasDerivWithinAt_pi.1 ((hγd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      have hterm : ∀ g : G, HasDerivWithinAt (fun τ => (γ τ g - 0) ^ 2 / α g)
          (2 * (γ t g * Z (γ t) g)) (Ici t) t := fun g => by
        have hsq := ((hd_pi g).sub_const 0).pow 2
        convert hsq.div_const (α g) using 1
        simp only [sub_zero, Nat.reduceSub, pow_one]
        push_cast
        field_simp [(hα g).ne']
      have hsum : HasDerivWithinAt (fun τ => (1 / 2 : ℝ) * ∑ g : G, (γ τ g - 0) ^ 2 / α g)
          ((1 / 2 : ℝ) * ∑ g : G, 2 * (γ t g * Z (γ t) g)) (Ici t) t :=
        (HasDerivWithinAt.fun_sum (u := Finset.univ) fun g _ => hterm g).const_mul (1 / 2 : ℝ)
      have h0 : (1 / 2 : ℝ) * ∑ g : G, 2 * (γ t g * Z (γ t) g) = 0 := by
        have hwt := hW (hγU t (Ico_subset_Icc_self ht))
        rw [expenditure_eq_sum] at hwt
        calc (1 / 2 : ℝ) * ∑ g : G, 2 * (γ t g * Z (γ t) g)
            = ∑ g : G, γ t g * Z (γ t) g := by
                rw [mul_sum]
                exact sum_congr rfl fun g _ => by ring
          _ = 0 := hwt
      have hfun : (fun τ => tatonnementLyapunov α 0 (γ τ)) =
          fun τ => (1 / 2 : ℝ) * ∑ g : G, (γ τ g - 0) ^ 2 / α g :=
        funext fun τ => by simp only [tatonnementLyapunov_eq, Pi.zero_apply]
      rw [hfun]
      exact hsum.congr_deriv h0
  have hcont : ContinuousOn (fun τ => tatonnementLyapunov α 0 (γ τ)) (Icc a b) := by
    simp_rw [tatonnementLyapunov_eq]
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun g _ =>
      ((((continuous_apply g).comp_continuousOn hγd.continuousOn).sub
        continuousOn_const).pow 2).div_const (α g))
  intro t ht
  have hconst := constant_of_has_deriv_right_zero hcont hd t ht
  simp only [tatonnementLyapunov_eq, Pi.zero_apply, sub_zero] at hconst
  linarith

private lemma invariant_sphere_box_of_barrier {Z : (G → ℝ) → G → ℝ} {α : G → ℝ}
    (hW : SatisfiesWalrasLaw Z) (hα : ∀ g, 0 < α g) {C₀ δ δ₁ : ℝ} (hδ_le : δ ≤ δ₁)
    (hbar₁ : ∀ q ∈ posOrthant G, (∑ g : G, q g ^ 2 / α g = C₀) → ∀ g, q g ≤ δ₁ → 0 < Z q g)
    ⦃a b : ℝ⦄ ⦃γ : ℝ → G → ℝ⦄
    (hγa : γ a ∈ Icc (fun _ => δ) (fun g => Real.sqrt (α g * C₀)) ∩
      (fun q => ∑ g : G, q g ^ 2 / α g) ⁻¹' {C₀})
    (hγd : IsIntegralCurveOn γ (fun _ q g => α g * Z q g) (Icc a b))
    (hγU : ∀ t ∈ Icc a b, γ t ∈ posOrthant G) :
    ∀ t ∈ Icc a b, γ t ∈ Icc (fun _ => δ) (fun g => Real.sqrt (α g * C₀)) ∩
      (fun q => ∑ g : G, q g ^ 2 / α g) ⁻¹' {C₀} := by
  have hsum_const := tatonnementLyapunov_zero_const_on_Icc hW hα hγd hγU hγa.2
  have hlow := forall_le_of_isIntegralCurveOn_barrier hα hγd (fun g => hγa.1.1 g)
    fun t ht g htg => hbar₁ (γ t) (hγU t ht) (hsum_const t ht) g (htg.le.trans hδ_le)
  intro t ht
  refine ⟨⟨hlow t ht, fun g => ?_⟩, hsum_const t ht⟩
  have hle : γ t g ^ 2 / α g ≤ C₀ :=
    (hsum_const t ht) ▸ single_le_sum (fun k _ => div_nonneg (sq_nonneg _) (hα k).le) (mem_univ g)
  exact Real.le_sqrt_of_sq_le ((div_le_iff₀ (hα g)).1 hle |>.trans_eq (mul_comm _ _))

/-- **Global forward existence and uniqueness** for continuous tâtonnement under Walras's law and
a positive lower-barrier condition on every weighted energy sphere. -/
theorem existsUnique_isContinuousTatonnementOn_Ici_of_barrier [Nonempty G]
    {Z : (G → ℝ) → G → ℝ} {α : G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hW : SatisfiesWalrasLaw Z)
    (hα : ∀ g, 0 < α g)
    (hbarr : ∀ R > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ q ∈ posOrthant G,
      (∑ g : G, q g ^ 2 / α g = R) → ∀ g, q g ≤ δ → 0 < Z q g)
    {p₀ : G → ℝ} (hp₀ : p₀ ∈ posOrthant G) :
    ∃ p : ℝ → G → ℝ, p 0 = p₀ ∧
      IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p ∧
      (∀ t ≥ 0, p t ∈ posOrthant G) ∧
      (∃ δ > (0 : ℝ), ∀ t ≥ 0, ∀ g, δ ≤ p t g) ∧
      ∀ q : ℝ → G → ℝ, q 0 = p₀ →
        IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) q → EqOn q p (Ici 0) := by
  set C₀ : ℝ := ∑ g : G, p₀ g ^ 2 / α g
  have hC₀ : 0 < C₀ :=
    sum_pos (fun g _ => div_pos (pow_pos (hp₀ g) 2) (hα g)) univ_nonempty
  obtain ⟨δ₁, hδ₁, hbar₁⟩ := hbarr C₀ hC₀
  set δ : ℝ := min δ₁ (univ.inf' univ_nonempty p₀)
  have hδ : 0 < δ := lt_min hδ₁ ((Finset.lt_inf'_iff _).2 fun g _ => hp₀ g)
  let K : Set (G → ℝ) :=
    Icc (fun _ => δ) (fun g => Real.sqrt (α g * C₀)) ∩ (fun q => ∑ g : G, q g ^ 2 / α g) ⁻¹' {C₀}
  have hK_comp : IsCompact K := by
    have hcont_sum : Continuous fun q : G → ℝ => ∑ g : G, q g ^ 2 / α g :=
      continuous_finsetSum Finset.univ fun g _ =>
        ((continuous_apply g : Continuous fun q : G → ℝ => q g).pow 2).div_const (α g)
    exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_singleton.preimage hcont_sum)) inter_subset_left
  have hKU : K ⊆ posOrthant G := fun q hq g => lt_of_lt_of_le hδ (hq.1.1 g)
  have hp₀K : p₀ ∈ K := by
    refine ⟨⟨fun g => (min_le_right _ _).trans (inf'_le p₀ (mem_univ g)), fun g => ?_⟩, rfl⟩
    have hle : p₀ g ^ 2 / α g ≤ C₀ :=
      single_le_sum (fun k _ => div_nonneg (sq_nonneg _) (hα k).le) (mem_univ g)
    exact Real.le_sqrt_of_sq_le ((div_le_iff₀ (hα g)).1 hle |>.trans_eq (mul_comm _ _))
  obtain ⟨p, hp0, hpd, hpK⟩ := exists_hasDerivAt_Ici_of_isCompact_invariant isOpen_posOrthant
    (locallyLipschitzOn_smul_speed α hLip) hK_comp hKU
    (fun _ _ _ _ hγa hγd hγU => invariant_sphere_box_of_barrier hW hα (min_le_left _ _) hbar₁
      hγa hγd hγU)
    hp₀K
  have hp_ode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p :=
    fun t ht => hasDerivAt_pi.1 (hpd t ht)
  exact ⟨p, hp0, hp_ode, fun t ht => hKU (hpK t ht), ⟨δ, hδ, fun t ht g => (hpK t ht).1.1 g⟩,
    fun q hq0 hq_ode =>
      (eqOn_Ici_of_isContinuousTatonnementOn hLip hp_ode (fun t ht => hKU (hpK t ht)) hq_ode
        (hp0.trans hq0.symm)).symm⟩

end LocalExistenceUniquenessAndBarrier

section GrossSubstitutesStability

variable {G : Type*} [Fintype G]

/-- **Arrow–Block–Hurwicz Euclidean Lyapunov derivative** at unit adjustment speed:
`d/dt ∑ g, (p t g - pHat g)^2 = -2 * expenditure pHat (Z (p t))`. -/
theorem hasDerivAt_sum_sq_sub_of_isContinuousTatonnementOn {Z : (G → ℝ) → G → ℝ}
    {pHat : G → ℝ} {s : Set ℝ} {p : ℝ → G → ℝ}
    (hode : IsContinuousTatonnementOn Z (fun _ z => z) s p)
    (hW : SatisfiesWalrasLaw Z) {t : ℝ} (ht : t ∈ s) (hp : p t ∈ posOrthant G) :
    HasDerivAt (fun τ => ∑ g : G, (p τ g - pHat g) ^ 2)
      (-2 * expenditure pHat (Z (p t))) t := by
  have h1 := (hasDerivAt_tatonnementLyapunov (pHat := pHat)
    (fun τ hτ g => by simpa only [one_mul] using hode τ hτ g)
    (fun _ => one_pos) hW ht hp).const_mul 2
  have heq : (fun τ => 2 * tatonnementLyapunov (fun _ => 1) pHat (p τ)) =
      fun τ => ∑ g : G, (p τ g - pHat g) ^ 2 := by
    ext τ
    simp only [tatonnementLyapunov_eq, div_one]
    ring
  rw [heq] at h1
  exact h1.congr_deriv (by ring)

/-- Off equilibrium under degree-`0` homogeneity, Walras's law, and weak gross substitutability,
the Lyapunov time-derivative `-2 * expenditure pHat (Z (p t))` is strictly negative. -/
theorem hasDerivAt_sum_sq_sub_neg_of_not_isWalrasianEquilibrium {Z : (G → ℝ) → G → ℝ}
    (hH : IsHomogeneousDegZero Z) (hW : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z) {pHat : G → ℝ}
    (heq : IsWalrasianEquilibrium Z pHat) {p : G → ℝ} (hp : p ∈ posOrthant G)
    (hnot : ¬ IsWalrasianEquilibrium Z p) :
    -2 * expenditure pHat (Z p) < 0 := by
  linarith [hWGS.expenditure_pos_of_not_isWalrasianEquilibrium hH hW heq hp hnot]

private lemma tatonnementLyapunov_strictAnti_on_Icc_of_isIntegralCurveOn
    {Z : (G → ℝ) → G → ℝ} {α pHat : G → ℝ} {γ : ℝ → G → ℝ}
    (hH : IsHomogeneousDegZero Z) (hW : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z) (heq : IsWalrasianEquilibrium Z pHat)
    (hα : ∀ g, 0 < α g) {ε : ℝ} (hε : 0 < ε)
    (hγd : IsIntegralCurveOn γ (fun _ q g => α g * Z q g) (Icc 0 ε))
    (hγU : ∀ s ∈ Icc 0 ε, γ s ∈ posOrthant G)
    (hnot : ∀ s ∈ Ioo 0 ε, ¬ IsWalrasianEquilibrium Z (γ s)) :
    tatonnementLyapunov α pHat (γ ε) < tatonnementLyapunov α pHat (γ 0) := by
  have hode_Ioo : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ioo 0 ε) γ :=
    fun s hs => hasDerivAt_pi.1 ((hγd s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2))
  have hcont : ContinuousOn (fun τ => tatonnementLyapunov α pHat (γ τ)) (Icc 0 ε) := by
    simp_rw [tatonnementLyapunov_eq]
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun g _ =>
      ((((continuous_apply g).comp_continuousOn hγd.continuousOn).sub
        continuousOn_const).pow 2).div_const (α g))
  have hanti : StrictAntiOn (fun τ => tatonnementLyapunov α pHat (γ τ)) (Icc 0 ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 ε) hcont fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_tatonnementLyapunov hode_Ioo hα hW hs (hγU s (Ioo_subset_Icc_self hs))).deriv]
    linarith [hWGS.expenditure_pos_of_not_isWalrasianEquilibrium hH hW heq
      (hγU s (Ioo_subset_Icc_self hs)) (hnot s hs)]
  exact hanti ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩ hε

/-- Sublevel coercivity of `tatonnementLyapunov α e`: small Lyapunov potential implies small
Euclidean distance to `e`. -/
theorem tatonnementLyapunov_coercive {α e : G → ℝ} (hα : ∀ g, 0 < α g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ q : G → ℝ, tatonnementLyapunov α e q < η → dist q e < ε := by
  rcases isEmpty_or_nonempty G with _ | _
  · refine ⟨1, one_pos, fun q _ => ?_⟩
    have hqe : q = e := funext isEmptyElim
    rw [hqe, dist_self]
    exact hε
  · set α_max : ℝ := Finset.univ.sup' Finset.univ_nonempty α
    have hα_max : 0 < α_max :=
      lt_of_lt_of_le (hα (Classical.arbitrary G)) (Finset.le_sup' α (mem_univ _))
    refine ⟨ε ^ 2 / (2 * α_max), by positivity, fun q hq => ?_⟩
    rw [dist_pi_lt_iff hε]
    intro g
    rw [Real.dist_eq]
    have hterm : (q g - e g) ^ 2 / α g ≤ 2 * tatonnementLyapunov α e q := by
      rw [tatonnementLyapunov_eq]
      have hsum := single_le_sum (f := fun k => (q k - e k) ^ 2 / α k)
        (fun k _ => div_nonneg (sq_nonneg _) (hα k).le) (mem_univ g)
      linarith
    have hαg_le : α g ≤ α_max := Finset.le_sup' α (mem_univ g)
    have hsq_lt : (q g - e g) ^ 2 < ε ^ 2 := by
      have hdiv : (q g - e g) ^ 2 / α g < ε ^ 2 / α_max := by
        calc (q g - e g) ^ 2 / α g ≤ 2 * tatonnementLyapunov α e q := hterm
          _ < 2 * (ε ^ 2 / (2 * α_max)) := by linarith
          _ = ε ^ 2 / α_max := by ring
      calc (q g - e g) ^ 2 = α g * ((q g - e g) ^ 2 / α g) :=
            (mul_div_cancel₀ _ (hα g).ne').symm
        _ < α g * (ε ^ 2 / α_max) := mul_lt_mul_of_pos_left hdiv (hα g)
        _ ≤ α_max * (ε ^ 2 / α_max) := mul_le_mul_of_nonneg_right hαg_le (by positivity)
        _ = ε ^ 2 := mul_div_cancel₀ _ hα_max.ne'
    exact abs_lt.2 (abs_lt_of_sq_lt_sq' hsq_lt hε.le)

/-- Continuity of `tatonnementLyapunov α pHat` on price vectors `G → ℝ`. -/
theorem continuous_tatonnementLyapunov (α pHat : G → ℝ) :
    Continuous (tatonnementLyapunov α pHat) := by
  have heq : tatonnementLyapunov α pHat =
      fun q => (1 / 2 : ℝ) * ∑ g : G, (q g - pHat g) ^ 2 / α g :=
    funext fun q => tatonnementLyapunov_eq α pHat q
  rw [heq]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun g _ =>
    (((continuous_apply g : Continuous fun q : G → ℝ => q g).sub
      continuous_const).pow 2).div_const (α g))

private lemma tatonnementLyapunov_strictDec_local {Z : (G → ℝ) → G → ℝ} {α pHat : G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hH : IsHomogeneousDegZero Z)
    (hW : SatisfiesWalrasLaw Z) (hWGS : IsWeakGrossSubstitutes Z)
    (heq : IsWalrasianEquilibrium Z pHat) (hα : ∀ g, 0 < α g)
    {y : G → ℝ} (hyU : y ∈ posOrthant G) (hvy : (fun g => α g * Z y g) ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ γ : ℝ → G → ℝ, γ 0 = y →
      IsIntegralCurveOn γ (fun _ q g => α g * Z q g) (Icc 0 ε) →
      (∀ s ∈ Icc 0 ε, γ s ∈ posOrthant G) →
      tatonnementLyapunov α pHat (γ ε) < tatonnementLyapunov α pHat y := by
  have hyZ : Z y ≠ 0 := fun hz => hvy (funext fun g => by rw [hz, Pi.zero_apply, mul_zero])
  have hcont_at : ContinuousAt Z y :=
    (hLip.continuousOn y hyU).continuousAt (isOpen_posOrthant.mem_nhds hyU)
  obtain ⟨r₀, hr₀, hball_ne⟩ := Metric.mem_nhds_iff.1 (hcont_at.preimage_mem_nhds
    (isOpen_ne.mem_nhds hyZ))
  obtain ⟨r₁, hr₁, _, _, _, L_v, _, _, hnorm, _⟩ :=
    exists_isIntegralCurveOn_Icc_of_locallyLipschitzOn isOpen_posOrthant
      (locallyLipschitzOn_smul_speed α hLip) hyU 0
  set r : ℝ := min (r₀ / 2) r₁
  have hr : 0 < r := lt_min (half_pos hr₀) hr₁
  refine ⟨(r / 2) / ((L_v : ℝ) + 1), div_pos (half_pos hr) (by positivity),
    fun ε hε γ hγ0 hγd hγU => ?_⟩
  have hLε : (L_v : ℝ) * (ε - 0) < r - 0 := by
    have hL1 : (L_v : ℝ) / ((L_v : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity : (0 : ℝ) < (L_v : ℝ) + 1)).2 (by linarith)
    calc (L_v : ℝ) * (ε - 0) ≤ (L_v : ℝ) * ((r / 2) / ((L_v : ℝ) + 1)) := by
          rw [sub_zero]
          exact mul_le_mul_of_nonneg_left hε.2 L_v.coe_nonneg
      _ = ((L_v : ℝ) / ((L_v : ℝ) + 1)) * (r / 2) := by ring
      _ < 1 * (r / 2) := mul_lt_mul_of_pos_right hL1 (half_pos hr)
      _ < r - 0 := by linarith
  have hγball := hγd.mem_ball_of_norm_le hr
    (by simpa only [hγ0] using mem_closedBall_self le_rfl)
    (fun q hq => hnorm q (closedBall_subset_closedBall (min_le_right _ _) hq)) hLε
  have hnot : ∀ s ∈ Ioo 0 ε, ¬ IsWalrasianEquilibrium Z (γ s) := fun s hs heqs =>
    hball_ne (lt_trans ((Metric.mem_ball.1 (hγball s (Ioo_subset_Icc_self hs))).trans_le
      (min_le_left _ _)) (half_lt_self hr₀))
      (hW.eq_zero_of_isWalrasianEquilibrium heqs)
  simpa only [hγ0] using tatonnementLyapunov_strictAnti_on_Icc_of_isIntegralCurveOn
    hH hW hWGS heq hα hε.1 hγd hγU hnot

/-- **Arrow–Block–Hurwicz global convergence under weak gross substitutes**
([ArrowBlockHurwicz1959]; [ArrowHurwicz1960a]; [CodenottiVaradarajan2007], Section 6.3.1,
pp. 143–144): any positive forward continuous tâtonnement trajectory bounded away from `0` in a
locally Lipschitz, degree-`0` homogeneous, Walras's-law, WGS excess-demand system converges to a
Walrasian equilibrium `pStar`. -/
theorem exists_tendsto_equilibrium_of_isWeakGrossSubstitutes {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hH : IsHomogeneousDegZero Z)
    (hW : SatisfiesWalrasLaw Z) (hWGS : IsWeakGrossSubstitutes Z)
    {pHat : G → ℝ} (heq : IsWalrasianEquilibrium Z pHat)
    {α : G → ℝ} (hα : ∀ g, 0 < α g) {p : ℝ → G → ℝ}
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p)
    (hp_pos : ∀ t ≥ 0, p t ∈ posOrthant G)
    (hbound : ∃ δ > (0 : ℝ), ∀ t ≥ 0, ∀ g, δ ≤ p t g) :
    ∃ pStar : G → ℝ, IsWalrasianEquilibrium Z pStar ∧ Tendsto p atTop (𝓝 pStar) := by
  obtain ⟨δ, hδ, hlow⟩ := hbound
  set C₀ : ℝ := ∑ g : G, p 0 g ^ 2 / α g
  let K : Set (G → ℝ) := Icc (fun _ => δ) (fun g => Real.sqrt (α g * C₀))
  have hKU : K ⊆ posOrthant G := fun q hq g => lt_of_lt_of_le hδ (hq.1 g)
  have hpK : ∀ t ≥ 0, p t ∈ K := fun t ht => ⟨hlow t ht, fun g => by
    have hsum := tatonnementLyapunov_zero_eq_const hW hα hode hp_pos ht
    have hle : p t g ^ 2 / α g ≤ C₀ :=
      (single_le_sum (f := fun k => p t k ^ 2 / α k)
        (fun k _ => div_nonneg (sq_nonneg _) (hα k).le) (mem_univ g)).trans_eq hsum
    exact Real.le_sqrt_of_sq_le ((div_le_iff₀ (hα g)).1 hle |>.trans_eq (mul_comm _ _))⟩
  have hV_anti : AntitoneOn (tatonnementLyapunov α pHat ∘ p) (Ici 0) :=
    fun t₁ ht₁ _ _ h12 => tatonnementLyapunov_antitoneOn hH hW hWGS heq
      (fun t ht => hode t (ht₁.trans ht.1)) hα
      (fun t ht => hp_pos t (ht₁.trans ht.1)) ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  obtain ⟨e, heK, hve, hlim⟩ := exists_tendsto_of_lyapunov_family isOpen_posOrthant
    (locallyLipschitzOn_smul_speed α hLip) isCompact_Icc hKU hode.isIntegralCurveOn hpK
    (continuous_tatonnementLyapunov α pHat).continuousOn hV_anti
    (fun y hyK hvy => tatonnementLyapunov_strictDec_local hLip hH hW hWGS heq hα (hKU hyK) hvy)
    (fun e heK hve t₁ ht₁ _ _ h12 => by
      have heq_e : IsWalrasianEquilibrium Z e := (hW.isWalrasianEquilibrium_iff_eq_zero).2
        ⟨hKU heK, funext fun g => (mul_eq_zero.1 (congrFun hve g)).resolve_left (hα g).ne'⟩
      exact tatonnementLyapunov_antitoneOn hH hW hWGS heq_e
        (fun t ht => hode t (ht₁.trans ht.1)) hα
        (fun t ht => hp_pos t (ht₁.trans ht.1)) ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12)
    (fun e _ _ => by
      have h0 : tatonnementLyapunov α e e = 0 := by simp [tatonnementLyapunov_eq]
      exact h0 ▸ (continuous_tatonnementLyapunov α e).continuousWithinAt.tendsto)
    (fun e _ _ _ hε => by
      obtain ⟨η, hη, hcoerc⟩ := tatonnementLyapunov_coercive hα hε
      exact ⟨η, hη, fun q _ => hcoerc q⟩)
  exact ⟨e, (hW.isWalrasianEquilibrium_iff_eq_zero).2 ⟨hKU heK, funext fun g =>
    (mul_eq_zero.1 (congrFun hve g)).resolve_left (hα g).ne'⟩, hlim⟩

/-- **Arrow–Block–Hurwicz global convergence to the unique equilibrium ray under strict GS**:
under strict gross substitutability, every positive forward continuous tâtonnement trajectory
bounded away from `0` converges to `c • pHat` for some `c > 0`. -/
theorem exists_tendsto_smul_of_isGrossSubstitutes [Nonempty G] {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hH : IsHomogeneousDegZero Z)
    (hW : SatisfiesWalrasLaw Z) (hGS : IsGrossSubstitutes Z)
    {pHat : G → ℝ} (heq : IsWalrasianEquilibrium Z pHat)
    {α : G → ℝ} (hα : ∀ g, 0 < α g) {p : ℝ → G → ℝ}
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p)
    (hp_pos : ∀ t ≥ 0, p t ∈ posOrthant G)
    (hbound : ∃ δ > (0 : ℝ), ∀ t ≥ 0, ∀ g, δ ≤ p t g) :
    ∃ c : ℝ, 0 < c ∧ Tendsto p atTop (𝓝 (c • pHat)) := by
  obtain ⟨pStar, heqStar, hlim⟩ := exists_tendsto_equilibrium_of_isWeakGrossSubstitutes
    hLip hH hW hGS.isWeakGrossSubstitutes heq hα hode hp_pos hbound
  obtain ⟨c, hc, rfl⟩ := hGS.eq_smul_of_isWalrasianEquilibrium hH hW heq heqStar
  exact ⟨c, hc, hlim⟩

end GrossSubstitutesStability

section CobbDouglasClient

variable {I G : Type*} [Fintype I] [Fintype G]

private lemma concaveOn_cobbDouglasUtility_zero {α : G → ℝ}
    (hα_pos : ∀ g, 0 < α g) {x y : G → ℝ}
    (hx : ∀ g, 0 ≤ x g) (hy : ∀ g, 0 ≤ y g)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    {g₀ : G} (hg₀ : a * x g₀ + c * y g₀ = 0) :
    a * cobbDouglasUtility α x + c * cobbDouglasUtility α y ≤
      cobbDouglasUtility α (a • x + c • y) := by
  have hw_nn : ∀ g, 0 ≤ (a • x + c • y) g := fun g =>
    add_nonneg (mul_nonneg ha (hx g)) (mul_nonneg hc (hy g))
  have ha0 : a = 0 ∨ x g₀ = 0 :=
    mul_eq_zero.mp (by linarith [mul_nonneg ha (hx g₀), mul_nonneg hc (hy g₀)])
  have hc0 : c = 0 ∨ y g₀ = 0 :=
    mul_eq_zero.mp (by linarith [mul_nonneg ha (hx g₀), mul_nonneg hc (hy g₀)])
  have hM : a * cobbDouglasUtility α x = 0 := by
    rcases ha0 with rfl | hx0
    · simp
    · have h0 : cobbDouglasUtility α x = 0 := by
        rw [cobbDouglasUtility_eq_prod]
        exact prod_eq_zero (mem_univ g₀) (by rw [hx0, Real.zero_rpow (hα_pos g₀).ne'])
      simp [h0]
  have hN : c * cobbDouglasUtility α y = 0 := by
    rcases hc0 with rfl | hy0
    · simp
    · have h0 : cobbDouglasUtility α y = 0 := by
        rw [cobbDouglasUtility_eq_prod]
        exact prod_eq_zero (mem_univ g₀) (by rw [hy0, Real.zero_rpow (hα_pos g₀).ne'])
      simp [h0]
  rw [hM, hN, add_zero]
  exact cobbDouglasUtility_nonneg hw_nn (α := α)

/-- Concavity of Cobb–Douglas utility `∏ g, b g ^ α g` on the nonnegative orthant when
`α g > 0` and `∑ g, α g = 1`. -/
theorem concaveOn_cobbDouglasUtility {α : G → ℝ}
    (hα_pos : ∀ g, 0 < α g) (hα_sum : ∑ g : G, α g = 1) :
    ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (cobbDouglasUtility α) := by
  classical
  refine ⟨fun x hx y hy a c ha hc _ g => add_nonneg (mul_nonneg ha (hx g)) (mul_nonneg hc (hy g)),
    fun x hx y hy a c ha hc _hac => ?_⟩
  let w : G → ℝ := a • x + c • y
  have hw_nn : ∀ g, 0 ≤ w g := fun g => add_nonneg (mul_nonneg ha (hx g)) (mul_nonneg hc (hy g))
  by_cases hzero : ∃ g₀ : G, w g₀ = 0
  · obtain ⟨g₀, hg₀⟩ := hzero
    simpa only [smul_eq_mul] using concaveOn_cobbDouglasUtility_zero hα_pos hx hy ha hc hg₀
  · push Not at hzero
    have hw_pos : ∀ g, 0 < w g := fun g => lt_of_le_of_ne (hw_nn g) (Ne.symm (hzero g))
    have hW_pos : 0 < cobbDouglasUtility α w := by
      rw [cobbDouglasUtility_eq_prod]
      exact prod_pos fun g _ => Real.rpow_pos_of_pos (hw_pos g) (α g)
    have hgm_x := Real.geom_mean_le_arith_mean_weighted univ α (fun g => x g / w g)
      (fun g _ => (hα_pos g).le) hα_sum fun g _ => div_nonneg (hx g) (hw_pos g).le
    have hgm_y := Real.geom_mean_le_arith_mean_weighted univ α (fun g => y g / w g)
      (fun g _ => (hα_pos g).le) hα_sum fun g _ => div_nonneg (hy g) (hw_pos g).le
    have hpx : ∏ g : G, (x g / w g) ^ α g = cobbDouglasUtility α x / cobbDouglasUtility α w := by
      simp only [cobbDouglasUtility_eq_prod, ← prod_div_distrib]
      exact prod_congr rfl fun g _ => Real.div_rpow (hx g) (hw_pos g).le (α g)
    have hpy : ∏ g : G, (y g / w g) ^ α g = cobbDouglasUtility α y / cobbDouglasUtility α w := by
      simp only [cobbDouglasUtility_eq_prod, ← prod_div_distrib]
      exact prod_congr rfl fun g _ => Real.div_rpow (hy g) (hw_pos g).le (α g)
    have hle_sum : a * (cobbDouglasUtility α x / cobbDouglasUtility α w) +
        c * (cobbDouglasUtility α y / cobbDouglasUtility α w) ≤ 1 := by
      calc a * (cobbDouglasUtility α x / cobbDouglasUtility α w) +
            c * (cobbDouglasUtility α y / cobbDouglasUtility α w)
          ≤ a * ∑ g, α g * (x g / w g) + c * ∑ g, α g * (y g / w g) :=
              add_le_add (mul_le_mul_of_nonneg_left (hpx ▸ hgm_x) ha)
                (mul_le_mul_of_nonneg_left (hpy ▸ hgm_y) hc)
        _ = ∑ g, α g * ((a * x g + c * y g) / w g) := by
            simp only [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun g _ => by ring
        _ = ∑ g, α g * 1 := sum_congr rfl fun g _ => by
            rw [show (a * x g + c * y g) / w g = w g / w g from rfl, div_self (hw_pos g).ne']
        _ = 1 := by simpa only [mul_one] using hα_sum
    have hmul := (mul_le_mul_iff_left₀ hW_pos).mpr hle_sum
    have hdiv_eq : cobbDouglasUtility α w *
        (a * (cobbDouglasUtility α x / cobbDouglasUtility α w) +
          c * (cobbDouglasUtility α y / cobbDouglasUtility α w)) =
        a * cobbDouglasUtility α x + c * cobbDouglasUtility α y := by
      field_simp [hW_pos.ne']
    rw [mul_comm _ (cobbDouglasUtility α w), hdiv_eq, one_mul] at hmul
    simpa only [smul_eq_mul] using hmul

/-- Strict local nonsatiation of Cobb–Douglas utility `∏ g, b g ^ α g` when `[Nonempty G]` and
`∀ g, 0 < α g`. -/
theorem isLocallyNonsatiated_cobbDouglasUtility [Nonempty G] {α : G → ℝ}
    (hα : ∀ g, 0 < α g) :
    IsLocallyNonsatiated (cobbDouglasUtility α) := by
  classical
  intro b hb ε hε
  let b' : G → ℝ := fun g => b g + ε / 2
  have hb'_nn : ∀ g, 0 ≤ b' g := fun g => add_nonneg (hb g) (half_pos hε).le
  have hlt_coord : ∀ g, b g ^ α g < b' g ^ α g := fun g =>
    Real.rpow_lt_rpow (hb g) (lt_add_of_pos_right (b g) (half_pos hε)) (hα g)
  set g₀ : G := Classical.arbitrary G
  have hlt_prod : cobbDouglasUtility α b < cobbDouglasUtility α b' := by
    simp only [cobbDouglasUtility_eq_prod]
    rw [← mul_prod_erase univ (fun g => b g ^ α g) (mem_univ g₀),
      ← mul_prod_erase univ (fun g => b' g ^ α g) (mem_univ g₀)]
    have hprod_le : ∏ g ∈ univ.erase g₀, b g ^ α g ≤ ∏ g ∈ univ.erase g₀, b' g ^ α g := by
      refine Finset.induction_on (univ.erase g₀) (by simp) fun g s hg ih => ?_
      rw [prod_insert hg, prod_insert hg]
      exact mul_le_mul (hlt_coord g).le ih
        (Finset.prod_induction (fun k => b k ^ α k) (fun t => 0 ≤ t)
          (fun _ _ => mul_nonneg) zero_le_one fun k _ => Real.rpow_nonneg (hb k) (α k))
        (Real.rpow_nonneg (add_pos_of_nonneg_of_pos (hb g) (half_pos hε)).le (α g))
    calc b g₀ ^ α g₀ * ∏ g ∈ univ.erase g₀, b g ^ α g
        ≤ b g₀ ^ α g₀ * ∏ g ∈ univ.erase g₀, b' g ^ α g :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg (hb g₀) (α g₀))
      _ < b' g₀ ^ α g₀ * ∏ g ∈ univ.erase g₀, b' g ^ α g :=
          mul_lt_mul_of_pos_right (hlt_coord g₀)
            (prod_pos fun g _ =>
              Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (hb g) (half_pos hε)) _)
  refine ⟨b', hb'_nn, fun g => ?_, hlt_prod⟩
  dsimp [b']
  rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

omit [Fintype I] in
/-- Coordinatewise Lipschitz bound for a single Cobb–Douglas trader's excess-demand term on a
compact positive coordinate box `[m / 2, 2 * M]^G`. -/
theorem cobbDouglas_term_lipschitz
    (E : CobbDouglasExchangeMarket I G) {m M : ℝ} (hm : 0 < m)
    {x y : G → ℝ} (hx : ∀ g, m / 2 ≤ x g ∧ x g ≤ 2 * M)
    (hy : ∀ g, m / 2 ≤ y g ∧ y g ≤ 2 * M) (i : I) (g : G) :
    |E.weight i g * expenditure x (E.endowment i) / x g -
        E.weight i g * expenditure y (E.endowment i) / y g| ≤
      4 * M * (∑ k : G, E.endowment i k) / (m / 2) ^ 2 * dist x y := by
  set wi : ℝ := ∑ k : G, E.endowment i k
  have hwi_nn : 0 ≤ wi := sum_nonneg fun k _ => E.endowment_nonneg i k
  have hxg_pos : 0 < x g := by linarith [(hx g).1]
  have hyg_pos : 0 < y g := by linarith [(hy g).1]
  have hM : 0 ≤ M := by linarith [(hx g).1, (hx g).2]
  have hweight_le : E.weight i g ≤ 1 := by
    simpa only [E.sum_weight i] using
      single_le_sum (fun k _ => E.weight_nonneg i k) (mem_univ g)
  have hexp_diff : |expenditure x (E.endowment i) - expenditure y (E.endowment i)| ≤
      wi * dist x y := by
    rw [expenditure_eq_sum, expenditure_eq_sum, ← sum_sub_distrib]
    calc |∑ k : G, (x k * E.endowment i k - y k * E.endowment i k)|
        ≤ ∑ k : G, |x k * E.endowment i k - y k * E.endowment i k| := abs_sum_le_sum_abs _ _
      _ = ∑ k : G, |x k - y k| * E.endowment i k :=
          sum_congr rfl fun k _ => by
            rw [← sub_mul, abs_mul, abs_of_nonneg (E.endowment_nonneg i k)]
      _ ≤ ∑ k : G, dist x y * E.endowment i k :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
            ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist x y k)) (E.endowment_nonneg i k)
      _ = wi * dist x y := by
          rw [← mul_sum, mul_comm]
  have hexp_y : expenditure y (E.endowment i) ≤ 2 * M * wi := by
    rw [expenditure_eq_sum]
    simpa only [← mul_sum] using
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hy k).2 (E.endowment_nonneg i k)
  have hdiv_eq : E.weight i g * expenditure x (E.endowment i) / x g -
      E.weight i g * expenditure y (E.endowment i) / y g =
      E.weight i g * ((expenditure x (E.endowment i) - expenditure y (E.endowment i)) * y g +
        expenditure y (E.endowment i) * (y g - x g)) / (x g * y g) := by
    field_simp [hxg_pos.ne', hyg_pos.ne']
    ring
  rw [hdiv_eq, abs_div, abs_of_pos (mul_pos hxg_pos hyg_pos)]
  have h1 : |(expenditure x (E.endowment i) - expenditure y (E.endowment i)) * y g| ≤
      wi * dist x y * (2 * M) := by
    rw [abs_mul, abs_of_pos hyg_pos]
    exact mul_le_mul hexp_diff (hy g).2 hyg_pos.le (mul_nonneg hwi_nn dist_nonneg)
  have h2 : |expenditure y (E.endowment i) * (y g - x g)| ≤ 2 * M * wi * dist x y := by
    rw [abs_mul, abs_of_nonneg (expenditure_nonneg (fun k => by linarith [(hy k).1])
      (E.endowment_nonneg i))]
    have hdist_yx : |y g - x g| ≤ dist x y :=
      ((Real.dist_eq (y g) (x g)).symm.trans_le (dist_le_pi_dist y x g)).trans_eq (dist_comm y x)
    exact mul_le_mul hexp_y hdist_yx (abs_nonneg _) (by positivity)
  have h3 : |(expenditure x (E.endowment i) - expenditure y (E.endowment i)) * y g +
      expenditure y (E.endowment i) * (y g - x g)| ≤ 4 * M * wi * dist x y :=
    (abs_add_le _ _).trans (by linarith [h1, h2])
  have hnum : |E.weight i g *
      ((expenditure x (E.endowment i) - expenditure y (E.endowment i)) * y g +
        expenditure y (E.endowment i) * (y g - x g))| ≤ 4 * M * wi * dist x y := by
    rw [abs_mul, abs_of_nonneg (E.weight_nonneg i g)]
    exact (mul_le_mul hweight_le h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hden_le : (m / 2) ^ 2 ≤ x g * y g :=
    (sq (m / 2)).symm ▸ mul_le_mul (hx g).1 (hy g).1 (by positivity) hxg_pos.le
  calc _ ≤ (4 * M * wi * dist x y) / (m / 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden_le
    _ = 4 * M * wi / (m / 2) ^ 2 * dist x y := by ring

/-- The aggregate excess-demand function `E.excessDemandFn` of a Cobb–Douglas exchange economy
is locally Lipschitz on `posOrthant G`. -/
theorem CobbDouglasExchangeMarket.locallyLipschitzOn_excessDemandFn
    (E : CobbDouglasExchangeMarket I G) :
    LocallyLipschitzOn (posOrthant G) E.excessDemandFn := by
  rcases isEmpty_or_nonempty G with _ | _
  · intro p₀ _
    refine ⟨0, univ, Filter.univ_mem, LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩
    have hxy : E.excessDemandFn x = E.excessDemandFn y := funext isEmptyElim
    rw [hxy, dist_self]
    exact mul_nonneg NNReal.zero_le_coe dist_nonneg
  · intro p₀ hp₀
    set m : ℝ := univ.inf' univ_nonempty p₀
    set M : ℝ := univ.sup' univ_nonempty p₀
    have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun g _ => hp₀ g
    have hmM : m ≤ M :=
      (inf'_le p₀ (mem_univ (Classical.arbitrary G))).trans (le_sup' p₀ (mem_univ _))
    have hM : 0 ≤ M := hm.le.trans hmM
    set box : Set (G → ℝ) := Icc (fun _ => m / 2) (fun _ => 2 * M)
    have hbox_nhd : box ∈ 𝓝[posOrthant G] p₀ := nhdsWithin_le_nhds <| pi_Icc_mem_nhds
      (fun g => by linarith [inf'_le p₀ (mem_univ g)])
      (fun g => by linarith [le_sup' p₀ (mem_univ g)])
    set W_sum : ℝ := ∑ i : I, ∑ k : G, E.endowment i k
    have hW_nn : 0 ≤ W_sum := sum_nonneg fun i _ => sum_nonneg fun k _ => E.endowment_nonneg i k
    set K_r : ℝ := 4 * M * W_sum / (m / 2) ^ 2
    have hKr_nn : 0 ≤ K_r := by positivity
    refine ⟨⟨K_r, hKr_nn⟩, box, hbox_nhd, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    refine (dist_pi_le_iff (mul_nonneg hKr_nn dist_nonneg)).2 fun g => ?_
    rw [Real.dist_eq, E.excessDemandFn_eq x g, E.excessDemandFn_eq y g]
    have hsub : (∑ i : I, E.weight i g * expenditure x (E.endowment i) / x g -
          E.toExchangeMarket.totalSupply g) -
        (∑ i : I, E.weight i g * expenditure y (E.endowment i) / y g -
          E.toExchangeMarket.totalSupply g) =
        ∑ i : I, (E.weight i g * expenditure x (E.endowment i) / x g -
          E.weight i g * expenditure y (E.endowment i) / y g) := by
      rw [sub_sub_sub_cancel_right, sum_sub_distrib]
    rw [hsub]
    calc |∑ i : I, _| ≤ ∑ i : I, |E.weight i g * expenditure x (E.endowment i) / x g -
            E.weight i g * expenditure y (E.endowment i) / y g| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : I, 4 * M * (∑ k : G, E.endowment i k) / (m / 2) ^ 2 * dist x y :=
            sum_le_sum fun i _ => cobbDouglas_term_lipschitz E hm
              (fun k => ⟨hx.1 k, hx.2 k⟩) (fun k => ⟨hy.1 k, hy.2 k⟩) i g
      _ = K_r * dist x y := by
            simp only [K_r, W_sum, ← sum_mul, mul_sum, sum_div]

private lemma cobbDouglas_eq_price_pos [Nonempty I]
    (E : CobbDouglasExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g) (hw : ∀ i g, 0 < E.weight i g)
    {x : I → G → ℝ} {p : G → ℝ} (hp : p ∈ priceSimplex G)
    (heq : E.toExchangeMarket.IsCompetitiveEquilibrium x p) : ∀ g : G, 0 < p g := by
  classical
  intro g
  refine lt_of_le_of_ne (hp.1 g) fun hg0 => ?_
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨g₁, hpg₁⟩ : ∃ g₁ : G, 0 < p g₁ := by
    by_contra! hall
    linarith [hp.2, sum_eq_zero (s := univ) fun k _ => le_antisymm (hall k) (hp.1 k)]
  have hinc_pos : 0 < E.toExchangeMarket.income p i₀ := by
    rw [E.toExchangeMarket.income_eq, expenditure_eq_sum, E.toExchangeMarket_endowment]
    exact sum_pos' (fun k _ => mul_nonneg (hp.1 k) (E.endowment_nonneg i₀ k))
      ⟨g₁, mem_univ g₁, mul_pos hpg₁ (hend i₀ g₁)⟩
  let M : ℝ := E.toExchangeMarket.income p i₀
  let b₀ : G → ℝ := fun _ => M / (∑ k : G, p k + 1)
  have hb₀_pos : ∀ k, 0 < b₀ k := fun k => div_pos hinc_pos (by linarith [hp.2])
  have hb₀_feas : E.toExchangeMarket.IsBudgetFeasible p i₀ b₀ := by
    refine ⟨fun k => (hb₀_pos k).le, ?_⟩
    rw [expenditure_eq_sum, ← sum_mul, mul_div_left_comm]
    exact mul_le_of_le_one_right hinc_pos.le ((div_le_one (by linarith [hp.2])).2 (by linarith))
  have hdem0 := (E.toExchangeMarket.mem_demandSet).1 (heq.2.1 i₀)
  rw [mem_demandSet, E.toExchangeMarket_utility] at hdem0
  have hb₀_u : 0 < cobbDouglasUtility (E.weight i₀) b₀ := by
    rw [cobbDouglasUtility_eq_prod]
    exact prod_pos fun k _ => Real.rpow_pos_of_pos (hb₀_pos k) _
  have hu_pos : 0 < cobbDouglasUtility (E.weight i₀) (x i₀) :=
    hb₀_u.trans_le (hdem0.2 b₀ hb₀_feas)
  have hx_pos : ∀ k, 0 < x i₀ k := fun k => by
    refine lt_of_le_of_ne (hdem0.1.1 k) fun hxk0 => ?_
    have hu0 : cobbDouglasUtility (E.weight i₀) (x i₀) = 0 := by
      rw [cobbDouglasUtility_eq_prod]
      exact prod_eq_zero (mem_univ k) (by rw [← hxk0, Real.zero_rpow (hw i₀ k).ne'])
    linarith
  let b' : G → ℝ := Function.update (x i₀) g (x i₀ g + 1)
  have hb'_nn : ∀ k, 0 ≤ b' k := fun k => by
    by_cases hk : k = g
    · rw [hk]
      simpa only [b', Function.update_self] using (by linarith [hx_pos g] : 0 ≤ x i₀ g + 1)
    · simpa only [b', Function.update_of_ne hk] using (hx_pos k).le
  have hb'_exp : expenditure p b' = expenditure p (x i₀) := by
    simp only [b', expenditure_eq_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k = g
    · rw [hk, ← hg0, zero_mul, zero_mul]
    · simp [hk]
  have hb'_lt :
      cobbDouglasUtility (E.weight i₀) (x i₀) < cobbDouglasUtility (E.weight i₀) b' := by
    simp only [cobbDouglasUtility_eq_prod]
    rw [← mul_prod_erase univ (fun k => (x i₀ k) ^ E.weight i₀ k) (mem_univ g),
      ← mul_prod_erase univ (fun k => (b' k) ^ E.weight i₀ k) (mem_univ g)]
    have hrest : ∏ k ∈ univ.erase g, (b' k) ^ E.weight i₀ k =
        ∏ k ∈ univ.erase g, (x i₀ k) ^ E.weight i₀ k :=
      prod_congr rfl fun k hk => by simp [b', (mem_erase.1 hk).1]
    rw [hrest]
    refine mul_lt_mul_of_pos_right ?_ (prod_pos fun k _ => Real.rpow_pos_of_pos (hx_pos k) _)
    simpa [b'] using Real.rpow_lt_rpow (hx_pos g).le (by linarith) (hw i₀ g)
  linarith [hdem0.2 b' ⟨hb'_nn, hb'_exp.symm ▸ hdem0.1.2⟩]

/-- Existence of a positive Walrasian equilibrium for any Cobb–Douglas exchange economy with
strictly positive endowments and expenditure weights. -/
theorem CobbDouglasExchangeMarket.exists_isWalrasianEquilibrium [Nonempty I] [Nonempty G]
    (E : CobbDouglasExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g) (hw : ∀ i g, 0 < E.weight i g) :
    ∃ p ∈ priceSimplex G, IsWalrasianEquilibrium E.excessDemandFn p := by
  classical
  have hcont : ∀ i, ContinuousOn (E.toExchangeMarket.utility i) {b | ∀ g, 0 ≤ b g} := fun i => by
    rw [E.toExchangeMarket_utility]
    have heq : cobbDouglasUtility (E.weight i) = fun b => ∏ g : G, (b g) ^ (E.weight i g) :=
      funext fun b => cobbDouglasUtility_eq_prod (E.weight i) b
    rw [heq]
    exact (continuous_finsetProd Finset.univ fun g _ =>
      (continuous_apply g).rpow_const fun _ => Or.inr (hw i g).le).continuousOn
  obtain ⟨x, p, hp, heq⟩ := E.toExchangeMarket.exists_isCompetitiveEquilibrium
    (fun i g => by rw [E.toExchangeMarket_endowment]; exact hend i g) hcont
    (fun i => by
      rw [E.toExchangeMarket_utility]
      exact HasConvexPreferences.of_concaveOn
        (concaveOn_cobbDouglasUtility (hw i) (E.sum_weight i)))
    (fun i => by
      rw [E.toExchangeMarket_utility]
      exact isLocallyNonsatiated_cobbDouglasUtility (hw i))
  have hp_pos : ∀ g : G, 0 < p g := cobbDouglas_eq_price_pos E hend hw hp heq
  have hx_eq : ∀ i, x i = cobbDouglasDemand (E.weight i) p (E.toExchangeMarket.income p i) := by
    intro i
    have hmem := (E.toExchangeMarket.mem_demandSet).1 (heq.2.1 i)
    rw [E.toExchangeMarket_utility, demandSet_cobbDouglasUtility_eq (hw i) (E.sum_weight i)
      hp_pos (E.toExchangeMarket.income_nonneg hp.1 i)] at hmem
    exact Set.mem_singleton_iff.1 hmem
  refine ⟨p, hp, hp_pos, fun g => ?_⟩
  have hex : E.excessDemandFn p g = E.toExchangeMarket.excessDemand x g := by
    rw [E.excessDemandFn_eq, ExchangeMarket.excessDemand_eq]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [hx_eq i, cobbDouglasDemand_apply, E.toExchangeMarket.income_eq,
      E.toExchangeMarket_endowment]
  rw [hex]
  exact heq.2.2.1 g

private lemma cobbDouglas_exists_coord_ge [Nonempty G] {α q : G → ℝ}
    {R α_min : ℝ} (hR : 0 < R) (hα : ∀ g, 0 < α g) (hα_min : ∀ g, α_min ≤ α g)
    (hsum : ∑ g : G, q g ^ 2 / α g = R) (hq : ∀ g, 0 < q g) :
    ∃ k : G, Real.sqrt (α_min * R / (Fintype.card G : ℝ)) ≤ q k := by
  set n : ℝ := (Fintype.card G : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hex_k : ∃ k : G, R / n ≤ q k ^ 2 / α k := by
    by_contra! hlt
    have hsum_lt : ∑ k : G, q k ^ 2 / α k < ∑ _k : G, R / n :=
      sum_lt_sum_of_nonempty univ_nonempty fun k _ => hlt k
    have hR_eq : ∑ _k : G, R / n = R := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
    linarith
  obtain ⟨k, hk⟩ := hex_k
  refine ⟨k, ?_⟩
  have hsq_ge : α_min * R / n ≤ q k ^ 2 := by
    calc α_min * R / n ≤ α k * (R / n) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (hα_min k) (by positivity)
      _ ≤ α k * (q k ^ 2 / α k) := mul_le_mul_of_nonneg_left hk (hα k).le
      _ = q k ^ 2 := mul_div_cancel₀ _ (hα k).ne'
  exact (Real.sqrt_le_sqrt hsq_ge).trans_eq (Real.sqrt_sq (hq k).le)

/-- Positive lower barrier for `CobbDouglasExchangeMarket.excessDemandFn` on every weighted energy
sphere `∑ g, q g ^ 2 / α g = R`. -/
theorem CobbDouglasExchangeMarket.exists_lower_barrier [Nonempty I] [Nonempty G]
    (E : CobbDouglasExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g) (hw : ∀ i g, 0 < E.weight i g)
    {α : G → ℝ} (hα : ∀ g, 0 < α g) :
    ∀ R > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ q ∈ posOrthant G,
      (∑ g : G, q g ^ 2 / α g = R) → ∀ g, q g ≤ δ → 0 < E.excessDemandFn q g := by
  intro R hR
  set n : ℝ := (Fintype.card G : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set w_min : ℝ := univ.inf' univ_nonempty fun i => univ.inf' univ_nonempty (E.weight i)
  set e_min : ℝ := univ.inf' univ_nonempty fun i => univ.inf' univ_nonempty (E.endowment i)
  set α_min : ℝ := univ.inf' univ_nonempty α
  set W_max : ℝ := univ.sup' univ_nonempty E.toExchangeMarket.totalSupply
  have hw_min : 0 < w_min := (Finset.lt_inf'_iff _).2 fun i _ =>
    (Finset.lt_inf'_iff _).2 fun g _ => hw i g
  have he_min : 0 < e_min := (Finset.lt_inf'_iff _).2 fun i _ =>
    (Finset.lt_inf'_iff _).2 fun g _ => hend i g
  have hα_min : 0 < α_min := (Finset.lt_inf'_iff _).2 fun g _ => hα g
  have hW_max : 0 < W_max := by
    have hsup_pos : 0 < E.toExchangeMarket.totalSupply (Classical.arbitrary G) := by
      rw [E.toExchangeMarket.totalSupply_eq_sum]
      simp only [E.toExchangeMarket_endowment]
      exact sum_pos (fun i _ => hend i (Classical.arbitrary G)) univ_nonempty
    exact lt_of_lt_of_le hsup_pos (le_sup' E.toExchangeMarket.totalSupply (mem_univ _))
  set r₀ : ℝ := Real.sqrt (α_min * R / n)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.2 (by positivity)
  set c : ℝ := w_min * e_min * r₀
  have hc : 0 < c := by positivity
  refine ⟨c / (2 * W_max), by positivity, fun q hq hsum g hqg => ?_⟩
  obtain ⟨k, hr₀_le⟩ := cobbDouglas_exists_coord_ge hR hα (α_min := α_min)
    (fun l => inf'_le α (mem_univ l)) hsum hq
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hterm_ge : c ≤ E.weight i₀ g * expenditure q (E.endowment i₀) := by
    have hwi : w_min ≤ E.weight i₀ g :=
      (inf'_le (fun i => univ.inf' univ_nonempty (E.weight i)) (mem_univ i₀)).trans
        (inf'_le (E.weight i₀) (mem_univ g))
    have hei : e_min ≤ E.endowment i₀ k :=
      (inf'_le (fun i => univ.inf' univ_nonempty (E.endowment i)) (mem_univ i₀)).trans
        (inf'_le (E.endowment i₀) (mem_univ k))
    have hexp_ge : e_min * r₀ ≤ expenditure q (E.endowment i₀) := by
      rw [expenditure_eq_sum]
      have hsingle := single_le_sum (f := fun l => q l * E.endowment i₀ l)
        (fun l _ => mul_nonneg (hq l).le (E.endowment_nonneg i₀ l)) (mem_univ k)
      calc e_min * r₀ ≤ E.endowment i₀ k * q k := mul_le_mul hei hr₀_le hr₀.le (hend i₀ k).le
        _ = q k * E.endowment i₀ k := mul_comm _ _
        _ ≤ ∑ l : G, q l * E.endowment i₀ l := hsingle
    calc c = w_min * (e_min * r₀) := by
          dsimp [c]
          ring
      _ ≤ E.weight i₀ g * expenditure q (E.endowment i₀) :=
            mul_le_mul hwi hexp_ge (by positivity) (hw i₀ g).le
  have hsum_ge : c ≤ ∑ i : I, E.weight i g * expenditure q (E.endowment i) :=
    hterm_ge.trans (single_le_sum (f := fun i => E.weight i g * expenditure q (E.endowment i))
      (fun i _ => mul_nonneg (E.weight_nonneg i g)
        (expenditure_nonneg (fun l => (hq l).le) (E.endowment_nonneg i))) (mem_univ i₀))
  have hdiv_ge : 2 * W_max ≤ (∑ i : I, E.weight i g * expenditure q (E.endowment i)) / q g := by
    have h1 : 2 * W_max = c / (c / (2 * W_max)) := by field_simp [hc.ne', hW_max.ne']
    have hsum_nn : 0 ≤ ∑ i : I, E.weight i g * expenditure q (E.endowment i) := hc.le.trans hsum_ge
    rw [h1]
    exact div_le_div₀ hsum_nn hsum_ge (hq g) hqg
  have hW_le : E.toExchangeMarket.totalSupply g ≤ W_max :=
    le_sup' E.toExchangeMarket.totalSupply (mem_univ g)
  rw [E.excessDemandFn_eq, ← sum_div]
  linarith

/-- **End-to-end continuous tâtonnement stability for positive Cobb–Douglas exchange economies**:
for any Cobb–Douglas exchange market with strictly positive endowments and expenditure shares,
positive adjustment speeds `α > 0`, and strictly positive initial price `p₀ ∈ posOrthant G`,
there exists a unique forward continuous tâtonnement trajectory `p` on `[0, ∞)` in `posOrthant G`,
and it converges to a positive multiple of the unique equilibrium ray. -/
theorem CobbDouglasExchangeMarket.existsUnique_tatonnement_and_tendsto [Nonempty I] [Nonempty G]
    (E : CobbDouglasExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g) (hw : ∀ i g, 0 < E.weight i g)
    {α : G → ℝ} (hα : ∀ g, 0 < α g) {p₀ : G → ℝ} (hp₀ : p₀ ∈ posOrthant G) :
    ∃ pHat : G → ℝ, IsWalrasianEquilibrium E.excessDemandFn pHat ∧
      ∃ p : ℝ → G → ℝ, p 0 = p₀ ∧
        IsContinuousTatonnementOn E.excessDemandFn (fun g z => α g * z) (Ici 0) p ∧
        (∀ t ≥ 0, p t ∈ posOrthant G) ∧
        (∀ q : ℝ → G → ℝ, q 0 = p₀ →
          IsContinuousTatonnementOn E.excessDemandFn (fun g z => α g * z) (Ici 0) q →
          EqOn q p (Ici 0)) ∧
        ∃ c : ℝ, 0 < c ∧ Tendsto p atTop (𝓝 (c • pHat)) := by
  obtain ⟨pHat, _, heq⟩ := E.exists_isWalrasianEquilibrium hend hw
  obtain ⟨p, hp0, hode, hp_pos, hbound, huniq⟩ :=
    existsUnique_isContinuousTatonnementOn_Ici_of_barrier E.locallyLipschitzOn_excessDemandFn
      E.satisfiesWalrasLaw_excessDemandFn hα (E.exists_lower_barrier hend hw hα) hp₀
  have hGS : IsGrossSubstitutes E.excessDemandFn :=
    E.isGrossSubstitutes_excessDemandFn fun g j _ =>
      ⟨Classical.arbitrary I, hw _ g, hend _ j⟩
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_smul_of_isGrossSubstitutes
    E.locallyLipschitzOn_excessDemandFn E.isHomogeneousDegZero_excessDemandFn
    E.satisfiesWalrasLaw_excessDemandFn hGS heq hα hode hp_pos hbound
  exact ⟨pHat, heq, p, hp0, hode, hp_pos, huniq, c, hc, hlim⟩

end CobbDouglasClient

end Cslib.GameTheory.Market
