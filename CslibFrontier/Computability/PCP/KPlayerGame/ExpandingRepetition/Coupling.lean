/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.KPlayerGame.ConnectionGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF.Bind

/-!
# Poincaré rounding, punctured edge-TV coupling, and fourth-root induction

This module provides the three analytic and coupling ingredients used by
`CslibFrontier.Computability.PCP.KPlayerGame.ExpandingRepetition` to prove the
Dinur-Harsha-Venkat-Yuen exponential parallel repetition theorem
([Dinur, Harsha, Venkat, and Yuen, Sections 2.3-2.5][DinurHarshaVenkatYuen2017]):

1. **Vector-valued Poincaré rounding via Hellinger distance (`sum_dirichletForm_sqrt_le_edgeDist`,
   `exists_global_dist_le_sqrt_two_mul_div_spectralGap`, Section 2.4, Lemma 13, pp. 12-13):** For
   any kernel `K : (∀ i, Q i) → PMF R` and `0 < lam ≤ G.connectionSpectralGap`, there exists a
   single global distribution `Ptilde : PMF R` within `G.questions`-average statistical distance
   `√(2 * E_edge / lam)`.
2. **Punctured tuples and edge-TV coupling (`Punctured`, `puncture`, `puncturedGiven`,
   `avg_dist_conditionalSnd_punctured_le`, `resampleCoord_edgeDist_le_of_punctured_dist`,
   `edgeDist_le_of_punctured_dist`, core of Section 2.3, Lemma 12, pp. 11-12):** Bounds the
   `connectionChain` edge statistical distance of `x ↦ conditionalSnd J x` by twice the average
   punctured resampling shift plus four times `dist (J.map Prod.fst) G.questions`.
3. **Threshold-free fourth-root coordinate induction (`le_pow_of_fourthRoot_step`,
   `le_exp_of_fourthRoot_step`):** Converts the single-step recurrence
   `p (m + 1) ≤ p m * (1 - ε + 3 * √(√δ) / √lam + √(δ / 2))` into the prefactor-free,
   threshold-free exponential bound `p n ≤ exp (-(1 / 80000) * ε^5 * lam^2 * n / L)` for all
   `n : ℕ`.

## References

* [I. Dinur, P. Harsha, R. Venkat, H. Yuen, *Multiplayer parallel repetition for expanding
  games*][DinurHarshaVenkatYuen2017]
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
* Builds on discrete probability and Hellinger distance infrastructure in
  `CslibFrontier.Probability.*` authored by Christian Reitwiessner, Josha Dekker, Devon Tuma,
  Kexing Ying, Karn Seth, Renfei Zhou, and Samuel Schlesinger.
-/

public section

namespace Cslib.PCP.KPlayerGame

open Finset
open scoped BigOperators ENNReal unitInterval Cslib.Probability.PMF

universe u v w

variable {P : Type u} {Q : P → Type v} {A : P → Type w}

/-! ### Vector-valued Poincaré rounding via Hellinger distance (DHVY17 Lemma 13) -/

/-- Summing the connection-chain Dirichlet form of `x ↦ √(K x r)` over `r : R` is at most the
average edge statistical distance of `K`. -/
theorem sum_dirichletForm_sqrt_le_edgeDist [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] {R : Type*} [Fintype R] (G : KPlayerGame P Q A)
    (K : (∀ i : P, Q i) → PMF R) :
    ∑ r : R, G.connectionChain.dirichletForm G.questions (fun x => Real.sqrt (K x r).toReal) ≤
      ∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal *
        dist (K x) (K y) := by
  have hrew : ∑ r : R, G.connectionChain.dirichletForm G.questions
        (fun x => Real.sqrt (K x r).toReal) =
      ∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal *
        Probability.PMF.hellingerSq (K x) (K y) := by
    simp_rw [Probability.MarkovChain.dirichletForm_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Probability.PMF.hellingerSq_eq_sum, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by ring
  exact hrew ▸ Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (Probability.PMF.hellingerSq_le_dist (K x) (K y)) (by positivity)

/-- Total coordinatewise variance of `x ↦ √(K x r)` equals `1 - ∑ r, gBar r ^ 2`. -/
private theorem sum_variance_sqrt_eq_one_sub {X R : Type*} [Fintype X] [Fintype R] (μ : PMF X)
    (K : X → PMF R) :
    ∑ r : R, ∑ x : X, (μ x).toReal *
        (Real.sqrt (K x r).toReal - ∑ y : X, (μ y).toReal * Real.sqrt (K y r).toReal) ^ 2 =
      1 - ∑ r : R, (∑ y : X, (μ y).toReal * Real.sqrt (K y r).toReal) ^ 2 := by
  have hpt (r : R) : ∑ x : X, (μ x).toReal *
        (Real.sqrt (K x r).toReal - ∑ y : X, (μ y).toReal * Real.sqrt (K y r).toReal) ^ 2 =
      (∑ x : X, (μ x).toReal * (K x r).toReal) -
        (∑ y : X, (μ y).toReal * Real.sqrt (K y r).toReal) ^ 2 := by
    set gBar := ∑ y : X, (μ y).toReal * Real.sqrt (K y r).toReal
    have hexp (x : X) : (μ x).toReal * (Real.sqrt (K x r).toReal - gBar) ^ 2 =
        (μ x).toReal * (K x r).toReal - 2 * gBar * ((μ x).toReal * Real.sqrt (K x r).toReal) +
          gBar ^ 2 * (μ x).toReal := by
      linear_combination (μ x).toReal * Real.sq_sqrt (ENNReal.toReal_nonneg (a := K x r))
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Probability.PMF.sum_toReal]
    ring
  simp_rw [hpt, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Probability.PMF.sum_toReal, mul_one, Probability.PMF.sum_toReal]

/-- Average Bhattacharyya coefficient of `K x` against the normalized squared-mean distribution. -/
private theorem sum_bhattacharyya_sq_mean {X R : Type*} [Fintype X] [Fintype R] (μ : PMF X)
    (K : X → PMF R) {Z : ℝ} (hZ_pos : 0 < Z)
    (hZ : Z = ∑ r : R, (∑ x : X, (μ x).toReal * Real.sqrt (K x r).toReal) ^ 2)
    (Ptilde : PMF R)
    (hPt : ∀ r, (Ptilde r).toReal =
      (∑ x : X, (μ x).toReal * Real.sqrt (K x r).toReal) ^ 2 / Z) :
    ∑ x : X, (μ x).toReal * Probability.PMF.bhattacharyya (K x) Ptilde = Real.sqrt Z := by
  let gBar (r : R) : ℝ := ∑ x : X, (μ x).toReal * Real.sqrt (K x r).toReal
  have hterm (x : X) (r : R) : Real.sqrt ((K x r).toReal * (Ptilde r).toReal) =
      Real.sqrt (K x r).toReal * (gBar r / Real.sqrt Z) := by
    have hgb : 0 ≤ gBar r := Finset.sum_nonneg fun _ _ => by positivity
    rw [hPt r, Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hgb]
  simp_rw [Probability.PMF.bhattacharyya_eq_sum, hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol (r : R) : ∑ x : X, (μ x).toReal * (Real.sqrt (K x r).toReal * (gBar r / Real.sqrt Z)) =
      gBar r ^ 2 / Real.sqrt Z := by
    rw [show (fun x => (μ x).toReal * (Real.sqrt (K x r).toReal * (gBar r / Real.sqrt Z))) =
        fun x => ((μ x).toReal * Real.sqrt (K x r).toReal) * (gBar r / Real.sqrt Z) from
      funext fun _ => by ring, ← Finset.sum_mul]
    ring
  rw [Finset.sum_congr rfl fun r _ => hcol r, ← Finset.sum_div, ← hZ]
  exact (div_eq_iff (Real.sqrt_ne_zero'.mpr hZ_pos)).mpr (Real.mul_self_sqrt hZ_pos.le).symm

/-- **Vector-valued Poincaré rounding via Hellinger distance**
([DinurHarshaVenkatYuen2017, Section 2.4, Lemma 13, pp. 12-13]): for any map `K : X → PMF R` and
`0 < lam ≤ G.connectionSpectralGap`, there exists a global distribution `Ptilde : PMF R` whose
`G.questions`-average statistical distance to `K x` is at most `√(2 * E_edge / lam)`. -/
theorem exists_global_dist_le_sqrt_two_mul_div_spectralGap
    [Fintype P] [DecidableEq P] [Nonempty P] [∀ i, Fintype (Q i)] {R : Type*} [Fintype R]
    (G : KPlayerGame P Q A) (K : (∀ i : P, Q i) → PMF R) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam : lam ≤ G.connectionSpectralGap) :
    ∃ Ptilde : PMF R,
      ∑ x, (G.questions x).toReal * dist (K x) Ptilde ≤
        Real.sqrt (2 * (∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal *
          dist (K x) (K y)) / lam) := by
  let gBar (r : R) : ℝ := ∑ x, (G.questions x).toReal * Real.sqrt (K x r).toReal
  let Z : ℝ := ∑ r, gBar r ^ 2
  let E : ℝ := ∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal * dist (K x) (K y)
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hvar := sum_variance_sqrt_eq_one_sub G.questions K
  have h1subZ_nn : 0 ≤ 1 - Z := hvar ▸ Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  have h1subZ_le : 1 - Z ≤ E / lam := by
    rw [le_div_iff₀ hlam_pos, mul_comm]
    refine (mul_le_mul_of_nonneg_right hlam h1subZ_nn).trans ?_
    rw [G.connectionSpectralGap_eq, ← hvar, Finset.mul_sum]
    exact (Finset.sum_le_sum fun r _ =>
      G.connectionChain.spectralGap_mul_le_dirichletForm G.questions
        (fun x => Real.sqrt (K x r).toReal)).trans (G.sum_dirichletForm_sqrt_le_edgeDist K)
  rcases (Finset.sum_nonneg fun (r : R) _ => sq_nonneg (gBar r)).eq_or_lt with hZ0 | hZ_pos
  · obtain ⟨x₀, _⟩ := G.questions.support_nonempty
    obtain ⟨r₀, _⟩ := (K x₀).support_nonempty
    refine ⟨PMF.pure r₀, ?_⟩
    have hle1 : ∑ x, (G.questions x).toReal * dist (K x) (PMF.pure r₀) ≤ 1 := by
      refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Probability.PMF.dist_le_one (K x) (PMF.pure r₀)) ENNReal.toReal_nonneg).trans_eq ?_
      simpa only [mul_one] using Probability.PMF.sum_toReal G.questions
    refine hle1.trans (Real.le_sqrt_of_sq_le ?_)
    have h1 : 1 ≤ E / lam := by linarith [h1subZ_le, show Z = 0 from hZ0.symm]
    rw [one_pow, mul_div_assoc]
    linarith [div_nonneg hE_nn hlam_pos.le]
  · let Ptilde : PMF R := PMF.ofFintype (fun r => ENNReal.ofReal (gBar r ^ 2 / Z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (sq_nonneg _) hZ_pos.le,
        ← Finset.sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one])
    have hbc := sum_bhattacharyya_sq_mean G.questions K hZ_pos rfl Ptilde
      fun r => ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hZ_pos.le)
    have hhell : ∑ x, (G.questions x).toReal * Probability.PMF.hellingerSq (K x) Ptilde ≤
        E / lam := by
      simp_rw [Probability.PMF.hellingerSq_eq_one_sub_bhattacharyya, mul_sub, mul_one,
        Finset.sum_sub_distrib, Probability.PMF.sum_toReal, hbc]
      linarith [Real.le_sqrt_of_sq_le (by nlinarith : Z ^ 2 ≤ Z)]
    refine ⟨Ptilde, Real.le_sqrt_of_sq_le ?_⟩
    calc (∑ x, (G.questions x).toReal * dist (K x) Ptilde) ^ 2
        ≤ ∑ x, (G.questions x).toReal * dist (K x) Ptilde ^ 2 := by
          simpa only [Probability.PMF.sum_toReal, one_mul] using
            Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
              (f := fun x => (G.questions x).toReal)
              (g := fun x => (G.questions x).toReal * dist (K x) Ptilde ^ 2)
              (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => by positivity)
              fun _ _ => le_of_eq (by ring)
      _ ≤ ∑ x, (G.questions x).toReal * (2 * Probability.PMF.hellingerSq (K x) Ptilde) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
            have hsq := pow_le_pow_left₀ dist_nonneg
              (Probability.PMF.dist_le_sqrt_two_mul_hellingerDist (K x) Ptilde) 2
            rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              Probability.PMF.hellingerDist_sq] at hsq) ENNReal.toReal_nonneg
      _ ≤ 2 * E / lam := by
          rw [mul_div_assoc]
          have h2 : ∑ x, (G.questions x).toReal * (2 * Probability.PMF.hellingerSq (K x) Ptilde) =
              2 * ∑ x, (G.questions x).toReal * Probability.PMF.hellingerSq (K x) Ptilde := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          exact h2 ▸ mul_le_mul_of_nonneg_left hhell (by norm_num)

/-! ### Punctured question tuples and edge-TV coupling (DHVY17 Lemma 12 core) -/

/-- A **`(k - 1)`-punctured question tuple**: a player `t : P` and the questions of all other
players. -/
abbrev Punctured (Q : P → Type v) :=
  Σ t : P, ∀ i : {i : P // i ≠ t}, Q i.val

/-- Puncture a full question tuple `q` by hiding player `t`'s question. -/
@[expose] def puncture (t : P) (q : ∀ i : P, Q i) : Punctured Q :=
  ⟨t, fun i => q i.val⟩

/-- Conditional law of a full question tuple of `G` given a `(k - 1)`-punctured tuple `⟨t, u⟩`,
defined by filling coordinate `t` with a default value and invoking `G.resampleCoord t`. -/
noncomputable def puncturedGiven (G : KPlayerGame P Q A) : Punctured Q → PMF (∀ i : P, Q i)
  | ⟨t, u⟩ => open scoped Classical in
      G.resampleCoord t fun i =>
        if h : i = t then G.questions.support_nonempty.choose i else u ⟨i, h⟩

/-- Unfolding equation for `KPlayerGame.puncturedGiven` in terms of `conditionalSnd`. -/
@[scoped grind =]
theorem puncturedGiven_mk (G : KPlayerGame P Q A) (t : P) (u : ∀ i : {i // i ≠ t}, Q i.val) :
    G.puncturedGiven ⟨t, u⟩ =
      Probability.PMF.conditionalSnd
        (G.questions.map fun q => ((fun i : {i // i ≠ t} => q i.val), q)) u := by
  classical
  rw [puncturedGiven, resampleCoord_eq]
  congr 1
  funext ⟨i, hi⟩
  exact dite_eq_right hi

/-- On `puncture t x`, `puncturedGiven G` coincides with single-coordinate resampling
`G.resampleCoord t x`. -/
@[simp, scoped grind =]
theorem puncturedGiven_puncture (G : KPlayerGame P Q A) (t : P) (x : ∀ i : P, Q i) :
    G.puncturedGiven (puncture t x) = G.resampleCoord t x := by
  rw [puncture, puncturedGiven_mk, resampleCoord_eq]

/-- Sampling from `G.questions` and puncturing at `t` equals sampling the punctured tuple and
resampling from `puncturedGiven G`. -/
theorem map_puncture_eq_bind (G : KPlayerGame P Q A) (t : P) :
    G.questions.map (fun q => (puncture t q, q)) =
      (G.questions.map (puncture t)).bind fun r => (G.puncturedGiven r).map (r, ·) := by
  let J := G.questions.map fun q => ((fun i : {i // i ≠ t} => q i.val), q)
  have h := congrArg (PMF.map fun uq : (∀ i : {i // i ≠ t}, Q i.val) × (∀ i : P, Q i) =>
      ((⟨t, uq.1⟩ : Punctured Q), uq.2)) (Probability.PMF.bind_conditionalSnd J)
  simpa only [J, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, puncture,
    puncturedGiven_mk] using h.symm

/-- Puncturing `G.questions` at `t` and resampling via `puncturedGiven` recovers `G.questions`. -/
theorem map_drop_bind_puncturedGiven (G : KPlayerGame P Q A) (t : P) :
    (G.questions.map fun q (i : {i // i ≠ t}) => q i.val).bind (fun u => G.puncturedGiven ⟨t, u⟩) =
      G.questions := by
  have h := congrArg (PMF.map Prod.snd) (G.map_puncture_eq_bind t)
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, puncture] at h
  simp only [show (fun x : ∀ i : P, Q i => x) = id from rfl, PMF.map_id] at h
  rw [PMF.bind_map]
  exact h.symm

/-- Distance between the full conditional kernel `K x` and the punctured conditional kernel
`L (x_{-t})` averaged over `G.questions`. -/
theorem avg_dist_conditionalSnd_punctured_le [Fintype P] [DecidableEq P]
    [∀ i, Fintype (Q i)] {R : Type*} [Fintype R] (G : KPlayerGame P Q A)
    (J : PMF ((∀ i : P, Q i) × R)) (t : P) :
    let drop (q : ∀ i : P, Q i) : ∀ i : {i // i ≠ t}, Q i.val := fun i => q i.val
    ∑ x, (G.questions x).toReal * dist (Probability.PMF.conditionalSnd J x)
        (Probability.PMF.conditionalSnd (J.map fun xr => (drop xr.1, xr.2)) (drop x)) ≤
      dist (J.map fun xr => ((puncture t xr.1, xr.2), xr.1))
        ((J.map fun xr => (puncture t xr.1, xr.2)).bind
          fun sr => (G.puncturedGiven sr.1).map (sr, ·)) +
      2 * dist (J.map Prod.fst) G.questions := by
  dsimp only
  let drop (q : ∀ i : P, Q i) : ∀ i : {i // i ≠ t}, Q i.val := fun i => q i.val
  let K := Probability.PMF.conditionalSnd J
  let M := J.map Prod.fst
  let L := Probability.PMF.conditionalSnd (J.map fun xr => (drop xr.1, xr.2))
  let QG := G.questions.bind fun x => (K x).map (x, ·)
  let μt := (G.questions.map drop).bind fun u =>
    (G.puncturedGiven ⟨t, u⟩).bind fun x => (L u).map (x, ·)
  let νt := (M.map drop).bind fun u =>
    (G.puncturedGiven ⟨t, u⟩).bind fun x => (L u).map (x, ·)
  have hμt : μt = G.questions.bind fun x => (L (drop x)).map (x, ·) := by
    conv_rhs => rw [← G.map_drop_bind_puncturedGiven t, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu =>
      Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    obtain ⟨q₀, hq₀, hqu⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
    have hdrop : drop x = u := by
      by_contra hne
      rw [show G.puncturedGiven ⟨t, u⟩ = G.resampleCoord t q₀ from
          hqu ▸ G.puncturedGiven_puncture t q₀, PMF.mem_support_iff,
        G.resampleCoord_apply_of_mem_support t hq₀ x, ite_eq_right fun h => hne (h.trans hqu)] at hx
      exact hx rfl
    rw [hdrop]
  have hνt : νt = ((J.map fun xr => (puncture t xr.1, xr.2)).bind
      fun sr => (G.puncturedGiven sr.1).map (sr, ·)).map fun srx => (srx.2, srx.1.2) := by
    have hJ : J.map (fun xr => (puncture t xr.1, xr.2)) =
        (M.map drop).bind fun u => (L u).map fun r => (⟨t, u⟩, r) := by
      have h := congrArg (PMF.map fun ur : (∀ i : {i // i ≠ t}, Q i.val) × R =>
          ((⟨t, ur.1⟩ : Punctured Q), ur.2))
        (Probability.PMF.bind_conditionalSnd (J.map fun xr => (drop xr.1, xr.2)))
      have hfst : (J.map fun xr => (drop xr.1, xr.2)).map Prod.fst = M.map drop := by
        simp only [M, PMF.map_comp, Function.comp_def]
      simpa only [L, hfst, PMF.map_bind, PMF.map_comp, Function.comp_def, puncture] using h.symm
    rw [hJ, PMF.map_bind, PMF.bind_bind]
    refine congrArg (M.map drop).bind (funext fun u => ?_)
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    simp only [PMF.map]
    exact PMF.bind_comm (G.puncturedGiven ⟨t, u⟩) (L u) fun x r => PMF.pure (x, r)
  have hd1 : dist QG J ≤ dist M G.questions := by
    rw [dist_comm M G.questions, show dist QG J = dist QG (M.bind fun x => (K x).map (x, ·)) from
      congrArg (dist QG) (Probability.PMF.bind_conditionalSnd J).symm]
    exact Probability.PMF.dist_bind_le G.questions M fun x => (K x).map (x, ·)
  let P1 : PMF ((Punctured Q × R) × (∀ i : P, Q i)) :=
    J.map fun xr => ((puncture t xr.1, xr.2), xr.1)
  let P2 : PMF ((Punctured Q × R) × (∀ i : P, Q i)) :=
    (J.map fun xr => (puncture t xr.1, xr.2)).bind fun sr => (G.puncturedGiven sr.1).map (sr, ·)
  let proj : (Punctured Q × R) × (∀ i : P, Q i) → (∀ i : P, Q i) × R := fun srx => (srx.2, srx.1.2)
  have hd2 : dist J νt ≤ dist P1 P2 :=
    (congrArg₂ dist (by simp only [P1, proj, PMF.map_comp, Function.comp_def, Prod.eta]
                        exact (PMF.map_id J).symm) hνt).le.trans
      (Probability.PMF.dist_map_le P1 P2 proj)
  have hd3 : dist νt μt ≤ dist M G.questions :=
    (Probability.PMF.dist_bind_le (M.map drop) (G.questions.map drop) _).trans
      (Probability.PMF.dist_map_le M G.questions drop)
  rw [← Probability.PMF.dist_bind_pair G.questions K (fun x => L (drop x)), ← hμt]
  linarith [dist_triangle QG J μt, dist_triangle J νt μt]

/-- Single-coordinate edge-TV coupling bound for `G.resampleCoord t`. -/
theorem resampleCoord_edgeDist_le_of_punctured_dist [Fintype P] [DecidableEq P]
    [∀ i, Fintype (Q i)] {R : Type*} [Fintype R] (G : KPlayerGame P Q A)
    (J : PMF ((∀ i : P, Q i) × R)) (t : P) :
    ∑ x, ∑ y, (G.questions x).toReal * (G.resampleCoord t x y).toReal *
        dist (Probability.PMF.conditionalSnd J x) (Probability.PMF.conditionalSnd J y) ≤
      2 * dist (J.map fun xr => ((puncture t xr.1, xr.2), xr.1))
          ((J.map fun xr => (puncture t xr.1, xr.2)).bind
            fun sr => (G.puncturedGiven sr.1).map (sr, ·)) +
      4 * dist (J.map Prod.fst) G.questions := by
  let drop (q : ∀ i : P, Q i) : ∀ i : {i // i ≠ t}, Q i.val := fun i => q i.val
  let K := Probability.PMF.conditionalSnd J
  let L := Probability.PMF.conditionalSnd (J.map fun xr => (drop xr.1, xr.2))
  have hstep (x y) : (G.questions x).toReal * (G.resampleCoord t x y).toReal * dist (K x) (K y) ≤
      (G.questions x).toReal * (G.resampleCoord t x y).toReal * dist (K x) (L (drop x)) +
      (G.questions y).toReal * (G.resampleCoord t y x).toReal * dist (K y) (L (drop y)) := by
    by_cases hx : x ∈ G.questions.support
    · by_cases hxy : drop y = drop x
      · have hrev : (G.questions x).toReal * (G.resampleCoord t x y).toReal =
            (G.questions y).toReal * (G.resampleCoord t y x).toReal := by
          simpa only [ENNReal.toReal_mul] using
            congrArg ENNReal.toReal (G.questions_mul_resampleCoord_comm t x y)
        have hdt : dist (K x) (K y) ≤ dist (K x) (L (drop x)) + dist (K y) (L (drop y)) :=
          (dist_triangle (K x) (L (drop x)) (K y)).trans_eq
            (congrArg (dist (K x) (L (drop x)) + ·) (by rw [← hxy, dist_comm]))
        calc _ ≤ (G.questions x).toReal * (G.resampleCoord t x y).toReal *
                (dist (K x) (L (drop x)) + dist (K y) (L (drop y))) :=
              mul_le_mul_of_nonneg_left hdt (by positivity)
          _ = _ := by rw [mul_add, ← hrev]
      · rw [G.resampleCoord_apply_of_mem_support t hx y, ite_eq_right hxy, ENNReal.toReal_zero,
          mul_zero, zero_mul]
        positivity
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hx, ENNReal.toReal_zero, zero_mul, zero_mul]
      positivity
  have hsum_drop (f : (∀ i : P, Q i) → ℝ) :
      ∑ x, ∑ y, (G.questions x).toReal * (G.resampleCoord t x y).toReal * f x =
        ∑ x, (G.questions x).toReal * f x :=
    Finset.sum_congr rfl fun x _ => by
      rw [show (fun y => (G.questions x).toReal * (G.resampleCoord t x y).toReal * f x) =
          fun y => ((G.questions x).toReal * f x) * (G.resampleCoord t x y).toReal from
        funext fun _ => by ring, ← Finset.mul_sum, Probability.PMF.sum_toReal, mul_one]
  have htri : ∑ x, ∑ y, (G.questions x).toReal * (G.resampleCoord t x y).toReal *
        dist (K x) (K y) ≤
      2 * ∑ x, (G.questions x).toReal * dist (K x) (L (drop x)) := by
    calc _ ≤ ∑ x, ∑ y, ((G.questions x).toReal * (G.resampleCoord t x y).toReal *
              dist (K x) (L (drop x)) +
            (G.questions y).toReal * (G.resampleCoord t y x).toReal *
              dist (K y) (L (drop y))) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hstep x y
      _ = (∑ x, ∑ y, (G.questions x).toReal * (G.resampleCoord t x y).toReal *
            dist (K x) (L (drop x))) +
          (∑ y, ∑ x, (G.questions y).toReal * (G.resampleCoord t y x).toReal *
            dist (K y) (L (drop y))) := by
          simp_rw [Finset.sum_add_distrib]
          rw [Finset.sum_comm (s := Finset.univ)]
      _ = 2 * ∑ x, (G.questions x).toReal * dist (K x) (L (drop x)) := by
          rw [hsum_drop]
          ring
  linarith [G.avg_dist_conditionalSnd_punctured_le J t]

/-- **Edge-TV coupling inequality**
(core of [DinurHarshaVenkatYuen2017, Section 2.3, Lemma 12, pp. 11-12]). -/
theorem edgeDist_le_of_punctured_dist [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] {R : Type*} [Fintype R] (G : KPlayerGame P Q A)
    (J : PMF ((∀ i : P, Q i) × R)) :
    ∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal *
        dist (Probability.PMF.conditionalSnd J x) (Probability.PMF.conditionalSnd J y) ≤
      2 * ((Fintype.card P : ℝ)⁻¹ * ∑ t : P,
        dist (J.map fun xr => ((puncture t xr.1, xr.2), xr.1))
          ((J.map fun xr => (puncture t xr.1, xr.2)).bind
            fun sr => (G.puncturedGiven sr.1).map (sr, ·))) +
      4 * dist (J.map Prod.fst) G.questions := by
  have hlhs : ∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal *
        dist (Probability.PMF.conditionalSnd J x) (Probability.PMF.conditionalSnd J y) =
      (Fintype.card P : ℝ)⁻¹ * ∑ t : P, ∑ x, ∑ y, (G.questions x).toReal *
        (G.resampleCoord t x y).toReal *
        dist (Probability.PMF.conditionalSnd J x) (Probability.PMF.conditionalSnd J y) := by
    simp_rw [G.connectionWeight_eq_sum, Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      enter [2, x]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by ring
  rw [hlhs]
  have hk_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) =>
    G.resampleCoord_edgeDist_le_of_punctured_dist J t
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk_pos.le)).trans_eq
    (by field_simp [hk_pos.ne'])

/-! ### Threshold-free fourth-root coordinate induction -/

/-- Holenstein-style fourth-root coordinate induction for `p (m + 1) ≤ p m * (1 - ε + ...)`. -/
theorem le_pow_of_fourthRoot_step {ε lam L : ℝ} {n : ℕ} {p : ℕ → ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤ p m * (1 - ε +
      3 * Real.sqrt (Real.sqrt (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m))) /
        Real.sqrt lam +
      Real.sqrt (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m) / 2)))
    {M : ℕ} (hMn : M ≤ n)
    (hcond : ∀ m : ℕ, 0 < m → m < M → (1 - ε / 2) ^ (m + 1) ≤ p m →
      ((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / (1 - ε / 2))) / ((n : ℝ) - m) ≤
        ε ^ 4 * lam ^ 2 / 4096) :
    p M ≤ (1 - ε / 2) ^ M := by
  set b : ℝ := 1 - ε / 2 with hb
  have hb_pos : 0 < b := by linarith
  induction M with
  | zero => simp [hp0]
  | succ m ih =>
    have hmn : m < n := by omega
    have IH := ih (by omega) fun k hk hkm => hcond k hk (by omega)
    by_cases hsmall : p m < b ^ (m + 1)
    · exact (hmono m).trans hsmall.le
    push Not at hsmall
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 := hstep 0 hmn
      simp only [hp0, Nat.cast_zero, zero_mul, div_one, Real.log_one, add_zero, zero_div,
        Real.sqrt_zero, mul_zero, one_mul] at h0
      simpa [b] using h0.trans (by linarith)
    have hnm : (0 : ℝ) < n - m := sub_pos.mpr (Nat.cast_lt.mpr hmn)
    have hpm_pos : 0 < p m := lt_of_lt_of_le (pow_pos hb_pos _) hsmall
    have hlog : Real.log (1 / p m) ≤ (m + 1 : ℝ) * Real.log (1 / b) := by
      have hinv : 1 / p m ≤ (1 / b) ^ (m + 1) := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (pow_pos hb_pos _) hsmall
      refine (Real.log_le_log (one_div_pos.mpr hpm_pos) hinv).trans_eq ?_
      rw [Real.log_pow]
      push_cast
      rfl
    let δ := ((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)
    have hδ_le : δ ≤ ε ^ 4 * lam ^ 2 / 4096 :=
      (div_le_div_of_nonneg_right (add_le_add_right hlog _) hnm.le).trans
        (hcond m hm (by omega) hsmall)
    have hrt4 : Real.sqrt (Real.sqrt δ) ≤ ε * Real.sqrt lam / 8 := by
      have h1 : Real.sqrt δ ≤ ε ^ 2 * lam / 64 := (Real.sqrt_le_sqrt hδ_le).trans_eq (by
        rw [show ε ^ 4 * lam ^ 2 / 4096 = (ε ^ 2 * lam / 64) ^ 2 by ring,
          Real.sqrt_sq (by positivity)])
      exact (Real.sqrt_le_sqrt h1).trans_eq (by
        rw [show ε ^ 2 * lam / 64 = (ε / 8) ^ 2 * lam by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        ring)
    have ht1 : 3 * Real.sqrt (Real.sqrt δ) / Real.sqrt lam ≤ 3 * ε / 8 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hlam0)]
      linarith [mul_le_mul_of_nonneg_left hrt4 (by norm_num : (0 : ℝ) ≤ 3)]
    have ht2 : Real.sqrt (δ / 2) ≤ ε / 8 := by
      have hle : δ / 2 ≤ (ε / 8) ^ 2 := by
        have hε2 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num : 2 ≤ 4)
        have hlam2 : lam ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ε]
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    calc p (m + 1) ≤ p m * (1 - ε + 3 * Real.sqrt (Real.sqrt δ) / Real.sqrt lam +
          Real.sqrt (δ / 2)) := hstep m hmn
      _ ≤ p m * b := mul_le_mul_of_nonneg_left (by linarith) (hnn m)
      _ ≤ b ^ m * b := mul_le_mul_of_nonneg_right IH hb_pos.le
      _ = b ^ (m + 1) := (pow_succ _ _).symm

/-- Threshold-free exponential bound from the fourth-root coordinate step recurrence: for all
`n : ℕ`, `p n ≤ exp (-(1 / 80000) * ε ^ 5 * lam ^ 2 * n / L)`. -/
theorem le_exp_of_fourthRoot_step {ε lam L : ℝ} {n : ℕ} {p : ℕ → ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hL : 1 ≤ L)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤ p m * (1 - ε +
      3 * Real.sqrt (Real.sqrt (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m))) /
        Real.sqrt lam +
      Real.sqrt (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m) / 2))) :
    p n ≤ Real.exp (-(1 / 80000 : ℝ) * ε ^ 5 * lam ^ 2 * (n : ℝ) / L) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp0]
  set t : ℝ := ε ^ 4 * lam ^ 2 * (n : ℝ) / (80000 * L) with ht
  have hexp_eq : -(1 / 80000 : ℝ) * ε ^ 5 * lam ^ 2 * (n : ℝ) / L = -(ε * t) := by
    rw [ht]
    ring
  rw [hexp_eq]
  by_cases ht1 : t ≤ 1
  · have hp1 : p 1 ≤ 1 - ε := by
      have h0 := hstep 0 hn
      simp only [hp0, Nat.cast_zero, zero_mul, div_one, Real.log_one, add_zero, zero_div,
        Real.sqrt_zero, mul_zero, one_mul] at h0
      linarith
    exact (antitone_nat_of_succ_le hmono hn).trans (hp1.trans
      ((by linarith [Real.add_one_le_exp (-ε)] : 1 - ε ≤ Real.exp (-ε)).trans
        (Real.exp_le_exp.mpr (by nlinarith))))
  push Not at ht1
  set b : ℝ := 1 - ε / 2 with hb
  have hb_pos : 0 < b := by linarith
  have hlogb : Real.log (1 / b) ≤ L := by
    have h1 : 1 / b ≤ 1 + ε := (div_le_iff₀ hb_pos).mpr (by nlinarith)
    exact ((Real.log_le_log (one_div_pos.mpr hb_pos)
      (h1.trans (by linarith [Real.add_one_le_exp ε]))).trans_eq (Real.log_exp ε)).trans
      (by linarith)
  set M : ℕ := ⌊3 * t⌋₊ with hM
  have hM_le : (M : ℝ) ≤ 3 * t := Nat.floor_le (by positivity)
  have hM_ge : 2 * t ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (3 * t)]
  have h3t_le : 3 * t ≤ (n : ℝ) / 2 := by
    have hnum : ε ^ 4 * lam ^ 2 ≤ 1 := by
      nlinarith [pow_le_one₀ hε0.le hε1 (n := 4), pow_le_one₀ hlam0.le hlam1 (n := 2),
        pow_nonneg hε0.le 4]
    have h3t_eq : 3 * t = 3 * (ε ^ 4 * lam ^ 2) * (n : ℝ) / (80000 * L) := by
      rw [ht]
      ring
    rw [h3t_eq, div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hMn : M ≤ n := by exact_mod_cast hM_le.trans (by linarith : 3 * t ≤ (n : ℝ))
  have hpM : p M ≤ b ^ M := le_pow_of_fourthRoot_step hε0 hε1 hlam0 hlam1 hp0 hnn hmono hstep hMn
    fun m hm hmM _ => by
      have hm_le : (m : ℝ) ≤ 3 * t := (Nat.cast_le.mpr hmM.le).trans hM_le
      have hnum : (m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b) ≤ 9 * t * L := by
        nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hm,
          mul_le_mul_of_nonneg_left hlogb (show (0 : ℝ) ≤ m + 1 by positivity)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc _ ≤ (9 * t * L) / ((n : ℝ) / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
        _ = 18 / 80000 * (ε ^ 4 * lam ^ 2) := by
            rw [ht]
            field_simp [hn_pos.ne', show L ≠ 0 by positivity]
            ring
        _ ≤ ε ^ 4 * lam ^ 2 / 4096 := by nlinarith [show 0 ≤ ε ^ 4 * lam ^ 2 by positivity]
  have hpow_exp : b ^ M ≤ Real.exp (-(ε * t)) := by
    refine (pow_le_pow_left₀ (b := Real.exp (-(ε / 2))) hb_pos.le
      (by linarith [Real.add_one_le_exp (-(ε / 2))]) M).trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact (antitone_nat_of_succ_le hmono hMn).trans (hpM.trans hpow_exp)

end Cslib.PCP.KPlayerGame
