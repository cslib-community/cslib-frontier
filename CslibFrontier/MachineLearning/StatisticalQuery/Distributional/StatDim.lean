/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.Probability.PMF.RealExpect
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional Statistical Dimension and `MVSTAT` Event Probabilities

Defines the $L^2(D)$-normalized discrimination norm $\kappa_2(\mathcal{D}, D)$, the distributional
statistical dimension $\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D), \kappa)$
[FeldmanPerkinsVempala2018, §7.1], the multivalued query event probability `mvstatProb`, and the
bad-set cardinality bounds used by both the `MVSTAT` and `1-MSTAT` lower bounds.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.pmfL2Norm`, `avgAbsDiff`, `discNorm`: $L^2(D)$-norm,
  average distinguishing bias, and discrimination norm $\kappa_2(\mathcal{D}, D) \in \mathbb{R}_{\ge
  0}^\infty$.
* `Cslib.MachineLearning.StatisticalQuery.HasStatDimAtLeast`, `statDim`: distributional statistical
  dimension in `ℕ∞`.
* `Cslib.MachineLearning.StatisticalQuery.mvstatProb`: subset-event probability
  $\Pr_{x \sim D}[h(x) \in Z]$ for an $L$-valued query $h : X \to \mathrm{Fin}\,L$.
* `Cslib.MachineLearning.StatisticalQuery.binBadSet`, `queryBadSet`: per-bin and per-query bad sets
  of distributions whose bin probabilities deviate by more than $\kappa \sqrt{p_\ell}$.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.discNorm_eq_top_iff`,
  `support_subset_of_discNorm_le_ofReal`: finiteness characterization of `discNorm`.
* `Cslib.MachineLearning.StatisticalQuery.le_statDim_of_hasStatDimAtLeast`,
  `hasStatDimAtLeast_of_le_statDim`: characterization of `statDim`.
* `Cslib.MachineLearning.StatisticalQuery.card_binBadSet_lt`, `card_queryBadSet_le`,
  `abs_mvstatProb_sub_le_of_notMem_bad`: bad-set size bounds under `HasStatDimAtLeast`.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Discrimination norm $\kappa_2$ and Statistical Dimension $\mathrm{SDN}$ -/

/-- $L^2(D)$-norm $\|h\|_D = \sqrt{\mathbb{E}_{x \sim D}[h(x)^2]}$. -/
@[expose] noncomputable def pmfL2Norm {X : Type*} [Fintype X] (D : PMF X) (h : X → ℝ) : ℝ :=
  PMF.l2Norm D h

/-- Nonnegativity of `pmfL2Norm`. -/
theorem pmfL2Norm_nonneg {X : Type*} [Fintype X] (D : PMF X) (h : X → ℝ) :
    0 ≤ pmfL2Norm D h :=
  PMF.l2Norm_nonneg D h

/-- The square of `pmfL2Norm` is the second moment under `D`. -/
theorem pmfL2Norm_sq {X : Type*} [Fintype X] (D : PMF X) (h : X → ℝ) :
    pmfL2Norm D h ^ 2 = PMF.expect D (fun x ↦ h x ^ 2) :=
  PMF.l2Norm_sq D h

/-- Characterization of unit $L^2(D)$ norm. -/
theorem pmfL2Norm_eq_one_iff {X : Type*} [Fintype X] (D : PMF X) (h : X → ℝ) :
    pmfL2Norm D h = 1 ↔ PMF.expect D (fun x ↦ h x ^ 2) = 1 :=
  PMF.l2Norm_eq_one_iff D h

/-- Expectation of a scaled indicator function under a finite distribution. -/
theorem pmfExpect_ite_const {X : Type*} [Fintype X] (D : PMF X) (p : X → Prop) [DecidablePred p]
    (c : ℝ) :
    PMF.expect D (fun x ↦ if p x then c else 0) =
      (∑ x : X, if p x then (D x).toReal else 0) * c :=
  PMF.expect_ite_const D p c

/-- Average distinguishing bias $\mathbb{E}_{D' \sim \mathcal{D}}[|\mathbb{E}_{D'}[h] -
\mathbb{E}_D[h]|]$ for a finite family $\mathcal{D}$ of distributions. -/
@[expose] noncomputable def avgAbsDiff {X : Type*} [Fintype X] (𝒟 : Finset (PMF X)) (D : PMF X)
    (h : X → ℝ) : ℝ :=
  (∑ D' ∈ 𝒟, |PMF.expect D' h - PMF.expect D h|) / (𝒟.card : ℝ)

/-- Nonnegativity of `avgAbsDiff`. -/
theorem avgAbsDiff_nonneg {X : Type*} [Fintype X] (𝒟 : Finset (PMF X)) (D : PMF X) (h : X → ℝ) :
    0 ≤ avgAbsDiff 𝒟 D h :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- Clearing the denominator in `c < avgAbsDiff 𝒟 D h` when `𝒟` is nonempty. -/
theorem lt_avgAbsDiff_iff {X : Type*} [Fintype X] {𝒟 : Finset (PMF X)} (h𝒟 : 𝒟.Nonempty)
    (D : PMF X) (h : X → ℝ) {c : ℝ} :
    c < avgAbsDiff 𝒟 D h ↔ c * (𝒟.card : ℝ) < ∑ D' ∈ 𝒟, |PMF.expect D' h - PMF.expect D h| :=
  lt_div_iff₀ (Nat.cast_pos.mpr h𝒟.card_pos)

/-- The discrimination norm $\kappa_2(\mathcal{D}, D) = \sup_{\|h\|_D = 1}
\mathbb{E}_{D' \sim \mathcal{D}}[|\mathbb{E}_{D'}[h] - \mathbb{E}_D[h]|]$, valued in `ℝ≥0∞` so
that any distribution in `𝒟` with positive mass outside `D.support` yields `⊤`. -/
noncomputable def discNorm {X : Type*} [Fintype X] (𝒟 : Finset (PMF X)) (D : PMF X) : ℝ≥0∞ :=
  ⨆ (h : X → ℝ) (_ : pmfL2Norm D h = 1), ENNReal.ofReal (avgAbsDiff 𝒟 D h)

/-- Cauchy–Schwarz bound for a single distribution `D'` whose support lies in `D.support`. -/
theorem abs_pmfExpect_sub_le_of_support {X : Type*} [Fintype X] {D D' : PMF X}
    (hsupp : D'.support ⊆ D.support) (h : X → ℝ) :
    |PMF.expect D' h - PMF.expect D h| ≤
      Real.sqrt
          (∑ x : X, if D x = 0 then 0 else ((D' x).toReal - (D x).toReal) ^ 2 / (D x).toReal) *
        pmfL2Norm D h := by
  rw [PMF.expect_sub_eq_inner_relDensity hsupp h, ← PMF.inner_relDensity_self_eq D D',
    PMF.inner_self_eq_expect_sq, ← PMF.l2Norm, pmfL2Norm, mul_comm]
  exact PMF.abs_inner_le_l2Norm D h (PMF.relDensity D D')

/-- Upper bound on `ENNReal.ofReal (avgAbsDiff 𝒟 D h)` by `discNorm 𝒟 D` for any
unit-$L^2(D)$ query function. -/
theorem ofReal_avgAbsDiff_le_discNorm {X : Type*} [Fintype X] (𝒟 : Finset (PMF X)) (D : PMF X)
    {h : X → ℝ} (hh : pmfL2Norm D h = 1) :
    ENNReal.ofReal (avgAbsDiff 𝒟 D h) ≤ discNorm 𝒟 D :=
  le_iSup₂ (f := fun (h : X → ℝ) (_ : pmfL2Norm D h = 1) ↦ ENNReal.ofReal (avgAbsDiff 𝒟 D h)) h hh

/-- Characterization of `discNorm 𝒟 D ≤ ENNReal.ofReal κ` for `0 ≤ κ`, without requiring an
external support-inclusion hypothesis. -/
theorem discNorm_le_ofReal_iff {X : Type*} [Fintype X] {𝒟 : Finset (PMF X)} {D : PMF X}
    {κ : ℝ} (hκ : 0 ≤ κ) :
    discNorm 𝒟 D ≤ ENNReal.ofReal κ ↔
      ∀ h : X → ℝ, pmfL2Norm D h = 1 → avgAbsDiff 𝒟 D h ≤ κ := by
  simp only [discNorm, iSup₂_le_iff, ENNReal.ofReal_le_ofReal_iff hκ]

private theorem discNorm_eq_top_of_not_support_subset {X : Type*} [Fintype X]
    {𝒟 : Finset (PMF X)} {D D' : PMF X} (hD' : D' ∈ 𝒟) (hnot : ¬ D'.support ⊆ D.support) :
    discNorm 𝒟 D = ⊤ := by
  classical
  obtain ⟨x₀, hx₀D', hx₀D⟩ := Set.not_subset.mp hnot
  have hDx₀ : D x₀ = 0 := (PMF.apply_eq_zero_iff D x₀).mpr hx₀D
  have hD'pos : 0 < (D' x₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff D' x₀).mp hx₀D') (D'.apply_ne_top x₀)
  have hcard : (0 : ℝ) < (𝒟.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨D', hD'⟩)
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let t : ℝ := 1 + (r : ℝ) * (𝒟.card : ℝ) / (D' x₀).toReal
  let h : X → ℝ := fun x ↦ if x = x₀ then t else 1
  have hED_eq (u : X → ℝ) (hu : ∀ x, x ≠ x₀ → u x = 1) : PMF.expect D u = 1 :=
    (Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x = x₀
      · simp [hx, hDx₀]
      · simp [hu x hx]).trans (PMF.expect_const D 1)
  have hh : pmfL2Norm D h = 1 :=
    (pmfL2Norm_eq_one_iff D h).mpr (hED_eq _ fun x hx ↦ by simp [h, hx])
  have hdiff : PMF.expect D' h - PMF.expect D h = (r : ℝ) * (𝒟.card : ℝ) := by
    rw [hED_eq h (fun x hx ↦ by simp [h, hx]), ← PMF.expect_const D' 1, ← PMF.expect_sub,
      PMF.expect, Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [h, hx]) (by simp)]
    simp only [h, ↓reduceIte, t, add_sub_cancel_left]
    exact mul_div_cancel₀ _ hD'pos.ne'
  have havg : (r : ℝ) ≤ avgAbsDiff 𝒟 D h := by
    rw [avgAbsDiff, le_div_iff₀ hcard, ← abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) * 𝒟.card),
      ← hdiff]
    exact Finset.single_le_sum (f := fun P ↦ |PMF.expect P h - PMF.expect D h|)
      (fun _ _ ↦ abs_nonneg _) hD'
  exact ENNReal.ofReal_coe_nnreal.symm.trans_le
    ((ENNReal.ofReal_le_ofReal havg).trans (ofReal_avgAbsDiff_le_discNorm 𝒟 D hh))

/-- `discNorm 𝒟 D = ⊤` if and only if some distribution in `𝒟` puts positive mass outside
`D.support`. -/
theorem discNorm_eq_top_iff {X : Type*} [Fintype X] {𝒟 : Finset (PMF X)} {D : PMF X} :
    discNorm 𝒟 D = ⊤ ↔ ∃ D' ∈ 𝒟, ¬ D'.support ⊆ D.support := by
  refine ⟨fun htop ↦ ?_, fun ⟨_, hD', hnot⟩ ↦ discNorm_eq_top_of_not_support_subset hD' hnot⟩
  by_contra hnone
  push Not at hnone
  let B : ℝ := (∑ D' ∈ 𝒟, Real.sqrt (∑ x : X,
    if D x = 0 then 0 else ((D' x).toReal - (D x).toReal) ^ 2 / (D x).toReal)) / (𝒟.card : ℝ)
  have hB0 : 0 ≤ B :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hle : discNorm 𝒟 D ≤ ENNReal.ofReal B := (discNorm_le_ofReal_iff hB0).mpr fun h hh ↦
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun D' hD' ↦ by
      simpa [hh] using abs_pmfExpect_sub_le_of_support (hnone D' hD') h) (Nat.cast_nonneg _)
  rw [htop] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- A finite upper bound `discNorm 𝒟₀ D ≤ ENNReal.ofReal κ` implies every `D' ∈ 𝒟₀` is supported
inside `D.support`. -/
theorem support_subset_of_discNorm_le_ofReal {X : Type*} [Fintype X]
    {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} (h : discNorm 𝒟₀ D ≤ ENNReal.ofReal κ) :
    ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support := fun D' hD' ↦ by
  by_contra hnot
  have htop := discNorm_eq_top_iff.mpr ⟨D', hD', hnot⟩
  rw [htop] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.mp h)

/-- Witness predicate for statistical dimension at least `d`: `0 ≤ κ`, `1 ≤ d`, and there exists a
nonempty finite subset $\mathcal{D}_0 \subseteq \mathcal{D}$ such that every nonempty
$\mathcal{D}' \subseteq \mathcal{D}_0$ with $|\mathcal{D}'| \ge |\mathcal{D}_0| / d$ satisfies
$\kappa_2(\mathcal{D}', D) \le \kappa$ (which in particular forces every $D' \in \mathcal{D}_0$
to satisfy $D'.\mathrm{support} \subseteq D.\mathrm{support}$). -/
@[expose] def HasStatDimAtLeast {X : Type*} [Fintype X] (𝒟 : Set (PMF X)) (D : PMF X) (κ : ℝ)
    (d : ℕ) : Prop :=
  0 ≤ κ ∧ 1 ≤ d ∧ ∃ 𝒟₀ : Finset (PMF X), (𝒟₀ : Set (PMF X)) ⊆ 𝒟 ∧ 𝒟₀.Nonempty ∧
    ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ ENNReal.ofReal κ

/-- Statistical dimension $\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D), \kappa) \in \mathbb{N}_\infty$
(in `ℕ∞`, so unbounded cases yield `⊤` rather than truncating to `0`). -/
noncomputable def statDim {X : Type*} [Fintype X] (𝒟 : Set (PMF X)) (D : PMF X) (κ : ℝ) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ n : ℕ, d = (n : ℕ∞) ∧ HasStatDimAtLeast 𝒟 D κ n}

/-- Any witness of `HasStatDimAtLeast 𝒟 D κ d` establishes `(d : ℕ∞) ≤ statDim 𝒟 D κ`. -/
theorem le_statDim_of_hasStatDimAtLeast {X : Type*} [Fintype X] {𝒟 : Set (PMF X)} {D : PMF X}
    {κ : ℝ} {d : ℕ} (h : HasStatDimAtLeast 𝒟 D κ d) :
    (d : ℕ∞) ≤ statDim 𝒟 D κ :=
  le_sSup ⟨d, rfl, h⟩

/-- Downward monotonicity of `HasStatDimAtLeast` in `d`. -/
theorem HasStatDimAtLeast.mono {X : Type*} [Fintype X] {𝒟 : Set (PMF X)} {D : PMF X}
    {κ : ℝ} {d₁ d₂ : ℕ} (h : HasStatDimAtLeast 𝒟 D κ d₂) (hd1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    HasStatDimAtLeast 𝒟 D κ d₁ :=
  let ⟨hκ, _, 𝒟₀, hsub, hne, hdisc⟩ := h
  ⟨hκ, hd1, 𝒟₀, hsub, hne, fun 𝒟' h𝒟' h𝒟'ne hcard ↦ hdisc 𝒟' h𝒟' h𝒟'ne <|
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by exact_mod_cast hle)).trans hcard⟩

/-- Extracting a concrete witness `HasStatDimAtLeast 𝒟 D κ d` from `(d : ℕ∞) ≤ statDim 𝒟 D κ`. -/
theorem hasStatDimAtLeast_of_le_statDim {X : Type*} [Fintype X] {𝒟 : Set (PMF X)} {D : PMF X}
    {κ : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : (d : ℕ∞) ≤ statDim 𝒟 D κ) :
    HasStatDimAtLeast 𝒟 D κ d := by
  by_contra hnot
  have hub : statDim 𝒟 D κ ≤ ((d - 1 : ℕ) : ℕ∞) := sSup_le fun _ ⟨n, hEq, hn⟩ ↦ hEq ▸
    Nat.cast_le.mpr (by by_contra hge; exact hnot (hn.mono hd (by omega)))
  have hnat : d ≤ d - 1 := Nat.cast_le.mp (h.trans hub)
  omega

/-! ### Multivalued query event probabilities -/

/-- Event probability $p_Z = \Pr_{x \sim D}[h(x) \in Z]$ for an $L$-valued query
$h : X \to \mathrm{Fin}\,L$ and subset $Z \subseteq \mathrm{Fin}\,L$. -/
@[expose] noncomputable def mvstatProb {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (Z : Finset (Fin L)) : ℝ :=
  ∑ x : X, if h x ∈ Z then (D x).toReal else 0

/-- Nonnegativity of `mvstatProb`. -/
theorem mvstatProb_nonneg {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (Z : Finset (Fin L)) : 0 ≤ mvstatProb L D h Z :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Upper bound `mvstatProb L D h Z ≤ 1`. -/
theorem mvstatProb_le_one {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (Z : Finset (Fin L)) : mvstatProb L D h Z ≤ 1 := by
  calc mvstatProb L D h Z
      ≤ ∑ x : X, (D x).toReal :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := Cslib.Probability.PMF.sum_toReal D

/-- Complement identity `mvstatProb L D h Zᶜ = 1 - mvstatProb L D h Z`. -/
theorem mvstatProb_compl {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (Z : Finset (Fin L)) : mvstatProb L D h Zᶜ = 1 - mvstatProb L D h Z := by
  have hsum : mvstatProb L D h Z + mvstatProb L D h Zᶜ = 1 := by
    rw [mvstatProb, mvstatProb, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun x _ ↦ by by_cases hx : h x ∈ Z <;> simp [hx]).trans
      (Cslib.Probability.PMF.sum_toReal D)
  linarith

/-- Additivity of `mvstatProb` over singletons in `Z`. -/
theorem mvstatProb_eq_sum_singleton {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (Z : Finset (Fin L)) :
    mvstatProb L D h Z = ∑ ℓ ∈ Z, mvstatProb L D h {ℓ} := by
  simp only [mvstatProb, Finset.mem_singleton]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite_eq]

/-- Singleton `mvstatProb` probabilities sum to `1`. -/
theorem sum_mvstatProb_singleton {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L) :
    ∑ ℓ : Fin L, mvstatProb L D h {ℓ} = 1 := by
  rw [← mvstatProb_eq_sum_singleton]
  simp only [mvstatProb, Finset.mem_univ, ↓reduceIte]
  exact Cslib.Probability.PMF.sum_toReal D

/-- Singleton `mvstatProb` equals the pushforward mass `(D.map h ℓ).toReal`. -/
theorem mvstatProb_singleton_eq_map {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (ℓ : Fin L) : mvstatProb L D h {ℓ} = (D.map h ℓ).toReal := by
  rw [mvstatProb, PMF.map_apply_toReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.mem_singleton, eq_comm]

/-- Support inclusion transfers zero `mvstatProb` from `D` to `D'`. -/
theorem mvstatProb_eq_zero_of_support {X : Type*} [Fintype X] {L : ℕ} {D D' : PMF X}
    (hsupp : D'.support ⊆ D.support) (h : X → Fin L) (Z : Finset (Fin L))
    (h0 : mvstatProb L D h Z = 0) : mvstatProb L D' h Z = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : h x ∈ Z
  · have hnonneg : ∀ y ∈ (Finset.univ : Finset X), 0 ≤ if h y ∈ Z then (D y).toReal else 0 :=
      fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hD0 : (D x).toReal = 0 := by
      simpa [hx] using (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 x (Finset.mem_univ x)
    have hDx : D x = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hD0).resolve_right (D.apply_ne_top x)
    simp [hx, PMF.apply_eq_zero_of_support_subset hsupp hDx]
  · simp [hx]

/-! ### Core bad-set lemmas for `HasStatDimAtLeast` -/

open Classical in
/-- For a single query `h : X → Fin L` and bin `ℓ`, the set of distributions in `𝒟₀` where
$|p'_\ell - p_\ell| > \kappa \sqrt{p_\ell}$. -/
noncomputable def binBadSet {X : Type*} [Fintype X] {L : ℕ} (𝒟₀ : Finset (PMF X))
    (D : PMF X) (κ : ℝ) (h : X → Fin L) (ℓ : Fin L) : Finset (PMF X) :=
  𝒟₀.filter fun D' ↦
    0 < mvstatProb L D h {ℓ} ∧
      κ * Real.sqrt (mvstatProb L D h {ℓ}) <
        |mvstatProb L D' h {ℓ} - mvstatProb L D h {ℓ}|

open Classical in
/-- Total bad set $B(h) = \bigcup_{\ell \in \mathrm{Fin}\,L} B_\ell(h)$ for query `h`. -/
noncomputable def queryBadSet {X : Type*} [Fintype X] {L : ℕ} (𝒟₀ : Finset (PMF X))
    (D : PMF X) (κ : ℝ) (h : X → Fin L) : Finset (PMF X) :=
  Finset.univ.biUnion fun ℓ : Fin L ↦ binBadSet 𝒟₀ D κ h ℓ

/-- Each per-bin bad set `binBadSet 𝒟₀ D κ h ℓ` has size strictly less than `|𝒟₀| / d`. -/
theorem card_binBadSet_lt {X : Type*} [Fintype X] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hd1 : 1 ≤ d) (h𝒟₀ne : 𝒟₀.Nonempty)
    (hsd : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ ENNReal.ofReal κ)
    (h : X → Fin L) (ℓ : Fin L) :
    ((binBadSet 𝒟₀ D κ h ℓ).card : ℝ) < (𝒟₀.card : ℝ) / (d : ℝ) := by
  classical
  set B := binBadSet 𝒟₀ D κ h ℓ
  by_contra hge; push Not at hge
  have hpos : (0 : ℝ) < (𝒟₀.card : ℝ) / (d : ℝ) :=
    div_pos (Nat.cast_pos.mpr h𝒟₀ne.card_pos) (Nat.cast_pos.mpr (by omega))
  have hBne : B.Nonempty := Finset.card_pos.mp <| by
    by_contra h0; have : B.card = 0 := by omega
    rw [this, Nat.cast_zero] at hge; linarith
  have hBsub : B ⊆ 𝒟₀ := fun _ hD' ↦ (Finset.mem_filter.mp hD').1
  have ⟨D₁, hD₁⟩ := hBne
  have hp_pos : 0 < mvstatProb L D h {ℓ} := (Finset.mem_filter.mp hD₁).2.1
  let g : X → ℝ := fun x ↦ if h x = ℓ then (Real.sqrt (mvstatProb L D h {ℓ}))⁻¹ else 0
  have hgnorm : pmfL2Norm D g = 1 := by
    rw [pmfL2Norm_eq_one_iff, show (fun x : X ↦ g x ^ 2) =
      fun x ↦ if h x = ℓ then (mvstatProb L D h {ℓ})⁻¹ else 0 from funext fun x ↦ by
        by_cases hx : h x = ℓ <;> simp [g, hx, inv_pow, Real.sq_sqrt hp_pos.le],
      PMF.expect_ite_const]
    simpa [mvstatProb] using mul_inv_cancel₀ hp_pos.ne'
  have havg_le : avgAbsDiff B D g ≤ κ :=
    (discNorm_le_ofReal_iff hκ).mp (hsd B hBsub hBne hge) g hgnorm
  have hexp (P : PMF X) :
      PMF.expect P g = mvstatProb L P h {ℓ} / Real.sqrt (mvstatProb L D h {ℓ}) := by
    rw [PMF.expect_ite_const, div_eq_mul_inv]; simp [mvstatProb]
  have hstrict : κ < avgAbsDiff B D g := by
    rw [lt_avgAbsDiff_iff hBne, ← mul_comm (B.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_lt_sum_of_nonempty hBne fun D' hD' ↦ ?_
    rw [hexp D', hexp D, ← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr hp_pos),
      lt_div_iff₀ (Real.sqrt_pos.mpr hp_pos)]
    exact (Finset.mem_filter.mp hD').2.2
  linarith

/-- The per-query bad set `queryBadSet 𝒟₀ D κ h` has size at most `L · |𝒟₀| / d`. -/
theorem card_queryBadSet_le {X : Type*} [Fintype X] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hd1 : 1 ≤ d) (h𝒟₀ne : 𝒟₀.Nonempty)
    (hsd : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ ENNReal.ofReal κ)
    (h : X → Fin L) :
    ((queryBadSet 𝒟₀ D κ h).card : ℝ) ≤ (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by
  classical
  calc ((queryBadSet 𝒟₀ D κ h).card : ℝ)
      ≤ ∑ ℓ : Fin L, ((binBadSet 𝒟₀ D κ h ℓ).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _ℓ : Fin L, (𝒟₀.card : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum fun ℓ _ ↦ (card_binBadSet_lt hκ hd1 h𝒟₀ne hsd h ℓ).le
    _ = (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Off the bad set `queryBadSet`, every bin satisfies
$|p'_\ell - p_\ell| \le \kappa \sqrt{p_\ell}$. -/
theorem abs_mvstatProb_sub_le_of_notMem_bad {X : Type*} [Fintype X] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D D' : PMF X} {κ : ℝ}
    (hD' : D' ∈ 𝒟₀) (hsupp : D'.support ⊆ D.support)
    (h : X → Fin L) (hnot : D' ∉ queryBadSet 𝒟₀ D κ h) (ℓ : Fin L) :
    |mvstatProb L D' h {ℓ} - mvstatProb L D h {ℓ}| ≤
      κ * Real.sqrt (mvstatProb L D h {ℓ}) := by
  classical
  have hnot_ℓ : D' ∉ binBadSet 𝒟₀ D κ h ℓ := fun hmem ↦
    hnot (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ _, hmem⟩)
  by_cases hp0 : mvstatProb L D h {ℓ} = 0
  · simp [hp0, mvstatProb_eq_zero_of_support hsupp h {ℓ} hp0]
  · have hp_pos : 0 < mvstatProb L D h {ℓ} :=
      lt_of_le_of_ne (mvstatProb_nonneg L D h {ℓ}) (Ne.symm hp0)
    by_contra hgt; push Not at hgt
    exact hnot_ℓ (Finset.mem_filter.mpr ⟨hD', hp_pos, hgt⟩)

end Cslib.MachineLearning.StatisticalQuery
