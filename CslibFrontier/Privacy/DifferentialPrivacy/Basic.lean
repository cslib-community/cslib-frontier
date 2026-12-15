/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.HockeyStick
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Differential privacy

A discrete mechanism is a map `M : D → PMF R` from datasets to output distributions. It is
`(ε, δ)`-differentially private with respect to an adjacency relation `Adj` on datasets when
`Pr[M x ∈ S] ≤ exp ε · Pr[M y ∈ S] + δ` for every pair of adjacent datasets `x`, `y` and every
event `S ⊆ R` (`Cslib.Privacy.DifferentiallyPrivate`, [DworkRoth2014, Definition 2.4]). Events are
arbitrary sets of outputs, measured by `PMF.toOuterMeasure`, so no measurable structure on `R` is
needed.

For general (including continuous) mechanisms `M : D → MeasureTheory.Measure R` on a measurable
space `R`, `Cslib.Privacy.MeasureDifferentiallyPrivate` states the same inequality over measurable
events `MeasurableSet S`. Discrete mechanisms embed into it via
`Cslib.Privacy.DifferentiallyPrivate.toMeasure`, and on a discrete measurable space the two
definitions coincide (`Cslib.Privacy.measureDifferentiallyPrivate_toMeasure_iff`).

**Scalar convention (`ε : ℝ` vs `δ : ℝ≥0∞`).** The multiplicative privacy loss `ε : ℝ` enters
through `ENNReal.ofReal (Real.exp ε)`, which is positive and finite for every `ε : ℝ` (and at
least `1` for `0 ≤ ε`). The additive slack `δ : ℝ≥0∞` matches `Measure` and `PMF.toOuterMeasure`
directly without finiteness side-conditions: `δ = 0` is pure privacy, `1 ≤ δ` is vacuous for
probability mechanisms (`of_one_le`), and for real-valued slack `0 ≤ δ` the `ENNReal.ofReal δ`
statement is equivalent to the real-valued inequality
`Pr[M x ∈ S] ≤ exp ε · Pr[M y ∈ S] + δ` (`DifferentiallyPrivate.iff_toReal_le`,
`MeasureDifferentiallyPrivate.iff_toReal_le`).

The adjacency relation is a parameter. Dwork and Roth compare databases at `ℓ₁` distance at most
one (adding or removing one record); Ghosh, Roughgarden and Sundararajan compare databases that
coincide in all but one row [GhoshRoughgardenSundararajan2012, §2.1], which is
`Cslib.Privacy.HammingAdjacent` in `CslibFrontier.Privacy.DifferentialPrivacy.Hamming`. Both are
instances. The definition quantifies over ordered pairs, so a symmetric guarantee needs a symmetric
`Adj`.

The pointwise characterization of pure privacy (`DifferentiallyPrivate.iff_apply_le`) is the
likelihood-ratio form used for mechanisms with a countable range
[GhoshRoughgardenSundararajan2012, §2.1]. It follows from the hockey-stick characterization
(`DifferentiallyPrivate.iff_hockeyStick_le`, via `Cslib.Probability.PMF.hockeyStick`): the optimal
`δ` for a fixed factor `exp ε` is the hockey-stick divergence of `M x` from `M y` at `exp ε`.

## Main definitions

* `Cslib.Privacy.DifferentiallyPrivate`: `(ε, δ)`-differential privacy for discrete mechanisms
  `D → PMF R` relative to `Adj`.
* `Cslib.Privacy.MeasureDifferentiallyPrivate`: `(ε, δ)`-differential privacy for measure-valued
  mechanisms `D → MeasureTheory.Measure R` relative to `Adj`.

## Main results

* `Cslib.Privacy.measureDifferentiallyPrivate_toMeasure_iff`,
  `Cslib.Privacy.DifferentiallyPrivate.toMeasure`: bridge between discrete `PMF` mechanisms and
  measure-valued mechanisms.
* `Cslib.Privacy.DifferentiallyPrivate.iff_toReal_le`,
  `Cslib.Privacy.MeasureDifferentiallyPrivate.iff_toReal_le`: equivalence with the real-valued
  `(ε, δ)` inequality for real slack `0 ≤ δ`.
* `Cslib.Privacy.DifferentiallyPrivate.iff_hockeyStick_le`: the hockey-stick characterization.
* `Cslib.Privacy.DifferentiallyPrivate.iff_apply_le`: pure privacy is a pointwise ratio bound.
* `Cslib.Privacy.DifferentiallyPrivate.bind`, `Cslib.Privacy.DifferentiallyPrivate.map`:
  post-processing by an arbitrary randomized or deterministic map [DworkRoth2014, Prop. 2.1].
* `Cslib.Privacy.DifferentiallyPrivate.trans`: privacy along a composite of two adjacency
  relations, the inductive step of group privacy.
* `Cslib.Privacy.DifferentiallyPrivate.dist_le`,
  `Cslib.Privacy.DifferentiallyPrivate.dist_le_of_pure`,
  `Cslib.Privacy.DifferentiallyPrivate.dist_le'`: group privacy for any `ℕ`-valued distance with
  zero-distance equality and one-step adjacency interpolation.

## References

* [DworkRoth2014]
* [GhoshRoughgardenSundararajan2012]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

universe u v w

variable {D : Type u} {R : Type v} {R' : Type w}

/-- A mechanism `M` is `(ε, δ)`-differentially private with respect to the adjacency relation
`Adj` when, for all adjacent datasets `x`, `y` and every event `S`,
`Pr[M x ∈ S] ≤ exp ε · Pr[M y ∈ S] + δ` [DworkRoth2014, Definition 2.4]. -/
@[expose] def DifferentiallyPrivate (Adj : D → D → Prop) (M : D → PMF R) (ε : ℝ) (δ : ℝ≥0∞) :
    Prop :=
  ∀ ⦃x y⦄, Adj x y → ∀ S : Set R,
    (M x).toOuterMeasure S ≤ ENNReal.ofReal (Real.exp ε) * (M y).toOuterMeasure S + δ

namespace DifferentiallyPrivate

variable {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}

/-- `(ε, δ)`-differential privacy bounds the hockey-stick divergence of adjacent output
distributions at factor `exp ε` by `δ`, and conversely. -/
theorem iff_hockeyStick_le :
    DifferentiallyPrivate Adj M ε δ ↔
      ∀ ⦃x y⦄, Adj x y →
        Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (M x) (M y) ≤ δ :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le ENNReal.ofReal_ne_top _ _ δ

/-- Pure `(ε, 0)`-differential privacy is the pointwise likelihood-ratio bound
`M x r ≤ exp ε · M y r` [GhoshRoughgardenSundararajan2012, §2.1]. -/
theorem iff_apply_le :
    DifferentiallyPrivate Adj M ε 0 ↔
      ∀ ⦃x y⦄, Adj x y → ∀ r, M x r ≤ ENNReal.ofReal (Real.exp ε) * M y r := by
  rw [iff_hockeyStick_le]
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [nonpos_iff_eq_zero, Probability.PMF.hockeyStick_eq_zero_iff]

/-- A pointwise likelihood-ratio bound gives pure differential privacy. -/
theorem of_apply_le (h : ∀ ⦃x y⦄, Adj x y → ∀ r, M x r ≤ ENNReal.ofReal (Real.exp ε) * M y r) :
    DifferentiallyPrivate Adj M ε 0 :=
  iff_apply_le.mpr h

/-- Differential privacy bounds expectations of `[0, 1]`-valued functions:
`E[g (M x)] ≤ exp ε · E[g (M y)] + δ` for adjacent `x`, `y`. -/
theorem tsum_mul_le (h : DifferentiallyPrivate Adj M ε δ) {x y : D} (hxy : Adj x y)
    {g : R → ℝ≥0∞} (hg : ∀ r, g r ≤ 1) :
    ∑' r, M x r * g r ≤ ENNReal.ofReal (Real.exp ε) * ∑' r, M y r * g r + δ :=
  (Probability.PMF.tsum_mul_le_mul_tsum_mul_add_hockeyStick _ _ _ hg).trans
    (by gcongr; exact iff_hockeyStick_le.mp h hxy)

/-- Differential privacy is monotone in both privacy parameters. -/
theorem mono {ε' : ℝ} {δ' : ℝ≥0∞} (h : DifferentiallyPrivate Adj M ε δ) (hε : ε ≤ ε')
    (hδ : δ ≤ δ') : DifferentiallyPrivate Adj M ε' δ' := fun _ _ hxy S =>
  (h hxy S).trans (by gcongr)

/-- Differential privacy is antitone in the adjacency relation. -/
theorem mono_adj {Adj' : D → D → Prop} (h : DifferentiallyPrivate Adj M ε δ)
    (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) : DifferentiallyPrivate Adj' M ε δ :=
  fun _ _ hxy => h (hAdj hxy)

/-- Any discrete mechanism is trivially `(ε, δ)`-differentially private when `1 ≤ δ`. -/
theorem of_one_le (hδ : 1 ≤ δ) : DifferentiallyPrivate Adj M ε δ := fun x _ _ S =>
  (Probability.PMF.toOuterMeasure_le_one (M x) S).trans (hδ.trans le_add_self)

/-- For real-valued additive slack `0 ≤ δ`, `(ε, ENNReal.ofReal δ)`-differential privacy is
equivalent to the real-valued event inequality
`Pr[M x ∈ S] ≤ exp ε · Pr[M y ∈ S] + δ`. -/
theorem iff_toReal_le {δ : ℝ} (hδ : 0 ≤ δ) :
    DifferentiallyPrivate Adj M ε (ENNReal.ofReal δ) ↔
      ∀ ⦃x y⦄, Adj x y → ∀ S : Set R,
        ((M x).toOuterMeasure S).toReal ≤
          Real.exp ε * ((M y).toOuterMeasure S).toReal + δ := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ =>
    forall_congr' fun S => ?_
  have hne_x : (M x).toOuterMeasure S ≠ ⊤ := Probability.PMF.toOuterMeasure_ne_top _ _
  have hne_y : (M y).toOuterMeasure S ≠ ⊤ := Probability.PMF.toOuterMeasure_ne_top _ _
  have hne_mul : ENNReal.ofReal (Real.exp ε) * (M y).toOuterMeasure S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_y
  have hne_rhs : ENNReal.ofReal (Real.exp ε) * (M y).toOuterMeasure S + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hne_mul, ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.toReal_le_toReal hne_x hne_rhs,
    ENNReal.toReal_add hne_mul ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le, ENNReal.toReal_ofReal hδ]

/-- Real-valued event inequality for `(ε, ENNReal.ofReal δ)`-differential privacy when `0 ≤ δ`. -/
theorem toReal_le {δ : ℝ} (h : DifferentiallyPrivate Adj M ε (ENNReal.ofReal δ)) (hδ : 0 ≤ δ)
    {x y : D} (hxy : Adj x y) (S : Set R) :
    ((M x).toOuterMeasure S).toReal ≤ Real.exp ε * ((M y).toOuterMeasure S).toReal + δ :=
  (iff_toReal_le hδ).1 h hxy S

/-- Post-processing: applying any randomized map `K` to the output of a differentially private
mechanism preserves its privacy parameters [DworkRoth2014, Proposition 2.1]. -/
theorem bind (h : DifferentiallyPrivate Adj M ε δ) (K : R → PMF R') :
    DifferentiallyPrivate Adj (fun x => (M x).bind K) ε δ :=
  iff_hockeyStick_le.mpr fun _ _ hxy =>
    (Probability.PMF.hockeyStick_bind_le _ _ _ K).trans (iff_hockeyStick_le.mp h hxy)

/-- Deterministic post-processing preserves differential privacy. -/
theorem map (h : DifferentiallyPrivate Adj M ε δ) (f : R → R') :
    DifferentiallyPrivate Adj (fun x => (M x).map f) ε δ :=
  iff_hockeyStick_le.mpr fun _ _ hxy =>
    (Probability.PMF.hockeyStick_map_le _ _ _ f).trans (iff_hockeyStick_le.mp h hxy)

/-- Precomposing a mechanism with a map that sends `Adj'`-adjacent datasets to `Adj`-adjacent
ones preserves differential privacy. -/
theorem comp {D' : Type*} {Adj' : D' → D' → Prop} (h : DifferentiallyPrivate Adj M ε δ)
    (f : D' → D) (hf : ∀ ⦃x y⦄, Adj' x y → Adj (f x) (f y)) :
    DifferentiallyPrivate Adj' (M ∘ f) ε δ := fun _ _ hxy => h (hf hxy)

/-- Privacy along the composite of two adjacency relations: if `M` is `(ε₁, δ₁)`-private for
`Adj₁` and `(ε₂, δ₂)`-private for `Adj₂`, it is `(ε₁ + ε₂, δ₁ + exp ε₁ · δ₂)`-private for
`Relation.Comp Adj₁ Adj₂`. -/
theorem trans {Adj₁ Adj₂ : D → D → Prop} {ε₁ ε₂ : ℝ} {δ₁ δ₂ : ℝ≥0∞}
    (h₁ : DifferentiallyPrivate Adj₁ M ε₁ δ₁) (h₂ : DifferentiallyPrivate Adj₂ M ε₂ δ₂) :
    DifferentiallyPrivate (Relation.Comp Adj₁ Adj₂) M (ε₁ + ε₂)
      (δ₁ + ENNReal.ofReal (Real.exp ε₁) * δ₂) := by
  rw [iff_hockeyStick_le]
  rintro x z ⟨y, hxy, hyz⟩
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (Probability.PMF.hockeyStick_mul_le _ _ (M x) (M y) (M z)).trans
    (add_le_add (iff_hockeyStick_le.mp h₁ hxy)
      (mul_le_mul_of_nonneg_left (iff_hockeyStick_le.mp h₂ hyz) zero_le))

/-- Group privacy for an `ℕ`-valued distance `dist` whose zero-distance pairs agree and whose
distance-`(k + 1)` pairs pass through an intermediate dataset at distance at most `k` and
`Adj`-adjacent to the target: an `(ε, δ)`-private mechanism for `Adj` is
`(k ε, ∑ i < k, exp (i ε) · δ)`-private for `dist x y ≤ k`. -/
theorem dist_le {dist : D → D → ℕ}
    (h0 : ∀ ⦃x y⦄, dist x y = 0 → x = y)
    (hstep : ∀ ⦃k : ℕ⦄ ⦃x y⦄, dist x y ≤ k + 1 → ∃ z, dist x z ≤ k ∧ Adj z y)
    (h : DifferentiallyPrivate Adj M ε δ) (k : ℕ) :
    DifferentiallyPrivate (fun x y => dist x y ≤ k) M (k * ε)
      (∑ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (i * ε)) * δ) := by
  induction k with
  | zero =>
    rintro x y hxy S
    obtain rfl := h0 (Nat.le_zero.mp hxy)
    simp
  | succ k ih =>
    convert ((ih.trans h).mono_adj fun _ _ hxy => hstep hxy) using 1
    · push_cast
      ring
    · rw [Finset.sum_range_succ]

/-- Group privacy for pure privacy with respect to an `ℕ`-valued distance `dist`. -/
theorem dist_le_of_pure {dist : D → D → ℕ}
    (h0 : ∀ ⦃x y⦄, dist x y = 0 → x = y)
    (hstep : ∀ ⦃k : ℕ⦄ ⦃x y⦄, dist x y ≤ k + 1 → ∃ z, dist x z ≤ k ∧ Adj z y)
    (h : DifferentiallyPrivate Adj M ε 0) (k : ℕ) :
    DifferentiallyPrivate (fun x y => dist x y ≤ k) M (k * ε) 0 := by
  simpa using h.dist_le h0 hstep k

/-- Group privacy with additive term `k exp ((k - 1) ε) δ` for an `ℕ`-valued distance `dist`, for
`0 ≤ ε`. -/
theorem dist_le' {dist : D → D → ℕ}
    (h0 : ∀ ⦃x y⦄, dist x y = 0 → x = y)
    (hstep : ∀ ⦃k : ℕ⦄ ⦃x y⦄, dist x y ≤ k + 1 → ∃ z, dist x z ≤ k ∧ Adj z y)
    (h : DifferentiallyPrivate Adj M ε δ) (hε : 0 ≤ ε) (k : ℕ) :
    DifferentiallyPrivate (fun x y => dist x y ≤ k) M (k * ε)
      (k * ENNReal.ofReal (Real.exp ((k - 1 : ℕ) * ε)) * δ) := by
  refine (h.dist_le h0 hstep k).mono le_rfl ?_
  calc ∑ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (i * ε)) * δ
      ≤ ∑ _i ∈ Finset.range k, ENNReal.ofReal (Real.exp ((k - 1 : ℕ) * ε)) * δ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ k - 1 := by
          have := Finset.mem_range.mp hi; omega
        gcongr
    _ = k * ENNReal.ofReal (Real.exp ((k - 1 : ℕ) * ε)) * δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end DifferentiallyPrivate

/-! ### Measure-valued mechanisms -/

/-- A measure-valued mechanism `M : D → MeasureTheory.Measure R` is `(ε, δ)`-differentially
private with respect to the adjacency relation `Adj` when, for all adjacent datasets `x`, `y` and
every measurable event `S`, `M x S ≤ exp ε · M y S + δ` [DworkRoth2014, Definition 2.4].

The multiplicative budget `ε : ℝ` enters via `ENNReal.ofReal (Real.exp ε)` and the additive slack
`δ : ℝ≥0∞` lives in `ℝ≥0∞` to match `Measure` values directly. -/
@[expose] def MeasureDifferentiallyPrivate [MeasurableSpace R]
    (Adj : D → D → Prop) (M : D → MeasureTheory.Measure R) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ ⦃x y⦄, Adj x y → ∀ S : Set R, MeasurableSet S →
    M x S ≤ ENNReal.ofReal (Real.exp ε) * M y S + δ

/-- Any `(ε, δ)`-differentially private discrete mechanism `M : D → PMF R` induces a measure-level
differentially private mechanism `fun x => (M x).toMeasure` for any measurable structure on `R`. -/
theorem DifferentiallyPrivate.toMeasure [MeasurableSpace R]
    {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (h : DifferentiallyPrivate Adj M ε δ) :
    MeasureDifferentiallyPrivate Adj (fun x => (M x).toMeasure) ε δ := by
  intro x y hxy S hS
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS]
  exact h hxy S

/-- On a discrete measurable space, `(ε, δ)`-differential privacy of `M : D → PMF R` coincides with
`MeasureDifferentiallyPrivate` for `fun x => (M x).toMeasure`. -/
theorem measureDifferentiallyPrivate_toMeasure_iff [MeasurableSpace R] [DiscreteMeasurableSpace R]
    {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞} :
    MeasureDifferentiallyPrivate Adj (fun x => (M x).toMeasure) ε δ ↔
      DifferentiallyPrivate Adj M ε δ := by
  simp only [MeasureDifferentiallyPrivate, DifferentiallyPrivate, MeasurableSet.of_discrete,
    forall_const, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]

namespace MeasureDifferentiallyPrivate

variable [MeasurableSpace R] {Adj : D → D → Prop} {M : D → MeasureTheory.Measure R}
  {ε : ℝ} {δ : ℝ≥0∞}

/-- Measure-level differential privacy is monotone in both privacy parameters. -/
theorem mono {ε' : ℝ} {δ' : ℝ≥0∞} (h : MeasureDifferentiallyPrivate Adj M ε δ) (hε : ε ≤ ε')
    (hδ : δ ≤ δ') : MeasureDifferentiallyPrivate Adj M ε' δ' := fun _ _ hxy S hS =>
  (h hxy S hS).trans (by gcongr)

/-- Measure-level differential privacy is antitone in the adjacency relation. -/
theorem mono_adj {Adj' : D → D → Prop} (h : MeasureDifferentiallyPrivate Adj M ε δ)
    (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) : MeasureDifferentiallyPrivate Adj' M ε δ :=
  fun _ _ hxy => h (hAdj hxy)

/-- Any family of probability measures is trivially `(ε, δ)`-differentially private when `1 ≤ δ`. -/
theorem of_one_le [∀ x, MeasureTheory.IsProbabilityMeasure (M x)] (hδ : 1 ≤ δ) :
    MeasureDifferentiallyPrivate Adj M ε δ := fun x _ _ S _ =>
  (MeasureTheory.prob_le_one (μ := M x) (s := S)).trans (hδ.trans le_add_self)

/-- For finite-measure mechanisms and real-valued additive slack `0 ≤ δ`,
`(ε, ENNReal.ofReal δ)`-differential privacy is equivalent to the real-valued inequality
`(M x S).toReal ≤ exp ε · (M y S).toReal + δ` on measurable sets `S`. -/
theorem iff_toReal_le [∀ x, MeasureTheory.IsFiniteMeasure (M x)] {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasureDifferentiallyPrivate Adj M ε (ENNReal.ofReal δ) ↔
      ∀ ⦃x y⦄, Adj x y → ∀ S : Set R, MeasurableSet S →
        (M x S).toReal ≤ Real.exp ε * (M y S).toReal + δ := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ =>
    forall_congr' fun S => forall_congr' fun _ => ?_
  have hne_x : M x S ≠ ⊤ := MeasureTheory.measure_ne_top (M x) S
  have hne_y : M y S ≠ ⊤ := MeasureTheory.measure_ne_top (M y) S
  have hne_mul : ENNReal.ofReal (Real.exp ε) * M y S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_y
  have hne_rhs : ENNReal.ofReal (Real.exp ε) * M y S + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hne_mul, ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.toReal_le_toReal hne_x hne_rhs,
    ENNReal.toReal_add hne_mul ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le, ENNReal.toReal_ofReal hδ]

/-- Measurable deterministic post-processing preserves measure-level differential privacy
[DworkRoth2014, Proposition 2.1]. -/
theorem map [MeasurableSpace R'] (h : MeasureDifferentiallyPrivate Adj M ε δ)
    {f : R → R'} (hf : Measurable f) :
    MeasureDifferentiallyPrivate Adj (fun x => (M x).map f) ε δ := by
  intro x y hxy S hS
  rw [MeasureTheory.Measure.map_apply hf hS, MeasureTheory.Measure.map_apply hf hS]
  exact h hxy (f ⁻¹' S) (hf hS)

/-- Precomposing a measure-valued mechanism with an adjacency-preserving map preserves differential
privacy. -/
theorem comp {D' : Type*} {Adj' : D' → D' → Prop} (h : MeasureDifferentiallyPrivate Adj M ε δ)
    (f : D' → D) (hf : ∀ ⦃x y⦄, Adj' x y → Adj (f x) (f y)) :
    MeasureDifferentiallyPrivate Adj' (M ∘ f) ε δ := fun _ _ hxy => h (hf hxy)

/-- Privacy along the composite of two adjacency relations for measure-valued mechanisms. -/
theorem trans {Adj₁ Adj₂ : D → D → Prop} {ε₁ ε₂ : ℝ} {δ₁ δ₂ : ℝ≥0∞}
    (h₁ : MeasureDifferentiallyPrivate Adj₁ M ε₁ δ₁)
    (h₂ : MeasureDifferentiallyPrivate Adj₂ M ε₂ δ₂) :
    MeasureDifferentiallyPrivate (Relation.Comp Adj₁ Adj₂) M (ε₁ + ε₂)
      (δ₁ + ENNReal.ofReal (Real.exp ε₁) * δ₂) := by
  rintro x z ⟨y, hxy, hyz⟩ S hS
  calc M x S ≤ ENNReal.ofReal (Real.exp ε₁) * M y S + δ₁ := h₁ hxy S hS
    _ ≤ ENNReal.ofReal (Real.exp ε₁) * (ENNReal.ofReal (Real.exp ε₂) * M z S + δ₂) + δ₁ := by
        gcongr; exact h₂ hyz S hS
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * M z S +
          (δ₁ + ENNReal.ofReal (Real.exp ε₁) * δ₂) := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        ac_rfl

/-- Group privacy for measure-valued mechanisms with respect to an `ℕ`-valued distance `dist`. -/
theorem dist_le {dist : D → D → ℕ}
    (h0 : ∀ ⦃x y⦄, dist x y = 0 → x = y)
    (hstep : ∀ ⦃k : ℕ⦄ ⦃x y⦄, dist x y ≤ k + 1 → ∃ z, dist x z ≤ k ∧ Adj z y)
    (h : MeasureDifferentiallyPrivate Adj M ε δ) (k : ℕ) :
    MeasureDifferentiallyPrivate (fun x y => dist x y ≤ k) M (k * ε)
      (∑ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (i * ε)) * δ) := by
  induction k with
  | zero =>
    rintro x y hxy S _
    obtain rfl := h0 (Nat.le_zero.mp hxy)
    simp
  | succ k ih =>
    convert ((ih.trans h).mono_adj fun _ _ hxy => hstep hxy) using 1
    · push_cast
      ring
    · rw [Finset.sum_range_succ]

/-- Group privacy for pure measure-level differential privacy. -/
theorem dist_le_of_pure {dist : D → D → ℕ}
    (h0 : ∀ ⦃x y⦄, dist x y = 0 → x = y)
    (hstep : ∀ ⦃k : ℕ⦄ ⦃x y⦄, dist x y ≤ k + 1 → ∃ z, dist x z ≤ k ∧ Adj z y)
    (h : MeasureDifferentiallyPrivate Adj M ε 0) (k : ℕ) :
    MeasureDifferentiallyPrivate (fun x y => dist x y ≤ k) M (k * ε) 0 := by
  simpa using h.dist_le h0 hstep k

end MeasureDifferentiallyPrivate

end Cslib.Privacy
