/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Matching
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Switched.Disintegration
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-threshold maximality of the Gaussian matched-pair cost

For any four unit vectors `u : Fin 4 → E` in a finite-dimensional real inner product space `E`,
the expected two-vertex threshold cost of `(⟪u 0, x⟫, ⟪u 1, x⟫, ⟪u 2, x⟫, ⟪u 3, x⟫)` under
`x ~ stdGaussian E` is maximized at threshold `t = 0` (`pairCost_le_zero`).

The proof avoids derivatives and singular covariance limits:

1. **Submodularity and complement symmetry (`maskCost_submodular`, `maskCost_compl`).** Viewing
   `twoVertexCost` as a function `maskCost : Finset (Fin 4) → ℕ` of the below-threshold coordinate
   set `{k | ⟪u k, x⟫ < t}`, complementation preserves `maskCost` and enlarging the background set
   `T ⊆ Fin 4 \ B` can only decrease every block jump `maskCost (T ∪ B) - maskCost T`.
2. **Reflection `t ↦ -t`.** Negating `x ↦ -x` sends `{k | ⟪u k, -x⟫ < -t}` to
   `Finset.univ \ {k | ⟪u k, x⟫ < t}` outside the null hyperplane union `⋃ k, {x | ⟪u k, x⟫ = t}`,
   so `pairCost u (-t) = pairCost u t`.
3. **Finite step-jump telescoping and reflection in a line (`pairCost_le_zero_of_nonneg`).** For
   `t ≥ 0`, grouping equal vectors into equivalence blocks `B i = {k | u k = u i}` telescopes
   `maskCost {k | ⟪u k, x⟫ < t} - maskCost {k | ⟪u k, x⟫ < 0}` almost surely over block
   representatives `i` with `0 < ⟪u i, x⟫ < t`. Reflection in the line spanned by `u i` preserves
   Gaussian measure and the coordinate `z = ⟪u i, x⟫`. For a vector outside the block, its scores
   at the two reflected samples sum to `2 z ⟪u j, u i⟫ < 2 z`. Thus at least one score lies
   below the block. Submodularity and complement symmetry make the two block jumps sum to at
   most zero.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.anyStradSet`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.bothStradSet`: threshold straddling events in `E`
  for a `4`-tuple of vectors `u : Fin 4 → E`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.pairCost`: expected two-vertex matched-pair cost at
  threshold `t` under `stdGaussian E`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.pairCost_le_zero`: `pairCost u t ≤ pairCost u 0`
  whenever `∀ i, ‖u i‖ = 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.Circuits.Frontier.Gaussian.PairBound

/-! ### Boolean submodularity and complement symmetry on `Finset (Fin 4)` -/

/-- Set-indexed two-vertex cut cost on subsets of `Fin 4`, pairing `{0, 1}` and `{2, 3}`. -/
private def maskCost (S : Finset (Fin 4)) : ℕ :=
  twoVertexCost (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S))

private theorem maskCost_compl (S : Finset (Fin 4)) :
    maskCost (Finset.univ \ S) = maskCost S := by
  have h : ∀ b0 b1 b2 b3 : Bool,
      twoVertexCost (!b0) (!b1) (!b2) (!b3) = twoVertexCost b0 b1 b2 b3 := by decide
  simpa [maskCost, Finset.mem_sdiff, Finset.mem_univ, true_and] using
    h (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S))

private def codeAt (c0 c1 c2 c3 : Fin 4) : Fin 4 → Fin 4
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3

/-- Encoding of `(B, T₁, T₂)` with `T₁ ⊆ T₂` and `Disjoint T₂ B` as `Fin 4 → Fin 4` (`0`: in `B`,
`1`: in `T₁`, `2`: in `T₂ \ T₁`, `3`: outside) for fast kernel `decide`. -/
private def codeCheck (c0 c1 c2 c3 : Fin 4) : Bool :=
  let c := codeAt c0 c1 c2 c3
  let t1 (k : Fin 4) : Bool := c k == 1
  let t2 (k : Fin 4) : Bool := (c k == 1) || (c k == 2)
  let t1B (k : Fin 4) : Bool := (c k == 1) || (c k == 0)
  let t2B (k : Fin 4) : Bool := (c k == 1) || (c k == 2) || (c k == 0)
  decide ((twoVertexCost (t2B 0) (t2B 1) (t2B 2) (t2B 3) : ℤ) -
      twoVertexCost (t2 0) (t2 1) (t2 2) (t2 3) ≤
    (twoVertexCost (t1B 0) (t1B 1) (t1B 2) (t1B 3) : ℤ) -
      twoVertexCost (t1 0) (t1 1) (t1 2) (t1 3))

private theorem codeCheck_all : ∀ c0 c1 c2 c3 : Fin 4, codeCheck c0 c1 c2 c3 = true := by
  decide

private theorem maskCost_submodular {B T₁ T₂ : Finset (Fin 4)} (hsub : T₁ ⊆ T₂)
    (hdisj : Disjoint T₂ B) :
    (maskCost (T₂ ∪ B) : ℝ) - maskCost T₂ ≤ (maskCost (T₁ ∪ B) : ℝ) - maskCost T₁ := by
  let c (k : Fin 4) : Fin 4 :=
    if k ∈ B then 0 else if k ∈ T₁ then 1 else if k ∈ T₂ then 2 else 3
  have hc := of_decide_eq_true (codeCheck_all (c 0) (c 1) (c 2) (c 3))
  have hc_eq (k : Fin 4) : codeAt (c 0) (c 1) (c 2) (c 3) k = c k := by
    fin_cases k <;> rfl
  have ht1 (k : Fin 4) : (codeAt (c 0) (c 1) (c 2) (c 3) k == 1) = decide (k ∈ T₁) := by
    rw [hc_eq]
    have hkB : k ∈ T₁ → k ∉ B := fun hk => Finset.disjoint_left.mp hdisj (hsub hk)
    dsimp [c]
    by_cases hB : k ∈ B <;> by_cases h1 : k ∈ T₁ <;> by_cases h2 : k ∈ T₂
    · exact (hkB h1 hB).elim
    · exact (hkB h1 hB).elim
    · simp [hB, h1]
    · simp [hB, h1]
    · simp [hB, h1]
    · simp [hB, h1]
    · simp [hB, h1, h2]
    · simp [hB, h1, h2]
  have ht2 (k : Fin 4) :
      ((codeAt (c 0) (c 1) (c 2) (c 3) k == 1) || (codeAt (c 0) (c 1) (c 2) (c 3) k == 2)) =
        decide (k ∈ T₂) := by
    rw [hc_eq]
    have hkB : k ∈ T₂ → k ∉ B := fun hk => Finset.disjoint_left.mp hdisj hk
    have hk12 : k ∈ T₁ → k ∈ T₂ := fun hk => hsub hk
    dsimp [c]
    by_cases hB : k ∈ B <;> by_cases h1 : k ∈ T₁ <;> by_cases h2 : k ∈ T₂
    · exact (hkB h2 hB).elim
    · exact (h2 (hk12 h1)).elim
    · exact (hkB h2 hB).elim
    · simp [hB, h2]
    · simp [hB, h1, h2]
    · exact (h2 (hk12 h1)).elim
    · simp [hB, h1, h2]
    · simp [hB, h1, h2]
  have ht1B (k : Fin 4) :
      ((codeAt (c 0) (c 1) (c 2) (c 3) k == 1) || (codeAt (c 0) (c 1) (c 2) (c 3) k == 0)) =
        decide (k ∈ T₁ ∪ B) := by
    rw [hc_eq]
    dsimp [c]
    by_cases hB : k ∈ B <;> by_cases h1 : k ∈ T₁ <;> by_cases h2 : k ∈ T₂ <;>
      simp [Finset.mem_union, hB, h1, h2]
  have ht2B (k : Fin 4) :
      ((codeAt (c 0) (c 1) (c 2) (c 3) k == 1) || (codeAt (c 0) (c 1) (c 2) (c 3) k == 2) ||
        (codeAt (c 0) (c 1) (c 2) (c 3) k == 0)) = decide (k ∈ T₂ ∪ B) := by
    rw [hc_eq]
    have hk12 : k ∈ T₁ → k ∈ T₂ := fun hk => hsub hk
    dsimp [c]
    by_cases hB : k ∈ B <;> by_cases h1 : k ∈ T₁ <;> by_cases h2 : k ∈ T₂
    · simp [Finset.mem_union, hB]
    · simp [Finset.mem_union, hB]
    · simp [Finset.mem_union, hB]
    · simp [Finset.mem_union, hB]
    · simp [Finset.mem_union, hB, h1, h2]
    · exact (h2 (hk12 h1)).elim
    · simp [Finset.mem_union, hB, h1, h2]
    · simp [Finset.mem_union, hB, h1, h2]
  dsimp [codeCheck] at hc
  rw [ht2B 0, ht2B 1, ht2B 2, ht2B 3, ht2 0, ht2 1, ht2 2, ht2 3,
    ht1B 0, ht1B 1, ht1B 2, ht1B 3, ht1 0, ht1 1, ht1 2, ht1 3] at hc
  have hcast : ((maskCost (T₂ ∪ B) : ℤ) - maskCost T₂ : ℝ) ≤
      ((maskCost (T₁ ∪ B) : ℤ) - maskCost T₁ : ℝ) := by exact_mod_cast hc
  simpa using hcast

/-! ### Equivalence blocks of `u : Fin 4 → α` -/

private noncomputable def eqBlock {α : Type*} (u : Fin 4 → α) (i : Fin 4) : Finset (Fin 4) :=
  letI := Classical.propDecidable
  Finset.univ.filter fun k => u k = u i

private noncomputable def eqReps {α : Type*} (u : Fin 4 → α) : Finset (Fin 4) :=
  letI := Classical.propDecidable
  Finset.univ.filter fun i => ∀ k : Fin 4, u k = u i → i ≤ k

private theorem mem_eqReps_min {α : Type*} (u : Fin 4 → α) (k : Fin 4) :
    ∃ i ∈ eqReps u, u k = u i := by
  classical
  have hne : (eqBlock u k).Nonempty := ⟨k, by simp [eqBlock]⟩
  have hmin : u ((eqBlock u k).min' hne) = u k := by
    simpa [eqBlock] using (eqBlock u k).min'_mem hne
  refine ⟨(eqBlock u k).min' hne, ?_, hmin.symm⟩
  simp only [eqReps, Finset.mem_filter, Finset.mem_univ, true_and]
  intro j hj
  exact (eqBlock u k).min'_le j (by simp [eqBlock, hj.trans hmin])

private theorem eq_of_mem_eqReps {α : Type*} {u : Fin 4 → α} {i j : Fin 4}
    (hi : i ∈ eqReps u) (hj : j ∈ eqReps u) (h : u i = u j) : i = j := by
  simp only [eqReps, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact le_antisymm (hi j h.symm) (hj i h)

/-! ### Connection between `maskCost` and straddling indicators -/

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Event in `E` that `(⟪u 0, x⟫, ..., ⟪u 3, x⟫)` straddles threshold `t`. -/
@[expose] def anyStradSet (u : Fin 4 → E) (t : ℝ) : Set E :=
  {x | StraddlesOn (fun i : Fin 4 => ⟪u i, x⟫) t univ}

/-- Event in `E` that both `{0, 1}` and `{2, 3}` straddle threshold `t`. -/
@[expose] def bothStradSet (u : Fin 4 → E) (t : ℝ) : Set E :=
  {x | StraddlesOn (fun i : Fin 4 => ⟪u i, x⟫) t {0, 1} ∧
       StraddlesOn (fun i : Fin 4 => ⟪u i, x⟫) t {2, 3}}

/-- Expected matched-pair two-vertex cost of `u : Fin 4 → E` at threshold `t` under
`stdGaussian E`. -/
@[expose] noncomputable def pairCost (u : Fin 4 → E) (t : ℝ) : ℝ :=
  (stdGaussian E).real (anyStradSet u t) + (stdGaussian E).real (bothStradSet u t)

omit [FiniteDimensional ℝ E] in
private theorem measurableSet_straddlesOn_inner (u : Fin 4 → E) (t : ℝ) (S : Set (Fin 4)) :
    MeasurableSet {x : E | StraddlesOn (fun i => ⟪u i, x⟫) t S} := by
  have heq : {x : E | StraddlesOn (fun i => ⟪u i, x⟫) t S} =
      (⋃ i ∈ S, {x | ⟪u i, x⟫ < t}) ∩ (⋃ i ∈ S, {x | t ≤ ⟪u i, x⟫}) := by
    ext x; simp [StraddlesOn]
  rw [heq]
  exact ((toFinite S).measurableSet_biUnion fun i _ =>
      measurableSet_lt (by fun_prop) measurable_const).inter
    ((toFinite S).measurableSet_biUnion fun i _ =>
      measurableSet_le measurable_const (by fun_prop))

omit [FiniteDimensional ℝ E] in
theorem measurableSet_anyStradSet (u : Fin 4 → E) (t : ℝ) : MeasurableSet (anyStradSet u t) :=
  measurableSet_straddlesOn_inner u t univ

omit [FiniteDimensional ℝ E] in
theorem measurableSet_bothStradSet (u : Fin 4 → E) (t : ℝ) : MeasurableSet (bothStradSet u t) :=
  (measurableSet_straddlesOn_inner u t {0, 1}).inter (measurableSet_straddlesOn_inner u t {2, 3})

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem indicator_sum_eq_maskCost (u : Fin 4 → E) (t : ℝ) (x : E) :
    (anyStradSet u t).indicator (1 : E → ℝ) x + (bothStradSet u t).indicator (1 : E → ℝ) x =
      (maskCost (Finset.univ.filter fun k : Fin 4 => ⟪u k, x⟫ < t) : ℝ) := by
  classical
  let S := Finset.univ.filter fun k : Fin 4 => ⟪u k, x⟫ < t
  have hmem (k : Fin 4) : (k ∈ S) ↔ ⟪u k, x⟫ < t := by simp [S]
  have hany : (x ∈ anyStradSet u t) ↔
      ((decide (0 ∈ S) && decide (1 ∈ S) && decide (2 ∈ S) && decide (3 ∈ S)) = false ∧
       (decide (0 ∈ S) || decide (1 ∈ S) || decide (2 ∈ S) || decide (3 ∈ S)) = true) := by
    simp only [anyStradSet, mem_ofPred_eq, StraddlesOn, mem_univ, true_and, not_lt.symm, ← hmem]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · rintro ⟨h1, h2⟩
      by_cases b0 : 0 ∈ S <;> by_cases b1 : 1 ∈ S <;> by_cases b2 : 2 ∈ S <;> by_cases b3 : 3 ∈ S
      · simp [b0, b1, b2, b3] at h1
      · exact ⟨⟨0, b0⟩, ⟨3, b3⟩⟩
      · exact ⟨⟨0, b0⟩, ⟨2, b2⟩⟩
      · exact ⟨⟨0, b0⟩, ⟨2, b2⟩⟩
      · exact ⟨⟨0, b0⟩, ⟨1, b1⟩⟩
      · exact ⟨⟨0, b0⟩, ⟨1, b1⟩⟩
      · exact ⟨⟨0, b0⟩, ⟨1, b1⟩⟩
      · exact ⟨⟨0, b0⟩, ⟨1, b1⟩⟩
      · exact ⟨⟨1, b1⟩, ⟨0, b0⟩⟩
      · exact ⟨⟨1, b1⟩, ⟨0, b0⟩⟩
      · exact ⟨⟨1, b1⟩, ⟨0, b0⟩⟩
      · exact ⟨⟨1, b1⟩, ⟨0, b0⟩⟩
      · exact ⟨⟨2, b2⟩, ⟨0, b0⟩⟩
      · exact ⟨⟨2, b2⟩, ⟨0, b0⟩⟩
      · exact ⟨⟨3, b3⟩, ⟨0, b0⟩⟩
      · simp [b0, b1, b2, b3] at h2
  have hboth : (x ∈ bothStradSet u t) ↔
      (decide (0 ∈ S) != decide (1 ∈ S)) = true ∧ (decide (2 ∈ S) != decide (3 ∈ S)) = true := by
    simp only [bothStradSet, mem_ofPred_eq, StraddlesOn, mem_insert_iff, mem_singleton_iff,
      not_lt.symm, ← hmem]
    constructor
    · rintro ⟨⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩, ⟨⟨k, hk1, hk2⟩, ⟨l, hl1, hl2⟩⟩⟩
      rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl <;>
        rcases hk1 with rfl | rfl <;> rcases hl1 with rfl | rfl <;> simp_all
    · rintro ⟨h01, h23⟩
      refine ⟨?_, ?_⟩
      · by_cases b0 : 0 ∈ S <;> by_cases b1 : 1 ∈ S <;> simp [b0, b1] at h01
        · exact ⟨⟨0, Or.inl rfl, b0⟩, ⟨1, Or.inr rfl, b1⟩⟩
        · exact ⟨⟨1, Or.inr rfl, b1⟩, ⟨0, Or.inl rfl, b0⟩⟩
      · by_cases b2 : 2 ∈ S <;> by_cases b3 : 3 ∈ S <;> simp [b2, b3] at h23
        · exact ⟨⟨2, Or.inl rfl, b2⟩, ⟨3, Or.inr rfl, b3⟩⟩
        · exact ⟨⟨3, Or.inr rfl, b3⟩, ⟨2, Or.inl rfl, b2⟩⟩
  have hbool : ∀ b0 b1 b2 b3 : Bool,
      (if (b0 && b1 && b2 && b3) = false ∧ (b0 || b1 || b2 || b3) = true then (1 : ℕ) else 0) +
      (if (b0 != b1) = true ∧ (b2 != b3) = true then 1 else 0) =
      twoVertexCost b0 b1 b2 b3 := by decide
  have hinst :
      ((if x ∈ anyStradSet u t then (1 : ℕ) else 0) +
        if x ∈ bothStradSet u t then 1 else 0) = maskCost S := by
    simpa only [hany, hboth, maskCost] using
      hbool (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S))
  have hcast : ((if x ∈ anyStradSet u t then (1 : ℝ) else 0) +
      if x ∈ bothStradSet u t then (1 : ℝ) else 0) = (maskCost S : ℝ) := by
    exact_mod_cast hinst
  simpa only [indicator_apply, Pi.one_apply, S] using hcast

private theorem pairCost_eq_integral_maskCost (u : Fin 4 → E) (t : ℝ) :
    pairCost u t = ∫ x, (maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < t) : ℝ)
      ∂stdGaussian E := by
  have hA := measurableSet_anyStradSet u t
  have hB := measurableSet_bothStradSet u t
  have hintA : Integrable ((anyStradSet u t).indicator (1 : E → ℝ)) (stdGaussian E) :=
    (integrable_const (1 : ℝ)).indicator hA
  have hintB : Integrable ((bothStradSet u t).indicator (1 : E → ℝ)) (stdGaussian E) :=
    (integrable_const (1 : ℝ)).indicator hB
  rw [pairCost, ← integral_indicator_one hA, ← integral_indicator_one hB,
    ← integral_add hintA hintB]
  exact integral_congr_ae (ae_of_all _ (indicator_sum_eq_maskCost u t))

private theorem integrable_maskCost (u : Fin 4 → E) (t : ℝ) :
    Integrable (fun x => (maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < t) : ℝ))
      (stdGaussian E) := by
  have hA := measurableSet_anyStradSet u t
  have hB := measurableSet_bothStradSet u t
  exact (((integrable_const (1 : ℝ)).indicator hA).add
    ((integrable_const (1 : ℝ)).indicator hB)).congr
    (ae_of_all _ (indicator_sum_eq_maskCost u t))

/-- Integral representation of `pairCost` via `twoVertexCost`. -/
theorem pairCost_eq_integral_twoVertexCost (u : Fin 4 → E) (t : ℝ) :
    pairCost u t = ∫ x, (twoVertexCost (decide (⟪u 0, x⟫ < t)) (decide (⟪u 1, x⟫ < t))
      (decide (⟪u 2, x⟫ < t)) (decide (⟪u 3, x⟫ < t)) : ℝ) ∂stdGaussian E := by
  rw [pairCost_eq_integral_maskCost]
  congr with x
  simp [maskCost]

/-- Integrability of the pointwise `twoVertexCost` threshold indicator under `stdGaussian E`. -/
theorem integrable_twoVertexCost (u : Fin 4 → E) (t : ℝ) :
    Integrable (fun x => (twoVertexCost (decide (⟪u 0, x⟫ < t)) (decide (⟪u 1, x⟫ < t))
      (decide (⟪u 2, x⟫ < t)) (decide (⟪u 3, x⟫ < t)) : ℝ)) (stdGaussian E) := by
  simpa [maskCost] using integrable_maskCost u t

private theorem stdGaussian_inner_ne_const_ae {v : E} (hv : v ≠ 0) (c : ℝ) :
    ∀ᵐ x ∂stdGaussian E, ⟪v, x⟫ ≠ c := by
  rw [ae_iff]
  have hset : {x : E | ¬⟪v, x⟫ ≠ c} = {x : E | ⟪v, x⟫ ∈ ({c} : Set ℝ)} := by ext x; simp
  rw [hset]
  have hle := stdGaussian_inner_mem_le hv (measurableSet_singleton c)
  simpa only [Real.volume_singleton, mul_zero, nonpos_iff_eq_zero] using hle

/-- **Reflection symmetry `t ↦ -t`.** For nonzero vectors `u`, `pairCost u (-t) = pairCost u t`. -/
private theorem pairCost_neg {u : Fin 4 → E} (hu : ∀ i, u i ≠ 0) (t : ℝ) :
    pairCost u (-t) = pairCost u t := by
  rw [pairCost_eq_integral_maskCost, pairCost_eq_integral_maskCost]
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hmp : MeasurePreserving f (stdGaussian E) (stdGaussian E) :=
    ⟨f.continuous.measurable, stdGaussian_map f⟩
  have hemb : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
  rw [← hmp.integral_comp hemb]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂stdGaussian E, ∀ k : Fin 4, ⟪u k, x⟫ ≠ t :=
    eventually_all.mpr fun k => stdGaussian_inner_ne_const_ae (hu k) t
  filter_upwards [hae] with x hx
  have hset : (Finset.univ.filter fun k : Fin 4 => ⟪u k, f x⟫ < -t) =
      Finset.univ \ (Finset.univ.filter fun k : Fin 4 => ⟪u k, x⟫ < t) := by
    ext k
    have hfx : f x = -x := rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hfx,
      inner_neg_right, neg_lt_neg_iff, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (hx k).symm⟩
  rw [hset, maskCost_compl]

/-! ### Finite step-jump telescoping for `0 ≤ t` -/

open Classical in
/-- Coordinates strictly below the block of equal vectors containing `i`. -/
private noncomputable def beforeBlock (u : Fin 4 → E) (i : Fin 4) (x : E) : Finset (Fin 4) :=
  Finset.univ.filter fun j => u j ≠ u i ∧ ⟪u j, x⟫ < ⟪u i, x⟫

/-- Contribution from crossing the block at `i` between thresholds `0` and `t`. -/
private noncomputable def blockJump (u : Fin 4 → E) (i : Fin 4) (t : ℝ) (x : E) : ℝ :=
  if 0 < ⟪u i, x⟫ ∧ ⟪u i, x⟫ < t then
    (maskCost (beforeBlock u i x ∪ eqBlock u i) : ℝ) - maskCost (beforeBlock u i x)
  else 0

open Classical in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem maskCost_telescope {u : Fin 4 → E} {x : E} {t : ℝ} (ht : 0 ≤ t)
    (h0 : ∀ k, ⟪u k, x⟫ ≠ 0) (hne : ∀ i j, u i ≠ u j → ⟪u i, x⟫ ≠ ⟪u j, x⟫) :
    (maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < t) : ℝ) -
        maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < 0) =
      ∑ i ∈ eqReps u, blockJump u i t x := by
  unfold blockJump
  let S₀ : Finset (Fin 4) := Finset.univ.filter fun k => ⟪u k, x⟫ < 0
  let A : Finset (Fin 4) := (eqReps u).filter fun i => 0 < ⟪u i, x⟫ ∧ ⟪u i, x⟫ < t
  have hind : ∀ (n : ℕ) (R : Finset (Fin 4)), R.card = n → R ⊆ A →
      (∀ i ∈ R, ∀ j ∈ A, ⟪u j, x⟫ < ⟪u i, x⟫ → j ∈ R) →
      (maskCost (S₀ ∪ R.biUnion (eqBlock u)) : ℝ) - maskCost S₀ =
        ∑ i ∈ R, ((maskCost (beforeBlock u i x ∪ eqBlock u i) : ℝ) -
          maskCost (beforeBlock u i x)) := by
    intro n
    induction n with
    | zero =>
      intro R hcard _ _
      rw [Finset.card_eq_zero.mp hcard]
      simp
    | succ n ih =>
      intro R hcard hRA hdown
      have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨im, himR, hmax⟩ := R.exists_max_image (fun i => ⟪u i, x⟫) hRne
      let R' := R.erase im
      have hcard' : R'.card = n := by rw [Finset.card_erase_of_mem himR, hcard]; omega
      have hR'A : R' ⊆ A := (Finset.erase_subset im R).trans hRA
      have himA : im ∈ A := hRA himR
      have him_rep : im ∈ eqReps u := (Finset.mem_filter.mp himA).1
      have him_pos : 0 < ⟪u im, x⟫ ∧ ⟪u im, x⟫ < t := (Finset.mem_filter.mp himA).2
      have hlt_im : ∀ j ∈ R', ⟪u j, x⟫ < ⟪u im, x⟫ := by
        intro j hj
        have hjR : j ∈ R := Finset.mem_of_mem_erase hj
        have hjne : j ≠ im := Finset.ne_of_mem_erase hj
        have hujeq : u j ≠ u im := fun heq =>
          hjne (eq_of_mem_eqReps (Finset.mem_filter.mp (hRA hjR)).1 him_rep heq)
        exact lt_of_le_of_ne (hmax j hjR) (hne j im hujeq)
      have hdown' : ∀ i ∈ R', ∀ j ∈ A, ⟪u j, x⟫ < ⟪u i, x⟫ → j ∈ R' := by
        intro i hi j hj hji
        have hjR : j ∈ R := hdown i (Finset.mem_of_mem_erase hi) j hj hji
        refine Finset.mem_erase.mpr ⟨?_, hjR⟩
        rintro rfl
        exact lt_asymm (hlt_im i hi) hji
      have hbase_eq : S₀ ∪ R'.biUnion (eqBlock u) = beforeBlock u im x := by
        ext k
        simp only [S₀, beforeBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, eqBlock]
        constructor
        · rintro (hk0 | ⟨j, hjR', hkj⟩)
          · refine ⟨fun heq => ?_, hk0.trans him_pos.1⟩
            rw [heq] at hk0
            exact lt_asymm hk0 him_pos.1
          · have hjne : j ≠ im := Finset.ne_of_mem_erase hjR'
            have hujeq : u j ≠ u im := fun heq =>
              hjne (eq_of_mem_eqReps (Finset.mem_filter.mp (hR'A hjR')).1 him_rep heq)
            rw [hkj]
            exact ⟨hujeq, hlt_im j hjR'⟩
        · rintro ⟨hk_ne, hk_lt⟩
          rcases lt_trichotomy ⟪u k, x⟫ 0 with hk0 | hk0 | hk0
          · exact Or.inl hk0
          · exact (h0 k hk0).elim
          · obtain ⟨j, hj_rep, hkj⟩ := mem_eqReps_min u k
            right
            refine ⟨j, ?_, hkj⟩
            have hjA : j ∈ A := Finset.mem_filter.mpr
              ⟨hj_rep, by rwa [← hkj], (by rwa [← hkj] : ⟪u j, x⟫ < ⟪u im, x⟫).trans him_pos.2⟩
            have hjR : j ∈ R := hdown im himR j hjA (by rwa [← hkj])
            refine Finset.mem_erase.mpr ⟨fun hjeq => hk_ne ?_, hjR⟩
            rw [hkj, hjeq]
      have hunion : S₀ ∪ R.biUnion (eqBlock u) =
          (S₀ ∪ R'.biUnion (eqBlock u)) ∪ eqBlock u im := by
        ext k
        simp only [Finset.mem_union, Finset.mem_biUnion, R', Finset.mem_erase]
        constructor
        · rintro (hk | ⟨j, hj, hkj⟩)
          · exact Or.inl (Or.inl hk)
          · by_cases hjeq : j = im
            · exact Or.inr (hjeq ▸ hkj)
            · exact Or.inl (Or.inr ⟨j, ⟨hjeq, hj⟩, hkj⟩)
        · rintro ((hk | ⟨j, ⟨_, hj⟩, hkj⟩) | hkim)
          · exact Or.inl hk
          · exact Or.inr ⟨j, hj, hkj⟩
          · exact Or.inr ⟨im, himR, hkim⟩
      have step := ih R' hcard' hR'A hdown'
      rw [← Finset.sum_erase_add _ _ himR, ← step, hunion, hbase_eq]
      ring
  have htot : S₀ ∪ A.biUnion (eqBlock u) = Finset.univ.filter fun k => ⟪u k, x⟫ < t := by
    ext k
    simp only [S₀, A, eqBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · rintro (hk0 | ⟨i, ⟨_, _, hit⟩, hki⟩)
      · exact hk0.trans_le ht
      · rwa [hki]
    · intro hkt
      rcases lt_trichotomy ⟪u k, x⟫ 0 with hk0 | hk0 | hk0
      · exact Or.inl hk0
      · exact (h0 k hk0).elim
      · obtain ⟨i, hi_rep, hki⟩ := mem_eqReps_min u k
        exact Or.inr ⟨i, ⟨hi_rep, by rwa [← hki], by rwa [← hki]⟩, hki⟩
  have hmain := hind A.card A rfl Finset.Subset.rfl (fun _ _ _ hj _ => hj)
  rw [htot] at hmain
  rw [hmain, ← Finset.sum_filter]

/-! ### Reflection and nonpositivity of each block jump -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inner_lt_one_of_ne {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : b ≠ a) :
    ⟪a, b⟫ < 1 := by
  have hpos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm)
  rw [norm_sub_sq_real, ha, hb] at hpos
  linarith

private theorem integrable_blockJump (u : Fin 4 → E) (i : Fin 4) (t : ℝ) :
    Integrable (blockJump u i t) (stdGaussian E) := by
  classical
  have coord (j : Fin 4) : Measurable fun x : E => ⟪u j, x⟫ := by fun_prop
  have hm : Measurable (beforeBlock u i) := by
    apply measurable_finset_iff.mpr
    intro j
    simp only [beforeBlock, Finset.mem_filter, Finset.mem_univ, true_and]
    apply measurableSet_setOfPred.mp
    exact (MeasurableSet.const _).inter (measurableSet_lt (coord j) (coord i))
  let delta := SimpleFunc.ofFinite fun T : Finset (Fin 4) =>
    (maskCost (T ∪ eqBlock u i) : ℝ) - maskCost T
  have hwin : MeasurableSet {x : E | 0 < ⟪u i, x⟫ ∧ ⟪u i, x⟫ < t} :=
    coord i measurableSet_Ioo
  have hint := (delta.comp _ hm).integrable_of_isFiniteMeasure (μ := stdGaussian E)
  refine (hint.indicator hwin).congr (ae_of_all _ fun x => ?_)
  by_cases hx : 0 < ⟪u i, x⟫ ∧ ⟪u i, x⟫ < t <;>
    simp [blockJump, hx, delta, SimpleFunc.ofFinite]

private theorem jump_integral_nonpos {u : Fin 4 → E} (hu : ∀ k, ‖u k‖ = 1) {t : ℝ} (i : Fin 4) :
    ∫ x, blockJump u i t x ∂stdGaussian E ≤ 0 := by
  classical
  let R := (ℝ ∙ u i).reflection
  have hfix : R (u i) = u i :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hcoord (x : E) : ⟪u i, R x⟫ = ⟪u i, x⟫ := by
    simpa only [hfix] using R.inner_map_map (u i) x
  have hpair (x : E) : blockJump u i t x + blockJump u i t (R x) ≤ 0 := by
    simp only [blockJump, hcoord]
    split_ifs with hz
    · let B := eqBlock u i
      let T := beforeBlock u i
      -- Every vector outside the block falls below its threshold in at least one sample.
      have hsub : Finset.univ \ (T (R x) ∪ B) ⊆ T x := by
        intro j hj
        have hj' := (Finset.mem_sdiff.mp hj).2
        simp only [Finset.mem_union, T, beforeBlock, B, eqBlock, Finset.mem_filter, Finset.mem_univ,
          true_and, hcoord, not_or] at hj'
        have hge : ⟪u i, x⟫ ≤ ⟪u j, R x⟫ := le_of_not_gt fun h => hj'.1 ⟨hj'.2, h⟩
        have hinner := inner_lt_one_of_ne (hu j) (hu i) (Ne.symm hj'.2)
        have hscore : ⟪u j, R x⟫ = 2 * ⟪u i, x⟫ * ⟪u j, u i⟫ - ⟪u j, x⟫ := by
          simp [R, Submodule.reflection_singleton_apply, hu, two_smul, inner_sub_right,
            inner_add_right, real_inner_smul_right]
          ring
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.2, by
          nlinarith only [hge, hscore, mul_lt_mul_of_pos_left hinner hz.1]⟩
      have hdisj : Disjoint (T x) B := Finset.disjoint_left.mpr fun j hj hB =>
        (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hB).2
      have hcompl : (Finset.univ \ (T (R x) ∪ B)) ∪ B = Finset.univ \ T (R x) := by
        ext j
        simp [T, beforeBlock, B, eqBlock]
        tauto
      have hle := maskCost_submodular hsub hdisj
      rw [hcompl, maskCost_compl, maskCost_compl] at hle
      change (maskCost (T x ∪ B) : ℝ) - maskCost (T x) +
        ((maskCost (T (R x) ∪ B) : ℝ) - maskCost (T (R x))) ≤ 0
      linarith only [hle]
    · exact le_of_eq (add_zero 0)
  have hmp : MeasurePreserving R (stdGaussian E) (stdGaussian E) :=
    ⟨R.continuous.measurable, stdGaussian_map R⟩
  have hemb := R.toHomeomorph.measurableEmbedding
  have hint := integrable_blockJump u i t
  have hintR : Integrable (fun x => blockJump u i t (R x)) (stdGaussian E) :=
    (hmp.integrable_comp_emb hemb).mpr hint
  have hsum := integral_nonpos (μ := stdGaussian E) hpair
  rw [integral_add hint hintR, hmp.integral_comp hemb] at hsum
  linarith

open Classical in
private theorem pairCost_le_zero_of_nonneg {u : Fin 4 → E} (hu : ∀ k, ‖u k‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) : pairCost u t ≤ pairCost u 0 := by
  have hu_ne (k : Fin 4) : u k ≠ 0 := fun h => by simpa [h] using hu k
  have hae0 : ∀ᵐ x ∂stdGaussian E, ∀ k : Fin 4, ⟪u k, x⟫ ≠ 0 :=
    eventually_all.mpr fun k => stdGaussian_inner_ne_const_ae (hu_ne k) 0
  have hae_ne : ∀ᵐ x ∂stdGaussian E, ∀ i j : Fin 4, u i ≠ u j → ⟪u i, x⟫ ≠ ⟪u j, x⟫ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : u i = u j
    · exact ae_of_all _ fun _ h => (h hij).elim
    · filter_upwards [stdGaussian_inner_ne_const_ae (sub_ne_zero.mpr hij) 0] with x hx _
      rwa [inner_sub_left, sub_ne_zero] at hx
  rw [pairCost_eq_integral_maskCost, pairCost_eq_integral_maskCost, ← sub_nonpos,
    ← integral_sub (integrable_maskCost u t) (integrable_maskCost u 0)]
  have hcongr : ∫ x, ((maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < t) : ℝ) -
        maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < 0)) ∂stdGaussian E =
      ∫ x, (∑ i ∈ eqReps u, blockJump u i t x) ∂stdGaussian E := by
    refine integral_congr_ae ?_
    filter_upwards [hae0, hae_ne] with x hx0 hxne
    exact maskCost_telescope ht hx0 hxne
  rw [hcongr]
  rw [integral_finsetSum _ fun i _ => integrable_blockJump u i t]
  exact Finset.sum_nonpos fun i _ => jump_integral_nonpos hu i

/-- **Zero-threshold maximality.** For any four unit vectors `u : Fin 4 → E` and any threshold
`t : ℝ`, `pairCost u t ≤ pairCost u 0`. -/
theorem pairCost_le_zero {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1) (t : ℝ) :
    pairCost u t ≤ pairCost u 0 := by
  rcases le_total 0 t with ht | ht
  · exact pairCost_le_zero_of_nonneg hu ht
  · have hu_ne (i : Fin 4) : u i ≠ 0 := fun h => by simpa [h] using hu i
    have hneg := pairCost_neg hu_ne (-t)
    rw [neg_neg] at hneg
    rw [hneg]
    exact pairCost_le_zero_of_nonneg hu (by linarith)

end Space

end Cslib.Circuits.Frontier.Gaussian.PairBound
