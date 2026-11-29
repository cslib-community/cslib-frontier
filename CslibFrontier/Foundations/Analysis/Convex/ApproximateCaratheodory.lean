/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact and `ℓ_∞` Approximate Carathéodory Theorems

In a finite-dimensional real vector space `E`, Carathéodory's theorem expresses every point in the
convex hull of a set `S ⊆ E` as a convex combination of at most `Module.finrank ℝ E + 1` points
from `S` (`caratheodory_finrank`, `caratheodory_pi`).

When `S ⊆ (ι → ℝ)` lies in the unit `ℓ_∞` ball (`∀ y ∈ S, ‖y‖ ≤ 1`), the `ℓ_∞` approximate
Carathéodory theorem reduces the required support size exponentially in the dimension: for every
`x ∈ convexHull ℝ S` and `δ > 0`, a uniform average of `k = O((log |ι|) / δ²)` points from `S`
approximates `x` within `δ` in `ℓ_∞` norm (`approx_caratheodory_linf_uniform`,
`approx_caratheodory_linf`). The proof draws `k` independent samples from a finite convex
representation of `x` and applies Hoeffding's inequality together with a union bound over the
`|ι|` coordinates.

Two complementary lower bounds witness tightness of both parameters in the `ℓ_∞` bound:
* `signCube_approx_caratheodory_lower_bound`: on a sign-cube family of `m` vectors in
  `{-1, 1}^(2^m)`, any `δ`-approximation to the barycenter uses support size `t.card` satisfying
  `2 * (1 - t.card / m) ≤ δ`, showing that the logarithmic factor must depend on the ambient
  dimension rather than on `|S|`.
* `walsh_approx_caratheodory_lower_bound`: on the `n = 2^r` Walsh-Hadamard vectors in
  `{-1, 1}^n` (where `|S| = n`), any `δ`-approximation to the barycenter satisfies
  `1 / t.card - 1 / n ≤ δ²`, showing that `Ω(1 / δ²)` support size is necessary.

## Main results

* `Cslib.Convex.caratheodory_finrank`: Carathéodory's theorem in finite dimension.
* `Cslib.Convex.caratheodory_pi`: Carathéodory's theorem on `ι → ℝ`.
* `Cslib.Convex.approx_caratheodory_linf_uniform`: uniform-average `ℓ_∞` approximate
  Carathéodory theorem under the Hoeffding threshold `2 * |ι| * exp (-(k * δ²) / 2) < 1`.
* `Cslib.Convex.approx_caratheodory_linf`: explicit `⌊2 * log (2 * max |ι| 1) / δ²⌋₊ + 1`
  sparsity bound for `ℓ_∞` approximate Carathéodory.
* `Cslib.Convex.signCube_approx_caratheodory_lower_bound`: ambient-dimension necessity.
* `Cslib.Convex.walsh_approx_caratheodory_lower_bound`: quadratic `1 / δ²` necessity.
-/

public section

namespace Cslib.Convex

open Finset

/-! ### Classical Carathéodory theorem in finite dimension -/

/-- Classical Carathéodory's theorem in a finite-dimensional real vector space: every point in
`convexHull ℝ S` is a convex combination of at most `Module.finrank ℝ E + 1` points from `S`. -/
theorem caratheodory_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ (t : Finset E) (w : E → ℝ),
      (t : Set E) ⊆ S ∧ t.card ≤ Module.finrank ℝ E + 1 ∧
      (∀ y ∈ t, 0 ≤ w y) ∧ ∑ y ∈ t, w y = 1 ∧ ∑ y ∈ t, w y • y = x := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, htS, hind, hxt⟩ := hx
  have hcard : t.card ≤ Module.finrank ℝ E + 1 := by
    have h1 := hind.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    exact h1.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [Finset.convexHull_eq] at hxt
  obtain ⟨w, hw₀, hw₁, hcm⟩ := hxt
  rw [t.centerMass_eq_of_sum_1 id hw₁] at hcm
  exact ⟨t, w, htS, hcard, hw₀, hw₁, hcm⟩

/-- Carathéodory's theorem on `ι → ℝ` for a finite index type `ι`: every `x ∈ convexHull ℝ S`
lies in the convex hull of a finite subset `t ⊆ S` of size at most `Fintype.card ι + 1`. -/
theorem caratheodory_pi {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hx : x ∈ convexHull ℝ S) :
    ∃ (t : Finset (ι → ℝ)) (w : (ι → ℝ) → ℝ),
      (t : Set (ι → ℝ)) ⊆ S ∧ t.card ≤ Fintype.card ι + 1 ∧
      (∀ y ∈ t, 0 ≤ w y) ∧ ∑ y ∈ t, w y = 1 ∧ ∑ y ∈ t, w y • y = x ∧
      x ∈ convexHull ℝ (t : Set (ι → ℝ)) := by
  obtain ⟨t, w, htS, hcard, hw₀, hw₁, hwx⟩ := caratheodory_finrank hx
  rw [Module.finrank_pi] at hcard
  refine ⟨t, w, htS, hcard, hw₀, hw₁, hwx, ?_⟩
  rw [Finset.convexHull_eq]
  exact ⟨w, hw₀, hw₁, by rw [t.centerMass_eq_of_sum_1 id hw₁]; exact hwx⟩

/-! ### `ℓ_∞` Approximate Carathéodory theorem -/

/-- Uniform-average `ℓ_∞` approximate Carathéodory theorem on `ι → ℝ`: if every `y ∈ S`
satisfies `‖y‖ ≤ 1`, `x ∈ convexHull ℝ S`, `δ > 0`, and `k > 0` satisfies
`2 * |ι| * exp (-(k * δ²) / 2) < 1`, then some `k`-tuple in `S` has uniform average in
`convexHull ℝ S` within `ℓ_∞` distance `δ` of `x`. -/
theorem approx_caratheodory_linf_uniform {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : ∀ y ∈ S, ‖y‖ ≤ 1)
    {x : ι → ℝ} (hx : x ∈ convexHull ℝ S)
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k)
    (hbound : 2 * (Fintype.card ι : ℝ) * Real.exp (-(k * δ ^ 2) / 2) < 1) :
    ∃ y : Fin k → (ι → ℝ), (∀ j, y j ∈ S) ∧
      ((k : ℝ)⁻¹ • ∑ j, y j) ∈ convexHull ℝ S ∧
      ‖x - (k : ℝ)⁻¹ • ∑ j, y j‖ ≤ δ := by
  classical
  obtain ⟨t, w, htS, _, hw₀, hw₁, hwx, _⟩ := caratheodory_pi hx
  have hp_sum : ∑ v : t, ENNReal.ofReal (w v.val) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hw₀ v.val v.property)]
    have hsum : ∑ v : t, w v.val = 1 := by
      rw [Finset.sum_coe_sort t w]
      exact hw₁
    rw [hsum, ENNReal.ofReal_one]
  let p : PMF t := PMF.ofFintype (fun v : t => ENNReal.ofReal (w v.val)) hp_sum
  have hp_toReal : ∀ v : t, (p v).toReal = w v.val := fun v => by
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₀ v.val v.property)]
  have hmean (i : ι) : ∑ v : t, (p v).toReal * v.val i = x i := by
    calc ∑ v : t, (p v).toReal * v.val i
        = ∑ v : t, w v.val * v.val i := by simp only [hp_toReal]
      _ = ∑ v ∈ t, w v * v i := Finset.sum_coe_sort t (fun v => w v * v i)
      _ = (∑ v ∈ t, w v • v) i := by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = x i := by rw [hwx]
  have hval (i : ι) (v : t) : |v.val i| ≤ 1 := by
    have h1 : ‖v.val i‖ ≤ ‖v.val‖ := norm_le_pi_norm v.val i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hS v.val (htS v.property))
  let P : PMF (Fin k → t) := Cslib.Probability.PMF.pi fun _ : Fin k => p
  let bad (i : ι) : Set (Fin k → t) :=
    {ω | δ ≤ |(∑ j : Fin k, (ω j).val i) / (k : ℝ) - x i|}
  have hbad (i : ι) : (P.toOuterMeasure (bad i)).toReal ≤ 2 * Real.exp (-(k * δ ^ 2) / 2) := by
    have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le
      (m := k) p (fun v : t => v.val i) (hval i) hδ.le
    simp only [hmean i] at hhoeff
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hhoeff
  have hunion : (P.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset ι), bad i)).toReal < 1 :=
    calc (P.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset ι), bad i)).toReal
        ≤ ∑ i ∈ (Finset.univ : Finset ι), (P.toOuterMeasure (bad i)).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P Finset.univ bad
      _ ≤ ∑ _i ∈ (Finset.univ : Finset ι), (2 * Real.exp (-(k * δ ^ 2) / 2)) :=
          Finset.sum_le_sum fun i _ => hbad i
      _ = 2 * (Fintype.card ι : ℝ) * Real.exp (-(k * δ ^ 2) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ < 1 := hbound
  obtain ⟨ω, _, hgood⟩ : ∃ ω ∈ P.support, ω ∉ ⋃ i ∈ (Finset.univ : Finset ι), bad i := by
    by_contra! h
    have hone : P.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset ι), bad i) = 1 :=
      (P.toOuterMeasure_apply_eq_one_iff _).mpr h
    rw [hone, ENNReal.toReal_one] at hunion
    exact lt_irrefl _ hunion
  refine ⟨fun j => (ω j).val, fun j => htS (ω j).property, ?_, ?_⟩
  · have hmem : ∑ j : Fin k, ((k : ℝ)⁻¹ • (ω j).val) ∈ convexHull ℝ S := by
      refine (convex_convexHull ℝ S).sum_mem (fun _ _ => by positivity) ?_
        (fun j _ => subset_convexHull ℝ S (htS (ω j).property))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')
    rwa [← Finset.smul_sum] at hmem
  · rw [pi_norm_le_iff_of_nonneg hδ.le]
    intro i
    have hnotbad : ¬(δ ≤ |(∑ j : Fin k, (ω j).val i) / (k : ℝ) - x i|) := fun h =>
      hgood (Set.mem_biUnion (Finset.mem_univ i) h)
    have hlt : |(∑ j : Fin k, (ω j).val i) / (k : ℝ) - x i| < δ := not_le.mp hnotbad
    have hcoord : (x - (k : ℝ)⁻¹ • ∑ j : Fin k, (ω j).val) i =
        -((∑ j : Fin k, (ω j).val i) / (k : ℝ) - x i) := by
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      ring
    rw [Real.norm_eq_abs, hcoord, abs_neg]
    exact hlt.le

/-- Explicit `ℓ_∞` approximate Carathéodory theorem on `ι → ℝ`: for `S` inside the unit `ℓ_∞`
ball, `x ∈ convexHull ℝ S`, and `δ > 0`, there is a finite subset `t ⊆ S` of cardinality at most
`⌊2 * log (2 * max |ι| 1) / δ²⌋₊ + 1` and `x' ∈ convexHull ℝ t` with `‖x - x'‖ ≤ δ`. -/
theorem approx_caratheodory_linf {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : ∀ y ∈ S, ‖y‖ ≤ 1)
    {x : ι → ℝ} (hx : x ∈ convexHull ℝ S)
    {δ : ℝ} (hδ : 0 < δ) :
    let k := ⌊2 * Real.log (2 * (max (Fintype.card ι) 1 : ℕ)) / δ ^ 2⌋₊ + 1
    ∃ (t : Finset (ι → ℝ)) (x' : ι → ℝ),
      (t : Set (ι → ℝ)) ⊆ S ∧ t.card ≤ k ∧
      x' ∈ convexHull ℝ (t : Set (ι → ℝ)) ∧
      x' ∈ convexHull ℝ S ∧ ‖x - x'‖ ≤ δ := by
  classical
  intro k
  have hk_pos : 0 < k := Nat.succ_pos _
  have hbound : 2 * (Fintype.card ι : ℝ) * Real.exp (-(k * δ ^ 2) / 2) < 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hn
    · simp [h0]
    · set n := Fintype.card ι
      have hmax : (max n 1 : ℕ) = n := max_eq_left hn
      have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hk_gt : 2 * Real.log (2 * (n : ℝ)) / δ ^ 2 < (k : ℝ) := by
        simpa only [k, n, hmax, Nat.cast_add, Nat.cast_one] using
          Nat.lt_floor_add_one (2 * Real.log (2 * (n : ℝ)) / δ ^ 2)
      have hexp_lt : Real.exp (-(k * δ ^ 2) / 2) < (2 * (n : ℝ))⁻¹ := by
        have h1 : Real.log (2 * (n : ℝ)) < (k : ℝ) * δ ^ 2 / 2 := by
          have hmul := mul_lt_mul_of_pos_right hk_gt (by positivity : (0 : ℝ) < δ ^ 2 / 2)
          have hsimp : 2 * Real.log (2 * (n : ℝ)) / δ ^ 2 * (δ ^ 2 / 2) =
              Real.log (2 * (n : ℝ)) := by
            field_simp
          linarith
        calc Real.exp (-(k * δ ^ 2) / 2)
            < Real.exp (-Real.log (2 * (n : ℝ))) := Real.exp_lt_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (2 * (n : ℝ))))⁻¹ := Real.exp_neg _
          _ = (2 * (n : ℝ))⁻¹ := by rw [Real.exp_log h2n]
      calc 2 * (n : ℝ) * Real.exp (-(k * δ ^ 2) / 2)
          < 2 * (n : ℝ) * (2 * (n : ℝ))⁻¹ := mul_lt_mul_of_pos_left hexp_lt h2n
        _ = 1 := mul_inv_cancel₀ h2n.ne'
  obtain ⟨y, hyS, hx'S, hdist⟩ := approx_caratheodory_linf_uniform hS hx hδ hk_pos hbound
  let t : Finset (ι → ℝ) := Finset.univ.image y
  refine ⟨t, (k : ℝ)⁻¹ • ∑ j, y j, ?_, ?_, ?_, hx'S, hdist⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact hyS j
  · exact Finset.card_image_le.trans_eq (Fintype.card_fin k)
  · have hmem : ∑ j : Fin k, ((k : ℝ)⁻¹ • y j) ∈ convexHull ℝ (t : Set (ι → ℝ)) := by
      refine (convex_convexHull ℝ (t : Set (ι → ℝ))).sum_mem (fun _ _ => by positivity) ?_
        (fun j _ => subset_convexHull ℝ (t : Set (ι → ℝ))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem y (Finset.mem_univ j))))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne')
    rwa [← Finset.smul_sum] at hmem

/-! ### Tightness lower bounds for `ℓ_∞` approximate Carathéodory -/

private noncomputable def signEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def signVec (m : ℕ) (i : Fin m) : Fin (2 ^ m) → ℝ :=
  fun idx => if signEquiv m idx i then 1 else -1

private theorem signVec_injective (m : ℕ) : Function.Injective (signVec m) := by
  intro i j hij
  by_contra hne
  let σ : Fin m → Bool := fun k => decide (k = i)
  have hval := congrFun hij ((signEquiv m).symm σ)
  simp only [signVec, Equiv.apply_symm_apply, σ, decide_true, ↓reduceIte,
    decide_eq_false (Ne.symm hne)] at hval
  norm_num at hval

private theorem norm_signVec_le_one (m : ℕ) (i : Fin m) : ‖signVec m i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro idx
  simp only [signVec, Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- Sign-cube lower bound for `ℓ_∞` approximate Carathéodory: for every `m > 0`, there is an
`m`-element subset `S ⊆ {-1, 1}^(2^m)` and `x ∈ convexHull ℝ S` such that any `δ`-approximation
supported on `t ⊆ S` satisfies `2 * (1 - t.card / m) ≤ δ`. -/
theorem signCube_approx_caratheodory_lower_bound {m : ℕ} (hm : 0 < m) :
    ∃ (S : Finset (Fin (2 ^ m) → ℝ)) (x : Fin (2 ^ m) → ℝ),
      S.card = m ∧ (∀ y ∈ S, ‖y‖ ≤ 1) ∧ x ∈ convexHull ℝ (S : Set (Fin (2 ^ m) → ℝ)) ∧
      ∀ (t : Finset (Fin (2 ^ m) → ℝ)) (x' : Fin (2 ^ m) → ℝ) (δ : ℝ),
        (t : Set (Fin (2 ^ m) → ℝ)) ⊆ (S : Set (Fin (2 ^ m) → ℝ)) →
        x' ∈ convexHull ℝ (t : Set (Fin (2 ^ m) → ℝ)) →
        ‖x - x'‖ ≤ δ →
        2 * (1 - (t.card : ℝ) / (m : ℝ)) ≤ δ := by
  classical
  let S : Finset (Fin (2 ^ m) → ℝ) := Finset.univ.image (signVec m)
  let x : Fin (2 ^ m) → ℝ := (m : ℝ)⁻¹ • ∑ i : Fin m, signVec m i
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ (signVec_injective m), Finset.card_univ, Fintype.card_fin]
  have hSnorm : ∀ y ∈ S, ‖y‖ ≤ 1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact norm_signVec_le_one m i
  have hxS : x ∈ convexHull ℝ (S : Set (Fin (2 ^ m) → ℝ)) := by
    have hmem : ∑ i : Fin m, ((m : ℝ)⁻¹ • signVec m i) ∈
        convexHull ℝ (S : Set (Fin (2 ^ m) → ℝ)) := by
      refine (convex_convexHull ℝ (S : Set (Fin (2 ^ m) → ℝ))).sum_mem (fun _ _ => by positivity) ?_
        (fun i _ => subset_convexHull ℝ (S : Set (Fin (2 ^ m) → ℝ))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem (signVec m) (Finset.mem_univ i))))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hmR.ne'
    simpa only [x, ← Finset.smul_sum] using hmem
  refine ⟨S, x, hScard, hSnorm, hxS, fun t x' δ htS hx't hdist => ?_⟩
  rw [Finset.convexHull_eq] at hx't
  obtain ⟨w, _, hw₁, hcm⟩ := hx't
  rw [t.centerMass_eq_of_sum_1 id hw₁] at hcm
  let I : Finset (Fin m) := Finset.univ.filter fun i => signVec m i ∈ t
  have hI_image : I.image (signVec m) = t := by
    ext y
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hy
      rcases Finset.mem_image.mp (htS hy) with ⟨i, _, rfl⟩
      exact ⟨i, hy, rfl⟩
  have hIcard : I.card = t.card := by
    rw [← hI_image, Finset.card_image_of_injective _ (signVec_injective m)]
  let μ : Fin m → ℝ := fun i => if i ∈ I then w (signVec m i) else 0
  have hμ_sum : ∑ i ∈ I, μ i = 1 := by
    have h1 : ∑ i ∈ I, μ i = ∑ i ∈ I, w (signVec m i) :=
      Finset.sum_congr rfl fun i hi => ite_eq_left hi
    rw [h1, ← Finset.sum_image (f := w) (fun a _ b _ hab => signVec_injective m hab),
      hI_image, hw₁]
  have hx'_eq : ∀ idx, x' idx = ∑ i : Fin m, μ i * signVec m i idx := by
    intro idx
    have h1 : x' idx = ∑ y ∈ t, w y * y idx := by
      rw [← hcm]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id_eq]
    rw [h1, ← hI_image, Finset.sum_image (fun a _ b _ hab => signVec_injective m hab)]
    symm
    rw [← Finset.sum_add_sum_compl I]
    have hzero : ∑ i ∈ Iᶜ, μ i * signVec m i idx = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [μ, ite_eq_right (Finset.mem_compl.mp hi), zero_mul]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun i hi => by simp only [μ, ite_eq_left hi]
  let σ : Fin m → Bool := fun i => decide ((m : ℝ)⁻¹ ≤ μ i)
  let idx : Fin (2 ^ m) := (signEquiv m).symm σ
  have hdiff : (x' - x) idx = ∑ i : Fin m, |μ i - (m : ℝ)⁻¹| := by
    have hx_idx : x idx = ∑ i : Fin m, (m : ℝ)⁻¹ * signVec m i idx := by
      simp only [x, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [Pi.sub_apply, hx'_eq idx, hx_idx, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul]
    simp only [signVec, idx, Equiv.apply_symm_apply, σ]
    by_cases h : (m : ℝ)⁻¹ ≤ μ i
    · rw [ite_eq_left (decide_eq_true h), mul_one, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [ite_eq_right (by simp [h]), mul_neg_one, abs_of_neg (sub_neg.mpr (not_le.mp h))]
  have hlower : 2 * (1 - (I.card : ℝ) / (m : ℝ)) ≤ ∑ i : Fin m, |μ i - (m : ℝ)⁻¹| := by
    rw [← Finset.sum_add_sum_compl I]
    have hI_part : 1 - (I.card : ℝ) / (m : ℝ) ≤ ∑ i ∈ I, |μ i - (m : ℝ)⁻¹| := by
      calc 1 - (I.card : ℝ) / (m : ℝ)
          = ∑ i ∈ I, (μ i - (m : ℝ)⁻¹) := by
            rw [Finset.sum_sub_distrib, hμ_sum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ ∑ i ∈ I, |μ i - (m : ℝ)⁻¹| := Finset.sum_le_sum fun i _ => le_abs_self _
    have hIc_part : 1 - (I.card : ℝ) / (m : ℝ) ≤ ∑ i ∈ Iᶜ, |μ i - (m : ℝ)⁻¹| := by
      have heq : ∑ i ∈ Iᶜ, |μ i - (m : ℝ)⁻¹| = (Iᶜ.card : ℝ) * (m : ℝ)⁻¹ := by
        calc ∑ i ∈ Iᶜ, |μ i - (m : ℝ)⁻¹|
            = ∑ _i ∈ Iᶜ, (m : ℝ)⁻¹ := Finset.sum_congr rfl fun i hi => by
              simp only [μ, ite_eq_right (Finset.mem_compl.mp hi), zero_sub, abs_neg,
                abs_of_pos (inv_pos.mpr hmR)]
          _ = (Iᶜ.card : ℝ) * (m : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [heq, Finset.card_compl, Fintype.card_fin]
      have hle : I.card ≤ m := (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)
      rw [Nat.cast_sub hle, sub_mul, mul_inv_cancel₀ hmR.ne', div_eq_mul_inv]
    linarith
  have hnorm_ge : |(x' - x) idx| ≤ δ := by
    have h1 : ‖(x - x') idx‖ ≤ ‖x - x'‖ := norm_le_pi_norm (x - x') idx
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm] at h1
    exact h1.trans hdist
  have hnonneg : 0 ≤ (x' - x) idx := by
    rw [hdiff]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_of_nonneg hnonneg, hdiff] at hnorm_ge
  rw [← hIcard]
  linarith

private def walshBit {r : ℕ} (a b : Fin r → Bool) : ℝ :=
  ∏ j : Fin r, if a j && b j then (-1 : ℝ) else 1

private theorem abs_walshBit {r : ℕ} (a b : Fin r → Bool) : |walshBit a b| = 1 := by
  unfold walshBit
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> norm_num

private theorem walshBit_orthog {r : ℕ} (a a' : Fin r → Bool) :
    ∑ b : Fin r → Bool, walshBit a b * walshBit a' b = if a = a' then (2 : ℝ) ^ r else 0 := by
  have hprod : ∀ b : Fin r → Bool,
      walshBit a b * walshBit a' b =
        ∏ j : Fin r, (if xor (a j) (a' j) && b j then (-1 : ℝ) else 1) := by
    intro b
    unfold walshBit
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases a j <;> cases a' j <;> cases b j <;> norm_num
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j c => if xor (a j) (a' j) && c then (-1 : ℝ) else 1)]
  by_cases h : a = a'
  · subst h
    rw [ite_eq_left rfl]
    calc ∏ j : Fin r, ∑ c : Bool, (if xor (a j) (a j) && c then (-1 : ℝ) else 1)
        = ∏ _j : Fin r, (2 : ℝ) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Fintype.sum_bool]
          cases a j <;> norm_num
      _ = (2 : ℝ) ^ r := by simp
  · rw [ite_eq_right h]
    have hex : ∃ j : Fin r, a j ≠ a' j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [Fintype.sum_bool]
    cases ha : a j₀ <;> cases ha' : a' j₀ <;> simp_all

private noncomputable def walshVec (r : ℕ) (a : Fin r → Bool) : Fin (2 ^ r) → ℝ :=
  fun idx => walshBit a (signEquiv r idx)

private theorem walshVec_orthog (r : ℕ) (a a' : Fin r → Bool) :
    ∑ idx : Fin (2 ^ r), walshVec r a idx * walshVec r a' idx =
      if a = a' then (2 : ℝ) ^ r else 0 := by
  simp only [walshVec]
  rw [Equiv.sum_comp (signEquiv r) (fun b => walshBit a b * walshBit a' b)]
  exact walshBit_orthog a a'

private theorem walshVec_injective (r : ℕ) : Function.Injective (walshVec r) := by
  intro a a' h
  by_contra hne
  have h1 := walshVec_orthog r a a'
  rw [h, ite_eq_right hne] at h1
  have h2 := walshVec_orthog r a' a'
  rw [ite_eq_left rfl] at h2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  linarith

private theorem norm_walshVec_le_one (r : ℕ) (a : Fin r → Bool) : ‖walshVec r a‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro idx
  rw [Real.norm_eq_abs, walshVec, abs_walshBit]

private theorem inv_card_le_sum_sq {α : Type*} {I : Finset α} (hI : I.Nonempty) {μ : α → ℝ}
    (hsum : ∑ i ∈ I, μ i = 1) : (I.card : ℝ)⁻¹ ≤ ∑ i ∈ I, μ i ^ 2 := by
  have hcard_ne : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_pos.ne'
  have hnonneg : 0 ≤ ∑ i ∈ I, (μ i - (I.card : ℝ)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i ∈ I, (μ i - (I.card : ℝ)⁻¹) ^ 2 =
      (∑ i ∈ I, μ i ^ 2) - (I.card : ℝ)⁻¹ := by
    have h1 : ∀ i ∈ I, (μ i - (I.card : ℝ)⁻¹) ^ 2 =
        μ i ^ 2 - 2 * (I.card : ℝ)⁻¹ * μ i + ((I.card : ℝ)⁻¹) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
    ring
  linarith

/-- Walsh-Hadamard lower bound for `ℓ_∞` approximate Carathéodory: for every `r : ℕ` and
`n = 2 ^ r`, there is an `n`-element subset `S ⊆ {-1, 1}^n` (`|S| = n`) and `x ∈ convexHull ℝ S`
such that any `δ`-approximation supported on `t ⊆ S` satisfies `0 < t.card` and
`1 / t.card - 1 / n ≤ δ²`. -/
theorem walsh_approx_caratheodory_lower_bound (r : ℕ) :
    ∃ (S : Finset (Fin (2 ^ r) → ℝ)) (x : Fin (2 ^ r) → ℝ),
      S.card = 2 ^ r ∧ (∀ y ∈ S, ‖y‖ ≤ 1) ∧ x ∈ convexHull ℝ (S : Set (Fin (2 ^ r) → ℝ)) ∧
      ∀ (t : Finset (Fin (2 ^ r) → ℝ)) (x' : Fin (2 ^ r) → ℝ) (δ : ℝ),
        (t : Set (Fin (2 ^ r) → ℝ)) ⊆ (S : Set (Fin (2 ^ r) → ℝ)) →
        x' ∈ convexHull ℝ (t : Set (Fin (2 ^ r) → ℝ)) →
        ‖x - x'‖ ≤ δ →
        0 < t.card ∧ (t.card : ℝ)⁻¹ - ((2 ^ r : ℕ) : ℝ)⁻¹ ≤ δ ^ 2 := by
  classical
  let n : ℕ := 2 ^ r
  have hn_pos : 0 < n := pow_pos (by norm_num) r
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hcard_bool : Fintype.card (Fin r → Bool) = n := by simp [n]
  let S : Finset (Fin n → ℝ) := Finset.univ.image (walshVec r)
  let x : Fin n → ℝ := (n : ℝ)⁻¹ • ∑ a : Fin r → Bool, walshVec r a
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ (walshVec_injective r), Finset.card_univ, hcard_bool]
  have hSnorm : ∀ y ∈ S, ‖y‖ ≤ 1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    exact norm_walshVec_le_one r a
  have hxS : x ∈ convexHull ℝ (S : Set (Fin n → ℝ)) := by
    have hmem : ∑ a : Fin r → Bool, ((n : ℝ)⁻¹ • walshVec r a) ∈
        convexHull ℝ (S : Set (Fin n → ℝ)) := by
      refine (convex_convexHull ℝ (S : Set (Fin n → ℝ))).sum_mem (fun _ _ => by positivity) ?_
        (fun a _ => subset_convexHull ℝ (S : Set (Fin n → ℝ))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem (walshVec r) (Finset.mem_univ a))))
      rw [Finset.sum_const, Finset.card_univ, hcard_bool, nsmul_eq_mul]
      exact mul_inv_cancel₀ hnR.ne'
    simpa only [x, ← Finset.smul_sum] using hmem
  refine ⟨S, x, hScard, hSnorm, hxS, fun t x' δ htS hx't hdist => ?_⟩
  rw [Finset.convexHull_eq] at hx't
  obtain ⟨w, _, hw₁, hcm⟩ := hx't
  rw [t.centerMass_eq_of_sum_1 id hw₁] at hcm
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hw₁
  let I : Finset (Fin r → Bool) := Finset.univ.filter fun a => walshVec r a ∈ t
  have hI_image : I.image (walshVec r) = t := by
    ext y
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hy
      rcases Finset.mem_image.mp (htS hy) with ⟨a, _, rfl⟩
      exact ⟨a, hy, rfl⟩
  have hIcard : I.card = t.card := by
    rw [← hI_image, Finset.card_image_of_injective _ (walshVec_injective r)]
  have hI_ne : I.Nonempty := Finset.card_pos.mp (hIcard.symm ▸ ht_ne.card_pos)
  let μ : (Fin r → Bool) → ℝ := fun a => if a ∈ I then w (walshVec r a) else 0
  have hμ_sum_I : ∑ a ∈ I, μ a = 1 := by
    have h1 : ∑ a ∈ I, μ a = ∑ a ∈ I, w (walshVec r a) :=
      Finset.sum_congr rfl fun a ha => ite_eq_left ha
    rw [h1, ← Finset.sum_image (f := w) (fun a _ b _ hab => walshVec_injective r hab),
      hI_image, hw₁]
  have hμ_sum_all : ∑ a : Fin r → Bool, μ a = 1 := by
    rw [← Finset.sum_add_sum_compl I]
    have hzero : ∑ a ∈ Iᶜ, μ a = 0 :=
      Finset.sum_eq_zero fun a ha => by simp only [μ, ite_eq_right (Finset.mem_compl.mp ha)]
    rw [hzero, add_zero, hμ_sum_I]
  have hμ_sq_all : ∑ a : Fin r → Bool, μ a ^ 2 = ∑ a ∈ I, μ a ^ 2 := by
    rw [← Finset.sum_add_sum_compl I]
    have hzero : ∑ a ∈ Iᶜ, μ a ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha => by
        simp only [μ, ite_eq_right (Finset.mem_compl.mp ha), sq, mul_zero]
    rw [hzero, add_zero]
  have hdiff_coord : ∀ idx, (x' - x) idx =
      ∑ a : Fin r → Bool, (μ a - (n : ℝ)⁻¹) * walshVec r a idx := by
    intro idx
    have hx'_idx : x' idx = ∑ a : Fin r → Bool, μ a * walshVec r a idx := by
      have h1 : x' idx = ∑ y ∈ t, w y * y idx := by
        rw [← hcm]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id_eq]
      rw [h1, ← hI_image, Finset.sum_image (fun a _ b _ hab => walshVec_injective r hab)]
      symm
      rw [← Finset.sum_add_sum_compl I]
      have hzero : ∑ a ∈ Iᶜ, μ a * walshVec r a idx = 0 :=
        Finset.sum_eq_zero fun a ha => by
          simp only [μ, ite_eq_right (Finset.mem_compl.mp ha), zero_mul]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun a ha => by simp only [μ, ite_eq_left ha]
    have hx_idx : x idx = ∑ a : Fin r → Bool, (n : ℝ)⁻¹ * walshVec r a idx := by
      simp only [x, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [Pi.sub_apply, hx'_idx, hx_idx, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => (sub_mul _ _ _).symm
  let c : (Fin r → Bool) → ℝ := fun a => μ a - (n : ℝ)⁻¹
  have hparseval : ∑ idx : Fin n, (x' - x) idx ^ 2 = (n : ℝ) * ∑ a : Fin r → Bool, c a ^ 2 := by
    calc ∑ idx : Fin n, (x' - x) idx ^ 2
        = ∑ idx : Fin n, ∑ a : Fin r → Bool, ∑ a' : Fin r → Bool,
            c a * c a' * (walshVec r a idx * walshVec r a' idx) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [hdiff_coord idx, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
          ring
      _ = ∑ a : Fin r → Bool, ∑ a' : Fin r → Bool,
            c a * c a' * ∑ idx : Fin n, walshVec r a idx * walshVec r a' idx := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ a : Fin r → Bool, c a ^ 2 * (n : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have horth : ∀ a' : Fin r → Bool,
              ∑ idx : Fin n, walshVec r a idx * walshVec r a' idx =
                if a = a' then (2 : ℝ) ^ r else 0 := fun a' => walshVec_orthog r a a'
          simp_rw [horth]
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            sq, n, Nat.cast_pow, Nat.cast_ofNat]
      _ = (n : ℝ) * ∑ a : Fin r → Bool, c a ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  have hcs_sum : ∑ a : Fin r → Bool, c a ^ 2 = (∑ a ∈ I, μ a ^ 2) - (n : ℝ)⁻¹ := by
    have h1 : ∀ a : Fin r → Bool,
        c a ^ 2 = μ a ^ 2 - 2 * (n : ℝ)⁻¹ * μ a + ((n : ℝ)⁻¹) ^ 2 := fun a => by
      simp only [c]; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ_sum_all, hμ_sq_all,
      Finset.sum_const, Finset.card_univ, hcard_bool, nsmul_eq_mul]
    field_simp
    ring
  have hupper : ∑ idx : Fin n, (x' - x) idx ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
    calc ∑ idx : Fin n, (x' - x) idx ^ 2
        ≤ ∑ _idx : Fin n, δ ^ 2 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          have h1 : |(x' - x) idx| ≤ δ := by
            have h2 : ‖(x - x') idx‖ ≤ ‖x - x'‖ := norm_le_pi_norm (x - x') idx
            rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm] at h2
            exact h2.trans hdist
          rw [← sq_abs ((x' - x) idx)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (n : ℝ) * δ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hcs := inv_card_le_sum_sq hI_ne hμ_sum_I
  rw [hIcard] at hcs
  refine ⟨ht_ne.card_pos, ?_⟩
  have hmul_le : (n : ℝ) * ((t.card : ℝ)⁻¹ - (n : ℝ)⁻¹) ≤ (n : ℝ) * δ ^ 2 := by
    have hstep : (n : ℝ) * ((t.card : ℝ)⁻¹ - (n : ℝ)⁻¹) ≤
        (n : ℝ) * ((∑ a ∈ I, μ a ^ 2) - (n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hcs _) hnR.le
    rw [← hcs_sum, ← hparseval] at hstep
    exact hstep.trans hupper
  exact le_of_mul_le_mul_left hmul_le hnR

end Cslib.Convex
