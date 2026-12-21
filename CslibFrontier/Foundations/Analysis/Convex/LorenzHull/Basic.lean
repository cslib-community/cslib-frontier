/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.FinDist
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Tactic.Positivity

/-!
# Probability Lorenz Polygons, Support Functions, and Lorenz Products

Core planar geometry, probability Lorenz polygons (`LorenzPolygon`), Minkowski-sum hulls,
nonexpansive Euclidean projections, Farkas support-function containment in error boxes,
distribution Lorenz hulls (`distLorenzPolygon`), and coordinate-wise Lorenz products
(`lorenzProd`, `lorenzProdList`) from Steinberger and Zhang ([SteinbergerZhang2026], Sections 2,
3, and 9, pp. 2–3, 7).

## Main definitions

* `Cslib.Analysis.Convex.LorenzHull.dot2`, `l1Norm`, `euclidDistSq`, `euclidDist`, `hadamard`,
  `det2`, `slopeLe`, `errBox`: planar Euclidean, determinant, slope-ordering, and `ℓ₁`/`ℓ_∞`
  primitives on `ℝ × ℝ`.
* `Cslib.Analysis.Convex.LorenzHull.LorenzPolygon`, `LorenzPolygon.hull`,
  `LorenzPolygon.supportFn`, `LorenzPolygon.euclidProj`: probability Lorenz polygons, their
  Minkowski-sum hulls, support functions, and Euclidean projections.
* `Cslib.Analysis.Convex.LorenzHull.distLorenzPolygon`: Lorenz hull `LH(P, Q)` of two finite
  distributions.
* `Cslib.Analysis.Convex.LorenzHull.lorenzProd`, `lorenzProdList`: binary and finite-list
  coordinate-wise Lorenz products.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.LorenzPolygon.mem_hull_add_errBox_iff_forall_dot2_le`,
  `LorenzPolygon.hull_subset_add_errBox_iff`: Farkas support-function characterization of
  containment in `L.hull + errBox δ`.
* `Cslib.Analysis.Convex.LorenzHull.mem_hull_lorenzProd_iff`, `hull_lorenzProd_comm`,
  `hull_lorenzProd_assoc`, `hull_lorenzProd_mono`, `hull_distLorenzPolygon_prod`: algebraic and
  order properties of the Lorenz product (Sections 2–3, Eq. (2), pp. 2–3).
* `Cslib.Analysis.Convex.LorenzHull.mem_lorenzProd_of_factorization`: Lemma 2 (p. 3).
* `Cslib.Analysis.Convex.LorenzHull.lorenzProd_subset_add_errBox`,
  `lorenzProdList_subset_add_errBox`: Lemma 7 (p. 7).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Sections 2, 3, and 9, pp. 2–3, 7.
-/

public section

open scoped BigOperators Pointwise
open Cslib.Probability Matrix

namespace Cslib.Analysis.Convex.LorenzHull

private theorem list_sum_eq_fin_sum {M : Type*} [AddCommMonoid M] (l : List M) :
    l.sum = ∑ i : Fin l.length, l[i] := by
  induction l with
  | nil => simp only [List.sum_nil, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
  | cons a t ih =>
    rw [List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (a :: t).length => (a :: t)[i]).symm

/-- Rewrites `(l.map f).sum` as a finite sum over `Fin l.length`. -/
theorem list_map_sum_eq_fin_sum {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (a :: t).length => f (a :: t)[i]).symm

/-- Permuting a list preserves its sum in an additive commutative monoid. -/
theorem list_perm_sum_eq {M : Type*} [AddCommMonoid M] {l₁ l₂ : List M}
    (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; abel
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_map_add_sum {α M : Type*} [AddCommMonoid M] (l : List α) (f g : α → M) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, add_zero]
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons]
    abel

private theorem list_flatMap_map_sum {α β M : Type*} [AddCommMonoid M]
    (l₁ : List α) (l₂ : List β) (g : α → β → M) :
    (l₁.flatMap fun a => l₂.map fun b => g a b).sum =
      (l₂.map fun b => (l₁.map fun a => g a b).sum).sum := by
  induction l₁ with
  | nil =>
    rw [List.flatMap_nil, List.sum_nil]
    induction l₂ with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, zero_add, ih]
  | cons a t ih =>
    rw [List.flatMap_cons, List.sum_append, ih]
    have harg : (fun b : β => ((a :: t).map fun a' => g a' b).sum) =
        (fun b : β => g a b + (t.map fun a' => g a' b).sum) := by
      ext b
      simp only [List.map_cons, List.sum_cons]
    rw [harg, list_map_add_sum]

private theorem finset_univ_toList_map_sum {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → M) :
    ((Finset.univ : Finset α).toList.map f).sum = ∑ x : α, f x := by
  change ((Finset.univ : Finset α).toList.map f).sum =
    ((Finset.univ : Finset α).val.map f).sum
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

/-! ### Planar geometry and error boxes -/

/-- Planar Euclidean inner product `u.1 * v.1 + u.2 * v.2` on `ℝ × ℝ`. -/
@[expose] def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Planar `ℓ₁` norm `|u.1| + |u.2|` on `ℝ × ℝ`. -/
@[expose] def l1Norm (u : ℝ × ℝ) : ℝ := |u.1| + |u.2|

/-- Squared planar Euclidean distance `(p.1 - q.1)^2 + (p.2 - q.2)^2` on `ℝ × ℝ`. -/
@[expose] def euclidDistSq (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Planar Euclidean distance `√((p.1 - q.1)^2 + (p.2 - q.2)^2)` on `ℝ × ℝ`. -/
@[expose] noncomputable def euclidDist (p q : ℝ × ℝ) : ℝ := Real.sqrt (euclidDistSq p q)

/-- Coordinate-wise (Hadamard) product `(u.1 * v.1, u.2 * v.2)` on `ℝ × ℝ`. -/
@[expose] def hadamard (u v : ℝ × ℝ) : ℝ × ℝ := (u.1 * v.1, u.2 * v.2)

/-- Closed planar `ℓ_∞` error box `E_δ = [-δ, δ]²` ([SteinbergerZhang2026], Section 2, p. 2). -/
@[expose] def errBox (δ : ℝ) : Set (ℝ × ℝ) := {p | |p.1| ≤ δ ∧ |p.2| ≤ δ}

@[simp, scoped grind =]
theorem dot2_def (u v : ℝ × ℝ) : dot2 u v = u.1 * v.1 + u.2 * v.2 := rfl

@[simp, scoped grind =]
theorem l1Norm_def (u : ℝ × ℝ) : l1Norm u = |u.1| + |u.2| := rfl

@[simp, scoped grind =]
theorem euclidDistSq_def (p q : ℝ × ℝ) : euclidDistSq p q = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := rfl

@[simp, scoped grind =]
theorem hadamard_fst (u v : ℝ × ℝ) : (hadamard u v).1 = u.1 * v.1 := rfl

@[simp, scoped grind =]
theorem hadamard_snd (u v : ℝ × ℝ) : (hadamard u v).2 = u.2 * v.2 := rfl

@[simp, scoped grind =]
theorem mem_errBox {δ : ℝ} {p : ℝ × ℝ} : p ∈ errBox δ ↔ |p.1| ≤ δ ∧ |p.2| ≤ δ := Iff.rfl

/-- Planar 2D determinant `a.1 * b.2 - a.2 * b.1`. -/
@[expose] def det2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

@[simp, scoped grind =]
theorem det2_def (a b : ℝ × ℝ) : det2 a b = a.1 * b.2 - a.2 * b.1 := rfl

/-- The 2D determinant of a vector with itself vanishes. -/
theorem det2_self (v : ℝ × ℝ) : det2 v v = 0 := by
  simp only [det2_def]
  ring

/-- Slope preorder `a.2 / a.1 ≤ b.2 / b.1` written division-free as `a.2 * b.1 ≤ b.2 * a.1`. -/
@[expose] def slopeLe (a b : ℝ × ℝ) : Prop := a.2 * b.1 ≤ b.2 * a.1

/-- `dot2` is symmetric. -/
theorem dot2_comm (u v : ℝ × ℝ) : dot2 u v = dot2 v u := by
  simp only [dot2_def]
  ring

/-- `dot2` is additive in the right argument. -/
theorem dot2_add_right (u v w : ℝ × ℝ) : dot2 u (v + w) = dot2 u v + dot2 u w := by
  simp only [dot2_def, Prod.fst_add, Prod.snd_add]
  ring

/-- `dot2` pulls out scalar multiplication on the right. -/
theorem dot2_smul_right (u v : ℝ × ℝ) (c : ℝ) : dot2 u (c • v) = c * dot2 u v := by
  simp only [dot2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- `dot2` distributes over finite sums in the right argument. -/
theorem dot2_sum_right {ι : Type*} (u : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    dot2 u (∑ i ∈ s, f i) = ∑ i ∈ s, dot2 u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, dot2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dot2_add_right, ih, Finset.sum_insert ha]

/-- `hadamard` is commutative. -/
theorem hadamard_comm (u v : ℝ × ℝ) : hadamard u v = hadamard v u := by
  ext <;> simp only [hadamard_fst, hadamard_snd, mul_comm]

/-- `hadamard` is associative. -/
theorem hadamard_assoc (u v w : ℝ × ℝ) : hadamard (hadamard u v) w = hadamard u (hadamard v w) := by
  ext <;> simp only [hadamard_fst, hadamard_snd, mul_assoc]

/-- Adjointness of `dot2` and `hadamard`: `dot2 u (hadamard a b) = dot2 (hadamard u b) a`. -/
theorem dot2_hadamard (u a b : ℝ × ℝ) : dot2 u (hadamard a b) = dot2 (hadamard u b) a := by
  simp only [dot2_def, hadamard_fst, hadamard_snd]
  ring

/-- `euclidDistSq` is nonnegative. -/
theorem euclidDistSq_nonneg (p q : ℝ × ℝ) : 0 ≤ euclidDistSq p q := by
  simp only [euclidDistSq_def]
  positivity

/-- `euclidDist` is nonnegative. -/
theorem euclidDist_nonneg (p q : ℝ × ℝ) : 0 ≤ euclidDist p q :=
  Real.sqrt_nonneg _

/-- `euclidDist p p = 0`. -/
@[simp, scoped grind =]
theorem euclidDist_self (p : ℝ × ℝ) : euclidDist p p = 0 := by
  simp only [euclidDist, euclidDistSq_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_zero]

/-- `euclidDist` is symmetric. -/
theorem euclidDist_comm (p q : ℝ × ℝ) : euclidDist p q = euclidDist q p := by
  unfold euclidDist
  congr 1
  simp only [euclidDistSq_def]
  ring

/-- Squaring `euclidDist` recovers `euclidDistSq`. -/
theorem sq_euclidDist (p q : ℝ × ℝ) : euclidDist p q ^ 2 = euclidDistSq p q :=
  Real.sq_sqrt (euclidDistSq_nonneg p q)

/-- Cauchy–Schwarz inequality in `ℝ²`. -/
theorem dot2_le_euclid_mul (a b : ℝ × ℝ) :
    dot2 a b ≤ Real.sqrt (a.1 ^ 2 + a.2 ^ 2) * Real.sqrt (b.1 ^ 2 + b.2 ^ 2) := by
  have ha : 0 ≤ a.1 ^ 2 + a.2 ^ 2 := by positivity
  have hb : 0 ≤ b.1 ^ 2 + b.2 ^ 2 := by positivity
  rw [← Real.sqrt_mul ha]
  refine Real.le_sqrt_of_sq_le ?_
  have hlag : (a.1 * b.1 + a.2 * b.2) ^ 2 + (a.1 * b.2 - a.2 * b.1) ^ 2 =
      (a.1 ^ 2 + a.2 ^ 2) * (b.1 ^ 2 + b.2 ^ 2) := by ring
  simp only [dot2_def]
  nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]

/-- Triangle inequality for planar Euclidean distance `euclidDist`. -/
theorem euclidDist_triangle (p q r : ℝ × ℝ) :
    euclidDist p r ≤ euclidDist p q + euclidDist q r := by
  have hcs := dot2_le_euclid_mul (p.1 - q.1, p.2 - q.2) (q.1 - r.1, q.2 - r.2)
  have hsq : euclidDistSq p r ≤ (euclidDist p q + euclidDist q r) ^ 2 := by
    have h1 := sq_euclidDist p q
    have h2 := sq_euclidDist q r
    simp only [euclidDistSq_def] at h1 h2 ⊢
    simp only [dot2_def] at hcs
    have h3 : (p.1 - r.1) ^ 2 + (p.2 - r.2) ^ 2 =
        ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) + ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2) +
        2 * ((p.1 - q.1) * (q.1 - r.1) + (p.2 - q.2) * (q.2 - r.2)) := by ring
    unfold euclidDist at h1 h2 ⊢
    simp only [euclidDistSq_def] at h1 h2 ⊢
    nlinarith
  calc euclidDist p r
      = Real.sqrt (euclidDistSq p r) := rfl
    _ ≤ Real.sqrt ((euclidDist p q + euclidDist q r) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = euclidDist p q + euclidDist q r :=
        Real.sqrt_sq (add_nonneg (euclidDist_nonneg p q) (euclidDist_nonneg q r))

/-- Coordinate gap bounds by planar Euclidean distance. -/
theorem abs_sub_fst_le_euclidDist (p q : ℝ × ℝ) : |p.1 - q.1| ≤ euclidDist p q := by
  rw [euclidDist, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by simp only [euclidDistSq_def]; nlinarith [sq_nonneg (p.2 - q.2)])

/-- Second-coordinate gap bound by planar Euclidean distance. -/
theorem abs_sub_snd_le_euclidDist (p q : ℝ × ℝ) : |p.2 - q.2| ≤ euclidDist p q := by
  rw [euclidDist, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by simp only [euclidDistSq_def]; nlinarith [sq_nonneg (p.1 - q.1)])

/-- The error box `errBox δ` is convex for every `δ : ℝ`. -/
theorem convex_errBox (δ : ℝ) : Convex ℝ (errBox δ) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_errBox, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · calc |a * x.1 + b * y.1| ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
      _ = a * |x.1| + b * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * δ + b * δ := by gcongr; exacts [hx.1, hy.1]
      _ = (a + b) * δ := by ring
      _ = δ := by rw [hab, one_mul]
  · calc |a * x.2 + b * y.2| ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
      _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * δ + b * δ := by gcongr; exacts [hx.2, hy.2]
      _ = (a + b) * δ := by ring
      _ = δ := by rw [hab, one_mul]

/-- Zero lies in `errBox δ` whenever `0 ≤ δ`. -/
theorem zero_mem_errBox {δ : ℝ} (hδ : 0 ≤ δ) : (0, 0) ∈ errBox δ := by
  simp only [mem_errBox, abs_zero, hδ, and_self]

/-- Minkowski sum of two error boxes: `errBox δ₁ + errBox δ₂ = errBox (δ₁ + δ₂)`. -/
theorem errBox_add_errBox {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) :
    errBox δ₁ + errBox δ₂ = errBox (δ₁ + δ₂) := by
  ext p
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp only [mem_errBox, Prod.fst_add, Prod.snd_add]
    exact ⟨(abs_add_le a.1 b.1).trans (add_le_add ha.1 hb.1),
      (abs_add_le a.2 b.2).trans (add_le_add ha.2 hb.2)⟩
  · intro hp
    by_cases hsum : δ₁ + δ₂ = 0
    · have h10 : δ₁ = 0 := by linarith
      have h20 : δ₂ = 0 := by linarith
      have hp1 : p.1 = 0 := abs_nonpos_iff.mp (by simpa [hsum] using hp.1)
      have hp2 : p.2 = 0 := abs_nonpos_iff.mp (by simpa [hsum] using hp.2)
      refine ⟨(0, 0), zero_mem_errBox h₁, (0, 0), zero_mem_errBox h₂, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, hp1, hp2]
    · have hpos : 0 < δ₁ + δ₂ := lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm hsum)
      set t₁ : ℝ := δ₁ / (δ₁ + δ₂)
      set t₂ : ℝ := δ₂ / (δ₁ + δ₂)
      have ht1 : 0 ≤ t₁ := div_nonneg h₁ hpos.le
      have ht2 : 0 ≤ t₂ := div_nonneg h₂ hpos.le
      refine ⟨t₁ • p, ?_, t₂ • p, ?_, ?_⟩
      · simp only [mem_errBox, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
          abs_of_nonneg ht1]
        refine ⟨?_, ?_⟩
        · calc t₁ * |p.1| ≤ t₁ * (δ₁ + δ₂) := mul_le_mul_of_nonneg_left hp.1 ht1
            _ = δ₁ := div_mul_cancel₀ δ₁ hpos.ne'
        · calc t₁ * |p.2| ≤ t₁ * (δ₁ + δ₂) := mul_le_mul_of_nonneg_left hp.2 ht1
            _ = δ₁ := div_mul_cancel₀ δ₁ hpos.ne'
      · simp only [mem_errBox, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
          abs_of_nonneg ht2]
        refine ⟨?_, ?_⟩
        · calc t₂ * |p.1| ≤ t₂ * (δ₁ + δ₂) := mul_le_mul_of_nonneg_left hp.1 ht2
            _ = δ₂ := div_mul_cancel₀ δ₂ hpos.ne'
        · calc t₂ * |p.2| ≤ t₂ * (δ₁ + δ₂) := mul_le_mul_of_nonneg_left hp.2 ht2
            _ = δ₂ := div_mul_cancel₀ δ₂ hpos.ne'
      · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          ← add_mul, t₁, t₂, ← add_div, div_self hpos.ne', one_mul]

/-- Support bound on `errBox δ`: `dot2 u e ≤ δ * l1Norm u`. -/
theorem dot2_le_of_mem_errBox {δ : ℝ} {e : ℝ × ℝ} (he : e ∈ errBox δ) (u : ℝ × ℝ) :
    dot2 u e ≤ δ * l1Norm u := by
  simp only [dot2_def, l1Norm_def]
  have hmul : ∀ x y : ℝ, |y| ≤ δ → x * y ≤ |x| * δ := fun x y hy =>
    (le_abs_self (x * y)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  linarith [hmul u.1 e.1 he.1, hmul u.2 e.2 he.2]

/-- The support bound `δ * l1Norm u` is attained at a corner of `errBox δ`. -/
theorem exists_mem_errBox_dot2_eq {δ : ℝ} (hδ : 0 ≤ δ) (u : ℝ × ℝ) :
    ∃ e ∈ errBox δ, dot2 u e = δ * l1Norm u := by
  refine ⟨(if 0 ≤ u.1 then δ else -δ, if 0 ≤ u.2 then δ else -δ), ?_, ?_⟩
  · simp only [mem_errBox]
    constructor <;> split_ifs <;> simp only [abs_neg, abs_of_nonneg hδ, le_rfl]
  · simp only [dot2_def, l1Norm_def]
    by_cases h1 : 0 ≤ u.1 <;> by_cases h2 : 0 ≤ u.2
    · simp only [h1, h2, ↓reduceIte, abs_of_nonneg h1, abs_of_nonneg h2]; ring
    · simp only [h1, h2, ↓reduceIte, abs_of_nonneg h1, abs_of_neg (lt_of_not_ge h2)]; ring
    · simp only [h1, h2, ↓reduceIte, abs_of_neg (lt_of_not_ge h1), abs_of_nonneg h2]; ring
    · simp only [h1, h2, ↓reduceIte, abs_of_neg (lt_of_not_ge h1),
        abs_of_neg (lt_of_not_ge h2)]; ring

/-! ### Probability Lorenz polygons -/

/-- A probability Lorenz polygon specified by a finite list of nonnegative planar edge generators
summing to `(1, 1)` ([SteinbergerZhang2026], Sections 2–3, pp. 2–3). -/
structure LorenzPolygon where
  /-- Nonnegative edge generator vectors `v₁, …, vᵣ ∈ ℝ≥0²`. -/
  gens : List (ℝ × ℝ)
  /-- Every generator has nonnegative coordinates. -/
  nonneg : ∀ v ∈ gens, 0 ≤ v.1 ∧ 0 ≤ v.2
  /-- The generators sum to `(1, 1)`. -/
  sum_eq : gens.sum = (1, 1)

namespace LorenzPolygon

/-- The trivial diagonal probability Lorenz polygon with single generator `[(1, 1)]`. -/
@[expose] def one : LorenzPolygon where
  gens := [(1, 1)]
  nonneg := by
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact ⟨zero_le_one, zero_le_one⟩
  sum_eq := by simp only [List.sum_cons, List.sum_nil, add_zero]

/-- Sum of `L.gens` written as an indexed `Fin` sum equals `(1, 1)`. -/
theorem sum_fin_gens (L : LorenzPolygon) :
    ∑ i : Fin L.gens.length, L.gens[i] = (1, 1) := by
  rw [← list_sum_eq_fin_sum, L.sum_eq]

/-- First coordinates of `L.gens` sum to `1`. -/
theorem sum_gens_fst (L : LorenzPolygon) :
    ∑ i : Fin L.gens.length, (L.gens[i]).1 = 1 := by
  have h := congrArg Prod.fst L.sum_fin_gens
  simpa only [Prod.fst_sum] using h

/-- Second coordinates of `L.gens` sum to `1`. -/
theorem sum_gens_snd (L : LorenzPolygon) :
    ∑ i : Fin L.gens.length, (L.gens[i]).2 = 1 := by
  have h := congrArg Prod.snd L.sum_fin_gens
  simpa only [Prod.snd_sum] using h

/-- Every indexed generator has nonnegative first coordinate. -/
theorem gen_fst_nonneg (L : LorenzPolygon) (i : Fin L.gens.length) : 0 ≤ (L.gens[i]).1 :=
  (L.nonneg _ (List.getElem_mem i.isLt)).1

/-- Every indexed generator has nonnegative second coordinate. -/
theorem gen_snd_nonneg (L : LorenzPolygon) (i : Fin L.gens.length) : 0 ≤ (L.gens[i]).2 :=
  (L.nonneg _ (List.getElem_mem i.isLt)).2

/-- Every probability Lorenz polygon has at least one generator. -/
theorem one_le_gens_length (L : LorenzPolygon) : 1 ≤ L.gens.length := by
  by_contra h
  have h0 : L.gens.length = 0 := by omega
  have hnil : L.gens = [] := List.eq_nil_of_length_eq_zero h0
  have hsum := L.sum_eq
  rw [hnil, List.sum_nil] at hsum
  exact zero_ne_one (congrArg Prod.fst hsum)

/-- The Minkowski-sum zonotope `∑ᵢ [0, vᵢ]` of a probability Lorenz polygon. -/
@[expose] def hull (L : LorenzPolygon) : Set (ℝ × ℝ) :=
  { p | ∃ c : Fin L.gens.length → ℝ,
      (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ p = ∑ i, c i • L.gens[i] }

/-- Any `[0, 1]`-weighted combination of generators lies in `L.hull`. -/
theorem sum_smul_mem_hull (L : LorenzPolygon) {c : Fin L.gens.length → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    ∑ i, c i • L.gens[i] ∈ L.hull :=
  ⟨c, hc, rfl⟩

/-- `(0, 0)` belongs to `L.hull`. -/
theorem zero_mem_hull (L : LorenzPolygon) : (0, 0) ∈ L.hull :=
  ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp only [zero_smul, Finset.sum_const_zero]; rfl⟩

/-- `(1, 1)` belongs to `L.hull`. -/
theorem one_mem_hull (L : LorenzPolygon) : (1, 1) ∈ L.hull :=
  ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, by simp only [one_smul, sum_fin_gens]⟩

/-- Every point of `L.hull` lies in the unit square `[0, 1]²`. -/
theorem mem_unitSquare_of_mem_hull {L : LorenzPolygon} {p : ℝ × ℝ} (hp : p ∈ L.hull) :
    0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rcases hp with ⟨c, hc, rfl⟩
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hle : ∀ g : Fin L.gens.length → ℝ, (∀ i, 0 ≤ g i) → (∑ i, g i) = 1 →
      (∑ i, c i * g i) ≤ 1 := fun g hg hsum =>
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i).2 (hg i)).trans (by
      simpa only [one_mul] using hsum.le)
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hc i).1 (L.gen_fst_nonneg i),
    hle _ L.gen_fst_nonneg L.sum_gens_fst,
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i).1 (L.gen_snd_nonneg i),
    hle _ L.gen_snd_nonneg L.sum_gens_snd⟩

/-- Central symmetry of `L.hull` about `(1/2, 1/2)`. -/
theorem mem_hull_symm_iff (L : LorenzPolygon) (p : ℝ × ℝ) :
    p ∈ L.hull ↔ (1 - p.1, 1 - p.2) ∈ L.hull := by
  have hsymm : ∀ q : ℝ × ℝ, q ∈ L.hull → (1 - q.1, 1 - q.2) ∈ L.hull := by
    rintro q ⟨c, hc, rfl⟩
    refine ⟨fun i => 1 - c i, fun i => ⟨by linarith [(hc i).2], by linarith [(hc i).1]⟩, ?_⟩
    ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, sub_mul, one_mul, Finset.sum_sub_distrib,
        sum_gens_fst]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, sub_mul, one_mul, Finset.sum_sub_distrib,
        sum_gens_snd]
  refine ⟨hsymm p, fun h => ?_⟩
  have h2 := hsymm (1 - p.1, 1 - p.2) h
  have heq : (1 - (1 - p.1), 1 - (1 - p.2)) = p := by ext <;> ring
  rwa [heq] at h2

/-- `L.hull` is convex. -/
theorem convex_hull (L : LorenzPolygon) : Convex ℝ L.hull := by
  rintro x ⟨cx, hcx, rfl⟩ y ⟨cy, hcy, rfl⟩ a b ha hb hab
  refine ⟨fun i => a * cx i + b * cy i, fun i => ?_, ?_⟩
  · exact ⟨by nlinarith [(hcx i).1, (hcy i).1], by nlinarith [(hcx i).2, (hcy i).2]⟩
  · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, mul_smul]

/-- `L.hull` is compact in `ℝ × ℝ`. -/
theorem isCompact_hull (L : LorenzPolygon) : IsCompact L.hull := by
  let box : Set (Fin L.gens.length → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  let f : (Fin L.gens.length → ℝ) → ℝ × ℝ := fun c => ∑ i, c i • L.gens[i]
  have hf : Continuous f := by
    unfold f
    fun_prop
  have himg : f '' box = L.hull := by
    ext p
    simp only [Set.mem_image, box, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, hull,
      Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨c, hc, hcp⟩ => ⟨c, hc, hcp.symm⟩, fun ⟨c, hc, hcp⟩ => ⟨c, hc, hcp.symm⟩⟩
  rw [← himg]
  exact hbox.image hf

/-- `L.hull` is closed in `ℝ × ℝ`. -/
theorem isClosed_hull (L : LorenzPolygon) : IsClosed L.hull :=
  L.isCompact_hull.isClosed

/-! ### Euclidean projection onto convex sets and Lorenz polygons -/

/-- Variational inequality characterizing Euclidean projection onto a convex set `S ⊆ ℝ²`. -/
theorem isMin_euclidDistSq_iff_dot2_le {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {t p : ℝ × ℝ}
    (hp : p ∈ S) :
    (∀ r ∈ S, euclidDistSq t p ≤ euclidDistSq t r) ↔ ∀ r ∈ S, dot2 (t - p) (r - p) ≤ 0 := by
  constructor
  · intro hmin r hr
    by_contra hpos
    push Not at hpos
    have hneq : 0 < euclidDistSq r p := by
      have h0 := euclidDistSq_nonneg r p
      rcases h0.eq_or_lt with hEq | hLt
      · exfalso
        have h1 : r.1 - p.1 = 0 := by
          simp only [euclidDistSq_def] at hEq
          nlinarith [sq_nonneg (r.1 - p.1), sq_nonneg (r.2 - p.2)]
        have h2 : r.2 - p.2 = 0 := by
          simp only [euclidDistSq_def] at hEq
          nlinarith [sq_nonneg (r.1 - p.1), sq_nonneg (r.2 - p.2)]
        simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, h1, h2, mul_zero, add_zero] at hpos
        exact lt_irrefl 0 hpos
      · exact hLt
    set ε : ℝ := min 1 (dot2 (t - p) (r - p) / euclidDistSq r p)
    have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hpos hneq)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε * euclidDistSq r p ≤ dot2 (t - p) (r - p) :=
      (le_div_iff₀ hneq).mp (min_le_right _ _)
    have hmem : (1 - ε) • p + ε • r ∈ S := hS hp hr (by linarith) hε0.le (by ring)
    have hle := hmin _ hmem
    have hexp : euclidDistSq t ((1 - ε) • p + ε • r) =
        euclidDistSq t p - 2 * ε * dot2 (t - p) (r - p) + ε ^ 2 * euclidDistSq r p := by
      simp only [euclidDistSq_def, dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    rw [hexp] at hle
    nlinarith
  · intro hdot r hr
    have hd := hdot r hr
    have hexp : euclidDistSq t r =
        euclidDistSq t p + euclidDistSq r p - 2 * dot2 (t - p) (r - p) := by
      simp only [euclidDistSq_def, dot2_def, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hexp]
    nlinarith [euclidDistSq_nonneg r p]

/-- Uniqueness of Euclidean projection onto a convex set `S ⊆ ℝ²`. -/
theorem eq_of_isMin_euclidDistSq {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {t p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (h₁ : ∀ r ∈ S, euclidDistSq t p₁ ≤ euclidDistSq t r)
    (h₂ : ∀ r ∈ S, euclidDistSq t p₂ ≤ euclidDistSq t r) : p₁ = p₂ := by
  have hd1 := (isMin_euclidDistSq_iff_dot2_le hS hp₁).mp h₁ p₂ hp₂
  have hd2 := (isMin_euclidDistSq_iff_dot2_le hS hp₂).mp h₂ p₁ hp₁
  have hsum : euclidDistSq p₁ p₂ = dot2 (t - p₁) (p₂ - p₁) + dot2 (t - p₂) (p₁ - p₂) := by
    simp only [euclidDistSq_def, dot2_def, Prod.fst_sub, Prod.snd_sub]
    ring
  have hzero : euclidDistSq p₁ p₂ = 0 := le_antisymm (by linarith) (euclidDistSq_nonneg p₁ p₂)
  simp only [euclidDistSq_def] at hzero
  ext
  · nlinarith [sq_nonneg (p₁.1 - p₂.1), sq_nonneg (p₁.2 - p₂.2)]
  · nlinarith [sq_nonneg (p₁.1 - p₂.1), sq_nonneg (p₁.2 - p₂.2)]

/-- Nonexpansiveness of Euclidean projection onto any convex set `S ⊆ ℝ²`. -/
theorem euclidDist_le_of_isMin {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {t₁ t₂ p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (h₁ : ∀ r ∈ S, euclidDistSq t₁ p₁ ≤ euclidDistSq t₁ r)
    (h₂ : ∀ r ∈ S, euclidDistSq t₂ p₂ ≤ euclidDistSq t₂ r) :
    euclidDist p₁ p₂ ≤ euclidDist t₁ t₂ := by
  have hd1 := (isMin_euclidDistSq_iff_dot2_le hS hp₁).mp h₁ p₂ hp₂
  have hd2 := (isMin_euclidDistSq_iff_dot2_le hS hp₂).mp h₂ p₁ hp₁
  have hineq : euclidDistSq p₁ p₂ ≤ dot2 (t₁ - t₂) (p₁ - p₂) := by
    simp only [euclidDistSq_def, dot2_def, Prod.fst_sub, Prod.snd_sub] at hd1 hd2 ⊢
    linarith
  have hcs := dot2_le_euclid_mul (t₁ - t₂) (p₁ - p₂)
  have hsq : euclidDist p₁ p₂ ^ 2 ≤ euclidDist t₁ t₂ * euclidDist p₁ p₂ := by
    rw [sq_euclidDist]
    refine hineq.trans ?_
    simpa only [euclidDist, euclidDistSq_def, Prod.fst_sub, Prod.snd_sub] using hcs
  by_cases h0 : euclidDist p₁ p₂ = 0
  · rw [h0]
    exact euclidDist_nonneg t₁ t₂
  · have hpos : 0 < euclidDist p₁ p₂ := lt_of_le_of_ne (euclidDist_nonneg p₁ p₂) (Ne.symm h0)
    nlinarith

/-- Existence of a Euclidean closest point in `L.hull`. -/
theorem exists_dist_min_lorenzPolygon (L : LorenzPolygon) (t : ℝ × ℝ) :
    ∃ p ∈ L.hull, ∀ r ∈ L.hull, euclidDistSq t p ≤ euclidDistSq t r := by
  have hcont : ContinuousOn (fun r => euclidDistSq t r) L.hull := by
    unfold euclidDistSq
    fun_prop
  obtain ⟨p, hp, hmin⟩ := L.isCompact_hull.exists_isMinOn ⟨(0, 0), L.zero_mem_hull⟩ hcont
  exact ⟨p, hp, fun r hr => hmin hr⟩

/-- Euclidean projection `π_L(t)` onto a probability Lorenz polygon `L`. -/
noncomputable def euclidProj (L : LorenzPolygon) (t : ℝ × ℝ) : ℝ × ℝ :=
  Classical.choose (L.exists_dist_min_lorenzPolygon t)

/-- `L.euclidProj t` belongs to `L.hull`. -/
theorem euclidProj_mem (L : LorenzPolygon) (t : ℝ × ℝ) : L.euclidProj t ∈ L.hull :=
  (Classical.choose_spec (L.exists_dist_min_lorenzPolygon t)).1

/-- `L.euclidProj t` minimizes squared Euclidean distance to `t` over `L.hull`. -/
theorem euclidProj_isMin (L : LorenzPolygon) (t : ℝ × ℝ) :
    ∀ r ∈ L.hull, euclidDistSq t (L.euclidProj t) ≤ euclidDistSq t r :=
  (Classical.choose_spec (L.exists_dist_min_lorenzPolygon t)).2

/-- Any minimizer of `euclidDistSq t` in `L.hull` equals `L.euclidProj t`. -/
theorem euclidProj_eq_of_isMin (L : LorenzPolygon) {t p : ℝ × ℝ} (hp : p ∈ L.hull)
    (hmin : ∀ r ∈ L.hull, euclidDistSq t p ≤ euclidDistSq t r) :
    L.euclidProj t = p :=
  eq_of_isMin_euclidDistSq L.convex_hull (L.euclidProj_mem t) hp (L.euclidProj_isMin t) hmin

/-- Variational inequality characterization of `L.euclidProj t`. -/
theorem euclidProj_eq_of_dot2_le (L : LorenzPolygon) {t p : ℝ × ℝ} (hp : p ∈ L.hull)
    (hdot : ∀ r ∈ L.hull, dot2 (t - p) (r - p) ≤ 0) :
    L.euclidProj t = p :=
  L.euclidProj_eq_of_isMin hp ((isMin_euclidDistSq_iff_dot2_le L.convex_hull hp).mpr hdot)

/-- `L.euclidProj` fixes every point of `L.hull`. -/
theorem euclidProj_eq_self_of_mem (L : LorenzPolygon) {t : ℝ × ℝ} (ht : t ∈ L.hull) :
    L.euclidProj t = t :=
  L.euclidProj_eq_of_isMin ht fun r _ => by
    simp only [euclidDistSq_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    positivity

/-- `L.euclidProj` is `1`-Lipschitz in planar Euclidean distance. -/
theorem euclidProj_nonexpansive (L : LorenzPolygon) (t₁ t₂ : ℝ × ℝ) :
    euclidDist (L.euclidProj t₁) (L.euclidProj t₂) ≤ euclidDist t₁ t₂ :=
  euclidDist_le_of_isMin L.convex_hull (L.euclidProj_mem t₁) (L.euclidProj_mem t₂)
    (L.euclidProj_isMin t₁) (L.euclidProj_isMin t₂)

/-- Projection onto `L.hull` does not increase Euclidean distance to any point `r ∈ L.hull`. -/
theorem euclidProj_dist_le (L : LorenzPolygon) (t : ℝ × ℝ) {r : ℝ × ℝ} (hr : r ∈ L.hull) :
    euclidDist (L.euclidProj t) r ≤ euclidDist t r := by
  simpa only [L.euclidProj_eq_self_of_mem hr] using L.euclidProj_nonexpansive t r

/-! ### Support functions and Farkas characterization -/

/-- Support function `h_L(u) = ∑ᵢ max(0, ⟨u, vᵢ⟩)` of a probability Lorenz polygon. -/
@[expose] def supportFn (L : LorenzPolygon) (u : ℝ × ℝ) : ℝ :=
  ∑ i : Fin L.gens.length, max 0 (dot2 u L.gens[i])

/-- Every point `p ∈ L.hull` satisfies `dot2 u p ≤ L.supportFn u`. -/
theorem dot2_le_supportFn (L : LorenzPolygon) {p : ℝ × ℝ} (hp : p ∈ L.hull) (u : ℝ × ℝ) :
    dot2 u p ≤ L.supportFn u := by
  rcases hp with ⟨c, hc, rfl⟩
  rw [dot2_sum_right]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [dot2_smul_right]
  by_cases h : 0 ≤ dot2 u L.gens[i]
  · rw [max_eq_right h]
    exact mul_le_of_le_one_left h (hc i).2
  · rw [max_eq_left (le_of_not_ge h)]
    exact mul_nonpos_of_nonneg_of_nonpos (hc i).1 (le_of_not_ge h)

/-- The support function `L.supportFn u` is attained by a vertex of `L.hull`. -/
theorem exists_mem_hull_dot2_eq_supportFn (L : LorenzPolygon) (u : ℝ × ℝ) :
    ∃ p ∈ L.hull, dot2 u p = L.supportFn u := by
  let c : Fin L.gens.length → ℝ := fun i => if 0 ≤ dot2 u L.gens[i] then 1 else 0
  refine ⟨∑ i, c i • L.gens[i], L.sum_smul_mem_hull fun i => ?_, ?_⟩
  · dsimp only [c]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · rw [dot2_sum_right, supportFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dot2_smul_right]
    dsimp only [c]
    split_ifs with h
    · rw [one_mul, max_eq_right h]
    · rw [zero_mul, max_eq_left (le_of_not_ge h)]

/-- Positive homogeneity of `L.supportFn`. -/
theorem supportFn_smul (L : LorenzPolygon) {c : ℝ} (hc : 0 ≤ c) (u : ℝ × ℝ) :
    L.supportFn (c • u) = c * L.supportFn u := by
  simp only [supportFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdot : dot2 (c • u) L.gens[i] = c * dot2 u L.gens[i] := by
    simp only [dot2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hdot, mul_max_of_nonneg _ _ hc, mul_zero]

/-- Exact Farkas characterization of membership in `L.hull + errBox δ`. -/
theorem mem_hull_add_errBox_iff_forall_dot2_le (L : LorenzPolygon) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : ℝ × ℝ) :
    p ∈ L.hull + errBox δ ↔ ∀ u : ℝ × ℝ, dot2 u p ≤ L.supportFn u + δ * l1Norm u := by
  constructor
  · rintro ⟨a, ha, e, he, rfl⟩ u
    rw [dot2_add_right]
    exact add_le_add (L.dot2_le_supportFn ha u) (dot2_le_of_mem_errBox he u)
  · intro hsup
    set r := L.gens.length
    let A : Matrix (Fin r ⊕ Fin r ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2) (Fin r ⊕ Fin 2) ℝ :=
      Matrix.of fun row col =>
        match row, col with
        | .inl i, .inl j => if i = j then -1 else 0
        | .inr (.inl i), .inl j => if i = j then 1 else 0
        | .inr (.inr (.inl k)), .inr l => if k = l then -1 else 0
        | .inr (.inr (.inr (.inl k))), .inr l => if k = l then 1 else 0
        | .inr (.inr (.inr (.inr (.inl k)))), .inl j =>
            if k = 0 then (L.gens[j]).1 else (L.gens[j]).2
        | .inr (.inr (.inr (.inr (.inl k)))), .inr l => if k = l then 1 else 0
        | .inr (.inr (.inr (.inr (.inr k)))), .inl j =>
            if k = 0 then -(L.gens[j]).1 else -(L.gens[j]).2
        | .inr (.inr (.inr (.inr (.inr k)))), .inr l => if k = l then -1 else 0
        | _, _ => 0
    let b : (Fin r ⊕ Fin r ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2) → ℝ := fun row =>
      match row with
      | .inl _ => 0
      | .inr (.inl _) => 1
      | .inr (.inr (.inl _)) => δ
      | .inr (.inr (.inr (.inl _))) => δ
      | .inr (.inr (.inr (.inr (.inl k)))) => if k = 0 then p.1 else p.2
      | .inr (.inr (.inr (.inr (.inr k)))) => if k = 0 then -p.1 else -p.2
    have hfeas : ∃ x, A *ᵥ x ≤ b := by
      rw [Matrix.exists_mulVec_le_iff]
      intro y hy hyA
      have hy' : ∀ idx, 0 ≤ y idx := fun idx => hy idx
      let u : ℝ × ℝ :=
        (y (.inr (.inr (.inr (.inr (.inr 0))))) - y (.inr (.inr (.inr (.inr (.inl 0))))),
         y (.inr (.inr (.inr (.inr (.inr 1))))) - y (.inr (.inr (.inr (.inr (.inl 1))))))
      have hcol_c : ∀ j : Fin r,
          y (.inr (.inl j)) - y (.inl j) = dot2 u L.gens[j] := by
        intro j
        have hj := congrFun hyA (.inl j)
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, A,
          Matrix.of_apply, Pi.zero_apply, mul_ite, mul_zero, mul_one, mul_neg,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, add_zero, zero_add] at hj
        simp only [dot2_def, u]
        linarith
      have hcol_e : ∀ k : Fin 2,
          y (.inr (.inr (.inr (.inl k)))) - y (.inr (.inr (.inl k))) =
            if k = 0 then u.1 else u.2 := by
        intro k
        have hk := congrFun hyA (.inr k)
        fin_cases k
        · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, A,
            Matrix.of_apply, Pi.zero_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_zero, mul_one, mul_neg,
            Finset.sum_const_zero, add_zero, zero_add] at hk
          simp only [Fin.zero_eta, ↓reduceIte, u]
          linarith
        · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, A,
            Matrix.of_apply, Pi.zero_apply, Fin.mk_one, Fin.isValue, ↓reduceIte,
            Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, mul_zero, mul_one, mul_neg,
            Finset.sum_const_zero, zero_add] at hk
          change y (.inr (.inr (.inr (.inl 1)))) - y (.inr (.inr (.inl 1))) = u.2
          simp only [u]
          linarith
      have hβ : ∀ j : Fin r, max 0 (dot2 u L.gens[j]) ≤ y (.inr (.inl j)) := fun j =>
        max_le (hy' _) (by linarith [hy' (.inl j), hcol_c j])
      have hγ0 : |u.1| ≤ y (.inr (.inr (.inl 0))) + y (.inr (.inr (.inr (.inl 0)))) := by
        have h := hcol_e 0
        simp only [↓reduceIte] at h
        rw [abs_le]
        constructor <;> linarith [hy' (.inr (.inr (.inl 0))), hy' (.inr (.inr (.inr (.inl 0))))]
      have hγ1 : |u.2| ≤ y (.inr (.inr (.inl 1))) + y (.inr (.inr (.inr (.inl 1)))) := by
        have h := hcol_e 1
        simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at h
        rw [abs_le]
        constructor <;> linarith [hy' (.inr (.inr (.inl 1))), hy' (.inr (.inr (.inr (.inl 1))))]
      have hdot : y ⬝ᵥ b =
          (∑ j : Fin r, y (.inr (.inl j))) +
            δ * ((y (.inr (.inr (.inl 0))) + y (.inr (.inr (.inr (.inl 0))))) +
                 (y (.inr (.inr (.inl 1))) + y (.inr (.inr (.inr (.inl 1)))))) -
            dot2 u p := by
        simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, b, mul_zero, mul_one,
          Finset.sum_const_zero, zero_add, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, dot2_def, u]
        ring
      rw [hdot]
      have hsumβ : L.supportFn u ≤ ∑ j : Fin r, y (.inr (.inl j)) :=
        Finset.sum_le_sum fun j _ => hβ j
      have hsumγ : δ * l1Norm u ≤
          δ * ((y (.inr (.inr (.inl 0))) + y (.inr (.inr (.inr (.inl 0))))) +
               (y (.inr (.inr (.inl 1))) + y (.inr (.inr (.inr (.inl 1)))))) :=
        mul_le_mul_of_nonneg_left (by simp only [l1Norm_def]; linarith) hδ
      linarith [hsup u]
    obtain ⟨x, hx⟩ := hfeas
    refine ⟨∑ j : Fin r, x (.inl j) • L.gens[j], L.sum_smul_mem_hull fun j => ?_,
      (x (.inr 0), x (.inr 1)), ?_, ?_⟩
    · have h1 := hx (.inl j)
      have h2 := hx (.inr (.inl j))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply,
        ite_mul, zero_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, add_zero] at h1 h2
      exact ⟨by linarith, h2⟩
    · have h0l := hx (.inr (.inr (.inl 0)))
      have h0u := hx (.inr (.inr (.inr (.inl 0))))
      have h1l := hx (.inr (.inr (.inl 1)))
      have h1u := hx (.inr (.inr (.inr (.inl 1))))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply,
        ite_mul, zero_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, zero_add] at h0l h0u h1l h1u
      exact ⟨abs_le.mpr ⟨by linarith, h0u⟩, abs_le.mpr ⟨by linarith, h1u⟩⟩
    · have hp0u := hx (.inr (.inr (.inr (.inr (.inl 0)))))
      have hp0l := hx (.inr (.inr (.inr (.inr (.inr 0)))))
      have hp1u := hx (.inr (.inr (.inr (.inr (.inl 1)))))
      have hp1l := hx (.inr (.inr (.inr (.inr (.inr 1)))))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply,
        ite_mul, zero_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Fin.isValue] at hp0u hp0l hp1u hp1l
      ext
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
        have hcomm : ∑ j : Fin r, x (.inl j) * (L.gens[j]).1 =
            ∑ j : Fin r, (L.gens[j]).1 * x (.inl j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [Finset.sum_neg_distrib] at hp0l
        linarith
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
        have hcomm : ∑ j : Fin r, x (.inl j) * (L.gens[j]).2 =
            ∑ j : Fin r, (L.gens[j]).2 * x (.inl j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [Finset.sum_neg_distrib] at hp1l
        linarith

/-- Exact support-function characterization of membership in `L.hull`. -/
theorem mem_hull_iff_forall_dot2_le (L : LorenzPolygon) (p : ℝ × ℝ) :
    p ∈ L.hull ↔ ∀ u : ℝ × ℝ, dot2 u p ≤ L.supportFn u := by
  have h := L.mem_hull_add_errBox_iff_forall_dot2_le le_rfl p
  have herr0 : L.hull + errBox 0 = L.hull := by
    ext q
    constructor
    · rintro ⟨a, ha, e, he, rfl⟩
      have he1 : e.1 = 0 := abs_nonpos_iff.mp he.1
      have he2 : e.2 = 0 := abs_nonpos_iff.mp he.2
      have he0 : e = (0, 0) := Prod.ext he1 he2
      simpa only [he0, Prod.mk_zero_zero, add_zero] using ha
    · intro hq
      exact ⟨q, hq, (0, 0), zero_mem_errBox le_rfl, add_zero q⟩
  simpa only [herr0, zero_mul, add_zero] using h

/-- Support-function characterization of `K.hull ⊆ L.hull + errBox δ`. -/
theorem hull_subset_add_errBox_iff (K L : LorenzPolygon) {δ : ℝ} (hδ : 0 ≤ δ) :
    K.hull ⊆ L.hull + errBox δ ↔ ∀ u : ℝ × ℝ, K.supportFn u ≤ L.supportFn u + δ * l1Norm u := by
  constructor
  · intro hsub u
    obtain ⟨p, hpK, hpEq⟩ := K.exists_mem_hull_dot2_eq_supportFn u
    rw [← hpEq]
    exact (L.mem_hull_add_errBox_iff_forall_dot2_le hδ p).mp (hsub hpK) u
  · intro hle p hpK
    rw [L.mem_hull_add_errBox_iff_forall_dot2_le hδ p]
    intro u
    exact (K.dot2_le_supportFn hpK u).trans (hle u)

/-- Support-function characterization of `K.hull ⊆ L.hull`. -/
theorem hull_subset_iff_supportFn_le (K L : LorenzPolygon) :
    K.hull ⊆ L.hull ↔ ∀ u : ℝ × ℝ, K.supportFn u ≤ L.supportFn u := by
  constructor
  · intro hsub u
    obtain ⟨p, hpK, hpEq⟩ := K.exists_mem_hull_dot2_eq_supportFn u
    rw [← hpEq]
    exact L.dot2_le_supportFn (hsub hpK) u
  · intro hle p hpK
    rw [L.mem_hull_iff_forall_dot2_le p]
    intro u
    exact (K.dot2_le_supportFn hpK u).trans (hle u)

/-- Two probability Lorenz polygons have equal hulls iff their support functions coincide. -/
theorem hull_eq_iff_supportFn_eq (K L : LorenzPolygon) :
    K.hull = L.hull ↔ ∀ u : ℝ × ℝ, K.supportFn u = L.supportFn u := by
  rw [Set.Subset.antisymm_iff, hull_subset_iff_supportFn_le, hull_subset_iff_supportFn_le]
  exact ⟨fun ⟨h1, h2⟩ u => le_antisymm (h1 u) (h2 u),
    fun h => ⟨fun u => (h u).le, fun u => (h u).ge⟩⟩

end LorenzPolygon

/-! ### Distribution Lorenz hull -/

/-- The probability Lorenz polygon `LH(P, Q)` of two finite probability distributions
([SteinbergerZhang2026], Section 2, p. 2). -/
noncomputable def distLorenzPolygon {α : Type*} [Fintype α] (P Q : FinDist ℝ α) :
    LorenzPolygon where
  gens := (Finset.univ : Finset α).toList.map fun x => (P.pmf x, Q.pmf x)
  nonneg := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
    exact ⟨P.nonneg x, Q.nonneg x⟩
  sum_eq := by
    have hsum : ∀ l : List α, (l.map fun x => (P.pmf x, Q.pmf x)).sum =
        ((l.map P.pmf).sum, (l.map Q.pmf).sum) := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, ih, Prod.mk_add_mk]
    rw [hsum, finset_univ_toList_map_sum P.pmf, finset_univ_toList_map_sum Q.pmf,
      P.sum_eq_one, Q.sum_eq_one]

/-- Support function of `distLorenzPolygon P Q`. -/
theorem supportFn_distLorenzPolygon {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (u : ℝ × ℝ) :
    (distLorenzPolygon P Q).supportFn u =
      ∑ x : α, max 0 (u.1 * P.pmf x + u.2 * Q.pmf x) := by
  unfold LorenzPolygon.supportFn distLorenzPolygon
  dsimp only
  rw [← list_map_sum_eq_fin_sum _ (fun w => max 0 (dot2 u w)), List.map_map]
  simpa only [Function.comp_def, dot2_def] using
    finset_univ_toList_map_sum (fun x : α => max 0 (u.1 * P.pmf x + u.2 * Q.pmf x))

/-- Characterization of `LH(P, Q) = {(E_P f, E_Q f) : 0 ≤ f ≤ 1}` ([SteinbergerZhang2026],
Section 2, p. 2). -/
theorem mem_hull_distLorenzPolygon_iff {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    (p : ℝ × ℝ) :
    p ∈ (distLorenzPolygon P Q).hull ↔
      ∃ f : α → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ p = (P.expect f, Q.expect f) := by
  classical
  let l : List α := (Finset.univ : Finset α).toList
  have hnodup : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ x : α, x ∈ l := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  have hlen : (distLorenzPolygon P Q).gens.length = l.length := List.length_map _
  have hbij : Function.Bijective (fun i : Fin (distLorenzPolygon P Q).gens.length =>
      l[i.val]'(hlen ▸ i.isLt)) := by
    refine ⟨fun i j hij => Fin.ext ((hnodup.getElem_inj_iff).mp hij), fun x => ?_⟩
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp (hmem x)
    exact ⟨⟨k, hlen.symm ▸ hk⟩, hkx⟩
  let e : Fin (distLorenzPolygon P Q).gens.length ≃ α := Equiv.ofBijective _ hbij
  have hgen : ∀ i : Fin (distLorenzPolygon P Q).gens.length,
      (distLorenzPolygon P Q).gens[i] = (P.pmf (e i), Q.pmf (e i)) := fun i => by
    change ((l.map fun x => (P.pmf x, Q.pmf x))[i.val]'(i.isLt)) =
      (P.pmf (l[i.val]'(hlen ▸ i.isLt)),
      Q.pmf (l[i.val]'(hlen ▸ i.isLt)))
    exact List.getElem_map _
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun x => c (e.symm x), fun x => hc (e.symm x), ?_⟩
    ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, hgen, FinDist.expect]
      refine Fintype.sum_equiv e (fun i => c i * P.pmf (e i))
        (fun x => P.pmf x * c (e.symm x)) fun i => ?_
      rw [Equiv.symm_apply_apply, mul_comm]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, hgen, FinDist.expect]
      refine Fintype.sum_equiv e (fun i => c i * Q.pmf (e i))
        (fun x => Q.pmf x * c (e.symm x)) fun i => ?_
      rw [Equiv.symm_apply_apply, mul_comm]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i => f (e i), fun i => hf (e i), ?_⟩
    ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, hgen, FinDist.expect]
      exact (Fintype.sum_equiv e (fun i => f (e i) * P.pmf (e i))
        (fun x => P.pmf x * f x) fun i => mul_comm _ _).symm
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, hgen, FinDist.expect]
      exact (Fintype.sum_equiv e (fun i => f (e i) * Q.pmf (e i))
        (fun x => Q.pmf x * f x) fun i => mul_comm _ _).symm

/-- Every `[0, 1]`-valued test has acceptance pair in `distLorenzPolygon P Q`. -/
theorem expect_pair_mem_distLorenzPolygon {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (P.expect f, Q.expect f) ∈ (distLorenzPolygon P Q).hull :=
  (mem_hull_distLorenzPolygon_iff P Q _).mpr ⟨f, hf, rfl⟩

/-- Every Boolean test has acceptance pair in `distLorenzPolygon P Q`. -/
theorem probBool_pair_mem_distLorenzPolygon {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    (f : α → Bool) :
    (P.probBool f, Q.probBool f) ∈ (distLorenzPolygon P Q).hull := by
  rw [P.probBool_eq_expect_ite, Q.probBool_eq_expect_ite]
  exact expect_pair_mem_distLorenzPolygon P Q fun x => by
    cases f x
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩

/-! ### Coordinate-wise Lorenz product and Lemma 2 / Lemma 7 -/

/-- Coordinate-wise Lorenz product `K ⊙ L` of two probability Lorenz polygons
([SteinbergerZhang2026], Sections 2–3, Eq. (2), pp. 2–3). -/
def lorenzProd (K L : LorenzPolygon) : LorenzPolygon where
  gens := K.gens.flatMap fun u => L.gens.map fun v => hadamard u v
  nonneg := by
    intro w hw
    rcases List.mem_flatMap.mp hw with ⟨u, hu, hv⟩
    rcases List.mem_map.mp hv with ⟨v, hv', rfl⟩
    exact ⟨mul_nonneg (K.nonneg u hu).1 (L.nonneg v hv').1,
      mul_nonneg (K.nonneg u hu).2 (L.nonneg v hv').2⟩
  sum_eq := by
    have hmap : ∀ u : ℝ × ℝ, (L.gens.map fun v => hadamard u v).sum = u := by
      intro u
      have hgen : ∀ l : List (ℝ × ℝ), (l.map fun v => hadamard u v).sum = hadamard u l.sum := by
        intro l
        induction l with
        | nil => ext <;> simp only [List.map_nil, List.sum_nil, Prod.fst_zero, Prod.snd_zero,
            hadamard_fst, hadamard_snd, mul_zero]
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, ih, List.sum_cons]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, hadamard_fst, hadamard_snd, mul_add]
      rw [hgen, L.sum_eq]
      ext <;> simp only [hadamard_fst, hadamard_snd, mul_one]
    have hflat : ∀ l : List (ℝ × ℝ),
        (l.flatMap fun u => L.gens.map fun v => hadamard u v).sum = l.sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.flatMap_cons, List.sum_append, hmap a, ih, List.sum_cons]
    rw [hflat, K.sum_eq]

/-- Support function of the Lorenz product `K ⊙ L`. -/
theorem supportFn_lorenzProd (K L : LorenzPolygon) (u : ℝ × ℝ) :
    (lorenzProd K L).supportFn u =
      ∑ j : Fin L.gens.length, K.supportFn (hadamard u L.gens[j]) := by
  have hLHS : (lorenzProd K L).supportFn u =
      (K.gens.flatMap fun a => L.gens.map fun b => max 0 (dot2 (hadamard u b) a)).sum := by
    unfold LorenzPolygon.supportFn lorenzProd
    dsimp only
    rw [← list_map_sum_eq_fin_sum _ (fun w => max 0 (dot2 u w)), List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun a _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_def, dot2_hadamard]
  have hRHS : (∑ j : Fin L.gens.length, K.supportFn (hadamard u L.gens[j])) =
      (L.gens.map fun b => (K.gens.map fun a => max 0 (dot2 (hadamard u b) a)).sum).sum := by
    rw [list_map_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold LorenzPolygon.supportFn
    rw [← list_map_sum_eq_fin_sum K.gens (fun a => max 0 (dot2 (hadamard u L.gens[j]) a))]
  rw [hLHS, hRHS]
  exact list_flatMap_map_sum K.gens L.gens fun a b => max 0 (dot2 (hadamard u b) a)

/-- Eq. (2) Minkowski-sum characterization of the Lorenz product:
`K ⊙ L = ∑ⱼ diag(vⱼ) K` ([SteinbergerZhang2026], Section 3, Eq. (2), p. 3). -/
theorem mem_hull_lorenzProd_iff (K L : LorenzPolygon) (p : ℝ × ℝ) :
    p ∈ (lorenzProd K L).hull ↔
      ∃ k : Fin L.gens.length → ℝ × ℝ,
        (∀ j, k j ∈ K.hull) ∧ p = ∑ j, hadamard L.gens[j] (k j) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hidx : ∀ l₁ l₂ : List (ℝ × ℝ),
        ∀ c : Fin (l₁.flatMap fun a => l₂.map fun b => hadamard a b).length → ℝ,
          (∀ m, 0 ≤ c m ∧ c m ≤ 1) →
          ∃ d : Fin l₂.length → Fin l₁.length → ℝ,
            (∀ j i, 0 ≤ d j i ∧ d j i ≤ 1) ∧
            (∑ m, c m • (l₁.flatMap fun a => l₂.map fun b => hadamard a b)[m]) =
              ∑ j : Fin l₂.length, hadamard l₂[j] (∑ i : Fin l₁.length, d j i • l₁[i]) := by
      intro l₁ l₂
      induction l₁ with
      | nil =>
        intro c _
        refine ⟨fun _ i => i.elim0, fun _ i => i.elim0, ?_⟩
        simp only [List.flatMap_nil, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        ext <;> simp only [hadamard_fst, hadamard_snd, Prod.fst_zero, Prod.snd_zero, mul_zero]
      | cons a t ih =>
        intro c hc
        have hlen : ((a :: t).flatMap fun a' => l₂.map fun b => hadamard a' b).length =
            l₂.length + (t.flatMap fun a' => l₂.map fun b => hadamard a' b).length := by
          simp only [List.flatMap_cons, List.length_append, List.length_map]
        let c₁ : Fin l₂.length → ℝ := fun j => c ⟨j.val, by omega⟩
        let c₂ : Fin (t.flatMap fun a' => l₂.map fun b => hadamard a' b).length → ℝ :=
          fun m => c ⟨l₂.length + m.val, by omega⟩
        obtain ⟨d₂, hd₂, hsum₂⟩ := ih c₂ (fun m => hc _)
        refine ⟨fun j => Fin.cons (c₁ j) (d₂ j), fun j i => ?_, ?_⟩
        · refine Fin.cases (hc _) (fun i' => hd₂ j i') i
        · have hsplit :
              (∑ m : Fin ((a :: t).flatMap fun a' => l₂.map fun b => hadamard a' b).length,
                c m • ((a :: t).flatMap fun a' => l₂.map fun b => hadamard a' b)[m]) =
              (∑ j : Fin l₂.length, c₁ j • hadamard a l₂[j]) +
              (∑ m : Fin (t.flatMap fun a' => l₂.map fun b => hadamard a' b).length,
                c₂ m • (t.flatMap fun a' => l₂.map fun b => hadamard a' b)[m]) := by
            let e := finCongr hlen
            have heq := Fintype.sum_equiv e
              (fun m => c m • ((a :: t).flatMap fun a' => l₂.map fun b => hadamard a' b)[m])
              (fun k => c (e.symm k) •
                ((a :: t).flatMap fun a' => l₂.map fun b => hadamard a' b)[(e.symm k).val])
              (fun m => by simp only [Equiv.symm_apply_apply]; rfl)
            rw [heq, Fin.sum_univ_add]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              have hj : (e.symm (Fin.castAdd _ j)).val = j.val := rfl
              have hget :
                  ((a :: t).flatMap fun a' => l₂.map fun b => hadamard a' b)[j.val]'(by omega) =
                  hadamard a l₂[j] := by
                simp only [List.flatMap_cons]
                rw [List.getElem_append_left (by simp only [List.length_map]; exact j.isLt)]
                exact List.getElem_map _
              exact congrArg₂ HSMul.hSMul (congrArg c (Fin.ext hj)) hget
            · refine Finset.sum_congr rfl fun m _ => ?_
              have hm : (e.symm (Fin.natAdd _ m)).val = l₂.length + m.val := rfl
              have hget : ((a :: t).flatMap fun a' =>
                  l₂.map fun b => hadamard a' b)[l₂.length + m.val]'(by omega) =
                  (t.flatMap fun a' => l₂.map fun b => hadamard a' b)[m] := by
                simp only [List.flatMap_cons]
                rw [List.getElem_append_right
                  (by simp only [List.length_map]; exact Nat.le_add_right _ _)]
                simp only [List.length_map, Nat.add_sub_cancel_left]
                rfl
              exact congrArg₂ HSMul.hSMul (congrArg c (Fin.ext hm)) hget
          rw [hsplit, hsum₂, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsucc : (∑ i : Fin (a :: t).length,
              Fin.cons (α := fun _ => ℝ) (c₁ j) (d₂ j) i • (a :: t)[i]) =
              c₁ j • a + ∑ i : Fin t.length, d₂ j i • t[i] :=
            Fin.sum_univ_succ fun i : Fin (a :: t).length =>
              Fin.cons (α := fun _ => ℝ) (c₁ j) (d₂ j) i • (a :: t)[i]
          dsimp only
          rw [hsucc]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            hadamard_fst, hadamard_snd, smul_eq_mul] <;> ring
    obtain ⟨d, hd, hsum⟩ := hidx K.gens L.gens c hc
    exact ⟨fun j => ∑ i, d j i • K.gens[i], fun j => K.sum_smul_mem_hull (hd j), hsum⟩
  · rintro ⟨k, hk, rfl⟩
    rw [(lorenzProd K L).mem_hull_iff_forall_dot2_le]
    intro u
    rw [dot2_sum_right, supportFn_lorenzProd]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hadamard_comm, dot2_hadamard]
    exact K.dot2_le_supportFn (hk j) (hadamard u L.gens[j])

/-- Commutativity of the Lorenz product on hulls. -/
theorem hull_lorenzProd_comm (K L : LorenzPolygon) :
    (lorenzProd K L).hull = (lorenzProd L K).hull := by
  rw [LorenzPolygon.hull_eq_iff_supportFn_eq]
  intro u
  rw [supportFn_lorenzProd, supportFn_lorenzProd]
  simp only [LorenzPolygon.supportFn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← dot2_hadamard, hadamard_comm, dot2_hadamard]

/-- Associativity of the Lorenz product on hulls. -/
theorem hull_lorenzProd_assoc (K L M : LorenzPolygon) :
    (lorenzProd (lorenzProd K L) M).hull = (lorenzProd K (lorenzProd L M)).hull := by
  rw [LorenzPolygon.hull_eq_iff_supportFn_eq]
  intro u
  rw [supportFn_lorenzProd, supportFn_lorenzProd]
  have h1 : ∀ j : Fin M.gens.length,
      (lorenzProd K L).supportFn (hadamard u M.gens[j]) =
        ∑ i : Fin L.gens.length, K.supportFn (hadamard u (hadamard L.gens[i] M.gens[j])) := by
    intro j
    rw [supportFn_lorenzProd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hadamard_assoc, hadamard_comm M.gens[j] L.gens[i]]
  simp_rw [h1]
  have hRHS : (∑ m : Fin (lorenzProd L M).gens.length,
      K.supportFn (hadamard u (lorenzProd L M).gens[m])) =
      (L.gens.flatMap fun a => M.gens.map fun b =>
        K.supportFn (hadamard u (hadamard a b))).sum := by
    rw [← list_map_sum_eq_fin_sum (lorenzProd L M).gens fun w => K.supportFn (hadamard u w)]
    change ((L.gens.flatMap fun a => M.gens.map fun b => hadamard a b).map
      fun w => K.supportFn (hadamard u w)).sum = _
    rw [List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun a _ => ?_
    rw [List.map_map]
    rfl
  rw [hRHS, list_flatMap_map_sum L.gens M.gens fun a b => K.supportFn (hadamard u (hadamard a b)),
    list_map_sum_eq_fin_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [list_map_sum_eq_fin_sum]

/-- Right unit for the Lorenz product on hulls. -/
theorem hull_lorenzProd_one_right (K : LorenzPolygon) :
    (lorenzProd K LorenzPolygon.one).hull = K.hull := by
  rw [LorenzPolygon.hull_eq_iff_supportFn_eq]
  intro u
  rw [supportFn_lorenzProd]
  change (∑ j : Fin 1, K.supportFn (hadamard u ([(1, 1)] : List (ℝ × ℝ))[j])) = K.supportFn u
  rw [Fin.sum_univ_one]
  congr 1
  change hadamard u (1, 1) = u
  ext <;> simp only [hadamard_fst, hadamard_snd, mul_one]

/-- Left unit for the Lorenz product on hulls. -/
theorem hull_lorenzProd_one_left (K : LorenzPolygon) :
    (lorenzProd LorenzPolygon.one K).hull = K.hull := by
  rw [hull_lorenzProd_comm, hull_lorenzProd_one_right]

/-- Inclusion preservation (monotonicity) of the Lorenz product ([SteinbergerZhang2026],
Section 2, p. 2). -/
theorem hull_lorenzProd_mono {K₁ K₂ L₁ L₂ : LorenzPolygon}
    (hK : K₁.hull ⊆ K₂.hull) (hL : L₁.hull ⊆ L₂.hull) :
    (lorenzProd K₁ L₁).hull ⊆ (lorenzProd K₂ L₂).hull := by
  rw [LorenzPolygon.hull_subset_iff_supportFn_le] at hK hL ⊢
  intro u
  calc (lorenzProd K₁ L₁).supportFn u
      = ∑ j : Fin L₁.gens.length, K₁.supportFn (hadamard u L₁.gens[j]) :=
        supportFn_lorenzProd K₁ L₁ u
    _ ≤ ∑ j : Fin L₁.gens.length, K₂.supportFn (hadamard u L₁.gens[j]) :=
        Finset.sum_le_sum fun j _ => hK _
    _ = (lorenzProd K₂ L₁).supportFn u := (supportFn_lorenzProd K₂ L₁ u).symm
    _ = (lorenzProd L₁ K₂).supportFn u :=
        (LorenzPolygon.hull_eq_iff_supportFn_eq _ _).mp (hull_lorenzProd_comm K₂ L₁) u
    _ = ∑ i : Fin K₂.gens.length, L₁.supportFn (hadamard u K₂.gens[i]) :=
        supportFn_lorenzProd L₁ K₂ u
    _ ≤ ∑ i : Fin K₂.gens.length, L₂.supportFn (hadamard u K₂.gens[i]) :=
        Finset.sum_le_sum fun i _ => hL _
    _ = (lorenzProd L₂ K₂).supportFn u := (supportFn_lorenzProd L₂ K₂ u).symm
    _ = (lorenzProd K₂ L₂).supportFn u :=
        (LorenzPolygon.hull_eq_iff_supportFn_eq _ _).mp (hull_lorenzProd_comm L₂ K₂) u

/-- Compatibility of `lorenzProd` with independent product distributions:
`LH(P₁ ⊗ P₂, Q₁ ⊗ Q₂) = LH(P₁, Q₁) ⊙ LH(P₂, Q₂)` ([SteinbergerZhang2026], Section 2, p. 2). -/
theorem hull_distLorenzPolygon_prod {α β : Type*} [Fintype α] [Fintype β]
    (P₁ Q₁ : FinDist ℝ α) (P₂ Q₂ : FinDist ℝ β) :
    (distLorenzPolygon (P₁.prod P₂) (Q₁.prod Q₂)).hull =
      (lorenzProd (distLorenzPolygon P₁ Q₁) (distLorenzPolygon P₂ Q₂)).hull := by
  rw [LorenzPolygon.hull_eq_iff_supportFn_eq]
  intro u
  rw [supportFn_distLorenzPolygon, supportFn_lorenzProd, Fintype.sum_prod_type]
  have hRHS : (∑ j : Fin (distLorenzPolygon P₂ Q₂).gens.length,
      (distLorenzPolygon P₁ Q₁).supportFn (hadamard u (distLorenzPolygon P₂ Q₂).gens[j])) =
      ∑ b : β, (distLorenzPolygon P₁ Q₁).supportFn (hadamard u (P₂.pmf b, Q₂.pmf b)) := by
    rw [← list_map_sum_eq_fin_sum (distLorenzPolygon P₂ Q₂).gens
      fun w => (distLorenzPolygon P₁ Q₁).supportFn (hadamard u w)]
    change (((Finset.univ : Finset β).toList.map fun b => (P₂.pmf b, Q₂.pmf b)).map
      fun w => (distLorenzPolygon P₁ Q₁).supportFn (hadamard u w)).sum = _
    rw [List.map_map]
    exact finset_univ_toList_map_sum _
  rw [hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [supportFn_distLorenzPolygon]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [FinDist.prod_pmf, hadamard_fst, hadamard_snd]
  ring_nf

/-- Finite `n`-fold coordinate-wise Lorenz product of a list of probability Lorenz polygons. -/
def lorenzProdList : List LorenzPolygon → LorenzPolygon
  | [] => LorenzPolygon.one
  | K :: Ks => lorenzProd K (lorenzProdList Ks)

/-- Empty-list unfolding lemma for `lorenzProdList`. -/
@[simp, scoped grind =]
theorem lorenzProdList_nil : lorenzProdList [] = LorenzPolygon.one := by rfl

/-- Cons unfolding lemma for `lorenzProdList`. -/
@[simp, scoped grind =]
theorem lorenzProdList_cons (K : LorenzPolygon) (Ks : List LorenzPolygon) :
    lorenzProdList (K :: Ks) = lorenzProd K (lorenzProdList Ks) := by rfl

/-- Lemma 2 (Factorization through a polygon, [SteinbergerZhang2026], Section 3, p. 3): if each
coefficient function `x ↦ lam j (F x)` has acceptance pair in `K.hull`, then the acceptance pair
of `x ↦ ∑ j, lam j (F x) • L.gens[j]` belongs to `(lorenzProd K L).hull`. -/
theorem mem_lorenzProd_of_factorization {X τ : Type*} [Fintype X]
    (K L : LorenzPolygon) (P Q : FinDist ℝ X) (F : X → τ)
    (lam : Fin L.gens.length → τ → ℝ)
    (hlam : ∀ j, (P.expect (fun x => lam j (F x)), Q.expect (fun x => lam j (F x))) ∈ K.hull) :
    (P.expect (fun x => (∑ j, lam j (F x) • L.gens[j]).1),
     Q.expect (fun x => (∑ j, lam j (F x) • L.gens[j]).2)) ∈ (lorenzProd K L).hull := by
  rw [mem_hull_lorenzProd_iff]
  refine ⟨fun j => (P.expect (fun x => lam j (F x)), Q.expect (fun x => lam j (F x))), hlam, ?_⟩
  ext
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, hadamard_fst, P.expect_sum,
      P.expect_mul_const]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, hadamard_snd, Q.expect_sum,
      Q.expect_mul_const]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Single-factor error-box stability on the left of a Lorenz product: if `K.hull ⊆ L.hull + E_δ`,
then `(K ⊙ A).hull ⊆ (L ⊙ A).hull + E_δ` ([SteinbergerZhang2026], Section 9, Lemma 7, p. 7). -/
theorem lorenzProd_subset_add_errBox_left {K L : LorenzPolygon} (A : LorenzPolygon) {δ : ℝ}
    (hδ : 0 ≤ δ) (hsub : K.hull ⊆ L.hull + errBox δ) :
    (lorenzProd K A).hull ⊆ (lorenzProd L A).hull + errBox δ := by
  rw [LorenzPolygon.hull_subset_add_errBox_iff _ _ hδ] at hsub ⊢
  intro u
  rw [supportFn_lorenzProd, supportFn_lorenzProd]
  calc ∑ j : Fin A.gens.length, K.supportFn (hadamard u A.gens[j])
      ≤ ∑ j : Fin A.gens.length,
          (L.supportFn (hadamard u A.gens[j]) + δ * l1Norm (hadamard u A.gens[j])) :=
        Finset.sum_le_sum fun j _ => hsub _
    _ = (∑ j : Fin A.gens.length, L.supportFn (hadamard u A.gens[j])) +
        δ * ∑ j : Fin A.gens.length, l1Norm (hadamard u A.gens[j]) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ j : Fin A.gens.length, L.supportFn (hadamard u A.gens[j])) + δ * l1Norm u := by
        congr 2
        have hterm : ∀ j : Fin A.gens.length,
            l1Norm (hadamard u A.gens[j]) = |u.1| * (A.gens[j]).1 + |u.2| * (A.gens[j]).2 := by
          intro j
          simp only [l1Norm_def, hadamard_fst, hadamard_snd, abs_mul,
            abs_of_nonneg (A.gen_fst_nonneg j), abs_of_nonneg (A.gen_snd_nonneg j)]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, A.sum_gens_fst, A.sum_gens_snd,
          mul_one, l1Norm_def]

/-- Single-factor error-box stability on the right of a Lorenz product. -/
theorem lorenzProd_subset_add_errBox_right (A : LorenzPolygon) {K L : LorenzPolygon} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsub : K.hull ⊆ L.hull + errBox δ) :
    (lorenzProd A K).hull ⊆ (lorenzProd A L).hull + errBox δ := by
  rw [hull_lorenzProd_comm A K, hull_lorenzProd_comm A L]
  exact lorenzProd_subset_add_errBox_left A hδ hsub

/-- Lemma 7 (Binary product stability under error boxes, [SteinbergerZhang2026], Section 9, p. 7):
if `K₁ ⊆ L₁ + E_{δ₁}` and `K₂ ⊆ L₂ + E_{δ₂}`, then `K₁ ⊙ K₂ ⊆ L₁ ⊙ L₂ + E_{δ₁ + δ₂}`. -/
theorem lorenzProd_subset_add_errBox {K₁ K₂ L₁ L₂ : LorenzPolygon} {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : K₁.hull ⊆ L₁.hull + errBox δ₁) (h₂ : K₂.hull ⊆ L₂.hull + errBox δ₂) :
    (lorenzProd K₁ K₂).hull ⊆ (lorenzProd L₁ L₂).hull + errBox (δ₁ + δ₂) := by
  have hstep1 := lorenzProd_subset_add_errBox_left K₂ hδ₁ h₁
  have hstep2 := lorenzProd_subset_add_errBox_right L₁ hδ₂ h₂
  intro p hp
  rcases hstep1 hp with ⟨q, hq, e₁, he₁, rfl⟩
  rcases hstep2 hq with ⟨r, hr, e₂, he₂, rfl⟩
  have hmem : e₂ + e₁ ∈ errBox (δ₁ + δ₂) := by
    rw [← errBox_add_errBox hδ₁ hδ₂]
    exact ⟨e₁, he₁, e₂, he₂, add_comm e₁ e₂⟩
  exact ⟨r, hr, e₂ + e₁, hmem, (add_assoc r e₂ e₁).symm⟩

/-- Lemma 7 (`n`-fold product stability under error boxes, [SteinbergerZhang2026], Section 9,
p. 7): errors add across arbitrary finite Lorenz products. -/
theorem lorenzProdList_subset_add_errBox :
    ∀ (Ks Ls : List LorenzPolygon) (δs : List ℝ)
      (hlen1 : Ks.length = Ls.length) (hlen2 : Ks.length = δs.length),
      (∀ i : Fin Ks.length, 0 ≤ δs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen2)) →
      (∀ i : Fin Ks.length,
        (Ks[i]).hull ⊆ (Ls[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen1)).hull +
          errBox (δs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen2))) →
      (lorenzProdList Ks).hull ⊆ (lorenzProdList Ls).hull + errBox δs.sum
  | [], [], [], _, _, _, _ => by
      intro p hp
      exact ⟨p, hp, (0, 0), zero_mem_errBox le_rfl, add_zero p⟩
  | K :: Ks, L :: Ls, δ :: δs, hlen1, hlen2, hδ, hsub => by
      have hlen1' : Ks.length = Ls.length := Nat.succ.inj hlen1
      have hlen2' : Ks.length = δs.length := Nat.succ.inj hlen2
      have hδ0 : 0 ≤ δ := hδ ⟨0, Nat.zero_lt_succ _⟩
      have hδ' : ∀ i : Fin Ks.length, 0 ≤ δs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen2') :=
        fun i => hδ i.succ
      have hsub0 : K.hull ⊆ L.hull + errBox δ := hsub ⟨0, Nat.zero_lt_succ _⟩
      have hsub' : ∀ i : Fin Ks.length,
          (Ks[i]).hull ⊆ (Ls[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen1')).hull +
            errBox (δs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen2')) := fun i => hsub i.succ
      have ih := lorenzProdList_subset_add_errBox Ks Ls δs hlen1' hlen2' hδ' hsub'
      have hsum_nonneg : 0 ≤ δs.sum := by
        rw [list_sum_eq_fin_sum]
        exact Finset.sum_nonneg fun i _ => hδ' ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen2'.symm⟩
      simpa only [lorenzProdList, List.sum_cons] using
        lorenzProd_subset_add_errBox hδ0 hsum_nonneg hsub0 ih

end Cslib.Analysis.Convex.LorenzHull
