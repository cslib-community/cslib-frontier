/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.MinorGcdAndUnimodular
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Prod

import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.LaplaceDeletionContraction
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# 2D Zonogon Ehrhart Evaluation and Lattice-Triangle Geometry

Purely algebraic, zero-`Real` (`assert_not_exists Real`) 2D lattice-geometry infrastructure backing
Pick's theorem for full-rank zonogons and arbitrary nondegenerate lattice triangles:

1. **2D minor-GCD & Ehrhart evaluation:** `minorGcd_singleton_fin2`, `minorGcd_pair_fin2`,
   `eval_zonotopeEhrhartPoly`, and `eval_zonotopeEhrhartPoly_dim2`
   (`L_{Z(V)}(x) = 1 + zonogonPerim V · x + zonogonArea V · x²`).
2. **Lattice-triangle enumerators & Cramer coordinates:** `InTriangle`, `InTriangleInt`,
   `triangleIntPts`, `triangleBdryPts`, and `mem_trianglePts_iff`.
3. **2D segment, parallelogram-diagonal, and boundary lattice-point counts:**
   `card_zonotopeRelInt_parallelogram_eq` and `card_triangleBdryPts_eq`.

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.zonogonPerim`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonogonArea`: half-perimeter lattice count and area
  sum of a 2D integer generator family.
* `Cslib.Combinatorics.OrderedFieldConvexity.InTriangle`,
  `Cslib.Combinatorics.OrderedFieldConvexity.InTriangleInt`: closed and strict interior barycentric
  membership in a lattice triangle `conv{p₀, p₁, p₂} ⊂ ℚ²`.
* `Cslib.Combinatorics.OrderedFieldConvexity.triangleIntPts`,
  `Cslib.Combinatorics.OrderedFieldConvexity.triangleBdryPts`: computable finite sets of interior
  and boundary integer lattice points of `conv{p₀, p₁, p₂}`.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd_singleton_fin2`,
  `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd_pair_fin2`: explicit 2D minor-gcd formulas.
* `Cslib.Combinatorics.OrderedFieldConvexity.eval_zonotopeEhrhartPoly_dim2`: quadratic evaluation
  of the 2D zonogon Ehrhart polynomial.
* `Cslib.Combinatorics.OrderedFieldConvexity.mem_trianglePts_iff`: exact membership
  characterization for `triangleIntPts` and `triangleBdryPts`.
* `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeRelInt_parallelogram_eq`,
  `Cslib.Combinatorics.OrderedFieldConvexity.card_triangleBdryPts_eq`: parallelogram diagonal
  splitting and exact boundary lattice-point count for nondegenerate lattice triangles.

## Implementation notes

Named `Prop`-valued structures (`InBasis2OpenSquare`, `InBasis2OpenTriangle`,
`InBasis2ClosedTriangle`) and the named Cramer coordinates (`triangleDet`, `triangleCramerU`,
`triangleCramerV`) replace nested conjunction projections and `let`-bound theorem statements across
the 2D triangle-decomposition proofs.

## References

* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* G. Pick, *Geometrisches zur Zahlenlehre*, Sitzungsber. Lotos Prag 19:311–319, 1899 [Pick1899].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

/-! ### 2D Minor-GCD Formulas and Quadratic Zonogon Ehrhart Evaluation -/

section Dim2Ehrhart

/-- Sum of generator lattice-segment lengths `∑ k, gcd (V k 0) (V k 1)` for a 2D zonogon. -/
abbrev zonogonPerim {m : ℕ} (V : Fin m → Fin 2 → ℤ) : ℕ :=
  ∑ k : Fin m, (V k 0).gcd (V k 1)

/-- Area sum `∑_{a < b} |det(V a, V b)|` of a 2D integer zonogon. -/
abbrev zonogonArea {m : ℕ} (V : Fin m → Fin 2 → ℤ) : ℕ :=
  ∑ p ∈ univ.filter (fun p : Fin m × Fin m => p.fst < p.snd),
    (V p.fst 0 * V p.snd 1 - V p.fst 1 * V p.snd 0).natAbs

/-- Evaluation of `zonotopeEhrhartPoly V` at an integer `x`. -/
theorem eval_zonotopeEhrhartPoly {m d : ℕ} (V : Fin m → Fin d → ℤ) (x : ℤ) :
    (zonotopeEhrhartPoly V).eval x =
      ∑ I : Finset (Fin m), (minorGcd V I : ℤ) * x ^ I.card := by
  unfold zonotopeEhrhartPoly
  change (Polynomial.evalRingHom x) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => by
    simp [Polynomial.evalRingHom]

private theorem minorGcd_eq_zero_of_card_gt {m d : ℕ} (V : Fin m → Fin d → ℤ)
    (I : Finset (Fin m)) (hgt : d < I.card) : minorGcd V I = 0 := by
  unfold minorGcd
  have hemp : (univ.filter fun C : Finset (Fin d) => C.card = I.card) = ∅ := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hC
    have hle : C.card ≤ d := by
      calc C.card ≤ (univ : Finset (Fin d)).card := Finset.card_le_univ C
        _ = d := by simp
    omega
  rw [hemp, Finset.gcd_empty]

/-- For 2D integer generators, the singleton minor gcd equals `gcd (V k 0) (V k 1)`. -/
theorem minorGcd_singleton_fin2 {m : ℕ} (V : Fin m → Fin 2 → ℤ) (k : Fin m) :
    minorGcd V {k} = (V k 0).gcd (V k 1) := by
  unfold minorGcd
  have hfilt : (univ.filter fun C : Finset (Fin 2) =>
      C.card = ({k} : Finset (Fin m)).card) = {{0}, {1}} := by
    ext C
    rw [Finset.mem_filter, Finset.card_singleton, Finset.card_eq_one,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, a, rfl⟩
      fin_cases a <;> simp
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_univ _, 0, rfl⟩
      · exact ⟨Finset.mem_univ _, 1, rfl⟩
  rw [hfilt, Finset.gcd_insert, Finset.gcd_singleton]
  have h01 : ∀ (a : Fin 2),
      (if h : ({a} : Finset (Fin 2)).card = ({k} : Finset (Fin m)).card then
        (Matrix.of fun (r c : Fin ({k} : Finset (Fin m)).card) =>
          V (({k} : Finset (Fin m)).orderEmbOfFin rfl r)
            (({a} : Finset (Fin 2)).orderEmbOfFin h c)).det.natAbs
      else 0) = (V k a).natAbs := by
    intro a
    have hcard : ({a} : Finset (Fin 2)).card = ({k} : Finset (Fin m)).card := by simp
    rw [dite_eq_left hcard]
    let e : Fin ({k} : Finset (Fin m)).card ≃ Fin 1 := finCongr (Finset.card_singleton k)
    have hdet : (Matrix.of fun (r c : Fin ({k} : Finset (Fin m)).card) =>
        V (({k} : Finset (Fin m)).orderEmbOfFin rfl r)
          (({a} : Finset (Fin 2)).orderEmbOfFin hcard c)).det = V k a := by
      rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
      have hk_eq : ({k} : Finset (Fin m)).orderEmbOfFin rfl (e.symm 0) = k :=
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
      have ha_eq : ({a} : Finset (Fin 2)).orderEmbOfFin hcard (e.symm 0) = a :=
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
      rw [hk_eq, ha_eq]
    rw [hdet]
  rw [h01 0, h01 1, normalize_eq]
  rfl

/-- For 2D integer generators, the pair minor gcd on `{a, b}` (`a < b`) is `|det(V a, V b)|`. -/
theorem minorGcd_pair_fin2 {m : ℕ} (V : Fin m → Fin 2 → ℤ) {a b : Fin m}
    (hab : a < b) :
    minorGcd V {a, b} = (V a 0 * V b 1 - V a 1 * V b 0).natAbs := by
  unfold minorGcd
  have hcard : ({a, b} : Finset (Fin m)).card = 2 := Finset.card_pair hab.ne
  have hfilt : (univ.filter fun C : Finset (Fin 2) =>
      C.card = ({a, b} : Finset (Fin m)).card) = {univ} := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard, Finset.mem_singleton]
    rw [← Finset.card_eq_iff_eq_univ]
    simp
  rw [hfilt, Finset.gcd_singleton, normalize_eq]
  have hu : (univ : Finset (Fin 2)).card = ({a, b} : Finset (Fin m)).card := by
    rw [hcard]
    simp
  rw [dite_eq_left hu]
  let e : Fin ({a, b} : Finset (Fin m)).card ≃ Fin 2 := finCongr hcard
  have hab_emb : ∀ r : Fin 2, ({a, b} : Finset (Fin m)).orderEmbOfFin hcard r = ![a, b] r := by
    have hstrict : StrictMono (![a, b] : Fin 2 → Fin m) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hmem : ∀ i : Fin 2, (![a, b] : Fin 2 → Fin m) i ∈ ({a, b} : Finset (Fin m)) := by
      intro i
      fin_cases i <;> simp
    have heq := Finset.orderEmbOfFin_unique hcard hmem hstrict
    exact fun r => (congrFun heq r).symm
  have hu2 : (univ : Finset (Fin 2)).card = 2 := by simp
  have hu_emb : ∀ c : Fin 2, (univ : Finset (Fin 2)).orderEmbOfFin hu2 c = c := by
    have heq := Finset.orderEmbOfFin_unique hu2 (fun c : Fin 2 => Finset.mem_univ c) strictMono_id
    exact fun c => (congrFun heq c).symm
  have hdet : (Matrix.of fun (r c : Fin ({a, b} : Finset (Fin m)).card) =>
      V (({a, b} : Finset (Fin m)).orderEmbOfFin rfl r)
        ((univ : Finset (Fin 2)).orderEmbOfFin hu c)).det =
      V a 0 * V b 1 - V a 1 * V b 0 := by
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    rw [orderEmbOfFin_finCongr rfl hcard 0, orderEmbOfFin_finCongr rfl hcard 1,
      orderEmbOfFin_finCongr hu hu2 0, orderEmbOfFin_finCongr hu hu2 1,
      hab_emb 0, hab_emb 1, hu_emb 0, hu_emb 1]
    simp
  rw [hdet]

/-- Quadratic evaluation formula for the Ehrhart polynomial of a 2D zonogon:
`L_{Z(V)}(x) = 1 + zonogonPerim V · x + zonogonArea V · x²`. -/
theorem eval_zonotopeEhrhartPoly_dim2 {m : ℕ} (V : Fin m → Fin 2 → ℤ) (x : ℤ) :
    (zonotopeEhrhartPoly V).eval x =
      1 + (zonogonPerim V : ℤ) * x + (zonogonArea V : ℤ) * x ^ 2 := by
  rw [eval_zonotopeEhrhartPoly]
  let f : Finset (Fin m) → ℤ := fun I => (minorGcd V I : ℤ) * x ^ I.card
  -- Split the subset sum by cardinality `0`, `1`, and `2` (larger subsets have `minorGcd = 0`).
  have hsplit : ∑ I : Finset (Fin m), f I =
      (∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 0), f I) +
      (∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 1), f I) +
      (∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 2), f I) := by
    have hsub : ∑ I : Finset (Fin m), f I =
        ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), f I := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun I _ hI => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hI
      simp [f, minorGcd_eq_zero_of_card_gt V I hI]
    rw [hsub]
    have hu : univ.filter (fun I : Finset (Fin m) => I.card ≤ 2) =
        (univ.filter (fun I : Finset (Fin m) => I.card = 0) ∪
          univ.filter (fun I : Finset (Fin m) => I.card = 1)) ∪
        univ.filter (fun I : Finset (Fin m) => I.card = 2) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hu, Finset.sum_union, Finset.sum_union]
    · exact Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
    · rw [Finset.disjoint_left]
      intro I h01 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2
      omega
  rw [hsplit]
  have h0 : ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 0), f I = 1 := by
    have hf0 : univ.filter (fun I : Finset (Fin m) => I.card = 0) = {∅} := by
      ext I
      simp [Finset.card_eq_zero]
    rw [hf0, Finset.sum_singleton]
    simp [f, minorGcd_empty]
  have h1 : ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 1), f I =
      (zonogonPerim V : ℤ) * x := by
    rw [Nat.cast_sum, Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun k _ => ({k} : Finset (Fin m)))
      (fun _ _ => by simp)
      (fun _ _ _ _ heq => Finset.singleton_injective heq)
      (fun I hI => by
        obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hI).right
        exact ⟨k, Finset.mem_univ k, rfl⟩)
      (fun k _ => by simp [f, minorGcd_singleton_fin2 V k])
  have h2 : ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 2), f I =
      (zonogonArea V : ℤ) * x ^ 2 := by
    rw [Nat.cast_sum, Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun p _ => ({p.fst, p.snd} : Finset (Fin m)))
      (fun p hp => by simp [Finset.card_pair (Finset.mem_filter.mp hp).right.ne])
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hlt1 : p₁.fst < p₁.snd := (Finset.mem_filter.mp hp₁).right
        have hlt2 : p₂.fst < p₂.snd := (Finset.mem_filter.mp hp₂).right
        have hm1 : p₁.fst ∈ ({p₂.fst, p₂.snd} : Finset (Fin m)) := heq ▸ by simp
        have hm2 : p₁.snd ∈ ({p₂.fst, p₂.snd} : Finset (Fin m)) := heq ▸ by simp
        have hm3 : p₂.fst ∈ ({p₁.fst, p₁.snd} : Finset (Fin m)) := heq.symm ▸ by simp
        have hm4 : p₂.snd ∈ ({p₁.fst, p₁.snd} : Finset (Fin m)) := heq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
        ext <;> rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22 <;>
          rcases hm3 with h31 | h32 <;> rcases hm4 with h41 | h42 <;> omega)
      (fun I hI => by
        obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hI).right
        rcases lt_or_gt_of_ne hne with hab | hba
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, Finset.pair_comm b a⟩)
      (fun p hp => by
        have hlt : p.fst < p.snd := (Finset.mem_filter.mp hp).right
        simp [f, minorGcd_pair_fin2 V hlt, Finset.card_pair hlt.ne])
  rw [h0, h1, h2]

end Dim2Ehrhart

/-! ### Lattice-Triangle Definitions and Cramer Barycentric Coordinates -/

section LatticeTriangleCramer

/-- Closed rational barycentric membership in the lattice triangle `conv{p₀, p₁, p₂} ⊂ ℚ²`. -/
@[expose] def InTriangle (p₀ p₁ p₂ z : Fin 2 → ℤ) : Prop :=
  ∃ a b c : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
    ∀ j : Fin 2, (z j : ℚ) = a * (p₀ j : ℚ) + b * (p₁ j : ℚ) + c * (p₂ j : ℚ)

/-- Strict interior rational barycentric membership in `conv{p₀, p₁, p₂} ⊂ ℚ²`. -/
@[expose] def InTriangleInt (p₀ p₁ p₂ z : Fin 2 → ℤ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
    ∀ j : Fin 2, (z j : ℚ) = a * (p₀ j : ℚ) + b * (p₁ j : ℚ) + c * (p₂ j : ℚ)

/-- Computable finite set of strict interior integer lattice points in `conv{p₀, p₁, p₂}`. -/
@[expose] def triangleIntPts (p₀ p₁ p₂ : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  let det : ℤ := (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)
  let s : ℤ := if 0 < det then 1 else -1
  let minX := min (p₀ 0) (min (p₁ 0) (p₂ 0))
  let maxX := max (p₀ 0) (max (p₁ 0) (p₂ 0))
  let minY := min (p₀ 1) (min (p₁ 1) (p₂ 1))
  let maxY := max (p₀ 1) (max (p₁ 1) (p₂ 1))
  ((Finset.Icc minX maxX ×ˢ Finset.Icc minY maxY).image
      (fun p => fun j : Fin 2 => if j.val = 0 then p.fst else p.snd)).filter fun z =>
    let u := (z 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (z 1 - p₀ 1) * (p₂ 0 - p₀ 0)
    let v := (p₁ 0 - p₀ 0) * (z 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (z 0 - p₀ 0)
    0 < s * u ∧ 0 < s * v ∧ s * u + s * v < s * det

/-- Computable finite set of boundary integer lattice points on `conv{p₀, p₁, p₂}`. -/
@[expose] def triangleBdryPts (p₀ p₁ p₂ : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  let det : ℤ := (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)
  let s : ℤ := if 0 < det then 1 else -1
  let minX := min (p₀ 0) (min (p₁ 0) (p₂ 0))
  let maxX := max (p₀ 0) (max (p₁ 0) (p₂ 0))
  let minY := min (p₀ 1) (min (p₁ 1) (p₂ 1))
  let maxY := max (p₀ 1) (max (p₁ 1) (p₂ 1))
  ((Finset.Icc minX maxX ×ˢ Finset.Icc minY maxY).image
      (fun p => fun j : Fin 2 => if j.val = 0 then p.fst else p.snd)).filter fun z =>
    let u := (z 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (z 1 - p₀ 1) * (p₂ 0 - p₀ 0)
    let v := (p₁ 0 - p₀ 0) * (z 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (z 0 - p₀ 0)
    (0 ≤ s * u ∧ 0 ≤ s * v ∧ s * u + s * v ≤ s * det) ∧
      ¬ (0 < s * u ∧ 0 < s * v ∧ s * u + s * v < s * det)

private def triangleDet (p₀ p₁ p₂ : Fin 2 → ℤ) : ℤ :=
  (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)

private def triangleSign (p₀ p₁ p₂ : Fin 2 → ℤ) : ℤ :=
  if 0 < triangleDet p₀ p₁ p₂ then 1 else -1

private def triangleCramerU (p₀ p₂ z : Fin 2 → ℤ) : ℤ :=
  (z 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (z 1 - p₀ 1) * (p₂ 0 - p₀ 0)

private def triangleCramerV (p₀ p₁ z : Fin 2 → ℤ) : ℤ :=
  (p₁ 0 - p₀ 0) * (z 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (z 0 - p₀ 0)

/-- Unique Cramer barycentric coordinates `(b, c)` of `z` in a nondegenerate integer triangle
`(p₀, p₁, p₂)`. -/
private theorem triangle_bary_cramer_uniq (p₀ p₁ p₂ z : Fin 2 → ℤ)
    (hdet : triangleDet p₀ p₁ p₂ ≠ 0) {a b c : ℚ} (habc : a + b + c = 1) :
    (∀ j : Fin 2, (z j : ℚ) = a * (p₀ j : ℚ) + b * (p₁ j : ℚ) + c * (p₂ j : ℚ)) ↔
      (b = ((triangleSign p₀ p₁ p₂ * triangleCramerU p₀ p₂ z : ℤ) : ℚ) /
          ((triangleSign p₀ p₁ p₂ * triangleDet p₀ p₁ p₂ : ℤ) : ℚ) ∧
       c = ((triangleSign p₀ p₁ p₂ * triangleCramerV p₀ p₁ z : ℤ) : ℚ) /
          ((triangleSign p₀ p₁ p₂ * triangleDet p₀ p₁ p₂ : ℤ) : ℚ)) := by
  let det := triangleDet p₀ p₁ p₂
  let s := triangleSign p₀ p₁ p₂
  let u := triangleCramerU p₀ p₂ z
  let v := triangleCramerV p₀ p₁ z
  have hs_pos : 0 < s * det := by
    dsimp only [s, triangleSign]
    split_ifs with hp
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hp) hdet]
  have hs_posQ : (0 : ℚ) < ((s * det : ℤ) : ℚ) := Int.cast_pos.mpr hs_pos
  have hdetQ : (det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hsQ : (s : ℚ) ≠ 0 := by
    dsimp only [s, triangleSign]
    split_ifs <;> norm_num
  have ha : a = 1 - b - c := by linarith
  constructor
  · intro hz
    have h0 := hz 0
    have h1 := hz 1
    have hbu : b * (det : ℚ) = (u : ℚ) := by
      dsimp only [det, u, triangleDet, triangleCramerU]
      push_cast
      rw [ha] at h0 h1
      linear_combination -(p₂ 1 - p₀ 1 : ℚ) * h0 + (p₂ 0 - p₀ 0 : ℚ) * h1
    have hcv : c * (det : ℚ) = (v : ℚ) := by
      dsimp only [det, v, triangleDet, triangleCramerV]
      push_cast
      rw [ha] at h0 h1
      linear_combination (p₁ 1 - p₀ 1 : ℚ) * h0 - (p₁ 0 - p₀ 0 : ℚ) * h1
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hs_posQ.ne']
      push_cast
      linear_combination (s : ℚ) * hbu
    · rw [eq_div_iff hs_posQ.ne']
      push_cast
      linear_combination (s : ℚ) * hcv
  · rintro ⟨hb, hc⟩ j
    have hbu : b * (det : ℚ) = (u : ℚ) := by
      have h1 : b * ((s * det : ℤ) : ℚ) = ((s * u : ℤ) : ℚ) := (eq_div_iff hs_posQ.ne').mp hb
      push_cast at h1
      exact mul_left_cancel₀ hsQ (by linear_combination h1)
    have hcv : c * (det : ℚ) = (v : ℚ) := by
      have h1 : c * ((s * det : ℤ) : ℚ) = ((s * v : ℤ) : ℚ) := (eq_div_iff hs_posQ.ne').mp hc
      push_cast at h1
      exact mul_left_cancel₀ hsQ (by linear_combination h1)
    have hid : (z j : ℚ) * (det : ℚ) =
        (p₀ j : ℚ) * (det : ℚ) + (u : ℚ) * ((p₁ j : ℚ) - (p₀ j : ℚ)) +
          (v : ℚ) * ((p₂ j : ℚ) - (p₀ j : ℚ)) := by
      fin_cases j
      · dsimp only [det, u, v, triangleDet, triangleCramerU, triangleCramerV]
        push_cast
        ring
      · dsimp only [det, u, v, triangleDet, triangleCramerU, triangleCramerV]
        push_cast
        ring
    apply mul_right_cancel₀ hdetQ
    rw [hid, ← hbu, ← hcv, ha]
    ring

private theorem triangle_cramer_iff (p₀ p₁ p₂ z : Fin 2 → ℤ)
    (hdet : triangleDet p₀ p₁ p₂ ≠ 0) :
    (InTriangle p₀ p₁ p₂ z ↔
      0 ≤ triangleSign p₀ p₁ p₂ * triangleCramerU p₀ p₂ z ∧
      0 ≤ triangleSign p₀ p₁ p₂ * triangleCramerV p₀ p₁ z ∧
      triangleSign p₀ p₁ p₂ * triangleCramerU p₀ p₂ z +
        triangleSign p₀ p₁ p₂ * triangleCramerV p₀ p₁ z ≤
        triangleSign p₀ p₁ p₂ * triangleDet p₀ p₁ p₂) ∧
    (InTriangleInt p₀ p₁ p₂ z ↔
      0 < triangleSign p₀ p₁ p₂ * triangleCramerU p₀ p₂ z ∧
      0 < triangleSign p₀ p₁ p₂ * triangleCramerV p₀ p₁ z ∧
      triangleSign p₀ p₁ p₂ * triangleCramerU p₀ p₂ z +
        triangleSign p₀ p₁ p₂ * triangleCramerV p₀ p₁ z <
        triangleSign p₀ p₁ p₂ * triangleDet p₀ p₁ p₂) := by
  let det := triangleDet p₀ p₁ p₂
  let s := triangleSign p₀ p₁ p₂
  let u := triangleCramerU p₀ p₂ z
  let v := triangleCramerV p₀ p₁ z
  have hs_pos : 0 < s * det := by
    dsimp only [s, triangleSign]
    split_ifs with hp
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hp) hdet]
  have hs_posQ : (0 : ℚ) < ((s * det : ℤ) : ℚ) := Int.cast_pos.mpr hs_pos
  let b0 : ℚ := ((s * u : ℤ) : ℚ) / ((s * det : ℤ) : ℚ)
  let c0 : ℚ := ((s * v : ℤ) : ℚ) / ((s * det : ℤ) : ℚ)
  have hsum_div : b0 + c0 = (((s * u : ℤ) : ℚ) + ((s * v : ℤ) : ℚ)) / ((s * det : ℤ) : ℚ) :=
    (add_div _ _ _).symm
  constructor
  · constructor
    · rintro ⟨a, b, c, ha, hb, hc, habc, hz⟩
      obtain ⟨rfl, rfl⟩ := (triangle_bary_cramer_uniq p₀ p₁ p₂ z hdet habc).mp hz
      have hsuQ : (0 : ℚ) ≤ ((s * u : ℤ) : ℚ) := (div_nonneg_iff.mp hb).resolve_right
        (fun h => not_le.mpr hs_posQ h.right) |>.left
      have hsvQ : (0 : ℚ) ≤ ((s * v : ℤ) : ℚ) := (div_nonneg_iff.mp hc).resolve_right
        (fun h => not_le.mpr hs_posQ h.right) |>.left
      have hdiv_le : (((s * u : ℤ) : ℚ) + ((s * v : ℤ) : ℚ)) / ((s * det : ℤ) : ℚ) ≤ 1 := by
        rw [← hsum_div]
        linarith
      have hsumQ : ((s * u : ℤ) : ℚ) + ((s * v : ℤ) : ℚ) ≤ ((s * det : ℤ) : ℚ) :=
        (div_le_one hs_posQ).mp hdiv_le
      exact ⟨by exact_mod_cast hsuQ, by exact_mod_cast hsvQ, by exact_mod_cast hsumQ⟩
    · rintro ⟨hsu, hsv, hsum⟩
      refine ⟨1 - b0 - c0, b0, c0, ?_, div_nonneg (by exact_mod_cast hsu) hs_posQ.le,
        div_nonneg (by exact_mod_cast hsv) hs_posQ.le, by ring,
        (triangle_bary_cramer_uniq p₀ p₁ p₂ z hdet (by ring)).mpr ⟨rfl, rfl⟩⟩
      have h2 : b0 + c0 ≤ 1 := by
        rw [hsum_div, ← Int.cast_add, div_le_one hs_posQ]
        exact Int.cast_le.mpr hsum
      linarith
  · constructor
    · rintro ⟨a, b, c, ha, hb, hc, habc, hz⟩
      obtain ⟨rfl, rfl⟩ := (triangle_bary_cramer_uniq p₀ p₁ p₂ z hdet habc).mp hz
      have hsuQ : (0 : ℚ) < ((s * u : ℤ) : ℚ) := (div_pos_iff.mp hb).resolve_right
        (fun h => not_lt.mpr hs_posQ.le h.right) |>.left
      have hsvQ : (0 : ℚ) < ((s * v : ℤ) : ℚ) := (div_pos_iff.mp hc).resolve_right
        (fun h => not_lt.mpr hs_posQ.le h.right) |>.left
      have hdiv_lt : (((s * u : ℤ) : ℚ) + ((s * v : ℤ) : ℚ)) / ((s * det : ℤ) : ℚ) < 1 := by
        rw [← hsum_div]
        linarith
      have hsumQ : ((s * u : ℤ) : ℚ) + ((s * v : ℤ) : ℚ) < ((s * det : ℤ) : ℚ) :=
        (div_lt_one hs_posQ).mp hdiv_lt
      exact ⟨by exact_mod_cast hsuQ, by exact_mod_cast hsvQ, by exact_mod_cast hsumQ⟩
    · rintro ⟨hsu, hsv, hsum⟩
      refine ⟨1 - b0 - c0, b0, c0, ?_, div_pos (Int.cast_pos.mpr hsu) hs_posQ,
        div_pos (Int.cast_pos.mpr hsv) hs_posQ, by ring,
        (triangle_bary_cramer_uniq p₀ p₁ p₂ z hdet (by ring)).mpr ⟨rfl, rfl⟩⟩
      have h2 : b0 + c0 < 1 := by
        rw [hsum_div, ← Int.cast_add, div_lt_one hs_posQ]
        exact Int.cast_lt.mpr hsum
      linarith

private theorem inTriangle_mem_box (p₀ p₁ p₂ z : Fin 2 → ℤ) (hz : InTriangle p₀ p₁ p₂ z) :
    z ∈ ((Finset.Icc (min (p₀ 0) (min (p₁ 0) (p₂ 0))) (max (p₀ 0) (max (p₁ 0) (p₂ 0))) ×ˢ
      Finset.Icc (min (p₀ 1) (min (p₁ 1) (p₂ 1))) (max (p₀ 1) (max (p₁ 1) (p₂ 1)))).image
      (fun p => fun j : Fin 2 => if j.val = 0 then p.fst else p.snd)) := by
  obtain ⟨a, b, c, ha, hb, hc, habc, heq⟩ := hz
  have hcoord : ∀ j : Fin 2,
      min (p₀ j) (min (p₁ j) (p₂ j)) ≤ z j ∧ z j ≤ max (p₀ j) (max (p₁ j) (p₂ j)) := by
    intro j
    let mn : ℤ := min (p₀ j) (min (p₁ j) (p₂ j))
    let mx : ℤ := max (p₀ j) (max (p₁ j) (p₂ j))
    have hmn0 : (mn : ℚ) ≤ (p₀ j : ℚ) := Int.cast_le.mpr (min_le_left _ _)
    have hmn1 : (mn : ℚ) ≤ (p₁ j : ℚ) :=
      Int.cast_le.mpr (le_trans (min_le_right _ _) (min_le_left _ _))
    have hmn2 : (mn : ℚ) ≤ (p₂ j : ℚ) :=
      Int.cast_le.mpr (le_trans (min_le_right _ _) (min_le_right _ _))
    have hmx0 : (p₀ j : ℚ) ≤ (mx : ℚ) := Int.cast_le.mpr (le_max_left _ _)
    have hmx1 : (p₁ j : ℚ) ≤ (mx : ℚ) :=
      Int.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
    have hmx2 : (p₂ j : ℚ) ≤ (mx : ℚ) :=
      Int.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
    have hloQ : (mn : ℚ) ≤ (z j : ℚ) := by
      rw [heq j]
      have h1 : (mn : ℚ) = a * (mn : ℚ) + b * (mn : ℚ) + c * (mn : ℚ) := by
        linear_combination -(mn : ℚ) * habc
      rw [h1]
      nlinarith
    have hhiQ : (z j : ℚ) ≤ (mx : ℚ) := by
      rw [heq j]
      have h1 : (mx : ℚ) = a * (mx : ℚ) + b * (mx : ℚ) + c * (mx : ℚ) := by
        linear_combination -(mx : ℚ) * habc
      rw [h1]
      nlinarith
    exact ⟨Int.cast_le.mp hloQ, Int.cast_le.mp hhiQ⟩
  rw [Finset.mem_image]
  refine ⟨(z 0, z 1), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (hcoord 0), Finset.mem_Icc.mpr (hcoord 1)⟩, ?_⟩
  funext j
  fin_cases j <;> rfl

/-- Exact membership characterization for `triangleIntPts` and `triangleBdryPts` (handling both
positive and negative determinant orientation). -/
theorem mem_trianglePts_iff (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0)
    (z : Fin 2 → ℤ) :
    (z ∈ triangleIntPts p₀ p₁ p₂ ↔ InTriangleInt p₀ p₁ p₂ z) ∧
    (z ∈ triangleBdryPts p₀ p₁ p₂ ↔ InTriangle p₀ p₁ p₂ z ∧ ¬ InTriangleInt p₀ p₁ p₂ z) := by
  have hcram := triangle_cramer_iff p₀ p₁ p₂ z hdet
  constructor
  · unfold triangleIntPts
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact hcram.right.mpr h.right
    · intro h
      have hcl : InTriangle p₀ p₁ p₂ z := by
        obtain ⟨a, b, c, ha, hb, hc, habc, heq⟩ := h
        exact ⟨a, b, c, ha.le, hb.le, hc.le, habc, heq⟩
      exact ⟨inTriangle_mem_box p₀ p₁ p₂ z hcl, hcram.right.mp h⟩
  · unfold triangleBdryPts
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hclCram, hnotIntCram⟩
      exact ⟨hcram.left.mpr hclCram, fun hi => hnotIntCram (hcram.right.mp hi)⟩
    · rintro ⟨hcl, hnotInt⟩
      exact ⟨inTriangle_mem_box p₀ p₁ p₂ z hcl,
        hcram.left.mp hcl, fun hi => hnotInt (hcram.right.mpr hi)⟩

end LatticeTriangleCramer

/-! ### 2D Lattice Segments, Parallelogram Diagonal Splitting, and Triangle Boundary -/

section TriangleDecomposition

private theorem card_lattice_segment_closed (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    ∃ S : Finset (Fin 2 → ℤ),
      (∀ w, w ∈ S ↔ ∃ c : ℚ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ j : Fin 2, (w j : ℚ) = c * (v j : ℚ)) ∧
      S.card = (v 0).gcd (v 1) + 1 := by
  let g : ℕ := (v 0).gcd (v 1)
  have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext fun j => by fin_cases j <;> simp [hall.left, hall.right])
  have hg_pos : 0 < g := by
    rcases hv_or with h0 | h1
    · exact Int.gcd_pos_of_ne_zero_left (v 1) h0
    · exact Int.gcd_pos_of_ne_zero_right (v 0) h1
  have hgQ_pos : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
  let u : Fin 2 → ℤ := fun j => v j / (g : ℤ)
  have hu : ∀ j : Fin 2, u j * (g : ℤ) = v j := fun j => by
    fin_cases j
    · exact Int.ediv_mul_cancel (Int.gcd_dvd_left (v 0) (v 1))
    · exact Int.ediv_mul_cancel (Int.gcd_dvd_right (v 0) (v 1))
  let x : ℤ := Int.gcdA (v 0) (v 1)
  let y : ℤ := Int.gcdB (v 0) (v 1)
  have hbez : v 0 * x + v 1 * y = (g : ℤ) := (Int.gcd_eq_gcd_ab (v 0) (v 1)).symm
  -- Parameterize lattice points on `[0, v]` as `k • (v / g)` for `k ∈ {0, …, g}`.
  let f : ℕ → Fin 2 → ℤ := fun k j => (k : ℤ) * u j
  have hf_coord : ∀ (k : ℕ) (j : Fin 2), ((f k j : ℤ) : ℚ) = (k : ℚ) / (g : ℚ) * (v j : ℚ) := by
    intro k j
    have hfj : ((f k j : ℤ) : ℚ) = (k : ℚ) * (u j : ℚ) := by simp [f]
    have hujQ : (u j : ℚ) * (g : ℚ) = (v j : ℚ) := by exact_mod_cast hu j
    rw [hfj, ← hujQ]
    field_simp [hgQ_pos.ne']
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hcoord : ∀ j : Fin 2, v j ≠ 0 → k₁ = k₂ := fun j hne => by
      have huj_ne : u j ≠ 0 := fun hz => by
        have := hu j
        rw [hz, zero_mul] at this
        exact hne this.symm
      exact Int.ofNat.inj (mul_right_cancel₀ huj_ne (congrFun h j))
    rcases hv_or with hne0 | hne1
    · exact hcoord 0 hne0
    · exact hcoord 1 hne1
  refine ⟨(Finset.range (g + 1)).image f, fun w => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(k : ℚ) / (g : ℚ), div_nonneg (Nat.cast_nonneg k) hgQ_pos.le,
        (div_le_one hgQ_pos).mpr (Nat.cast_le.mpr (by omega)), hf_coord k⟩
    · rintro ⟨c, hc0, hc1, hw⟩
      let kZ : ℤ := x * w 0 + y * w 1
      have hkZ_eq : (kZ : ℚ) = c * (g : ℚ) := by
        have hbezQ : (v 0 : ℚ) * (x : ℚ) + (v 1 : ℚ) * (y : ℚ) = (g : ℚ) := by exact_mod_cast hbez
        dsimp only [kZ]
        push_cast
        rw [hw 0, hw 1]
        linear_combination c * hbezQ
      have hkZ_ge : 0 ≤ kZ := by
        have h1 : (0 : ℚ) ≤ (kZ : ℚ) := by
          rw [hkZ_eq]
          exact mul_nonneg hc0 hgQ_pos.le
        exact_mod_cast h1
      have hkZ_le : kZ ≤ (g : ℤ) := by
        have h1 : (kZ : ℚ) ≤ (g : ℚ) := by
          rw [hkZ_eq]
          nlinarith [hc1, hgQ_pos]
        exact_mod_cast h1
      let k : ℕ := kZ.toNat
      have hk_eq : (k : ℤ) = kZ := Int.toNat_of_nonneg hkZ_ge
      refine ⟨k, by omega, funext fun j => ?_⟩
      have hc_eq : c = (k : ℚ) / (g : ℚ) := by
        rw [eq_div_iff hgQ_pos.ne', ← hkZ_eq, ← hk_eq]
        simp
      have hj : ((f k j : ℤ) : ℚ) = (w j : ℚ) := by rw [hf_coord k j, ← hc_eq, hw j]
      exact_mod_cast hj
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]

private theorem card_lattice_segment_open (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    ∃ S : Finset (Fin 2 → ℤ),
      (∀ w, w ∈ S ↔ ∃ c : ℚ, 0 < c ∧ c < 1 ∧ ∀ j : Fin 2, (w j : ℚ) = c * (v j : ℚ)) ∧
      S.card = (v 0).gcd (v 1) - 1 := by
  obtain ⟨Scl, hScl_mem, hScl_card⟩ := card_lattice_segment_closed v hv
  have h0_mem : (0 : Fin 2 → ℤ) ∈ Scl :=
    (hScl_mem 0).mpr ⟨0, le_rfl, zero_le_one, fun j => by simp⟩
  have hv_mem : v ∈ Scl := (hScl_mem v).mpr ⟨1, zero_le_one, le_rfl, fun j => by simp⟩
  let S := (Scl.erase 0).erase v
  have hv_ex : ∃ j : Fin 2, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  refine ⟨S, fun w => ?_, ?_⟩
  · simp only [S, Finset.mem_erase, hScl_mem]
    constructor
    · rintro ⟨hwv, hw0, c, hc0, hc1, hweq⟩
      have hc_ne0 : c ≠ 0 := fun h0 => hw0 (funext fun j => by
        have hj := hweq j
        rw [h0, zero_mul] at hj
        exact_mod_cast hj)
      have hc_ne1 : c ≠ 1 := fun h1 => hwv (funext fun j => by
        have hj := hweq j
        rw [h1, one_mul] at hj
        exact_mod_cast hj)
      exact ⟨c, lt_of_le_of_ne hc0 hc_ne0.symm, lt_of_le_of_ne hc1 hc_ne1, hweq⟩
    · rintro ⟨c, hc0, hc1, hweq⟩
      obtain ⟨j, hj⟩ := hv_ex
      have hvQ : (v j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hj
      refine ⟨fun hwv => ?_, fun hw0 => ?_, c, hc0.le, hc1.le, hweq⟩
      · have hj' := hweq j
        rw [hwv] at hj'
        have hc1' : c = 1 := mul_right_cancel₀ hvQ (by linarith)
        linarith
      · have hj' := hweq j
        rw [hw0] at hj'
        have hc0' : c = 0 := mul_right_cancel₀ hvQ (by simpa using hj'.symm)
        linarith
  · have hSdef : S = (Scl.erase 0).erase v := rfl
    finset_card [hSdef, hScl_card, h0_mem, hv_mem, hv]

/-- First rational coordinate of `w` in the 2D integer basis `{v₁, v₂}`. -/
private def basis2Coord1 (v₁ v₂ w : Fin 2 → ℤ) : ℚ :=
  ((w 0 * v₂ 1 - w 1 * v₂ 0 : ℤ) : ℚ) / ((v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 : ℤ) : ℚ)

/-- Second rational coordinate of `w` in the 2D integer basis `{v₁, v₂}`. -/
private def basis2Coord2 (v₁ v₂ w : Fin 2 → ℤ) : ℚ :=
  ((v₁ 0 * w 1 - v₁ 1 * w 0 : ℤ) : ℚ) / ((v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 : ℤ) : ℚ)

/-- Coordinates of `w` in `{v₁, v₂}` lie in the open unit square `(0, 1) × (0, 1)`. -/
private structure InBasis2OpenSquare (v₁ v₂ w : Fin 2 → ℤ) : Prop where
  coord1_pos : 0 < basis2Coord1 v₁ v₂ w
  coord1_lt_one : basis2Coord1 v₁ v₂ w < 1
  coord2_pos : 0 < basis2Coord2 v₁ v₂ w
  coord2_lt_one : basis2Coord2 v₁ v₂ w < 1

/-- Coordinates of `w` in `{v₁, v₂}` lie in the open simplex `c₁ > 0, c₂ > 0, c₁ + c₂ < 1`. -/
private structure InBasis2OpenTriangle (v₁ v₂ w : Fin 2 → ℤ) : Prop where
  coord1_pos : 0 < basis2Coord1 v₁ v₂ w
  coord2_pos : 0 < basis2Coord2 v₁ v₂ w
  sum_lt_one : basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w < 1

/-- Coordinates of `w` in `{v₁, v₂}` lie in the closed simplex `c₁ ≥ 0, c₂ ≥ 0, c₁ + c₂ ≤ 1`. -/
private structure InBasis2ClosedTriangle (v₁ v₂ w : Fin 2 → ℤ) : Prop where
  coord1_nonneg : 0 ≤ basis2Coord1 v₁ v₂ w
  coord2_nonneg : 0 ≤ basis2Coord2 v₁ v₂ w
  sum_le_one : basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w ≤ 1

/-- Coordinates of `w` in `{v₁, v₂}` lie on the open diagonal `c₁ > 0, c₂ > 0, c₁ + c₂ = 1`. -/
private structure OnBasis2OpenDiag (v₁ v₂ w : Fin 2 → ℤ) : Prop where
  coord1_pos : 0 < basis2Coord1 v₁ v₂ w
  coord2_pos : 0 < basis2Coord2 v₁ v₂ w
  sum_eq_one : basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w = 1

/-- Unique rational coordinates in a nondegenerate integer basis `{v₁, v₂}` of `ℚ²`. -/
private theorem basis2_coord_iff (v₁ v₂ : Fin 2 → ℤ)
    (hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (w : Fin 2 → ℤ) (a b : ℚ) :
    (∀ j : Fin 2, (w j : ℚ) = a * (v₁ j : ℚ) + b * (v₂ j : ℚ)) ↔
      (a = basis2Coord1 v₁ v₂ w ∧ b = basis2Coord2 v₁ v₂ w) := by
  have hdetQ : ((v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  constructor
  · intro hw
    have h0 := hw 0
    have h1 := hw 1
    refine ⟨?_, ?_⟩
    · rw [basis2Coord1, eq_div_iff hdetQ]
      push_cast
      linear_combination -(v₂ 1 : ℚ) * h0 + (v₂ 0 : ℚ) * h1
    · rw [basis2Coord2, eq_div_iff hdetQ]
      push_cast
      linear_combination (v₁ 1 : ℚ) * h0 - (v₁ 0 : ℚ) * h1
  · rintro ⟨rfl, rfl⟩ j
    dsimp only [basis2Coord1, basis2Coord2]
    apply mul_right_cancel₀ hdetQ
    field_simp [hdetQ]
    fin_cases j
    · push_cast
      ring
    · push_cast
      ring

/-- Characterization of parallelogram interior, triangle interior, and closed triangle lattice
points in the unique basis `{p₁ - p₀, p₂ - p₀}`. -/
private theorem triangle_basis2_mem_iff (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (∀ w : Fin 2 → ℤ, w ∈ zonotopeRelIntLatticePts ![p₁ - p₀, p₂ - p₀] 1 ↔
      InBasis2OpenSquare (p₁ - p₀) (p₂ - p₀) w) ∧
    (∀ z : Fin 2 → ℤ, z ∈ triangleIntPts p₀ p₁ p₂ ↔
      InBasis2OpenTriangle (p₁ - p₀) (p₂ - p₀) (z - p₀)) ∧
    (∀ z : Fin 2 → ℤ, InTriangle p₀ p₁ p₂ z ↔
      InBasis2ClosedTriangle (p₁ - p₀) (p₂ - p₀) (z - p₀)) := by
  let v₁ := p₁ - p₀
  let v₂ := p₂ - p₀
  have hdet' : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := hdet
  have hbary_iff : ∀ (z : Fin 2 → ℤ) (a b c : ℚ), a + b + c = 1 →
      ((∀ j : Fin 2, (z j : ℚ) = a * (p₀ j : ℚ) + b * (p₁ j : ℚ) + c * (p₂ j : ℚ)) ↔
        (b = basis2Coord1 v₁ v₂ (z - p₀) ∧ c = basis2Coord2 v₁ v₂ (z - p₀))) :=
    fun z a b c habc => by
    rw [← basis2_coord_iff v₁ v₂ hdet' (z - p₀) b c]
    refine forall_congr' fun j => ?_
    have ha : a = 1 - b - c := by linarith
    simp only [Pi.sub_apply, Int.cast_sub, v₁, v₂, ha]
    constructor <;> intro h <;> linarith
  refine ⟨fun w => ?_, fun z => ?_, fun z => ?_⟩
  · rw [(mem_zonotopeLatticePts_iff ![v₁, v₂] 1 w).right]
    constructor
    · rintro ⟨lam, hlam, heq⟩
      have hrep : ∀ j : Fin 2, (w j : ℚ) = lam 0 * (v₁ j : ℚ) + lam 1 * (v₂ j : ℚ) := fun j => by
        simpa [Fin.sum_univ_two] using heq j
      obtain ⟨h1, h2⟩ := (basis2_coord_iff v₁ v₂ hdet' w (lam 0) (lam 1)).mp hrep
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← h1]
        exact (hlam 0).left
      · rw [← h1]
        simpa using (hlam 0).right
      · rw [← h2]
        exact (hlam 1).left
      · rw [← h2]
        simpa using (hlam 1).right
    · rintro ⟨h1l, h1r, h2l, h2r⟩
      refine ⟨![basis2Coord1 v₁ v₂ w, basis2Coord2 v₁ v₂ w], fun i => ?_, fun j => ?_⟩
      · fin_cases i
        · exact ⟨h1l, by simpa using h1r⟩
        · exact ⟨h2l, by simpa using h2r⟩
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (basis2_coord_iff v₁ v₂ hdet' w _ _).mpr ⟨rfl, rfl⟩ j
  · rw [(mem_trianglePts_iff p₀ p₁ p₂ hdet z).left]
    constructor
    · rintro ⟨a, b, c, ha, hb, hc, habc, heq⟩
      obtain ⟨rfl, rfl⟩ := (hbary_iff z a b c habc).mp heq
      exact ⟨hb, hc, by linarith⟩
    · rintro ⟨hb, hc, hsum⟩
      exact ⟨1 - basis2Coord1 v₁ v₂ (z - p₀) - basis2Coord2 v₁ v₂ (z - p₀),
        basis2Coord1 v₁ v₂ (z - p₀), basis2Coord2 v₁ v₂ (z - p₀),
        by linarith, hb, hc, by ring, (hbary_iff z _ _ _ (by ring)).mpr ⟨rfl, rfl⟩⟩
  · constructor
    · rintro ⟨a, b, c, ha, hb, hc, habc, heq⟩
      obtain ⟨rfl, rfl⟩ := (hbary_iff z a b c habc).mp heq
      exact ⟨hb, hc, by linarith⟩
    · rintro ⟨hb, hc, hsum⟩
      exact ⟨1 - basis2Coord1 v₁ v₂ (z - p₀) - basis2Coord2 v₁ v₂ (z - p₀),
        basis2Coord1 v₁ v₂ (z - p₀), basis2Coord2 v₁ v₂ (z - p₀),
        by linarith, hb, hc, by ring, (hbary_iff z _ _ _ (by ring)).mpr ⟨rfl, rfl⟩⟩

private theorem mem_triangleBdryPts_basis2_iff (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) (z : Fin 2 → ℤ) :
    z ∈ triangleBdryPts p₀ p₁ p₂ ↔
      InBasis2ClosedTriangle (p₁ - p₀) (p₂ - p₀) (z - p₀) ∧
        ¬ InBasis2OpenTriangle (p₁ - p₀) (p₂ - p₀) (z - p₀) := by
  obtain ⟨_, hTint_iff, hTcl_iff⟩ := triangle_basis2_mem_iff p₀ p₁ p₂ hdet
  rw [(mem_trianglePts_iff p₀ p₁ p₂ hdet z).right, hTcl_iff,
    ← (mem_trianglePts_iff p₀ p₁ p₂ hdet z).left, hTint_iff]

/-- Characterization of lattice points on the open diagonal between `v₁` and `v₂` in
`(v₁, v₂)`-coordinates: `OnBasis2OpenDiag v₁ v₂ w` iff `w - v₁` lies on the open segment
`(0, v₂ - v₁)`. -/
private theorem basis2_open_diag_iff (v₁ v₂ : Fin 2 → ℤ)
    (hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (w : Fin 2 → ℤ) :
    OnBasis2OpenDiag v₁ v₂ w ↔
      ∃ c : ℚ, 0 < c ∧ c < 1 ∧ ∀ j : Fin 2, ((w - v₁) j : ℚ) = c * ((v₂ - v₁) j : ℚ) := by
  constructor
  · rintro ⟨hc1, hc2, hsum⟩
    refine ⟨basis2Coord2 v₁ v₂ w, hc2, by linarith, fun j => ?_⟩
    have hj := (basis2_coord_iff v₁ v₂ hdet w (basis2Coord1 v₁ v₂ w)
      (basis2Coord2 v₁ v₂ w)).mpr ⟨rfl, rfl⟩ j
    have h1 : basis2Coord1 v₁ v₂ w = 1 - basis2Coord2 v₁ v₂ w := by linarith
    rw [h1] at hj
    simp only [Pi.sub_apply, Int.cast_sub] at hj ⊢
    linarith
  · rintro ⟨c, hc0, hc1, hweq⟩
    have hrep : ∀ j : Fin 2, (w j : ℚ) = (1 - c) * (v₁ j : ℚ) + c * (v₂ j : ℚ) := fun j => by
      have hj := hweq j
      simp only [Pi.sub_apply, Int.cast_sub] at hj
      linarith
    obtain ⟨h1, h2⟩ := (basis2_coord_iff v₁ v₂ hdet w (1 - c) c).mp hrep
    refine ⟨?_, ?_, ?_⟩
    · rw [← h1]
      linarith
    · rw [← h2]
      exact hc0
    · rw [← h1, ← h2]
      ring

private theorem sub_ne_zero_of_det_ne_zero (v₁ v₂ : Fin 2 → ℤ)
    (hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) : v₂ - v₁ ≠ 0 := fun h0 => by
  have h00 : v₂ 0 = v₁ 0 := sub_eq_zero.mp (congrFun h0 0)
  have h01 : v₂ 1 = v₁ 1 := sub_eq_zero.mp (congrFun h0 1)
  apply hdet
  rw [h00, h01]
  ring

/-- Splitting the interior of the fundamental parallelogram `Z(![p₁ - p₀, p₂ - p₀], 1)` along the
diagonal `c1 + c2 = 1` into two congruent copies of `triangleIntPts` plus the open diagonal. -/
theorem card_zonotopeRelInt_parallelogram_eq (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (zonotopeRelIntLatticePts ![p₁ - p₀, p₂ - p₀] 1).card =
      2 * (triangleIntPts p₀ p₁ p₂).card + ((p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) - 1) := by
  let v₁ := p₁ - p₀
  let v₂ := p₂ - p₀
  have hdet' : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := hdet
  obtain ⟨hZint_iff0, hTint_iff, _⟩ := triangle_basis2_mem_iff p₀ p₁ p₂ hdet
  obtain ⟨S3_open, hS3_open_mem, hS3_open_card⟩ :=
    card_lattice_segment_open (v₂ - v₁) (sub_ne_zero_of_det_ne_zero v₁ v₂ hdet')
  -- Partition the parallelogram interior into `c₁ + c₂ < 1`, `c₁ + c₂ = 1`, and `c₁ + c₂ > 1`.
  let Zint := zonotopeRelIntLatticePts ![v₁, v₂] 1
  have hZint_iff : ∀ w : Fin 2 → ℤ, w ∈ Zint ↔ InBasis2OpenSquare v₁ v₂ w := hZint_iff0
  let Zlo := Zint.filter fun w => basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w < 1
  let Zeq := Zint.filter fun w => basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w = 1
  let Zhi := Zint.filter fun w => 1 < basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w
  have hZint_part : Zint.card = Zlo.card + Zeq.card + Zhi.card := by
    have hunion : Zint = (Zlo ∪ Zeq) ∪ Zhi := by
      ext w
      simp only [Finset.mem_union, Zlo, Zeq, Zhi, Finset.mem_filter]
      constructor
      · intro hw
        rcases lt_trichotomy (basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w) 1 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hw, hlt⟩)
        · exact Or.inl (Or.inr ⟨hw, heq⟩)
        · exact Or.inr ⟨hw, hgt⟩
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    rw [hunion, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    · rw [Finset.disjoint_left]
      intro w h12 h3
      simp only [Finset.mem_union, Zlo, Zeq, Zhi, Finset.mem_filter] at h12 h3
      rcases h12 with ⟨_, hlt⟩ | ⟨_, heq⟩ <;> linarith [h3.right]
  have hZlo_card : Zlo.card = (triangleIntPts p₀ p₁ p₂).card := by
    refine Finset.card_bij (fun w _ => p₀ + w)
      (fun w hw => by
        obtain ⟨hsq, hsum⟩ := Finset.mem_filter.mp hw
        have hsq' := (hZint_iff w).mp hsq
        rw [hTint_iff, add_sub_cancel_left]
        exact ⟨hsq'.coord1_pos, hsq'.coord2_pos, hsum⟩)
      (fun _ _ _ _ h => add_left_cancel h)
      (fun z hz => by
        have ht := (hTint_iff z).mp hz
        refine ⟨z - p₀, ?_, add_sub_cancel p₀ z⟩
        refine Finset.mem_filter.mpr ⟨(hZint_iff _).mpr ?_, ht.sum_lt_one⟩
        exact ⟨ht.coord1_pos, by linarith [ht.coord2_pos, ht.sum_lt_one],
          ht.coord2_pos, by linarith [ht.coord1_pos, ht.sum_lt_one]⟩)
  -- Central reflection `w ↦ v₁ + v₂ - w` bijects `Zhi` onto `Zlo`.
  have hflip_coord : ∀ w : Fin 2 → ℤ,
      basis2Coord1 v₁ v₂ (v₁ + v₂ - w) = 1 - basis2Coord1 v₁ v₂ w ∧
      basis2Coord2 v₁ v₂ (v₁ + v₂ - w) = 1 - basis2Coord2 v₁ v₂ w := fun w => by
    have hrep : ∀ j : Fin 2, ((v₁ + v₂ - w) j : ℚ) =
        (1 - basis2Coord1 v₁ v₂ w) * (v₁ j : ℚ) + (1 - basis2Coord2 v₁ v₂ w) * (v₂ j : ℚ) :=
      fun j => by
        have hj := (basis2_coord_iff v₁ v₂ hdet' w _ _).mpr ⟨rfl, rfl⟩ j
        simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
        linarith
    have h := (basis2_coord_iff v₁ v₂ hdet' (v₁ + v₂ - w) _ _).mp hrep
    exact ⟨h.left.symm, h.right.symm⟩
  have hZhi_card : Zhi.card = Zlo.card := by
    refine Finset.card_bij (fun w _ => v₁ + v₂ - w)
      (fun w hw => by
        obtain ⟨hsq, hsum⟩ := Finset.mem_filter.mp hw
        have hsq' := (hZint_iff w).mp hsq
        obtain ⟨hf1, hf2⟩ := hflip_coord w
        refine Finset.mem_filter.mpr ⟨(hZint_iff _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
          linarith [hsq'.coord1_pos, hsq'.coord1_lt_one, hsq'.coord2_pos, hsq'.coord2_lt_one])
      (fun _ _ _ _ h => by simpa using congrArg (fun u => v₁ + v₂ - u) h)
      (fun w hw => by
        obtain ⟨hsq, hsum⟩ := Finset.mem_filter.mp hw
        have hsq' := (hZint_iff w).mp hsq
        obtain ⟨hf1, hf2⟩ := hflip_coord w
        refine ⟨v₁ + v₂ - w, ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨(hZint_iff _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
          linarith [hsq'.coord1_pos, hsq'.coord1_lt_one, hsq'.coord2_pos, hsq'.coord2_lt_one])
  have hZeq_card : Zeq.card = ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) - 1 := by
    rw [← hS3_open_card]
    refine Finset.card_bij (fun w _ => w - v₁)
      (fun w hw => by
        obtain ⟨hsq, hsum⟩ := Finset.mem_filter.mp hw
        have hsq' := (hZint_iff w).mp hsq
        exact (hS3_open_mem _).mpr ((basis2_open_diag_iff v₁ v₂ hdet' w).mp
          ⟨hsq'.coord1_pos, hsq'.coord2_pos, hsum⟩))
      (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun u hu => by
        refine ⟨v₁ + u, ?_, add_sub_cancel_left v₁ u⟩
        have hdiag := (basis2_open_diag_iff v₁ v₂ hdet' (v₁ + u)).mpr
          (by simpa only [add_sub_cancel_left] using (hS3_open_mem u).mp hu)
        refine Finset.mem_filter.mpr ⟨(hZint_iff _).mpr ?_, hdiag.sum_eq_one⟩
        exact ⟨hdiag.coord1_pos, by linarith [hdiag.coord2_pos, hdiag.sum_eq_one],
          hdiag.coord2_pos, by linarith [hdiag.coord1_pos, hdiag.sum_eq_one]⟩)
  have hv3_eq : ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) = (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) := by
    simp only [Pi.sub_apply, v₁, v₂, sub_sub_sub_cancel_right]
  change Zint.card = _
  rw [hZint_part, hZhi_card, hZlo_card, hZeq_card, hv3_eq]
  omega

/-- Counting the boundary lattice points on the two closed edges meeting at `p₀`:
`|∂T \ open_diag| = gcd(p₁ - p₀) + gcd(p₂ - p₀) + 1`. -/
private theorem card_triangleBdry_sides_eq (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    ((triangleBdryPts p₀ p₁ p₂).filter fun z =>
      ¬ (0 < basis2Coord1 (p₁ - p₀) (p₂ - p₀) (z - p₀) ∧
         0 < basis2Coord2 (p₁ - p₀) (p₂ - p₀) (z - p₀))).card =
      (p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1) + 1 := by
  let v₁ := p₁ - p₀
  let v₂ := p₂ - p₀
  have hdet' : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := hdet
  have hv₁_ne : v₁ ≠ 0 := fun h => hdet' (by
    rw [congrFun h 0, congrFun h 1]
    simp)
  have hv₂_ne : v₂ ≠ 0 := fun h => hdet' (by
    rw [congrFun h 0, congrFun h 1]
    simp)
  obtain ⟨S1_cl, hS1_cl_mem, hS1_cl_card⟩ := card_lattice_segment_closed v₁ hv₁_ne
  obtain ⟨S2_cl, hS2_cl_mem, hS2_cl_card⟩ := card_lattice_segment_closed v₂ hv₂_ne
  let B_sides := (triangleBdryPts p₀ p₁ p₂).filter fun z =>
    ¬ (0 < basis2Coord1 v₁ v₂ (z - p₀) ∧ 0 < basis2Coord2 v₁ v₂ (z - p₀))
  -- Identify `B_sides` with the union of the two closed lattice segments meeting at `p₀`.
  have hB_sides_eq : B_sides = S1_cl.image (fun w => p₀ + w) ∪ S2_cl.image (fun w => p₀ + w) := by
    ext z
    rw [Finset.mem_filter, mem_triangleBdryPts_basis2_iff p₀ p₁ p₂ hdet z,
      Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp_rw [hS1_cl_mem, hS2_cl_mem]
    constructor
    · rintro ⟨⟨⟨h1, h2, hsum⟩, _⟩, hnot⟩
      have hor : basis2Coord1 v₁ v₂ (z - p₀) = 0 ∨ basis2Coord2 v₁ v₂ (z - p₀) = 0 := by
        by_contra hne
        push Not at hne
        exact hnot ⟨lt_of_le_of_ne h1 hne.left.symm, lt_of_le_of_ne h2 hne.right.symm⟩
      rcases hor with hc1 | hc2
      · refine Or.inr ⟨z - p₀, ⟨basis2Coord2 v₁ v₂ (z - p₀), h2, by linarith, fun j => ?_⟩,
          add_sub_cancel p₀ z⟩
        have hj := (basis2_coord_iff v₁ v₂ hdet' (z - p₀) _ _).mpr ⟨rfl, rfl⟩ j
        rwa [hc1, zero_mul, zero_add] at hj
      · refine Or.inl ⟨z - p₀, ⟨basis2Coord1 v₁ v₂ (z - p₀), h1, by linarith, fun j => ?_⟩,
          add_sub_cancel p₀ z⟩
        have hj := (basis2_coord_iff v₁ v₂ hdet' (z - p₀) _ _).mpr ⟨rfl, rfl⟩ j
        rwa [hc2, zero_mul, add_zero] at hj
    · rintro (⟨w, ⟨c, hc0, hc1, hweq⟩, rfl⟩ | ⟨w, ⟨c, hc0, hc1, hweq⟩, rfl⟩)
      · rw [add_sub_cancel_left]
        obtain ⟨h1, h2⟩ := (basis2_coord_iff v₁ v₂ hdet' w c 0).mp fun j => by
          rw [zero_mul, add_zero]
          exact hweq j
        refine ⟨⟨⟨?_, ?_, ?_⟩, fun h => by linarith [h.coord2_pos]⟩,
          fun h => by linarith [h.right]⟩ <;> linarith
      · rw [add_sub_cancel_left]
        obtain ⟨h1, h2⟩ := (basis2_coord_iff v₁ v₂ hdet' w 0 c).mp fun j => by
          rw [zero_mul, zero_add]
          exact hweq j
        refine ⟨⟨⟨?_, ?_, ?_⟩, fun h => by linarith [h.coord1_pos]⟩,
          fun h => by linarith [h.left]⟩ <;> linarith
  have hB_sides_inter :
      S1_cl.image (fun w => p₀ + w) ∩ S2_cl.image (fun w => p₀ + w) = {p₀} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, hS1_cl_mem, hS2_cl_mem, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨w₁, ⟨c₁, _, _, hw₁⟩, rfl⟩, ⟨w₂, ⟨c₂, _, _, hw₂⟩, hweq⟩⟩
      have hw : w₂ = w₁ := add_left_cancel hweq
      subst hw
      obtain ⟨h1, _⟩ := (basis2_coord_iff v₁ v₂ hdet' w₂ c₁ 0).mp fun j => by
        rw [zero_mul, add_zero]
        exact hw₁ j
      obtain ⟨h2, _⟩ := (basis2_coord_iff v₁ v₂ hdet' w₂ 0 c₂).mp fun j => by
        rw [zero_mul, zero_add]
        exact hw₂ j
      have hw0 : w₂ = 0 := funext fun j => by
        have hj := hw₁ j
        rw [h1.trans h2.symm, zero_mul] at hj
        exact_mod_cast hj
      rw [hw0, add_zero]
    · rintro rfl
      exact ⟨⟨0, ⟨0, le_rfl, zero_le_one, fun j => by simp⟩, add_zero _⟩,
             ⟨0, ⟨0, le_rfl, zero_le_one, fun j => by simp⟩, add_zero _⟩⟩
  have hinc := Finset.card_union_add_card_inter
    (S1_cl.image fun w => p₀ + w) (S2_cl.image fun w => p₀ + w)
  rw [← hB_sides_eq, hB_sides_inter, Finset.card_singleton,
    Finset.card_image_of_injective _ (add_right_injective p₀),
    Finset.card_image_of_injective _ (add_right_injective p₀),
    hS1_cl_card, hS2_cl_card] at hinc
  change B_sides.card = (v₁ 0).gcd (v₁ 1) + (v₂ 0).gcd (v₂ 1) + 1
  omega

/-- Counting the boundary lattice points of a nondegenerate lattice triangle:
`|∂(conv{p₀, p₁, p₂}) ∩ ℤ²| = g₁ + g₂ + g₃`. -/
theorem card_triangleBdryPts_eq (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (triangleBdryPts p₀ p₁ p₂).card =
      (p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1) +
        (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) := by
  let v₁ := p₁ - p₀
  let v₂ := p₂ - p₀
  have hdet' : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := hdet
  have hv₃_ne : v₂ - v₁ ≠ 0 := sub_ne_zero_of_det_ne_zero v₁ v₂ hdet'
  have hg₃_pos : 0 < ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) := by
    by_contra h0
    have hgcd0 : ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) = 0 := by omega
    have hpair := Int.gcd_eq_zero_iff.mp hgcd0
    exact hv₃_ne (funext fun j => by fin_cases j <;> simp [hpair.left, hpair.right])
  obtain ⟨S3_open, hS3_open_mem, hS3_open_card⟩ := card_lattice_segment_open (v₂ - v₁) hv₃_ne
  let B := triangleBdryPts p₀ p₁ p₂
  let B_diag := B.filter fun z =>
    0 < basis2Coord1 v₁ v₂ (z - p₀) ∧ 0 < basis2Coord2 v₁ v₂ (z - p₀)
  let B_sides := B.filter fun z =>
    ¬ (0 < basis2Coord1 v₁ v₂ (z - p₀) ∧ 0 < basis2Coord2 v₁ v₂ (z - p₀))
  have hB_split : B.card = B_diag.card + B_sides.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  -- Biject the open diagonal boundary `B_diag` onto `S3_open`.
  have hB_diag_card : B_diag.card = ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) - 1 := by
    rw [← hS3_open_card]
    refine Finset.card_bij (fun z _ => (z - p₀) - v₁)
      (fun z hz => by
        obtain ⟨hzB, hc1, hc2⟩ := Finset.mem_filter.mp hz
        obtain ⟨hcl, hnotInt⟩ := (mem_triangleBdryPts_basis2_iff p₀ p₁ p₂ hdet z).mp hzB
        have hsum1 : basis2Coord1 v₁ v₂ (z - p₀) + basis2Coord2 v₁ v₂ (z - p₀) = 1 := by
          have hnotlt : ¬ basis2Coord1 v₁ v₂ (z - p₀) + basis2Coord2 v₁ v₂ (z - p₀) < 1 :=
            fun hlt => hnotInt ⟨hc1, hc2, hlt⟩
          linarith [hcl.sum_le_one]
        exact (hS3_open_mem _).mpr
          ((basis2_open_diag_iff v₁ v₂ hdet' (z - p₀)).mp ⟨hc1, hc2, hsum1⟩))
      (fun _ _ _ _ h => sub_left_inj.mp (sub_left_inj.mp h))
      (fun u hu => by
        refine ⟨p₀ + (v₁ + u), ?_, by rw [add_sub_cancel_left, add_sub_cancel_left]⟩
        have hdiag := (basis2_open_diag_iff v₁ v₂ hdet' (v₁ + u)).mpr
          (by simpa only [add_sub_cancel_left] using (hS3_open_mem u).mp hu)
        refine Finset.mem_filter.mpr
          ⟨(mem_triangleBdryPts_basis2_iff p₀ p₁ p₂ hdet _).mpr ?_, ?_⟩
        · rw [add_sub_cancel_left]
          exact ⟨⟨hdiag.coord1_pos.le, hdiag.coord2_pos.le, hdiag.sum_eq_one.le⟩,
            fun h => by linarith [h.sum_lt_one, hdiag.sum_eq_one]⟩
        · rw [add_sub_cancel_left]
          exact ⟨hdiag.coord1_pos, hdiag.coord2_pos⟩)
  have hB_sides_card := card_triangleBdry_sides_eq p₀ p₁ p₂ hdet
  have hv3_eq : ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) = (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) := by
    simp only [Pi.sub_apply, v₁, v₂, sub_sub_sub_cancel_right]
  change B.card = _
  rw [hB_split, hB_diag_card, hB_sides_card, hv3_eq]
  rw [hv3_eq] at hg₃_pos
  omega

end TriangleDecomposition

end Cslib.Combinatorics.OrderedFieldConvexity
