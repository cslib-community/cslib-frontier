/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered-Field Discrete Convexity and Zonotope Ehrhart–Macdonald Reciprocity

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) formalization of two pillars of
discrete convex geometry:

1. **All-Ordered-Field Discrete Convexity (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`,
   including `ℚ` and non-Archimedean ordered fields, with zero compactness and zero `sqrt`):**
   Building on Mathlib's zero-`Real` `Convex K`, `convexHull K`, Carathéodory, and Helly API, we
   prove Wolfe's (1976) rational Gram-matrix minimum-squared-distance simplex theorem,
   Kirchberger's (1903) strict hyperplane separation theorem (with `d + 1` sharpness for `d ≥ 1`),
   Bárány's (1982) Colorful Carathéodory theorem, Tverberg's theorem (1966/1981, via Sarkaria 1992
   and Bárány–Onn 1997 for every `r ≥ 1`, including composite `r`, and every `d ≥ 0`) paired with a
   strictly injective `(r - 1)(d + 1)` counterexample (`d, r ≥ 1`), and Rado's (1946) centerpoint
   theorem with exact threshold `(n + d) / (d + 1)`.
2. **Shephard–Stanley Zonotope Ehrhart Polynomial, Ehrhart–Macdonald Reciprocity, & 2D Pick:**
   For every integer generator family `V : Fin m → Fin d → ℤ` (including non-unimodular, parallel,
   zero, and low-rank families) and every `t ≥ 1`, `|(t · Z(V)) ∩ ℤ^d| = ∑_I minorGcd(V_I) t^{|I|}`
   and `|(t · Z(V)°) ∩ ℤ^d| = (-1)^{rank V} L_Z(-t)`, with unimodular specialization and exact 2D
   Pick's theorem on full-rank integer zonogons and arbitrary nondegenerate lattice triangles.

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.InIndexedHull`,
  `Cslib.Combinatorics.OrderedFieldConvexity.StrictlySeparated`: indexed convex hulls and strict
  hyperplane separation (complementing Mathlib's `Convex K` and `convexHull K`).
* `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeEhrhartPoly`,
  `Cslib.Combinatorics.OrderedFieldConvexity.generatorRank`,
  `Cslib.Combinatorics.OrderedFieldConvexity.InZonotope`,
  `Cslib.Combinatorics.OrderedFieldConvexity.InZonotopeRelInt`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeFMFeasible`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeLatticePts`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeRelIntLatticePts`,
  `Cslib.Combinatorics.OrderedFieldConvexity.IsUnimodularGenerators`: zonotope Ehrhart data and
  computable Fourier–Motzkin lattice-point enumerators.
* `Cslib.Combinatorics.OrderedFieldConvexity.InTriangle`,
  `Cslib.Combinatorics.OrderedFieldConvexity.InTriangleInt`,
  `Cslib.Combinatorics.OrderedFieldConvexity.triangleIntPts`,
  `Cslib.Combinatorics.OrderedFieldConvexity.triangleBdryPts`: lattice-triangle membership and
  computable interior/boundary lattice-point enumerators.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.exists_simplex_min_sqDist`,
  `Cslib.Combinatorics.OrderedFieldConvexity.kirchberger_separation`,
  `Cslib.Combinatorics.OrderedFieldConvexity.exists_not_strictlySeparated_with_all_sub_d_add_one`:
  Wolfe minimum-norm simplex and Kirchberger strict separation with `d + 1` sharpness.
* `Cslib.Combinatorics.OrderedFieldConvexity.colorful_caratheodory`,
  `Cslib.Combinatorics.OrderedFieldConvexity.tverberg_partition`,
  `Cslib.Combinatorics.OrderedFieldConvexity.exists_injective_no_tverberg_partition`,
  `Cslib.Combinatorics.OrderedFieldConvexity.exists_rado_centerpoint`:
  Bárány Colorful Carathéodory, all-`r` Sarkaria–Tverberg pincer, and Rado centerpoint.
* `Cslib.Combinatorics.OrderedFieldConvexity.generatorRank_spec`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeFMFeasible_eq_true_iff`,
  `Cslib.Combinatorics.OrderedFieldConvexity.mem_zonotopeLatticePts_iff`,
  `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeLatticePts_eq_eval`,
  `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeLatticePts_of_isUnimodular`,
  `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeRelIntLatticePts_reciprocity`,
  `Cslib.Combinatorics.OrderedFieldConvexity.pick_zonogon`,
  `Cslib.Combinatorics.OrderedFieldConvexity.mem_trianglePts_iff`,
  `Cslib.Combinatorics.OrderedFieldConvexity.pick_lattice_triangle`:
  Shephard–Stanley zonotope Ehrhart, Ehrhart–Macdonald reciprocity, and 2D Pick's theorem.

## References

* C. Carathéodory, *Über den Variabilitätsbereich der Koeffizienten von Potenzreihen*, Math. Ann.
  64:95–115, 1907.
* P. Kirchberger, *Über Tschebyschefsche Annäherungsmethoden*, Math. Ann. 57:509–540, 1903.
* J. Radon, *Mengen konvexer Körper, die einen gemeinsamen Punkt enthalten*, Math. Ann.
  83:113–115, 1921.
* E. Helly, *Über Mengen konvexer Körper mit gemeinschaftlichen Punkten*, Jahresber. DMV
  32:175–176, 1923.
* R. Rado, *A theorem on general measure*, J. London Math. Soc. 21:291–300, 1946.
* H. Tverberg, *A generalization of Radon's theorem*, J. London Math. Soc. 41:123–128, 1966;
  [H. Tverberg, *A generalization of Radon's theorem II*, Bull. Austral. Math. Soc.
  24(3):321–325, 1981][Tverberg1981].
* P. Wolfe, *Finding the nearest point in a polytope*, Math. Programming 11:128–149, 1976.
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. 40:141–152, 1982.
* K. S. Sarkaria, *Tverberg's theorem via number fields*, Israel J. Math. 79:317–320, 1992.
* I. Bárány and S. Onn, *Colourful linear programming and its relatives*, Math. Oper. Res.
  22:550–567, 1997.
* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974.
* [R. P. Stanley, *A zonotope associated with graphical degree sequences*, in *Applied Geometry
  and Discrete Mathematics*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4:555–570, AMS,
  1991, Theorem 2.2][Stanley1991].
* I. G. Macdonald, *Polynomials associated with finite cell-complexes*, J. London Math. Soc. (2)
  4:181–192, 1971.
* G. Pick, *Geometrisches zur Zahlenlehre*, Sitzungsber. Lotos Prag 19:311–319, 1899.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

universe u

section OrderedFieldPart

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

/-! ### Part I: Ordered-Field Wolfe, Kirchberger, Colorful Carathéodory, Tverberg, and Rado -/

/-- Membership in the convex hull of an indexed finite family `p : ι → Fin d → K` over `A`. -/
@[expose] def InIndexedHull {ι : Type*} (p : ι → Fin d → K) (A : Finset ι)
    (x : Fin d → K) : Prop :=
  ∃ w : ι → K, (∀ i ∈ A, 0 ≤ w i) ∧ (∑ i ∈ A, w i = 1) ∧ x = ∑ i ∈ A, w i • p i

private theorem sum_smul_mem_convexHull {ι : Type*} {S : Set (Fin d → K)}
    {t : Finset ι} {p : ι → Fin d → K} {w : ι → K}
    (hp : ∀ i ∈ t, p i ∈ S) (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1) :
    (∑ i ∈ t, w i • p i) ∈ convexHull K S := by
  rw [← t.centerMass_eq_of_sum_1 p hsum]
  exact t.centerMass_mem_convexHull hw (by rw [hsum]; exact zero_lt_one) hp

private theorem caratheodory_fin_of_mem_convexHull {S : Set (Fin d → K)} {x : Fin d → K}
    (hx : x ∈ convexHull K S) :
    ∃ (p : Fin (d + 1) → Fin d → K) (w : Fin (d + 1) → K),
      (∀ i, p i ∈ S) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ x = ∑ i, w i • p i := by
  obtain ⟨ι, _, z, w, hz_range, h_aff, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  have hcard_le : Fintype.card ι ≤ d + 1 := by
    calc Fintype.card ι
        ≤ Module.finrank K (vectorSpan K (Set.range z)) + 1 := h_aff.card_le_finrank_succ
      _ ≤ Module.finrank K (Fin d → K) + 1 :=
          Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = d + 1 := by rw [Module.finrank_fin_fun]
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hw_sum
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let pPad : Fin (d + 1) → Fin d → K := fun i =>
    if h : i.val < Fintype.card ι then z (e ⟨i.val, h⟩) else z (e ⟨0, hcard_pos⟩)
  let wPad : Fin (d + 1) → K := fun i =>
    if h : i.val < Fintype.card ι then w (e ⟨i.val, h⟩) else 0
  refine ⟨pPad, wPad, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [pPad]
    split_ifs <;> exact hz_range (Set.mem_range_self _)
  · intro i
    dsimp only [wPad]
    split_ifs
    · exact (hw_pos _).le
    · exact le_rfl
  · rw [← hw_sum, ← e.sum_comp w]
    refine (Finset.sum_of_injOn (fun j : Fin (Fintype.card ι) => Fin.castLE hcard_le j)
      (fun _ _ _ _ h => Fin.castLE_injective hcard_le h)
      (fun _ _ => Finset.mem_univ _)
      (fun i _ hi => ?_)
      (fun j _ => by simp [wPad, j.isLt])).symm
    have hnot : ¬ i.val < Fintype.card ι :=
      fun hlt => hi ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [wPad, hnot]
  · rw [← hw_eq, ← e.sum_comp (fun a => w a • z a)]
    refine Finset.sum_of_injOn (fun j : Fin (Fintype.card ι) => Fin.castLE hcard_le j)
      (fun _ _ _ _ h => Fin.castLE_injective hcard_le h)
      (fun _ _ => Finset.mem_univ _)
      (fun i _ hi => ?_)
      (fun j _ => by simp [wPad, pPad, j.isLt])
    have hnot : ¬ i.val < Fintype.card ι :=
      fun hlt => hi ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    dsimp only [wPad, pPad]
    rw [dite_eq_right hnot, zero_smul]

/-! ### Wolfe's Rational Gram-Matrix Minimum Squared-Distance Simplex & Kirchberger -/

private def sqNorm (x : Fin d → K) : K := dotProduct x x

private theorem sqNorm_nonneg (x : Fin d → K) : 0 ≤ sqNorm x := by
  unfold sqNorm dotProduct
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)

private theorem sqNorm_eq_zero_iff {x : Fin d → K} : sqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold sqNorm dotProduct at h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp h
    funext j
    exact mul_self_eq_zero.mp (hall j (Finset.mem_univ j))
  · rintro rfl
    simp [sqNorm]

private theorem sqNorm_pos_of_ne_zero {x : Fin d → K} (hx : x ≠ 0) : 0 < sqNorm x :=
  lt_of_le_of_ne (sqNorm_nonneg x) (fun h => hx (sqNorm_eq_zero_iff.mp h.symm))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sqNorm_add_smul (q u : Fin d → K) (t : K) :
    sqNorm (q + t • u) = sqNorm q + 2 * t * dotProduct q u + t * t * sqNorm u := by
  simp only [sqNorm, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin d, (q j + t * u j) * (q j + t * u j) =
      q j * q j + 2 * t * (q j * u j) + t * t * (u j * u j) := fun j => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sqNorm_add_eq (a b : Fin d → K) :
    sqNorm (a + b) = sqNorm a + 2 * dotProduct a b + sqNorm b := by
  have h := sqNorm_add_smul a b 1
  simpa using h

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dotProduct_comm_ord (x y : Fin d → K) : dotProduct x y = dotProduct y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dotProduct_sum_right {ι : Type*} (s : Finset ι) (q : Fin d → K)
    (f : ι → Fin d → K) :
    dotProduct q (∑ i ∈ s, f i) = ∑ i ∈ s, dotProduct q (f i) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dotProduct_smul_right (q x : Fin d → K) (c : K) :
    dotProduct q (c • x) = c * dotProduct q x := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dotProduct_sub_right (q x y : Fin d → K) :
    dotProduct q (x - y) = dotProduct q x - dotProduct q y := by
  simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private def AffIndep {k : ℕ} (v : Fin k → Fin d → K) (S : Finset (Fin k)) : Prop :=
  ∀ c : Fin k → K, (∑ i ∈ S, c i = 0) → (∑ i ∈ S, c i • v i = 0) → ∀ i ∈ S, c i = 0

private theorem exists_affine_proj {k : ℕ} (v : Fin k → Fin d → K) {S : Finset (Fin k)}
    (hSne : S.Nonempty) (haff : AffIndep v S) :
    ∃ α : Fin k → K, (∑ i ∈ S, α i = 1) ∧
      ∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v j) = 0 := by
  let s₀ : Fin k := S.min' hSne
  have hs₀ : s₀ ∈ S := S.min'_mem hSne
  let T : Finset (Fin k) := S.erase s₀
  let u : T → Fin d → K := fun a => v a.val - v s₀
  let G : Matrix T T K := Matrix.of fun a b => dotProduct (u a) (u b)
  have hGinj : Function.Injective G.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hGc : G.mulVec c = 0 := LinearMap.mem_ker.mp hc
    have hdot0 : dotProduct c (G.mulVec c) = 0 := by rw [hGc, dotProduct_zero]
    have hsq : sqNorm (∑ a : T, c a • u a) = dotProduct c (G.mulVec c) := by
      simp only [sqNorm, dotProduct, Matrix.mulVec, G, Matrix.of_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      calc ∑ j : Fin d, (∑ a : T, c a * u a j) * (∑ b : T, c b * u b j)
          = ∑ j : Fin d, ∑ a : T, ∑ b : T, c a * (u a j * u b j * c b) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : T, ∑ b : T, ∑ j : Fin d, c a * (u a j * u b j * c b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : T, c a * ∑ b : T, (∑ j : Fin d, u a j * u b j) * c b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
    have hu0 : ∑ a : T, c a • u a = 0 := sqNorm_eq_zero_iff.mp (hsq.trans hdot0)
    let cExt : Fin k → K := fun i =>
      if h : i ∈ T then c ⟨i, h⟩ else if i = s₀ then -(∑ a : T, c a) else 0
    have hsum_c : ∑ i ∈ S, cExt i = 0 := by
      rw [← Finset.add_sum_erase S cExt hs₀]
      have h0 : cExt s₀ = -(∑ a : T, c a) := by
        simp [cExt, T]
      have hT : ∑ i ∈ T, cExt i = ∑ a : T, c a := by
        rw [← Finset.sum_attach T cExt]
        exact Finset.sum_congr rfl fun a _ => by simp [cExt, a.property]
      change cExt s₀ + ∑ i ∈ T, cExt i = 0
      rw [h0, hT, neg_add_cancel]
    have hvec_c : ∑ i ∈ S, cExt i • v i = 0 := by
      rw [← Finset.add_sum_erase S (fun i => cExt i • v i) hs₀]
      have h0 : cExt s₀ = -(∑ a : T, c a) := by simp [cExt, T]
      have hT : ∑ i ∈ T, cExt i • v i = ∑ a : T, c a • v a.val := by
        rw [← Finset.sum_attach T (fun i => cExt i • v i)]
        exact Finset.sum_congr rfl fun a _ => by simp [cExt, a.property]
      change cExt s₀ • v s₀ + ∑ i ∈ T, cExt i • v i = 0
      rw [h0, hT, neg_smul, Finset.sum_smul]
      have hsub : -(∑ a : T, c a • v s₀) + ∑ a : T, c a • v a.val = ∑ a : T, c a • u a := by
        rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => (smul_sub _ _ _).symm
      rw [hsub, hu0]
    funext a
    have haS : a.val ∈ S := Finset.mem_of_mem_erase a.property
    have hzero := haff cExt hsum_c hvec_c a.val haS
    simpa [cExt, a.property] using hzero
  have hGsurj : Function.Surjective G.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hGinj
  obtain ⟨αT, hαT⟩ := hGsurj fun a : T => -dotProduct (u a) (v s₀)
  let α : Fin k → K := fun i =>
    if h : i ∈ T then αT ⟨i, h⟩ else if i = s₀ then 1 - ∑ a : T, αT a else 0
  have hsum_α : ∑ i ∈ S, α i = 1 := by
    rw [← Finset.add_sum_erase S α hs₀]
    have h0 : α s₀ = 1 - ∑ a : T, αT a := by simp [α, T]
    have hT : ∑ i ∈ T, α i = ∑ a : T, αT a := by
      rw [← Finset.sum_attach T α]
      exact Finset.sum_congr rfl fun a _ => by simp [α, a.property]
    change α s₀ + ∑ i ∈ T, α i = 1
    rw [h0, hT, sub_add_cancel]
  have hq_eq : ∑ l ∈ S, α l • v l = v s₀ + ∑ a : T, αT a • u a := by
    rw [← Finset.add_sum_erase S (fun l => α l • v l) hs₀]
    have h0 : α s₀ = 1 - ∑ a : T, αT a := by simp [α, T]
    have hT : ∑ l ∈ T, α l • v l = ∑ a : T, αT a • v a.val := by
      rw [← Finset.sum_attach T (fun l => α l • v l)]
      exact Finset.sum_congr rfl fun a _ => by simp [α, a.property]
    change α s₀ • v s₀ + ∑ l ∈ T, α l • v l = _
    rw [h0, hT, sub_smul, one_smul, Finset.sum_smul]
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u]
    have hrew : ∑ a : T, αT a * (v a.val j - v s₀ j) =
        ∑ a : T, (αT a * v a.val j - αT a * v s₀ j) :=
      Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
    rw [hrew, Finset.sum_sub_distrib]
    ring
  have horth_s₀ : ∀ i ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v s₀) = 0 := by
    intro i hi
    by_cases his : i = s₀
    · subst his; simp [sub_self]
    · have hiT : i ∈ T := Finset.mem_erase.mpr ⟨his, hi⟩
      rw [hq_eq, dotProduct_comm_ord]
      change dotProduct (u ⟨i, hiT⟩) (v s₀ + ∑ a : T, αT a • u a) = 0
      rw [dotProduct_add, dotProduct_sum_right]
      have hrow := congrFun hαT ⟨i, hiT⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G, Matrix.of_apply] at hrow
      have hterm : ∑ a : T, dotProduct (u ⟨i, hiT⟩) (αT a • u a) =
          ∑ a : T, dotProduct (u ⟨i, hiT⟩) (u a) * αT a :=
        Finset.sum_congr rfl fun a _ => by rw [dotProduct_smul_right, mul_comm]
      rw [hterm]
      change dotProduct (u ⟨i, hiT⟩) (v s₀) +
        ∑ a : T, (∑ j : Fin d, u ⟨i, hiT⟩ j * u a j) * αT a = 0
      rw [hrow]
      exact add_neg_cancel (dotProduct (u ⟨i, hiT⟩) (v s₀))
  refine ⟨α, hsum_α, fun i hi j hj => ?_⟩
  have hsub : v i - v j = (v i - v s₀) - (v j - v s₀) := by abel
  rw [hsub, dotProduct_sub_right, horth_s₀ i hi, horth_s₀ j hj, sub_self]

private theorem pythagoras_of_affine_proj {k : ℕ} {v : Fin k → Fin d → K} {S : Finset (Fin k)}
    {α β : Fin k → K} (hsum_α : ∑ i ∈ S, α i = 1) (hsum_β : ∑ i ∈ S, β i = 1)
    (horth : ∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v j) = 0) :
    let q := ∑ l ∈ S, α l • v l
    let y := ∑ l ∈ S, β l • v l
    dotProduct q (y - q) = 0 ∧ sqNorm y = sqNorm q + sqNorm (y - q) := by
  intro q y
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_α
    exact zero_ne_one hsum_α
  obtain ⟨s₀, hs₀⟩ := hSne
  have hy_sub : y - q = ∑ i ∈ S, (β i - α i) • (v i - v s₀) := by
    funext t
    simp only [y, q, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ i ∈ S, (β i - α i) * (v i t - v s₀ t) =
        (∑ i ∈ S, β i * v i t - ∑ i ∈ S, α i * v i t) -
          (∑ i ∈ S, β i - ∑ i ∈ S, α i) * v s₀ t := by
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hsum_β, hsum_α, sub_self, zero_mul, sub_zero]
  have hdot : dotProduct q (y - q) = 0 := by
    rw [hy_sub, dotProduct_sum_right]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [dotProduct_smul_right, horth i hi s₀ hs₀, mul_zero]
  refine ⟨hdot, ?_⟩
  have hsplit : y = q + (y - q) := by abel
  conv_lhs => rw [hsplit]
  rw [sqNorm_add_eq, hdot, mul_zero, add_zero]

private theorem exists_feasible_affIndep_le_sqNorm {k : ℕ} (v : Fin k → Fin d → K) :
    ∀ m : ℕ, ∀ (U : Finset (Fin k)) (x : Fin d → K), U.card ≤ m → InIndexedHull v U x →
      ∃ (S : Finset (Fin k)) (α : Fin k → K),
        S.Nonempty ∧ AffIndep v S ∧ (∀ i ∈ S, 0 ≤ α i) ∧ (∑ i ∈ S, α i = 1) ∧
        (∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v j) = 0) ∧
        sqNorm (∑ l ∈ S, α l • v l) ≤ sqNorm x := by
  intro m
  induction m with
  | zero =>
    intro U x hU hx
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    obtain ⟨w, _, hsum, _⟩ := hx
    rw [hU0, Finset.sum_empty] at hsum
    exact absurd hsum zero_ne_one
  | succ m ih =>
    intro U x hU hx
    obtain ⟨β, hβ_nn, hβ_sum, rfl⟩ := hx
    have hUne : U.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hβ_sum
      exact zero_ne_one hβ_sum
    by_cases haff : AffIndep v U
    · obtain ⟨α, hα_sum, hα_orth⟩ := exists_affine_proj v hUne haff
      by_cases hfeas : ∀ i ∈ U, 0 ≤ α i
      · refine ⟨U, α, hUne, haff, hfeas, hα_sum, hα_orth, ?_⟩
        have hpyth := (pythagoras_of_affine_proj hα_sum hβ_sum hα_orth).right
        linarith [sqNorm_nonneg ((∑ i ∈ U, β i • v i) - (∑ i ∈ U, α i • v i))]
      · push Not at hfeas
        let N : Finset (Fin k) := U.filter fun i => α i < 0
        have hNne : N.Nonempty := by
          obtain ⟨i, hiU, hαi⟩ := hfeas
          exact ⟨i, Finset.mem_filter.mpr ⟨hiU, hαi⟩⟩
        obtain ⟨i₀, hi₀N, hmin⟩ := Finset.exists_min_image N (fun i => β i / (β i - α i)) hNne
        have hi₀U : i₀ ∈ U := (Finset.mem_filter.mp hi₀N).left
        have hαi₀ : α i₀ < 0 := (Finset.mem_filter.mp hi₀N).right
        have hdenom_pos : 0 < β i₀ - α i₀ := by linarith [hβ_nn i₀ hi₀U]
        let lam : K := β i₀ / (β i₀ - α i₀)
        have hlam_nn : 0 ≤ lam := div_nonneg (hβ_nn i₀ hi₀U) hdenom_pos.le
        have hlam_lt1 : lam < 1 := (div_lt_one hdenom_pos).mpr (by linarith)
        let β' : Fin k → K := fun i => (1 - lam) * β i + lam * α i
        have hβ'_i₀ : β' i₀ = 0 := by
          dsimp only [β', lam]
          field_simp [hdenom_pos.ne']
          ring
        have hβ'_nn : ∀ i ∈ U, 0 ≤ β' i := by
          intro i hiU
          dsimp only [β']
          by_cases hαi : α i < 0
          · have hdi : 0 < β i - α i := by linarith [hβ_nn i hiU]
            have hle : lam ≤ β i / (β i - α i) :=
              hmin i (Finset.mem_filter.mpr ⟨hiU, hαi⟩)
            have hmul : lam * (β i - α i) ≤ β i := (le_div_iff₀ hdi).mp hle
            linarith
          · push Not at hαi
            exact add_nonneg (mul_nonneg (by linarith) (hβ_nn i hiU)) (mul_nonneg hlam_nn hαi)
        have hβ'_sum : ∑ i ∈ U.erase i₀, β' i = 1 := by
          have hfull : ∑ i ∈ U, β' i = 1 := by
            dsimp only [β']
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hβ_sum, hα_sum]
            ring
          have := Finset.add_sum_erase U β' hi₀U
          rw [hβ'_i₀, zero_add] at this
          exact this.trans hfull
        let x' : Fin d → K := ∑ i ∈ U.erase i₀, β' i • v i
        have hx'_eq : x' = (1 - lam) • (∑ i ∈ U, β i • v i) + lam • (∑ i ∈ U, α i • v i) := by
          have hfull : ∑ i ∈ U, β' i • v i =
              (1 - lam) • (∑ i ∈ U, β i • v i) + lam • (∑ i ∈ U, α i • v i) := by
            dsimp only [β']
            simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
          have := Finset.add_sum_erase U (fun i => β' i • v i) hi₀U
          rw [hβ'_i₀, zero_smul, zero_add] at this
          exact this.trans hfull
        have hsq_le : sqNorm x' ≤ sqNorm (∑ i ∈ U, β i • v i) := by
          let qU := ∑ i ∈ U, α i • v i
          let xU := ∑ i ∈ U, β i • v i
          have hpyth := pythagoras_of_affine_proj hα_sum hβ_sum hα_orth
          have hdiff : x' = qU + (1 - lam) • (xU - qU) := by
            rw [hx'_eq]
            funext t
            simp only [qU, xU, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hdiff, sqNorm_add_smul, hpyth.left, mul_zero, add_zero]
          have h1m_le : (1 - lam) * (1 - lam) ≤ 1 := by
            have h1 : 0 ≤ 1 - lam := by linarith
            have h2 : 1 - lam ≤ 1 := by linarith
            calc (1 - lam) * (1 - lam) ≤ 1 * 1 := mul_le_mul h2 h2 h1 (by norm_num)
              _ = 1 := one_mul 1
          have hmul_le : (1 - lam) * (1 - lam) * sqNorm (xU - qU) ≤ 1 * sqNorm (xU - qU) :=
            mul_le_mul_of_nonneg_right h1m_le (sqNorm_nonneg _)
          rw [one_mul] at hmul_le
          linarith [hpyth.right]
        have hcard_lt : (U.erase i₀).card ≤ m := by
          rw [Finset.card_erase_of_mem hi₀U]; omega
        obtain ⟨S, αS, hSne, hSaff, hSnn, hSsum, hSorth, hSsq⟩ :=
          ih (U.erase i₀) x' hcard_lt
            ⟨β', fun i hi => hβ'_nn i (Finset.mem_of_mem_erase hi), hβ'_sum, rfl⟩
        exact ⟨S, αS, hSne, hSaff, hSnn, hSsum, hSorth, hSsq.trans hsq_le⟩
    · simp only [AffIndep, not_forall] at haff
      obtain ⟨c, hc_sum, hc_vec, i₁, hi₁U, hci₁⟩ := haff
      let P : Finset (Fin k) := U.filter fun i => 0 < c i
      have hPne : P.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle0 : ∀ i ∈ U, c i ≤ 0 := fun i hiU => by
          by_contra hgt
          push Not at hgt
          have : i ∈ P := Finset.mem_filter.mpr ⟨hiU, hgt⟩
          rw [hemp] at this
          exact Finset.notMem_empty _ this
        have hneg0 : ∑ i ∈ U, (-c i) = 0 := by rw [Finset.sum_neg_distrib, hc_sum, neg_zero]
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => neg_nonneg.mpr (hle0 i hi)).mp
          hneg0
        exact hci₁ (neg_eq_zero.mp (hall0 i₁ hi₁U))
      obtain ⟨i₀, hi₀P, hmin⟩ := Finset.exists_min_image P (fun i => β i / c i) hPne
      have hi₀U : i₀ ∈ U := (Finset.mem_filter.mp hi₀P).left
      have hci₀ : 0 < c i₀ := (Finset.mem_filter.mp hi₀P).right
      let t : K := β i₀ / c i₀
      have ht_nn : 0 ≤ t := div_nonneg (hβ_nn i₀ hi₀U) hci₀.le
      let β' : Fin k → K := fun i => β i - t * c i
      have hβ'_i₀ : β' i₀ = 0 := by
        dsimp only [β', t]
        rw [div_mul_cancel₀ _ hci₀.ne', sub_self]
      have hβ'_nn : ∀ i ∈ U, 0 ≤ β' i := by
        intro i hiU
        dsimp only [β']
        by_cases hci : 0 < c i
        · have hle : t ≤ β i / c i := hmin i (Finset.mem_filter.mpr ⟨hiU, hci⟩)
          have hmul : t * c i ≤ β i := (le_div_iff₀ hci).mp hle
          linarith
        · push Not at hci
          linarith [hβ_nn i hiU, mul_nonpos_of_nonneg_of_nonpos ht_nn hci]
      have hβ'_sum : ∑ i ∈ U.erase i₀, β' i = 1 := by
        have hfull : ∑ i ∈ U, β' i = 1 := by
          dsimp only [β']
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc_sum, mul_zero, sub_zero, hβ_sum]
        have := Finset.add_sum_erase U β' hi₀U
        rw [hβ'_i₀, zero_add] at this
        exact this.trans hfull
      have hβ'_vec : ∑ i ∈ U, β i • v i = ∑ i ∈ U.erase i₀, β' i • v i := by
        have hfull : ∑ i ∈ U, β' i • v i = ∑ i ∈ U, β i • v i := by
          dsimp only [β']
          have hsub : ∑ i ∈ U, (β i - t * c i) • v i =
              (∑ i ∈ U, β i • v i) - t • ∑ i ∈ U, c i • v i := by
            simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
          rw [hsub, hc_vec, smul_zero, sub_zero]
        have := Finset.add_sum_erase U (fun i => β' i • v i) hi₀U
        rw [hβ'_i₀, zero_smul, zero_add] at this
        exact (this.trans hfull).symm
      have hcard_lt : (U.erase i₀).card ≤ m := by
        rw [Finset.card_erase_of_mem hi₀U]; omega
      rw [hβ'_vec]
      exact ih (U.erase i₀) (∑ i ∈ U.erase i₀, β' i • v i) hcard_lt
        ⟨β', fun i hi => hβ'_nn i (Finset.mem_of_mem_erase hi), hβ'_sum, rfl⟩

/-- Wolfe's (1976) rational Gram-matrix minimum squared-distance simplex theorem over every
linearly ordered field `K`. -/
theorem exists_simplex_min_sqDist {k : ℕ} (hk : 1 ≤ k)
    (v : Fin k → Fin d → K) (p : Fin d → K) :
    ∃ (q : Fin d → K), InIndexedHull v univ q ∧
      (∀ i : Fin k, dotProduct (q - p) (q - p) ≤ dotProduct (q - p) (v i - p)) ∧
      ∀ y : Fin d → K, InIndexedHull v univ y →
        dotProduct (q - p) (q - p) ≤ dotProduct (y - p) (y - p) := by
  let v' : Fin k → Fin d → K := fun i => v i - p
  have hzero : ∃ q' : Fin d → K, InIndexedHull v' univ q' ∧
      (∀ i : Fin k, sqNorm q' ≤ dotProduct q' (v' i)) := by
    let P (S : Finset (Fin k)) : Prop :=
      ∃ α : Fin k → K, S.Nonempty ∧ AffIndep v' S ∧ (∀ i ∈ S, 0 ≤ α i) ∧ (∑ i ∈ S, α i = 1) ∧
        ∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v' l) (v' i - v' j) = 0
    let _ : DecidablePred P := Classical.decPred P
    let F : Finset (Finset (Fin k)) := univ.filter P
    have hFne : F.Nonempty := by
      let i₀ : Fin k := ⟨0, hk⟩
      refine ⟨{i₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => 1,
        Finset.singleton_nonempty i₀, ?_, fun _ _ => zero_le_one, by simp, ?_⟩⟩
      · intro c hsum _ i hi
        rw [Finset.mem_singleton.mp hi]
        simpa using hsum
      · intro i hi j hj
        rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj, sub_self, dotProduct_zero]
    let qOf (S : Finset (Fin k)) : Fin d → K :=
      if h : P S then ∑ l ∈ S, (Classical.choose h) l • v' l else 0
    have hqOf_unique : ∀ {S : Finset (Fin k)} (h : P S) (α : Fin k → K),
        (∑ i ∈ S, α i = 1) →
        (∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v' l) (v' i - v' j) = 0) →
        ∑ l ∈ S, α l • v' l = qOf S := by
      intro S h α hα_sum hα_orth
      have hspec := Classical.choose_spec h
      have hqeq : qOf S = ∑ l ∈ S, Classical.choose h l • v' l := dite_eq_left h
      rw [hqeq]
      have hp1 := pythagoras_of_affine_proj hα_sum hspec.right.right.right.left hα_orth
      have hp2 := pythagoras_of_affine_proj hspec.right.right.right.left hα_sum
        hspec.right.right.right.right
      have hsq_eq :
          sqNorm (∑ l ∈ S, α l • v' l) = sqNorm (∑ l ∈ S, Classical.choose h l • v' l) := by
        linarith [hp1.right, hp2.right,
          sqNorm_nonneg ((∑ l ∈ S, Classical.choose h l • v' l) - (∑ l ∈ S, α l • v' l)),
          sqNorm_nonneg ((∑ l ∈ S, α l • v' l) - (∑ l ∈ S, Classical.choose h l • v' l))]
      have hdiff0 :
          sqNorm ((∑ l ∈ S, α l • v' l) - (∑ l ∈ S, Classical.choose h l • v' l)) = 0 := by
        linarith [hp2.right]
      exact sub_eq_zero.mp (sqNorm_eq_zero_iff.mp hdiff0)
    obtain ⟨S₀, hS₀F, hS₀min⟩ := Finset.exists_min_image F (fun S => sqNorm (qOf S)) hFne
    have hPS₀ : P S₀ := (Finset.mem_filter.mp hS₀F).right
    have hspec₀ := Classical.choose_spec hPS₀
    let α₀ := Classical.choose hPS₀
    let q₀ := qOf S₀
    have hq₀_eq : q₀ = ∑ l ∈ S₀, α₀ l • v' l := dite_eq_left hPS₀
    have hq₀_hull : InIndexedHull v' univ q₀ := by
      refine ⟨fun i => if i ∈ S₀ then α₀ i else 0, fun i _ => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs with hi
        · exact hspec₀.right.right.left i hi
        · exact le_rfl
      · rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact hspec₀.right.right.right.left
      · rw [hq₀_eq]
        have : ∑ i : Fin k, (if i ∈ S₀ then α₀ i else 0) • v' i =
            ∑ i ∈ S₀, α₀ i • v' i := by
          have hfilt : (univ.filter fun i => i ∈ S₀) = S₀ := by ext i; simp
          have hsub : ∑ i : Fin k, (if i ∈ S₀ then α₀ i else 0) • v' i =
              ∑ i : Fin k, if i ∈ S₀ then α₀ i • v' i else 0 :=
            Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
          rw [hsub, ← Finset.sum_filter, hfilt]
        exact this.symm
    refine ⟨q₀, hq₀_hull, fun i => ?_⟩
    by_contra hlt
    push Not at hlt
    have hne : v' i - q₀ ≠ 0 := fun h => by
      have heq : v' i = q₀ := sub_eq_zero.mp h
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    have hD_pos : 0 < sqNorm (v' i - q₀) := sqNorm_pos_of_ne_zero hne
    let Δ : K := sqNorm q₀ - dotProduct q₀ (v' i)
    have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
    let t₀ : K := min ((1 : K) / 2) (Δ / sqNorm (v' i - q₀))
    have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hΔ_pos hD_pos)
    have ht₀_le_half : t₀ ≤ (1 : K) / 2 := min_le_left _ _
    have ht₀_le_rat : t₀ ≤ Δ / sqNorm (v' i - q₀) := min_le_right _ _
    have hdot_diff : dotProduct q₀ (v' i - q₀) = -Δ := by
      rw [dotProduct_sub_right]
      dsimp only [Δ, sqNorm]
      ring
    let x₀ : Fin d → K := (1 - t₀) • q₀ + t₀ • v' i
    have hx₀_eq : x₀ = q₀ + t₀ • (v' i - q₀) := by
      dsimp only [x₀]
      funext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hx₀_sq : sqNorm x₀ < sqNorm q₀ := by
      rw [hx₀_eq, sqNorm_add_smul, hdot_diff]
      have hmul : t₀ * sqNorm (v' i - q₀) ≤ Δ := (le_div_iff₀ hD_pos).mp ht₀_le_rat
      have hmul2 : t₀ * t₀ * sqNorm (v' i - q₀) ≤ t₀ * Δ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmul ht₀_pos.le
      have htd_pos : 0 < t₀ * Δ := mul_pos ht₀_pos hΔ_pos
      linarith
    have hx₀_hull : InIndexedHull v' univ x₀ := by
      obtain ⟨w₀, hw₀_nn, hw₀_sum, hw₀_eq⟩ := hq₀_hull
      refine ⟨fun j => (1 - t₀) * w₀ j + if j = i then t₀ else 0, fun j _ => ?_, ?_, ?_⟩
      · have h1 : 0 ≤ (1 - t₀) * w₀ j := mul_nonneg (by linarith) (hw₀_nn j (Finset.mem_univ j))
        dsimp only
        split_ifs <;> linarith
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₀_sum, mul_one,
          Finset.sum_ite_eq' univ i (fun _ => t₀)]
        simp
      · dsimp only [x₀]
        rw [hw₀_eq]
        simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact absurd (Finset.mem_univ i) h
    obtain ⟨S₁, α₁, hS₁ne, hS₁aff, hS₁nn, hS₁sum, hS₁orth, hS₁sq⟩ :=
      exists_feasible_affIndep_le_sqNorm v' k univ x₀ (by simp) hx₀_hull
    have hPS₁ : P S₁ := ⟨α₁, hS₁ne, hS₁aff, hS₁nn, hS₁sum, hS₁orth⟩
    have hS₁F : S₁ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPS₁⟩
    have hq₁_eq : ∑ l ∈ S₁, α₁ l • v' l = qOf S₁ := hqOf_unique hPS₁ α₁ hS₁sum hS₁orth
    rw [hq₁_eq] at hS₁sq
    have hmin_le : sqNorm q₀ ≤ sqNorm (qOf S₁) := hS₀min S₁ hS₁F
    linarith
  obtain ⟨q', ⟨w, hw_nn, hw_sum, hq'_eq⟩, hvar⟩ := hzero
  let q : Fin d → K := q' + p
  have hqp : q - p = q' := add_sub_cancel_right q' p
  have hq_hull : InIndexedHull v univ q := by
    refine ⟨w, hw_nn, hw_sum, ?_⟩
    dsimp only [q]
    rw [hq'_eq]
    funext j
    simp only [v', Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, sub_add_cancel]
  refine ⟨q, hq_hull, ?_, ?_⟩
  · intro i
    rw [hqp]
    exact hvar i
  · intro y ⟨wy, hwy_nn, hwy_sum, hy_eq⟩
    rw [hqp]
    have hyp : y - p = ∑ i : Fin k, wy i • v' i := by
      rw [hy_eq]
      funext j
      simp only [v', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hwy_sum, one_mul]
    have hdot_ge : sqNorm q' ≤ dotProduct q' (y - p) := by
      rw [hyp, dotProduct_sum_right]
      calc sqNorm q' = ∑ i : Fin k, wy i * sqNorm q' := by
            rw [← Finset.sum_mul, hwy_sum, one_mul]
        _ ≤ ∑ i : Fin k, wy i * dotProduct q' (v' i) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hvar i)
              (hwy_nn i (Finset.mem_univ i))
        _ = ∑ i : Fin k, dotProduct q' (wy i • v' i) :=
            Finset.sum_congr rfl fun i _ => (dotProduct_smul_right q' (v' i) (wy i)).symm
    have hsplit : y - p = q' + ((y - p) - q') := by abel
    have hsq_exp : sqNorm (y - p) =
        sqNorm q' + 2 * (dotProduct q' (y - p) - sqNorm q') + sqNorm ((y - p) - q') := by
      conv_lhs => rw [hsplit]
      rw [sqNorm_add_eq, dotProduct_sub_right]
      rfl
    change sqNorm q' ≤ sqNorm (y - p)
    linarith [hsq_exp, sqNorm_nonneg ((y - p) - q')]

/-- Strict affine hyperplane separation between finite point sets `A, B : Finset (Fin d → K)`. -/
@[expose] def StrictlySeparated (A B : Finset (Fin d → K)) : Prop :=
  ∃ (a : Fin d → K) (γ : K),
    (∀ x ∈ A, dotProduct a x < γ) ∧ (∀ y ∈ B, γ < dotProduct a y)

private theorem strictlySeparated_iff_disjoint_hull (A B : Finset (Fin d → K)) :
    Disjoint (convexHull K (A : Set (Fin d → K))) (convexHull K (B : Set (Fin d → K))) ↔
      StrictlySeparated A B := by
  constructor
  · intro hdisj
    by_cases hA : A = ∅
    · subst hA
      exact ⟨0, -1, fun _ h => absurd h (Finset.notMem_empty _), fun y _ => by simp⟩
    · by_cases hB : B = ∅
      · subst hB
        exact ⟨0, 1, fun x _ => by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
      · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA
        have hBne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB
        let P := A ×ˢ B
        have hPne : P.Nonempty := hAne.product hBne
        let k := P.card
        have hk : 1 ≤ k := Finset.Nonempty.card_pos hPne
        let e : Fin k ≃ P := (Fintype.equivFinOfCardEq (by simp [k])).symm
        let v : Fin k → Fin d → K := fun i => (e i).val.snd - (e i).val.fst
        obtain ⟨q, ⟨w, hw_nn, hw_sum, hq_eq⟩, hvar, _⟩ := exists_simplex_min_sqDist hk v 0
        have hq_ne : q ≠ 0 := by
          intro hq0
          let zA : Fin d → K := ∑ i : Fin k, w i • (e i).val.fst
          let zB : Fin d → K := ∑ i : Fin k, w i • (e i).val.snd
          have hzA : zA ∈ convexHull K (A : Set (Fin d → K)) :=
            sum_smul_mem_convexHull (fun i _ => (Finset.mem_product.mp (e i).property).left)
              hw_nn hw_sum
          have hzB : zB ∈ convexHull K (B : Set (Fin d → K)) :=
            sum_smul_mem_convexHull (fun i _ => (Finset.mem_product.mp (e i).property).right)
              hw_nn hw_sum
          have heq : zB - zA = q := by
            rw [hq_eq]
            dsimp only [zA, zB, v]
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
          have hz_eq : zA = zB := (sub_eq_zero.mp (heq.trans hq0)).symm
          exact Set.disjoint_left.mp hdisj hzA (hz_eq ▸ hzB)
        have hq_pos : 0 < sqNorm q := sqNorm_pos_of_ne_zero hq_ne
        have hsep_pair : ∀ x ∈ A, ∀ y ∈ B, dotProduct q x + sqNorm q ≤ dotProduct q y := by
          intro x hx y hy
          let i : Fin k := e.symm ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩
          have hei : (e i).val = (x, y) := congrArg Subtype.val (e.apply_symm_apply _)
          have hvi := hvar i
          simp only [sub_zero, v, hei] at hvi
          rw [dotProduct_sub_right] at hvi
          change sqNorm q ≤ dotProduct q y - dotProduct q x at hvi
          linarith
        obtain ⟨x₀, hx₀, hmaxA⟩ := Finset.exists_max_image A (fun x => dotProduct q x) hAne
        obtain ⟨y₀, hy₀, hminB⟩ := Finset.exists_min_image B (fun y => dotProduct q y) hBne
        let γ : K := (dotProduct q x₀ + dotProduct q y₀) / 2
        have hgap : dotProduct q x₀ + sqNorm q ≤ dotProduct q y₀ := hsep_pair x₀ hx₀ y₀ hy₀
        refine ⟨q, γ, fun x hx => ?_, fun y hy => ?_⟩
        · have hxle := hmaxA x hx
          dsimp only [γ]
          linarith
        · have hyle := hminB y hy
          dsimp only [γ]
          linarith
  · rintro ⟨a, γ, hA, hB⟩
    have hconvA : Convex K {z : Fin d → K | dotProduct a z < γ} := by
      intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [dotProduct_add, dotProduct_smul_right, dotProduct_smul_right]
      rcases lt_or_eq_of_le ht₁ with ht₁' | rfl
      · have h1 : t₁ * dotProduct a x < t₁ * γ := mul_lt_mul_of_pos_left hx ht₁'
        have h2 : t₂ * dotProduct a y ≤ t₂ * γ := mul_le_mul_of_nonneg_left hy.le ht₂
        have hγ : t₁ * γ + t₂ * γ = γ := by rw [← add_mul, hsum, one_mul]
        linarith
      · have ht₂' : t₂ = 1 := by linarith
        rw [ht₂', zero_mul, one_mul, zero_add]
        exact hy
    have hconvB : Convex K {z : Fin d → K | γ < dotProduct a z} := by
      intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [dotProduct_add, dotProduct_smul_right, dotProduct_smul_right]
      rcases lt_or_eq_of_le ht₁ with ht₁' | rfl
      · have h1 : t₁ * γ < t₁ * dotProduct a x := mul_lt_mul_of_pos_left hx ht₁'
        have h2 : t₂ * γ ≤ t₂ * dotProduct a y := mul_le_mul_of_nonneg_left hy.le ht₂
        have hγ : t₁ * γ + t₂ * γ = γ := by rw [← add_mul, hsum, one_mul]
        linarith
      · have ht₂' : t₂ = 1 := by linarith
        rw [ht₂', zero_mul, one_mul, zero_add]
        exact hy
    rw [Set.disjoint_left]
    intro z hzA hzB
    have hlt : dotProduct a z < γ := convexHull_min (fun x hx => hA x hx) hconvA hzA
    have hgt : γ < dotProduct a z := convexHull_min (fun y hy => hB y hy) hconvB hzB
    linarith

/-- Kirchberger's (1903) Strict Hyperplane Separation Theorem over every linearly ordered field. -/
theorem kirchberger_separation (A B : Finset (Fin d → K)) :
    (Disjoint (convexHull K (A : Set (Fin d → K))) (convexHull K (B : Set (Fin d → K))) ↔
      StrictlySeparated A B) ∧
    (StrictlySeparated A B ↔
      ∀ S ⊆ A ∪ B, S.card ≤ d + 2 → StrictlySeparated (A ∩ S) (B ∩ S)) := by
  refine ⟨strictlySeparated_iff_disjoint_hull A B, ⟨?_, ?_⟩⟩
  · rintro ⟨a, γ, hA, hB⟩ S _ _
    exact ⟨a, γ, fun x hx => hA x (Finset.mem_inter.mp hx).left,
      fun y hy => hB y (Finset.mem_inter.mp hy).left⟩
  · intro hsub
    by_cases hAB_le : (A ∪ B).card ≤ d + 2
    · have h := hsub (A ∪ B) (Finset.Subset.refl _) hAB_le
      have h1 : A ∩ (A ∪ B) = A := Finset.inter_eq_left.mpr Finset.subset_union_left
      have h2 : B ∩ (A ∪ B) = B := Finset.inter_eq_left.mpr Finset.subset_union_right
      rwa [h1, h2] at h
    · have hAdisjB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        obtain ⟨a, γ, h1, h2⟩ := hsub {x} (Finset.singleton_subset_iff.mpr
          (Finset.mem_union_left B hxA)) (by simp)
        have hlt := h1 x (Finset.mem_inter.mpr ⟨hxA, Finset.mem_singleton_self x⟩)
        have hgt := h2 x (Finset.mem_inter.mpr ⟨hxB, Finset.mem_singleton_self x⟩)
        linarith
      let U := A ∪ B
      let n := U.card
      have hn : Module.finrank K (Fin (d + 1) → K) + 1 ≤ (univ : Finset (Fin n)).card := by
        rw [Module.finrank_fin_fun, Finset.card_univ, Fintype.card_fin]
        dsimp only [n, U]; omega
      let e : Fin n ≃ U := (Fintype.equivFinOfCardEq (by simp [n])).symm
      let F : Fin n → Set (Fin (d + 1) → K) := fun i =>
        if (e i).val ∈ A then
          {v | dotProduct (fun j : Fin d => v j.castSucc) (e i).val + 1 ≤ v (Fin.last d)}
        else
          {v | v (Fin.last d) + 1 ≤ dotProduct (fun j : Fin d => v j.castSucc) (e i).val}
      have hconv : ∀ i ∈ (univ : Finset (Fin n)), Convex K (F i) := by
        intro i _ v₁ hv₁ v₂ hv₂ t₁ t₂ ht₁ ht₂ hsum
        dsimp only [F] at hv₁ hv₂ ⊢
        have hdot : dotProduct (fun j : Fin d => (t₁ • v₁ + t₂ • v₂) j.castSucc) (e i).val =
            t₁ * dotProduct (fun j : Fin d => v₁ j.castSucc) (e i).val +
              t₂ * dotProduct (fun j : Fin d => v₂ j.castSucc) (e i).val := by
          simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
            (Finset.sum_congr rfl fun _ _ => by ring)
        split_ifs at hv₁ hv₂ ⊢
        · simp only [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
          rw [hdot, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          nlinarith
        · simp only [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
          rw [hdot, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          nlinarith
      have hhelly_sub : ∀ S ⊆ (univ : Finset (Fin n)),
          S.card = Module.finrank K (Fin (d + 1) → K) + 1 → (⋂ i ∈ S, F i).Nonempty := by
        intro S _ hScard
        rw [Module.finrank_fin_fun] at hScard
        let T : Finset (Fin d → K) := S.image fun i => (e i).val
        have hTU : T ⊆ U := fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact (e i).property
        have hTcard : T.card ≤ d + 2 := Finset.card_image_le.trans (by omega)
        obtain ⟨a, γ, hAsep, hBsep⟩ := hsub T hTU hTcard
        let gaps : Finset K := S.image fun i =>
          if (e i).val ∈ A then γ - dotProduct a (e i).val else dotProduct a (e i).val - γ
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨δ, hδ_mem, hδ_min⟩ := Finset.exists_min_image gaps id (hSne.image _)
        have hδ_pos : 0 < δ := by
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hδ_mem
          have hiT : (e i).val ∈ T := Finset.mem_image_of_mem _ hiS
          split_ifs with hiA
          · exact sub_pos.mpr (hAsep _ (Finset.mem_inter.mpr ⟨hiA, hiT⟩))
          · have hiB : (e i).val ∈ B := by
              rcases Finset.mem_union.mp (e i).property with h | h
              · exact absurd h hiA
              · exact h
            exact sub_pos.mpr (hBsep _ (Finset.mem_inter.mpr ⟨hiB, hiT⟩))
        let v : Fin (d + 1) → K := Fin.snoc (δ⁻¹ • a) (δ⁻¹ * γ)
        refine ⟨v, Set.mem_iInter₂.mpr fun i hiS => ?_⟩
        have hle_gap : δ ≤ if (e i).val ∈ A then γ - dotProduct a (e i).val
            else dotProduct a (e i).val - γ := hδ_min _ (Finset.mem_image_of_mem _ hiS)
        have hdot_v : dotProduct (fun j : Fin d => v j.castSucc) (e i).val =
            δ⁻¹ * dotProduct a (e i).val := by
          have hvcast : (fun j : Fin d => v j.castSucc) = δ⁻¹ • a := by
            funext j; simp [v, Fin.snoc_castSucc]
          rw [hvcast, dotProduct_comm_ord, dotProduct_smul_right, dotProduct_comm_ord]
        have hvlast : v (Fin.last d) = δ⁻¹ * γ := Fin.snoc_last _ _
        dsimp only [F]
        split_ifs at hle_gap ⊢
        · simp only [Set.mem_ofPred_eq, hdot_v, hvlast]
          have hmul : δ⁻¹ * δ ≤ δ⁻¹ * (γ - dotProduct a (e i).val) :=
            mul_le_mul_of_nonneg_left hle_gap (inv_nonneg.mpr hδ_pos.le)
          rw [inv_mul_cancel₀ hδ_pos.ne', mul_sub] at hmul
          linarith
        · simp only [Set.mem_ofPred_eq, hdot_v, hvlast]
          have hmul : δ⁻¹ * δ ≤ δ⁻¹ * (dotProduct a (e i).val - γ) :=
            mul_le_mul_of_nonneg_left hle_gap (inv_nonneg.mpr hδ_pos.le)
          rw [inv_mul_cancel₀ hδ_pos.ne', mul_sub] at hmul
          linarith
      obtain ⟨v, hv⟩ := Convex.helly_theorem hn hconv hhelly_sub
      have hv_all : ∀ i : Fin n, v ∈ F i := fun i => Set.mem_iInter₂.mp hv i (Finset.mem_univ i)
      refine ⟨fun j : Fin d => v j.castSucc, v (Fin.last d), fun x hxA => ?_, fun y hyB => ?_⟩
      · let i : Fin n := e.symm ⟨x, Finset.mem_union_left B hxA⟩
        have hei : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply _)
        have hvi := hv_all i
        simp only [F, hei, hxA, ↓reduceIte, Set.mem_ofPred_eq] at hvi
        linarith
      · let i : Fin n := e.symm ⟨y, Finset.mem_union_right A hyB⟩
        have hei : (e i).val = y := congrArg Subtype.val (e.apply_symm_apply _)
        have hy_notA : y ∉ A := Finset.disjoint_right.mp hAdisjB hyB
        have hvi := hv_all i
        simp only [F, hei, hy_notA, ↓reduceIte, Set.mem_ofPred_eq] at hvi
        linarith

/-- Unit-sharpness of Kirchberger's threshold at `d + 1` for every `d ≥ 1`. -/
theorem exists_not_strictlySeparated_with_all_sub_d_add_one (K : Type u) [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ} (hd : 1 ≤ d) :
    ∃ A B : Finset (Fin d → K), ¬ StrictlySeparated A B ∧
      ∀ S ⊆ A ∪ B, S.card ≤ d + 1 → StrictlySeparated (A ∩ S) (B ∩ S) := by
  let e : Fin (d + 1) → Fin d → K := fun k =>
    if h : k.val < d then fun j => if j.val = k.val then 1 else 0 else 0
  let bary : Fin d → K := fun _ => (1 : K) / ((d + 1 : ℕ) : K)
  let A : Finset (Fin d → K) := univ.image e
  let B : Finset (Fin d → K) := {bary}
  have hd1_pos : (0 : K) < ((d + 1 : ℕ) : K) := Nat.cast_pos.mpr (by omega)
  have hbary_in : bary ∈ convexHull K (A : Set (Fin d → K)) := by
    have hbary_eq : bary = ∑ i : Fin (d + 1), ((1 : K) / ((d + 1 : ℕ) : K)) • e i := by
      funext j
      simp only [bary, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (Fin.castSucc j)]
      · simp [e, j.isLt]
      · intro k _ hkj
        dsimp only [e]
        split_ifs with hkd
        · dsimp only
          split_ifs with hjk
          · exact absurd (Fin.ext hjk.symm) hkj
          · simp
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hbary_eq]
    refine sum_smul_mem_convexHull
      (fun i _ => Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_univ i)))
      (fun _ _ => div_nonneg zero_le_one hd1_pos.le) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hd1_pos.ne']
  have hnot_sep : ¬ StrictlySeparated A B := by
    rw [← strictlySeparated_iff_disjoint_hull]
    intro hdisj
    have hbB : bary ∈ convexHull K (B : Set (Fin d → K)) :=
      subset_convexHull K _ (by simp [B])
    exact Set.disjoint_left.mp hdisj hbary_in hbB
  have he_inj : Function.Injective e := by
    intro k₁ k₂ h
    by_cases h1 : k₁.val < d <;> by_cases h2 : k₂.val < d
    · have hc := congrFun h ⟨k₁.val, h1⟩
      simp only [e, h1, h2, ↓reduceDIte, ↓reduceIte] at hc
      split_ifs at hc with heq
      · exact Fin.ext heq
      · exact absurd hc one_ne_zero
    · have hc := congrFun h ⟨k₁.val, h1⟩
      simp only [e, h1, h2, ↓reduceDIte, ↓reduceIte, Pi.zero_apply] at hc
      exact absurd hc one_ne_zero
    · have hc := congrFun h ⟨k₂.val, h2⟩
      simp only [e, h1, h2, ↓reduceDIte, ↓reduceIte, Pi.zero_apply] at hc
      exact absurd hc.symm one_ne_zero
    · exact Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega)
  have hbary_notA : bary ∉ A := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    by_cases hkd : k.val < d
    · have hval := congrFun hk ⟨k.val, hkd⟩
      simp only [e, hkd, ↓reduceDIte, ↓reduceIte, bary] at hval
      have hlt : (1 : K) / ((d + 1 : ℕ) : K) < 1 := by
        rw [div_lt_one hd1_pos]
        have : (1 : ℕ) < d + 1 := by omega
        exact_mod_cast this
      linarith
    · have hval := congrFun hk ⟨0, hd⟩
      simp only [e, hkd, ↓reduceDIte, Pi.zero_apply, bary] at hval
      exact (div_pos zero_lt_one hd1_pos).ne hval
  have hAcard : A.card = d + 1 := by rw [Finset.card_image_of_injective _ he_inj, Finset.card_fin]
  refine ⟨A, B, hnot_sep, fun S hSU hScard => ?_⟩
  by_cases hbS : bary ∈ S
  · have hAnS : ¬ A ⊆ S := by
      intro hsub
      have hUsub : A ∪ B ⊆ S := Finset.union_subset hsub (Finset.singleton_subset_iff.mpr hbS)
      have hUcard : (A ∪ B).card = d + 2 := by
        have hdisj : Disjoint A B := Finset.disjoint_singleton_right.mpr hbary_notA
        rw [Finset.card_union_of_disjoint hdisj, hAcard, Finset.card_singleton]
      have := Finset.card_le_card hUsub
      omega
    obtain ⟨x₀, hx₀A, hx₀_notS⟩ := Finset.not_subset.mp hAnS
    obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hx₀A
    by_cases hk₀ : k₀.val < d
    · let j₀ : Fin d := ⟨k₀.val, hk₀⟩
      refine ⟨fun j => if j = j₀ then 1 else 0, (1 : K) / ((2 * (d + 1) : ℕ) : K), ?_, ?_⟩
      · intro x hx
        obtain ⟨hxA, hxS⟩ := Finset.mem_inter.mp hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
        have hkne : k ≠ k₀ := fun h => hx₀_notS (h ▸ hxS)
        have hdot0 : dotProduct (fun j : Fin d => if j = j₀ then (1 : K) else 0) (e k) = 0 := by
          rw [dotProduct, Finset.sum_eq_single j₀]
          · simp only [↓reduceIte, one_mul, e]
            split_ifs with hkd
            · dsimp only
              split_ifs with hjk
              · exact absurd (Fin.ext hjk.symm) hkne
              · rfl
            · rfl
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [hdot0]
        exact div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
      · intro y hy
        have hyb : y = bary := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).left
        subst hyb
        have hdotb : dotProduct (fun j : Fin d => if j = j₀ then (1 : K) else 0) bary =
            (1 : K) / ((d + 1 : ℕ) : K) := by
          rw [dotProduct, Finset.sum_eq_single j₀]
          · simp [bary]
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [hdotb]
        have h2pos : (0 : K) < ((2 * (d + 1) : ℕ) : K) := Nat.cast_pos.mpr (by omega)
        rw [div_lt_div_iff₀ h2pos hd1_pos, one_mul, one_mul]
        have : d + 1 < 2 * (d + 1) := by omega
        exact_mod_cast this
    · refine ⟨fun _ => -1, -((d : K) + 1 / 2) / ((d + 1 : ℕ) : K), ?_, ?_⟩
      · intro x hx
        obtain ⟨hxA, hxS⟩ := Finset.mem_inter.mp hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
        have hkd : k.val < d := by
          by_contra hge
          have hkeq : k = k₀ := Fin.ext (by have := k.isLt; have := k₀.isLt; omega)
          exact hx₀_notS (hkeq ▸ hxS)
        have hdot : dotProduct (fun _ : Fin d => (-1 : K)) (e k) = -1 := by
          rw [dotProduct, Finset.sum_eq_single ⟨k.val, hkd⟩]
          · simp [e, hkd]
          · intro j _ hj
            simp only [e, hkd, ↓reduceDIte]
            split_ifs with hjk
            · exact absurd (Fin.ext hjk) hj
            · simp
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdot, lt_div_iff₀ hd1_pos]
        push_cast
        linarith
      · intro y hy
        have hyb : y = bary := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).left
        subst hyb
        have hdot : dotProduct (fun _ : Fin d => (-1 : K)) bary =
            -(d : K) / ((d + 1 : ℕ) : K) := by
          simp only [dotProduct, bary, neg_one_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [hdot, div_lt_div_iff₀ hd1_pos hd1_pos]
        nlinarith
  · have hBemp : B ∩ S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hyb : y = bary := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).left
      exact hbS (hyb ▸ (Finset.mem_inter.mp hy).right)
    rw [hBemp]
    exact ⟨0, 1, fun x _ => by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩

/-! ### Bárány's Colorful Carathéodory, All-`r` Sarkaria–Tverberg, and Rado Centerpoint -/

/-- Bárány's (1982) Colorful Carathéodory Theorem over every linearly ordered field `K`. -/
theorem colorful_caratheodory (C : Fin (d + 1) → Set (Fin d → K)) (p : Fin d → K)
    (hp : ∀ i : Fin (d + 1), p ∈ convexHull K (C i)) :
    ∃ (c : Fin (d + 1) → Fin d → K) (w : Fin (d + 1) → K),
      (∀ i, c i ∈ C i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ p = ∑ i, w i • c i := by
  have hzero : ∀ C' : Fin (d + 1) → Set (Fin d → K),
      (∀ i, (0 : Fin d → K) ∈ convexHull K (C' i)) →
      ∃ (c : Fin (d + 1) → Fin d → K) (w : Fin (d + 1) → K),
        (∀ i, c i ∈ C' i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (0 : Fin d → K) = ∑ i, w i • c i := by
    intro C' hC'
    have hcar : ∀ i : Fin (d + 1), ∃ (pts : Fin (d + 1) → Fin d → K) (wt : Fin (d + 1) → K),
        (∀ j, pts j ∈ C' i) ∧ (∀ j, 0 ≤ wt j) ∧ (∑ j, wt j = 1) ∧ 0 = ∑ j, wt j • pts j :=
      fun i => caratheodory_fin_of_mem_convexHull (hC' i)
    choose pts wt hpts_mem hwt_nn hwt_sum hwt_zero using hcar
    let σType := Fin (d + 1) → Fin (d + 1)
    let vOf (σ : σType) : Fin (d + 1) → Fin d → K := fun i => pts i (σ i)
    have hmin_ex : ∀ σ : σType, ∃ q : Fin d → K, InIndexedHull (vOf σ) univ q ∧
        (∀ i : Fin (d + 1), sqNorm q ≤ dotProduct q (vOf σ i)) ∧
        ∀ y : Fin d → K, InIndexedHull (vOf σ) univ y → sqNorm q ≤ sqNorm y := fun σ => by
      obtain ⟨q, hq, hv, hgl⟩ := exists_simplex_min_sqDist (Nat.succ_pos d) (vOf σ) 0
      simp only [sub_zero] at hv hgl
      exact ⟨q, hq, hv, hgl⟩
    choose qOf hq_hull hq_var hq_min using hmin_ex
    obtain ⟨σ₀, _, hσ₀_min⟩ := Finset.exists_min_image (univ : Finset σType)
      (fun σ => sqNorm (qOf σ)) ⟨fun _ => 0, Finset.mem_univ _⟩
    have hq₀_zero : qOf σ₀ = 0 := by
      by_contra hq_ne
      have hq_pos : 0 < sqNorm (qOf σ₀) := sqNorm_pos_of_ne_zero hq_ne
      obtain ⟨w₀, hw₀_nn, hw₀_sum, hw₀_eq⟩ := hq_hull σ₀
      have hdrop : ∃ (i₀ : Fin (d + 1)) (w₁ : Fin (d + 1) → K),
          w₁ i₀ = 0 ∧ (∀ i, 0 ≤ w₁ i) ∧ (∑ i, w₁ i = 1) ∧ qOf σ₀ = ∑ i, w₁ i • vOf σ₀ i := by
        by_cases h0 : ∃ i₀, w₀ i₀ = 0
        · obtain ⟨i₀, hi₀⟩ := h0
          exact ⟨i₀, w₀, hi₀, fun i => hw₀_nn i (Finset.mem_univ i), hw₀_sum, hw₀_eq⟩
        · push Not at h0
          have hw₀_pos : ∀ i, 0 < w₀ i := fun i => lt_of_le_of_ne (hw₀_nn i (Finset.mem_univ i))
            (Ne.symm (h0 i))
          have hall_eq : ∀ i : Fin (d + 1), dotProduct (qOf σ₀) (vOf σ₀ i) = sqNorm (qOf σ₀) := by
            intro i
            by_contra hne
            have hgt : sqNorm (qOf σ₀) < dotProduct (qOf σ₀) (vOf σ₀ i) :=
              lt_of_le_of_ne (hq_var σ₀ i) (Ne.symm hne)
            have hsum_lt : sqNorm (qOf σ₀) < dotProduct (qOf σ₀) (qOf σ₀) := by
              have hdot_eq : dotProduct (qOf σ₀) (qOf σ₀) =
                  ∑ j : Fin (d + 1), dotProduct (qOf σ₀) (w₀ j • vOf σ₀ j) := by
                calc dotProduct (qOf σ₀) (qOf σ₀)
                    = dotProduct (qOf σ₀) (∑ j : Fin (d + 1), w₀ j • vOf σ₀ j) :=
                        congrArg (dotProduct (qOf σ₀)) hw₀_eq
                  _ = ∑ j : Fin (d + 1), dotProduct (qOf σ₀) (w₀ j • vOf σ₀ j) :=
                        dotProduct_sum_right _ _ _
              rw [hdot_eq]
              calc sqNorm (qOf σ₀) = ∑ j : Fin (d + 1), w₀ j * sqNorm (qOf σ₀) := by
                    rw [← Finset.sum_mul, hw₀_sum, one_mul]
                _ < ∑ j : Fin (d + 1), w₀ j * dotProduct (qOf σ₀) (vOf σ₀ j) := by
                    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hq_var σ₀ j)
                      (hw₀_nn j (Finset.mem_univ j))) ⟨i, Finset.mem_univ _,
                        mul_lt_mul_of_pos_left hgt (hw₀_pos i)⟩
                _ = ∑ j : Fin (d + 1), dotProduct (qOf σ₀) (w₀ j • vOf σ₀ j) :=
                    Finset.sum_congr rfl fun j _ => (dotProduct_smul_right _ _ _).symm
            exact lt_irrefl _ hsum_lt
          have hd_pos : 0 < d := by
            by_contra hd0
            have h0d : d = 0 := by omega
            subst h0d
            exact hq_ne (funext fun j => j.elim0)
          let φ : (Fin d → K) →ₗ[K] K :=
            { toFun := fun x => dotProduct (qOf σ₀) x
              map_add' := fun x y => dotProduct_add _ _ _
              map_smul' := fun r x => by simp }
          let H : Submodule K (Fin d → K) := LinearMap.ker φ
          have hH_ne_top : H ≠ ⊤ := by
            intro htop
            have hmem : qOf σ₀ ∈ H := htop ▸ Submodule.mem_top
            exact hq_pos.ne' (LinearMap.mem_ker.mp hmem)
          have hH_rank : Module.finrank K H < d := by
            have := Submodule.finrank_lt hH_ne_top
            rwa [Module.finrank_fin_fun] at this
          let L : (Fin d → K) →ₗ[K] H :=
            { toFun := fun c => ⟨∑ j : Fin d, c j • (vOf σ₀ j.succ - vOf σ₀ 0), by
                rw [LinearMap.mem_ker]
                change dotProduct (qOf σ₀) (∑ j : Fin d, c j • (vOf σ₀ j.succ - vOf σ₀ 0)) = 0
                rw [dotProduct_sum_right]
                refine Finset.sum_eq_zero fun j _ => ?_
                rw [dotProduct_smul_right, dotProduct_sub_right, hall_eq j.succ, hall_eq 0,
                  sub_self, mul_zero]⟩
              map_add' := fun c₁ c₂ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
              map_smul' := fun r c => Subtype.ext (by simp [mul_smul, Finset.smul_sum]) }
          have hker_ne : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
            (by rw [Module.finrank_fin_fun]; exact hH_rank)
          obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
          have hc_vec : ∑ j : Fin d, c j • (vOf σ₀ j.succ - vOf σ₀ 0) = 0 :=
            congrArg Subtype.val (LinearMap.mem_ker.mp hc_mem)
          let cFull : Fin (d + 1) → K := Fin.cons (-(∑ j : Fin d, c j)) c
          have hcFull_sum : ∑ i : Fin (d + 1), cFull i = 0 := by
            rw [Fin.sum_univ_succ]
            simp [cFull]
          have hcFull_vec : ∑ i : Fin (d + 1), cFull i • vOf σ₀ i = 0 := by
            rw [Fin.sum_univ_succ]
            simp only [cFull, Fin.cons_zero, Fin.cons_succ, neg_smul, Finset.sum_smul]
            have hsub : -(∑ j : Fin d, c j • vOf σ₀ 0) + ∑ j : Fin d, c j • vOf σ₀ j.succ =
                ∑ j : Fin d, c j • (vOf σ₀ j.succ - vOf σ₀ 0) := by
              rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
            rw [hsub, hc_vec]
          have hcFull_ne : ∃ i : Fin (d + 1), cFull i ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hc_ne (funext fun j => hall j.succ)
          let Pos : Finset (Fin (d + 1)) := univ.filter fun i => 0 < cFull i
          have hPos_ne : Pos.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hle0 : ∀ i, cFull i ≤ 0 := fun i => by
              by_contra hgt; push Not at hgt
              have : i ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
              rw [hemp] at this; exact Finset.notMem_empty _ this
            have hneg0 : ∑ i, (-cFull i) = 0 := by
              rw [Finset.sum_neg_distrib, hcFull_sum, neg_zero]
            have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => neg_nonneg.mpr (hle0 i)).mp
              hneg0
            obtain ⟨i₁, hi₁⟩ := hcFull_ne
            exact hi₁ (neg_eq_zero.mp (hall0 i₁ (Finset.mem_univ _)))
          obtain ⟨i₀, hi₀P, hmin⟩ := Finset.exists_min_image Pos (fun i => w₀ i / cFull i) hPos_ne
          have hci₀ : 0 < cFull i₀ := (Finset.mem_filter.mp hi₀P).right
          let t : K := w₀ i₀ / cFull i₀
          have ht_nn : 0 ≤ t := div_nonneg (hw₀_nn i₀ (Finset.mem_univ _)) hci₀.le
          let w₁ : Fin (d + 1) → K := fun i => w₀ i - t * cFull i
          refine ⟨i₀, w₁, ?_, ?_, ?_, ?_⟩
          · dsimp only [w₁, t]; rw [div_mul_cancel₀ _ hci₀.ne', sub_self]
          · intro i
            dsimp only [w₁]
            by_cases hci : 0 < cFull i
            · have hle : t ≤ w₀ i / cFull i :=
                hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
              linarith [(le_div_iff₀ hci).mp hle]
            · push Not at hci
              linarith [hw₀_nn i (Finset.mem_univ _), mul_nonpos_of_nonneg_of_nonpos ht_nn hci]
          · dsimp only [w₁]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcFull_sum, mul_zero, sub_zero, hw₀_sum]
          · rw [hw₀_eq]
            dsimp only [w₁]
            have hsub : ∑ i, (w₀ i - t * cFull i) • vOf σ₀ i =
                (∑ i, w₀ i • vOf σ₀ i) - t • ∑ i, cFull i • vOf σ₀ i := by
              simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
            rw [hsub, hcFull_vec, smul_zero, sub_zero]
      obtain ⟨i₀, w₁, hw₁_i₀, hw₁_nn, hw₁_sum, hw₁_eq⟩ := hdrop
      have hex_neg : ∃ j₀ : Fin (d + 1), dotProduct (qOf σ₀) (pts i₀ j₀) < sqNorm (qOf σ₀) := by
        by_contra hall
        push Not at hall
        have hsum_pos : 0 < dotProduct (qOf σ₀) (∑ j, wt i₀ j • pts i₀ j) := by
          rw [dotProduct_sum_right]
          calc (0 : K) < sqNorm (qOf σ₀) := hq_pos
            _ = ∑ j, wt i₀ j * sqNorm (qOf σ₀) := by
                rw [← Finset.sum_mul, hwt_sum i₀, one_mul]
            _ ≤ ∑ j, wt i₀ j * dotProduct (qOf σ₀) (pts i₀ j) :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hall j) (hwt_nn i₀ j)
            _ = ∑ j, dotProduct (qOf σ₀) (wt i₀ j • pts i₀ j) :=
                Finset.sum_congr rfl fun j _ => (dotProduct_smul_right _ _ _).symm
        rw [← hwt_zero i₀, dotProduct_zero] at hsum_pos
        exact lt_irrefl _ hsum_pos
      obtain ⟨j₀, hj₀⟩ := hex_neg
      let σ₁ : σType := Function.update σ₀ i₀ j₀
      have hv_ne : pts i₀ j₀ - qOf σ₀ ≠ 0 := fun h => by
        have heq : pts i₀ j₀ = qOf σ₀ := sub_eq_zero.mp h
        rw [heq] at hj₀
        exact lt_irrefl _ hj₀
      have hD_pos : 0 < sqNorm (pts i₀ j₀ - qOf σ₀) := sqNorm_pos_of_ne_zero hv_ne
      let Δ : K := sqNorm (qOf σ₀) - dotProduct (qOf σ₀) (pts i₀ j₀)
      have hΔ_pos : 0 < Δ := sub_pos.mpr hj₀
      let t₀ : K := min ((1 : K) / 2) (Δ / sqNorm (pts i₀ j₀ - qOf σ₀))
      have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hΔ_pos hD_pos)
      have ht₀_le_half : t₀ ≤ (1 : K) / 2 := min_le_left _ _
      have ht₀_le_rat : t₀ ≤ Δ / sqNorm (pts i₀ j₀ - qOf σ₀) := min_le_right _ _
      let y : Fin d → K := (1 - t₀) • qOf σ₀ + t₀ • pts i₀ j₀
      have hy_sq : sqNorm y < sqNorm (qOf σ₀) := by
        have hy_eq : y = qOf σ₀ + t₀ • (pts i₀ j₀ - qOf σ₀) := by
          dsimp only [y]
          funext j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hdot : dotProduct (qOf σ₀) (pts i₀ j₀ - qOf σ₀) = -Δ := by
          rw [dotProduct_sub_right]; dsimp only [Δ, sqNorm]; ring
        rw [hy_eq, sqNorm_add_smul, hdot]
        have hmul : t₀ * sqNorm (pts i₀ j₀ - qOf σ₀) ≤ Δ := (le_div_iff₀ hD_pos).mp ht₀_le_rat
        have hmul2 : t₀ * t₀ * sqNorm (pts i₀ j₀ - qOf σ₀) ≤ t₀ * Δ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul ht₀_pos.le
        linarith [mul_pos ht₀_pos hΔ_pos]
      have hy_hull : InIndexedHull (vOf σ₁) univ y := by
        refine ⟨fun i => (1 - t₀) * w₁ i + if i = i₀ then t₀ else 0, fun i _ => ?_, ?_, ?_⟩
        · have h1 : 0 ≤ (1 - t₀) * w₁ i := mul_nonneg (by linarith) (hw₁_nn i)
          dsimp only
          split_ifs <;> linarith
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, mul_one,
            Finset.sum_ite_eq' univ i₀ (fun _ => t₀)]
          simp
        · dsimp only [y]
          have hq_σ₁ : qOf σ₀ = ∑ i, w₁ i • vOf σ₁ i := by
            rw [hw₁_eq]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i = i₀
            · subst hi; simp [hw₁_i₀]
            · simp [vOf, σ₁, Function.update_of_ne hi]
          rw [hq_σ₁]
          simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
          congr 1
          rw [Finset.sum_eq_single i₀]
          · simp [vOf, σ₁]
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hle1 : sqNorm (qOf σ₁) ≤ sqNorm y := hq_min σ₁ y hy_hull
      have hle2 : sqNorm (qOf σ₀) ≤ sqNorm (qOf σ₁) := hσ₀_min σ₁ (Finset.mem_univ σ₁)
      linarith
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hq_hull σ₀
    rw [hq₀_zero] at hw_eq
    exact ⟨vOf σ₀, w, fun i => hpts_mem i (σ₀ i), fun i => hw_nn i (Finset.mem_univ i), hw_sum,
      hw_eq⟩
  let C' : Fin (d + 1) → Set (Fin d → K) := fun i => (fun x => x - p) '' C i
  have hC' : ∀ i, (0 : Fin d → K) ∈ convexHull K (C' i) := by
    intro i
    obtain ⟨q, w, hq, hw_nn, hw_sum, hp_eq⟩ := caratheodory_fin_of_mem_convexHull (hp i)
    have hzero_eq : (0 : Fin d → K) = ∑ j : Fin (d + 1), w j • (q j - p) := by
      funext t
      have hpt := congrFun hp_eq t
      simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul] at hpt ⊢
      linarith
    rw [hzero_eq]
    exact sum_smul_mem_convexHull (fun j _ => ⟨q j, hq j, rfl⟩) (fun j _ => hw_nn j) hw_sum
  obtain ⟨c', w, hc'_mem, hw_nn, hw_sum, hzero_eq⟩ := hzero C' hC'
  choose c hc_mem hc_eq using hc'_mem
  refine ⟨c, w, hc_mem, hw_nn, hw_sum, ?_⟩
  funext t
  have hz := congrFun hzero_eq t
  simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz ⊢
  have hrew : ∑ i, w i * c' i t = (∑ i, w i * c i t) - p t := by
    calc ∑ i, w i * c' i t = ∑ i, w i * (c i t - p t) :=
          Finset.sum_congr rfl fun i _ => by rw [← hc_eq i]; rfl
      _ = (∑ i, w i * c i t) - (∑ i, w i) * p t := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (∑ i, w i * c i t) - p t := by rw [hw_sum, one_mul]
  rw [hrew] at hz
  linarith

/-- Tverberg's Theorem (1966/1981; Sarkaria 1992; Bárány–Onn 1997) over every linearly ordered
field `K`, for every `r ≥ 1` (prime powers and composites alike) and every `d ≥ 0`. -/
theorem tverberg_partition {r : ℕ} (hr : 1 ≤ r)
    (p : Fin ((r - 1) * (d + 1) + 1) → Fin d → K) :
    ∃ (P : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (z : Fin d → K),
      (∀ k : Fin r, (P k).Nonempty) ∧
      (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) ∧
      ∀ k : Fin r, InIndexedHull p (P k) z := by
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨fun _ => univ, p ⟨0, by omega⟩, fun _ => ⟨⟨0, by omega⟩, Finset.mem_univ _⟩,
      fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne, fun _ => ?_⟩
    refine ⟨fun _ => 1, fun _ _ => zero_le_one, by simp, ?_⟩
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro i _ hi; exact absurd (Fin.ext (by have := i.isLt; omega)) hi
    · intro h; exact absurd (Finset.mem_univ _) h
  · let m := r - 1
    have hm1 : 1 ≤ m := by dsimp only [m]; omega
    have hrm : r = m + 1 := by dsimp only [m]; omega
    let D := m * (d + 1)
    let N := D + 1
    let v : Fin r → Fin m → K := fun k a =>
      if k.val < m then (if a.val = k.val then 1 else 0) else -1
    have hv_sum : ∀ a : Fin m, ∑ k : Fin r, v k a = 0 := by
      intro a
      let ka : Fin r := ⟨a.val, by have := a.isLt; omega⟩
      let kl : Fin r := ⟨m, by omega⟩
      have hne : ka ≠ kl := fun h => by
        have hval := congrArg Fin.val h
        have halt := a.isLt
        change a.val = m at hval
        omega
      have hsub : ∑ k : Fin r, v k a = v ka a + v kl a := by
        rw [← Finset.sum_pair (f := fun k => v k a) hne]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        dsimp only [v]
        have hk_lt : k.val < m := by
          have := k.isLt
          have hne_val : k.val ≠ m := fun heq => hnot.right (Fin.ext heq)
          omega
        have hne_a : a.val ≠ k.val := fun heq => hnot.left (Fin.ext heq.symm)
        simp [hk_lt, hne_a]
      rw [hsub]
      simp [v, ka, kl, a.isLt]
    have hv_ker : ∀ α : Fin r → K, (∀ a : Fin m, ∑ k : Fin r, α k * v k a = 0) →
        ∀ k : Fin r, α k = α ⟨m, by omega⟩ := by
      intro α hα k
      by_cases hkm : k.val < m
      · let a : Fin m := ⟨k.val, hkm⟩
        have ha := hα a
        let kl : Fin r := ⟨m, by omega⟩
        have hne : k ≠ kl := fun h => by
          have hval := congrArg Fin.val h
          change k.val = m at hval
          omega
        have hpair : ∑ j : Fin r, α j * v j a = α k * v k a + α kl * v kl a := by
          rw [← Finset.sum_pair (f := fun j => α j * v j a) hne]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          dsimp only [v, a]
          have hj_lt : j.val < m := by
            have := j.isLt
            have hne_val : j.val ≠ m := fun heq => hnot.right (Fin.ext heq)
            omega
          have hne_k : k.val ≠ j.val := fun heq => hnot.left (Fin.ext heq.symm)
          simp [hj_lt, hne_k]
        rw [hpair] at ha
        simp only [v, a, kl, hkm, ↓reduceIte, lt_irrefl, mul_one, mul_neg, mul_one] at ha
        linarith
      · have hkeq : k = ⟨m, by omega⟩ := Fin.ext (by change k.val = m; have := k.isLt; omega)
        rw [hkeq]
    let pHat : Fin N → Fin (d + 1) → K := fun i => Fin.cons 1 (p i)
    let ten (k : Fin r) (i : Fin N) : Fin D → K := fun idx =>
      let pair := finProdFinEquiv.symm idx
      v k pair.fst * pHat i pair.snd
    let C : Fin N → Set (Fin D → K) := fun i => Set.range fun k : Fin r => ten k i
    have hr_pos : (0 : K) < (r : K) := Nat.cast_pos.mpr (by omega)
    have h0_mem : ∀ i : Fin N, (0 : Fin D → K) ∈ convexHull K (C i) := by
      intro i
      have hzero_sum : (0 : Fin D → K) = ∑ k : Fin r, ((1 : K) / (r : K)) • ten k i := by
        funext idx
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ten]
        have hfac : ∑ k : Fin r, (1 : K) / (r : K) * (v k (finProdFinEquiv.symm idx).fst *
            pHat i (finProdFinEquiv.symm idx).snd) =
            ((1 : K) / (r : K) * pHat i (finProdFinEquiv.symm idx).snd) *
              ∑ k : Fin r, v k (finProdFinEquiv.symm idx).fst := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hfac, hv_sum, mul_zero]
      rw [hzero_sum]
      refine sum_smul_mem_convexHull (fun k _ => ⟨k, rfl⟩)
        (fun _ _ => div_nonneg zero_le_one hr_pos.le) ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hr_pos.ne']
    obtain ⟨c, w, hc_mem, hw_nn, hw_sum, hzero_eq⟩ := colorful_caratheodory C 0 h0_mem
    choose col hcol using hc_mem
    let P : Fin r → Finset (Fin N) := fun k => univ.filter fun i => col i = k
    have hP_disj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂) := fun k₁ k₂ hne =>
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hcoord : ∀ (b : Fin (d + 1)) (k : Fin r),
        ∑ i ∈ P k, w i * pHat i b = ∑ i ∈ P ⟨m, by omega⟩, w i * pHat i b := by
      intro b
      refine hv_ker (fun k => ∑ i ∈ P k, w i * pHat i b) fun a => ?_
      have hidx := congrFun hzero_eq (finProdFinEquiv (a, b))
      simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hidx
      have hpart : ∑ i : Fin N, w i * c i (finProdFinEquiv (a, b)) =
          ∑ k : Fin r, (∑ i ∈ P k, w i * pHat i b) * v k a := by
        have hbi : ∑ k : Fin r, ∑ i ∈ P k, w i * (v k a * pHat i b) =
            ∑ i : Fin N, w i * (v (col i) a * pHat i b) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := col) (t := univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).right]
        have hc_eq : ∑ i : Fin N, w i * c i (finProdFinEquiv (a, b)) =
            ∑ i : Fin N, w i * (v (col i) a * pHat i b) :=
          Finset.sum_congr rfl fun i _ => by
            rw [← hcol i]
            simp only [ten, Equiv.symm_apply_apply]
        rw [hc_eq, ← hbi]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hpart] at hidx
      exact hidx.symm
    have hS_eq : ∀ k : Fin r, ∑ i ∈ P k, w i = (1 : K) / (r : K) := by
      have hall : ∀ k : Fin r, ∑ i ∈ P k, w i = ∑ i ∈ P ⟨m, by omega⟩, w i := fun k => by
        simpa [pHat] using hcoord 0 k
      have htot : ∑ k : Fin r, ∑ i ∈ P k, w i = 1 := by
        rw [← hw_sum]
        exact Finset.sum_fiberwise_of_maps_to (g := col) (t := univ)
          (fun _ _ => Finset.mem_univ _) w
      have hmul : (r : K) * ∑ i ∈ P ⟨m, by omega⟩, w i = 1 := by
        calc (r : K) * ∑ i ∈ P ⟨m, by omega⟩, w i
            = ∑ _k : Fin r, ∑ i ∈ P ⟨m, by omega⟩, w i := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ∑ k : Fin r, ∑ i ∈ P k, w i := Finset.sum_congr rfl fun k _ => (hall k).symm
          _ = 1 := htot
      intro k
      rw [hall k, eq_div_iff hr_pos.ne', mul_comm]
      exact hmul
    have hPne : ∀ k : Fin r, (P k).Nonempty := by
      intro k
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 := hS_eq k
      rw [hemp, Finset.sum_empty] at h0
      exact (div_pos zero_lt_one hr_pos).ne h0
    let z : Fin d → K := ∑ i ∈ P ⟨m, by omega⟩, ((r : K) * w i) • p i
    refine ⟨P, z, hPne, hP_disj, fun k => ?_⟩
    refine ⟨fun i => (r : K) * w i, fun i _ => mul_nonneg hr_pos.le (hw_nn i), ?_, ?_⟩
    · rw [← Finset.mul_sum, hS_eq k, mul_one_div_cancel hr_pos.ne']
    · funext j
      dsimp only [z]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      congr 1
      have hj := hcoord j.succ k
      simpa [pHat] using hj.symm

/-- Unit-sharp strictly injective counterexample to Tverberg's theorem at `(r - 1) * (d + 1)`
points for all `d ≥ 1` and `r ≥ 1`. -/
theorem exists_injective_no_tverberg_partition (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∃ p : Fin ((r - 1) * (d + 1)) → Fin d → K, Function.Injective p ∧
      ¬ ∃ (P : Fin r → Finset (Fin ((r - 1) * (d + 1)))) (z : Fin d → K),
        (∀ k : Fin r, (P k).Nonempty) ∧
        (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) ∧
        ∀ k : Fin r, InIndexedHull p (P k) z := by
  by_cases hr1 : r = 1
  · subst hr1
    have h0 : (1 - 1) * (d + 1) = 0 := by omega
    refine ⟨fun i => Fin.elim0 (i.cast h0), fun i => Fin.elim0 (i.cast h0), ?_⟩
    rintro ⟨P, _, hne, _, _⟩
    obtain ⟨i, _⟩ := hne 0
    exact Fin.elim0 (i.cast h0)
  · let m := r - 1
    let D : K := ((2 * r * (d + 1) : ℕ) : K)
    have hD_pos : 0 < D := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (by omega))
    let ε (c : Fin m) : K := ((c.val + 1 : ℕ) : K) / D
    have hε_pos : ∀ c : Fin m, 0 < ε c := fun c =>
      div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hD_pos
    have hε_lt : ∀ c : Fin m, ε c < (1 : K) / ((2 * (d + 1) : ℕ) : K) := fun c => by
      have h2d : (0 : K) < ((2 * (d + 1) : ℕ) : K) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_div_iff₀ hD_pos h2d, one_mul]
      have hnat : (c.val + 1) * (2 * (d + 1)) < 2 * r * (d + 1) := by
        have hcr : c.val + 1 < r := by have := c.isLt; dsimp only [m] at this; omega
        calc (c.val + 1) * (2 * (d + 1)) < r * (2 * (d + 1)) :=
              Nat.mul_lt_mul_of_pos_right hcr (by omega)
          _ = 2 * r * (d + 1) := by ring
      dsimp only [D]
      exact_mod_cast hnat
    have hε_lt1 : ∀ c : Fin m, ε c < 1 := fun c =>
      (hε_lt c).trans (by
        rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
        have : 1 < 2 * (d + 1) := by omega
        exact_mod_cast this)
    have hε_inj : Function.Injective ε := fun c₁ c₂ h => by
      have h1 : ((c₁.val + 1 : ℕ) : K) = ((c₂.val + 1 : ℕ) : K) := by
        have := (div_eq_div_iff hD_pos.ne' hD_pos.ne').mp h
        exact mul_right_cancel₀ hD_pos.ne' this
      have h2 : c₁.val + 1 = c₂.val + 1 := Nat.cast_injective h1
      exact Fin.ext (by omega)
    let pt (c : Fin m) (cl : Fin (d + 1)) : Fin d → K :=
      Fin.cases (fun _ => ε c) (fun j₀ t => if t = j₀ then 1 + ε c else 0) cl
    let p : Fin (m * (d + 1)) → Fin d → K := fun idx =>
      let pair := finProdFinEquiv.symm idx
      pt pair.fst pair.snd
    have hpt_inj : ∀ c₁ c₂ cl₁ cl₂, pt c₁ cl₁ = pt c₂ cl₂ → c₁ = c₂ ∧ cl₁ = cl₂ := by
      intro c₁ c₂ cl₁ cl₂
      refine Fin.cases ?_ (fun j₁ => ?_) cl₁ <;> refine Fin.cases ?_ (fun j₂ => ?_) cl₂ <;> intro h
      · simp only [pt, Fin.cases_zero] at h
        exact ⟨hε_inj (congrFun h ⟨0, hd⟩), rfl⟩
      · simp only [pt, Fin.cases_zero, Fin.cases_succ] at h
        have hc := congrFun h j₂
        simp only [↓reduceIte] at hc
        linarith [hε_lt1 c₁, hε_pos c₂]
      · simp only [pt, Fin.cases_zero, Fin.cases_succ] at h
        have hc := congrFun h j₁
        simp only [↓reduceIte] at hc
        linarith [hε_lt1 c₂, hε_pos c₁]
      · simp only [pt, Fin.cases_succ] at h
        by_cases hj : j₁ = j₂
        · subst hj
          have hc := congrFun h j₁
          simp only [↓reduceIte] at hc
          exact ⟨hε_inj (add_left_cancel hc), rfl⟩
        · have hc := congrFun h j₁
          simp only [↓reduceIte, ite_eq_right hj] at hc
          linarith [hε_pos c₁]
    have hp_inj : Function.Injective p := by
      intro i₁ i₂ h
      have ⟨hc, hcl⟩ := hpt_inj _ _ _ _ h
      exact finProdFinEquiv.symm.injective (Prod.ext hc hcl)
    refine ⟨p, hp_inj, ?_⟩
    rintro ⟨P, z, hPne, hPdisj, hPhull⟩
    have hcluster_card : ∀ cl : Fin (d + 1),
        (univ.filter fun idx : Fin (m * (d + 1)) => (finProdFinEquiv.symm idx).snd = cl).card =
          m := by
      intro cl
      have heq : (univ.filter fun idx : Fin (m * (d + 1)) => (finProdFinEquiv.symm idx).snd = cl) =
          univ.image (fun c : Fin m => finProdFinEquiv (c, cl)) := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h
          refine ⟨(finProdFinEquiv.symm idx).fst, ?_⟩
          rw [← h, Equiv.apply_symm_apply]
        · rintro ⟨c, rfl⟩
          simp
      rw [heq, Finset.card_image_of_injective _ (fun c₁ c₂ h =>
        (Prod.mk.inj (finProdFinEquiv.injective h)).left), Finset.card_fin]
    have hpigeon : ∀ cl : Fin (d + 1),
        (∀ k : Fin r, ∃ idx ∈ P k, (finProdFinEquiv.symm idx).snd = cl) → False := by
      intro cl hall
      choose f hfP hfcl using hall
      have hfinj : Function.Injective f := fun k₁ k₂ h => by
        by_contra hne
        exact Finset.disjoint_left.mp (hPdisj k₁ k₂ hne) (hfP k₁) (h ▸ hfP k₂)
      have hsub : univ.image f ⊆
          univ.filter (fun idx : Fin (m * (d + 1)) => (finProdFinEquiv.symm idx).snd = cl) := by
        intro idx hidx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hidx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfcl k⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin, hcluster_card cl] at hle
      dsimp only [m] at hle
      omega
    by_cases hsum_le : ∑ t : Fin d, z t ≤ 1
    · refine hpigeon 0 fun k => ?_
      by_contra hno0
      push Not at hno0
      obtain ⟨w, hw_nn, hw_sum, hz_eq⟩ := hPhull k
      have hgt1 : ∀ idx ∈ P k, 1 < ∑ t : Fin d, p idx t := by
        intro idx hidx
        have hne0 := hno0 idx hidx
        dsimp only [p]
        generalize hcl : (finProdFinEquiv.symm idx).snd = cl at hne0 ⊢
        refine Fin.cases (fun h => absurd rfl h) (fun j₀ _ => ?_) cl hne0
        simp only [pt, Fin.cases_succ]
        rw [Finset.sum_eq_single j₀]
        · simp only [↓reduceIte]; linarith [hε_pos (finProdFinEquiv.symm idx).fst]
        · intro t _ ht; simp [ht]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpos_ex : ∃ idx ∈ P k, 0 < w idx := by
        by_contra hall
        push Not at hall
        have h0 : ∑ idx ∈ P k, w idx = 0 :=
          Finset.sum_eq_zero fun idx hidx => le_antisymm (hall idx hidx) (hw_nn idx hidx)
        exact zero_ne_one (h0.symm.trans hw_sum)
      have hsum_gt : 1 < ∑ t : Fin d, z t := by
        rw [hz_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        calc (1 : K) = ∑ idx ∈ P k, w idx * 1 := by rw [← Finset.sum_mul, hw_sum, one_mul]
          _ < ∑ idx ∈ P k, w idx * ∑ t : Fin d, p idx t := by
              refine Finset.sum_lt_sum (fun idx hidx => mul_le_mul_of_nonneg_left
                (hgt1 idx hidx).le (hw_nn idx hidx)) ?_
              obtain ⟨idx₀, hidx₀, hw₀⟩ := hpos_ex
              exact ⟨idx₀, hidx₀, mul_lt_mul_of_pos_left (hgt1 idx₀ hidx₀) hw₀⟩
          _ = ∑ idx ∈ P k, ∑ t : Fin d, w idx * p idx t :=
              Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      linarith
    · push Not at hsum_le
      have hex_j₀ : ∃ j₀ : Fin d, (1 : K) / ((2 * (d + 1) : ℕ) : K) < z j₀ := by
        by_contra hall
        push Not at hall
        have hle : ∑ t : Fin d, z t ≤ (d : K) * ((1 : K) / ((2 * (d + 1) : ℕ) : K)) := by
          calc ∑ t : Fin d, z t ≤ ∑ _t : Fin d, (1 : K) / ((2 * (d + 1) : ℕ) : K) :=
                Finset.sum_le_sum fun t _ => hall t
            _ = (d : K) * ((1 : K) / ((2 * (d + 1) : ℕ) : K)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hlt1 : (d : K) * ((1 : K) / ((2 * (d + 1) : ℕ) : K)) < 1 := by
          rw [mul_one_div, div_lt_one (Nat.cast_pos.mpr (by omega))]
          have : d < 2 * (d + 1) := by omega
          exact_mod_cast this
        linarith
      obtain ⟨j₀, hj₀⟩ := hex_j₀
      refine hpigeon j₀.succ fun k => ?_
      by_contra hno
      push Not at hno
      obtain ⟨w, hw_nn, hw_sum, hz_eq⟩ := hPhull k
      have hcoord_lt : ∀ idx ∈ P k, p idx j₀ < (1 : K) / ((2 * (d + 1) : ℕ) : K) := by
        intro idx hidx
        have hne := hno idx hidx
        dsimp only [p]
        generalize hcl : (finProdFinEquiv.symm idx).snd = cl at hne ⊢
        refine Fin.cases (fun _ => ?_) (fun j hne' => ?_) cl hne
        · simp only [pt, Fin.cases_zero]
          exact hε_lt _
        · simp only [pt, Fin.cases_succ]
          have hjj₀ : j₀ ≠ j := fun h => hne' (by rw [h])
          rw [ite_eq_right hjj₀]
          exact div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
      have hz_le : z j₀ ≤ (1 : K) / ((2 * (d + 1) : ℕ) : K) := by
        have hz := congrFun hz_eq j₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz
        rw [hz]
        calc ∑ idx ∈ P k, w idx * p idx j₀
            ≤ ∑ idx ∈ P k, w idx * ((1 : K) / ((2 * (d + 1) : ℕ) : K)) :=
              Finset.sum_le_sum fun idx hidx => mul_le_mul_of_nonneg_left
                (hcoord_lt idx hidx).le (hw_nn idx hidx)
          _ = (1 : K) / ((2 * (d + 1) : ℕ) : K) := by rw [← Finset.sum_mul, hw_sum, one_mul]
      linarith

/-- Rado's (1946) Centerpoint Theorem over every linearly ordered field `K` with exact threshold
`(n + d) / (d + 1)`. -/
theorem exists_rado_centerpoint {n : ℕ} (hn : 1 ≤ n) (p : Fin n → Fin d → K) :
    ∃ c : Fin d → K, ∀ (a : Fin d → K) (γ : K), dotProduct a c ≤ γ →
      (n + d) / (d + 1) ≤ (univ.filter fun i : Fin n => dotProduct a (p i) ≤ γ).card := by
  let r := (n + d) / (d + 1)
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    exact Nat.div_pos (by omega) (by omega)
  have hNle : (r - 1) * (d + 1) + 1 ≤ n := by
    have hmul : r * (d + 1) ≤ n + d := Nat.div_mul_le_self (n + d) (d + 1)
    have hsub : (r - 1) * (d + 1) + (d + 1) = r * (d + 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, one_mul]
    omega
  let emb : Fin ((r - 1) * (d + 1) + 1) → Fin n := fun i => ⟨i.val, by have := i.isLt; omega⟩
  have hemb_inj : Function.Injective emb := fun i j h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  obtain ⟨P, c, hPne, hPdisj, hPhull⟩ := tverberg_partition hr1 (p ∘ emb)
  refine ⟨c, fun a γ hac => ?_⟩
  have hex : ∀ k : Fin r, ∃ idx ∈ P k, dotProduct a (p (emb idx)) ≤ γ := by
    intro k
    by_contra hall
    push Not at hall
    obtain ⟨w, hw_nn, hw_sum, hc_eq⟩ := hPhull k
    have hpos_ex : ∃ idx ∈ P k, 0 < w idx := by
      by_contra hle0
      push Not at hle0
      have h0 : ∑ idx ∈ P k, w idx = 0 :=
        Finset.sum_eq_zero fun idx hidx => le_antisymm (hle0 idx hidx) (hw_nn idx hidx)
      exact zero_ne_one (h0.symm.trans hw_sum)
    have hgt : γ < dotProduct a c := by
      rw [hc_eq, dotProduct_sum_right]
      calc γ = ∑ idx ∈ P k, w idx * γ := by rw [← Finset.sum_mul, hw_sum, one_mul]
        _ < ∑ idx ∈ P k, w idx * dotProduct a (p (emb idx)) := by
            refine Finset.sum_lt_sum (fun idx hidx => mul_le_mul_of_nonneg_left
              (hall idx hidx).le (hw_nn idx hidx)) ?_
            obtain ⟨idx₀, hidx₀, hw₀⟩ := hpos_ex
            exact ⟨idx₀, hidx₀, mul_lt_mul_of_pos_left (hall idx₀ hidx₀) hw₀⟩
        _ = ∑ idx ∈ P k, dotProduct a (w idx • (p ∘ emb) idx) :=
            Finset.sum_congr rfl fun idx _ => (dotProduct_smul_right a _ (w idx)).symm
    linarith
  choose f hfP hfdot using hex
  have hfinj : Function.Injective (fun k : Fin r => emb (f k)) := fun k₁ k₂ h => by
    by_contra hne
    have hfeq := hemb_inj h
    exact Finset.disjoint_left.mp (hPdisj k₁ k₂ hne) (hfP k₁) (hfeq ▸ hfP k₂)
  have hsub : univ.image (fun k : Fin r => emb (f k)) ⊆
      univ.filter (fun i : Fin n => dotProduct a (p i) ≤ γ) := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfdot k⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hfinj, Finset.card_fin] at hcard

end OrderedFieldPart

/-! ### Part II: Shephard–Stanley Zonotope Ehrhart, Ehrhart–Macdonald Reciprocity, & Pick -/

/-- Exact greatest common divisor of all `|I| × |I|` minor determinants of `V` on row set `I`. -/
@[expose] def minorGcd {m d : ℕ} (V : Fin m → Fin d → ℤ) (I : Finset (Fin m)) : ℕ :=
  (univ.filter fun C : Finset (Fin d) => C.card = I.card).gcd fun C =>
    if h : C.card = I.card then
      (Matrix.of fun (r c : Fin I.card) =>
        V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin h c)).det.natAbs
    else 0

/-- Shephard–Stanley zonotope Ehrhart polynomial
`L_{Z(V)}(X) = ∑_{I ⊆ Fin m} minorGcd(V_I) X^{|I|}`. -/
@[expose] noncomputable def zonotopeEhrhartPoly {m d : ℕ} (V : Fin m → Fin d → ℤ) : Polynomial ℤ :=
  ∑ I : Finset (Fin m), Polynomial.C (minorGcd V I : ℤ) * Polynomial.X ^ I.card

/-- Computable rank of `V : Fin m → Fin d → ℤ` over `ℚ`, uniquely pinned by
`generatorRank_spec`. -/
@[expose] def generatorRank {m d : ℕ} (V : Fin m → Fin d → ℤ) : ℕ :=
  ((univ : Finset (Finset (Fin m))).filter fun I => minorGcd V I ≠ 0).sup Finset.card

private theorem minorGcd_empty {m d : ℕ} (V : Fin m → Fin d → ℤ) :
    minorGcd V ∅ = 1 := by
  unfold minorGcd
  have hfilt : (univ.filter fun C : Finset (Fin d) =>
      C.card = (∅ : Finset (Fin m)).card) = {∅} := by
    ext C
    simp [Finset.card_eq_zero]
  rw [hfilt, Finset.gcd_singleton]
  simp only [normalize_eq]
  split_ifs with h
  · have hempty : IsEmpty (Fin (∅ : Finset (Fin m)).card) :=
      ⟨fun x => by have hx := x.isLt; simp at hx⟩
    rw [@Matrix.det_isEmpty _ _ _ _ _ hempty]
    rfl
  · exact (h rfl).elim

private theorem linearIndependent_insert_of_not_mem_span {ι α : Type*} [DecidableEq ι]
    (v : ι → α → ℚ) {I : Finset ι} (hli : LinearIndependent ℚ (fun i : I => v i.val))
    {i₀ : ι} (hi₀ : i₀ ∉ I)
    (hnot : v i₀ ∉ Submodule.span ℚ (Set.range fun i : I => v i.val)) :
    LinearIndependent ℚ (fun i : ↥(insert i₀ I) => v i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit : c ⟨i₀, Finset.mem_insert_self i₀ I⟩ • v i₀ +
      ∑ i : I, c ⟨i.val, Finset.mem_insert_of_mem i.property⟩ • v i.val = 0 := by
    rw [← hc]
    have h1 : ∑ i : ↥(insert i₀ I), c i • v i.val =
        ∑ x ∈ insert i₀ I, (if h : x ∈ insert i₀ I then c ⟨x, h⟩ • v x else 0) := by
      rw [← Finset.sum_attach (insert i₀ I)]
      refine Finset.sum_congr rfl fun i _ => by simp [i.property]
    rw [h1, Finset.sum_insert hi₀, dite_eq_left (Finset.mem_insert_self i₀ I)]
    congr 1
    rw [← Finset.sum_attach I]
    refine Finset.sum_congr rfl fun i _ => by simp [Finset.mem_insert_of_mem i.property]
  have hc0 : c ⟨i₀, Finset.mem_insert_self i₀ I⟩ = 0 := by
    by_contra hne0
    apply hnot
    have hr : v i₀ = ∑ i : I,
        (-(c ⟨i₀, Finset.mem_insert_self i₀ I⟩)⁻¹ *
          c ⟨i.val, Finset.mem_insert_of_mem i.property⟩) • v i.val := by
      have h1 := eq_neg_of_add_eq_zero_left hsplit
      have h2 := congrArg ((c ⟨i₀, Finset.mem_insert_self i₀ I⟩)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, neg_mul, neg_smul]
    rw [hr]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hc0, zero_smul, zero_add] at hsplit
  have hI0 := Fintype.linearIndependent_iff.mp hli _ hsplit
  intro i
  by_cases hi : i.val = i₀
  · have : i = ⟨i₀, Finset.mem_insert_self i₀ I⟩ := Subtype.ext hi
    rw [this]; exact hc0
  · exact hI0 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hi⟩

private theorem exists_full_row_minor_ne_zero {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℚ)
    (hli : LinearIndependent ℚ fun r : Fin k => M r) :
    ∃ C : Finset (Fin d), ∃ hC : C.card = k,
      (Matrix.of fun (r c : Fin k) => M r (C.orderEmbOfFin hC c)).det ≠ 0 := by
  let cols : Fin d → (Fin k → ℚ) := fun j r => M r j
  have hcol_span : Submodule.span ℚ (Set.range cols) = ⊤ := by
    by_contra hne
    have hlt : Module.finrank ℚ (Submodule.span ℚ (Set.range cols)) <
        Module.finrank ℚ (Fin k → ℚ) :=
      Submodule.finrank_lt hne
    let S := Submodule.span ℚ (Set.range cols)
    have hdual_lt : Module.finrank ℚ S < k := by rwa [Module.finrank_fin_fun] at hlt
    let L : (Fin k → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
      { toFun := fun c j => ∑ r : Fin k, c r * M r j
        map_add' := fun c₁ c₂ => by
          funext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c => by
          funext j; simp [mul_assoc, Finset.mul_sum] }
    have hL_inj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have h0 : L c = 0 := LinearMap.mem_ker.mp hc
      have hcomb : ∑ r : Fin k, c r • M r = 0 := by
        funext j
        have hj := congrFun h0 j
        simpa [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      have hall := Fintype.linearIndependent_iff.mp hli c hcomb
      exact funext hall
    let b := Module.finBasis ℚ S
    let L' : (Fin k → ℚ) →ₗ[ℚ] (Fin (Module.finrank ℚ S) → ℚ) :=
      { toFun := fun c i => dotProduct c (b i).val
        map_add' := fun c₁ c₂ => by
          funext i; exact add_dotProduct c₁ c₂ (b i).val
        map_smul' := fun a c => by
          funext i; simp [smul_dotProduct] }
    have hL'_inj : Function.Injective L' := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have h0 : L' c = 0 := LinearMap.mem_ker.mp hc
      have hdot_S : ∀ v : S, dotProduct c v.val = 0 := by
        intro v
        have hval : v.val = ∑ i, b.repr v i • (b i).val := by
          conv_lhs => rw [← b.sum_repr v]
          rw [Submodule.coe_sum]
          rfl
        rw [hval, dotProduct_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        have hi : dotProduct c (b i).val = 0 := congrFun h0 i
        rw [hi, mul_zero]
      apply hL_inj
      funext j
      have hmem : cols j ∈ S := Submodule.subset_span ⟨j, rfl⟩
      simpa [L, dotProduct, cols] using hdot_S ⟨cols j, hmem⟩
    have hrank_le : Module.finrank ℚ (Fin k → ℚ) ≤
        Module.finrank ℚ (Fin (Module.finrank ℚ S) → ℚ) :=
      LinearMap.finrank_le_finrank_of_injective hL'_inj
    simp only [Module.finrank_fin_fun] at hrank_le
    omega
  have hmax : ∃ C : Finset (Fin d),
      LinearIndependent ℚ (fun j : C => cols j.val) ∧
      Submodule.span ℚ (cols '' (C : Set (Fin d))) = ⊤ := by
    let P (C : Finset (Fin d)) : Prop := LinearIndependent ℚ (fun j : C => cols j.val)
    let _ : DecidablePred P := Classical.decPred P
    let F : Finset (Finset (Fin d)) := univ.filter P
    have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change LinearIndependent ℚ _
      rw [Fintype.linearIndependent_iff]
      intro g _ i; exact (Finset.notMem_empty i.val i.property).elim⟩⟩
    obtain ⟨C, hCF, hCmax⟩ := Finset.exists_max_image F Finset.card hFne
    have hCli : LinearIndependent ℚ (fun j : C => cols j.val) := (Finset.mem_filter.mp hCF).right
    refine ⟨C, hCli, ?_⟩
    rw [← hcol_span]
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j₀, rfl⟩
    by_cases hj₀ : j₀ ∈ C
    · exact Submodule.subset_span ⟨j₀, hj₀, rfl⟩
    · by_contra hnot_mem
      have hnot_range : cols j₀ ∉ Submodule.span ℚ (Set.range fun j : C => cols j.val) := by
        intro hm
        apply hnot_mem
        have hrange : Set.range (fun j : C => cols j.val) = cols '' (C : Set (Fin d)) := by
          ext x; simp
        rwa [← hrange]
      have hli_ins : LinearIndependent ℚ (fun j : ↥(insert j₀ C) => cols j.val) :=
        linearIndependent_insert_of_not_mem_span cols hCli hj₀ hnot_range
      have hle := hCmax (insert j₀ C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli_ins⟩)
      rw [Finset.card_insert_of_notMem hj₀] at hle
      omega
  obtain ⟨C, hCli, hCspan⟩ := hmax
  have hCcard : C.card = k := by
    have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range fun j : C => cols j.val)) = C.card := by
      rw [finrank_span_eq_card hCli, Fintype.card_coe]
    have hrange : Set.range (fun j : C => cols j.val) = cols '' (C : Set (Fin d)) := by
      ext x; simp
    rw [hrange, hCspan, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  refine ⟨C, hCcard, ?_⟩
  let A : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun r c => M r (C.orderEmbOfFin hCcard c)
  intro hdet0
  have hnot_inj : ¬ Function.Injective A.mulVecLin := fun hinj => by
    have hbij : Function.Bijective A.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective A.mulVecLin hbij
    let B : Matrix (Fin k) (Fin k) ℚ := LinearMap.toMatrix' e.symm.toLinearMap
    have hAB : A * B = 1 := by
      apply Matrix.mulVecLin_injective
      apply LinearMap.ext
      intro v
      simp only [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.comp_apply,
        LinearMap.id_apply, B, LinearMap.mulVecLin_toMatrix']
      exact e.apply_symm_apply v
    have hdet1 : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
    rw [hdet0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  have hker_ne : LinearMap.ker A.mulVecLin ≠ ⊥ := fun hbot =>
    hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hAw : A.mulVec w = 0 := LinearMap.mem_ker.mp hw_ker
  have hli_emb : LinearIndependent ℚ (fun c : Fin k => cols (C.orderEmbOfFin hCcard c)) :=
    hCli.comp (fun c : Fin k => ⟨C.orderEmbOfFin hCcard c, C.orderEmbOfFin_mem hCcard c⟩)
      (fun c₁ c₂ h => (C.orderEmbOfFin hCcard).injective (congrArg Subtype.val h))
  have hcomb : ∑ c : Fin k, w c • cols (C.orderEmbOfFin hCcard c) = 0 := by
    funext r
    have hr := congrFun hAw r
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply] at hr
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Pi.zero_apply]
    have hcomm : ∑ c : Fin k, w c * M r (C.orderEmbOfFin hCcard c) =
        ∑ c : Fin k, M r (C.orderEmbOfFin hCcard c) * w c :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, hr]
  exact hw_ne (funext (Fintype.linearIndependent_iff.mp hli_emb w hcomb))

private theorem minorGcd_ne_zero_iff_linearIndependent {m d : ℕ} (V : Fin m → Fin d → ℤ)
    (I : Finset (Fin m)) :
    minorGcd V I ≠ 0 ↔
      LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) := by
  constructor
  · intro hne
    unfold minorGcd at hne
    have hex : ∃ C ∈ univ.filter (fun C : Finset (Fin d) => C.card = I.card),
        (if h : C.card = I.card then
          (Matrix.of fun (r c : Fin I.card) =>
            V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin h c)).det.natAbs
         else 0) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.gcd_eq_zero_iff.mpr hall)
    obtain ⟨C, hCmem, hCne⟩ := hex
    have hCcard : C.card = I.card := (Finset.mem_filter.mp hCmem).right
    rw [dite_eq_left hCcard] at hCne
    let A : Matrix (Fin I.card) (Fin I.card) ℤ :=
      Matrix.of fun r c => V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)
    have hdet_int : A.det ≠ 0 := Int.natAbs_ne_zero.mp hCne
    let AQ : Matrix (Fin I.card) (Fin I.card) ℚ := A.map (Int.castRingHom ℚ)
    have hdet_Q : AQ.det ≠ 0 := by
      have hdet_eq : AQ.det = (A.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) A).symm
      rw [hdet_eq]
      exact Int.cast_ne_zero.mpr hdet_int
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let g' : Fin I.card → ℚ := fun r => g ⟨I.orderEmbOfFin rfl r, I.orderEmbOfFin_mem rfl r⟩
    have hvec : AQ.transpose.mulVec g' = 0 := by
      funext c
      have hc := congrFun hg (C.orderEmbOfFin hCcard c)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, AQ, A, Matrix.map_apply,
        Matrix.of_apply, eq_intCast, Pi.zero_apply]
      have hbij : ∑ r : Fin I.card, (V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c) : ℚ) *
          g' r = ∑ i : I, g i * (V i.val (C.orderEmbOfFin hCcard c) : ℚ) := by
        refine Fintype.sum_equiv
          (Equiv.ofBijective
            (fun r : Fin I.card => (⟨I.orderEmbOfFin rfl r, I.orderEmbOfFin_mem rfl r⟩ : I))
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun r₁ r₂ h => (I.orderEmbOfFin rfl).injective (congrArg Subtype.val h),
               by simp⟩)) _ _ fun r => by
          dsimp only [g']
          exact mul_comm _ _
      rw [hbij, hc]
    have hg'_zero : g' = 0 := by
      have hdet_tr : AQ.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
      have hinv := Matrix.nonsing_inv_mul AQ.transpose (isUnit_iff_ne_zero.mpr hdet_tr)
      have h1 := congrArg (AQ.transpose⁻¹.mulVec) hvec
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    intro i
    have hmem : i.val ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact i.property
    obtain ⟨r, hr⟩ := hmem
    have hi_eq : i = ⟨I.orderEmbOfFin rfl r, I.orderEmbOfFin_mem rfl r⟩ := Subtype.ext hr.symm
    rw [hi_eq]
    exact congrFun hg'_zero r
  · intro hli
    let M : Matrix (Fin I.card) (Fin d) ℚ :=
      Matrix.of fun r j => (V (I.orderEmbOfFin rfl r) j : ℚ)
    have hMli : LinearIndependent ℚ fun r : Fin I.card => M r :=
      hli.comp (fun r : Fin I.card => ⟨I.orderEmbOfFin rfl r, I.orderEmbOfFin_mem rfl r⟩)
        (fun r₁ r₂ h => (I.orderEmbOfFin rfl).injective (congrArg Subtype.val h))
    obtain ⟨C, hCcard, hCdet⟩ := exists_full_row_minor_ne_zero M hMli
    have hdet_int : (Matrix.of fun (r c : Fin I.card) =>
        V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)).det ≠ 0 := by
      intro h0
      apply hCdet
      have hmap : (Matrix.of fun (r c : Fin I.card) => M r (C.orderEmbOfFin hCcard c)) =
          (Matrix.of fun (r c : Fin I.card) =>
            V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)).map (Int.castRingHom ℚ) := by
        ext r c; simp [M]
      rw [hmap]
      have hdet_eq :
          ((Matrix.of fun (r c : Fin I.card) =>
            V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)).map
              (Int.castRingHom ℚ)).det =
          ((Matrix.of fun (r c : Fin I.card) =>
            V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)).det : ℚ) :=
        (RingHom.map_det (Int.castRingHom ℚ) _).symm
      rw [hdet_eq, h0, Int.cast_zero]
    intro hg0
    have hzero := Finset.gcd_eq_zero_iff.mp hg0 C
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCcard⟩)
    rw [dite_eq_left hCcard] at hzero
    exact hdet_int (Int.natAbs_eq_zero.mp hzero)

/-- Exact characterization of `generatorRank V` as the maximum size of a `ℚ`-linearly independent
row subset of `V`. -/
theorem generatorRank_spec {m d : ℕ} (V : Fin m → Fin d → ℤ) :
    generatorRank V ≤ d ∧
      (∀ I : Finset (Fin m),
        LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) →
        I.card ≤ generatorRank V) ∧
      ∃ I : Finset (Fin m),
        LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) ∧
        I.card = generatorRank V := by
  let F : Finset (Finset (Fin m)) := univ.filter fun I => minorGcd V I ≠ 0
  have hFne : F.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [minorGcd_empty]; exact one_ne_zero⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sup_le fun I hI => ?_
    have hli := (minorGcd_ne_zero_iff_linearIndependent V I).mp (Finset.mem_filter.mp hI).right
    have hcard := hli.fintype_card_le_finrank
    rwa [Fintype.card_coe, Module.finrank_fin_fun] at hcard
  · intro I hli
    have hmem : I ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (minorGcd_ne_zero_iff_linearIndependent V I).mpr hli⟩
    exact Finset.le_sup (f := Finset.card) hmem
  · obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image F Finset.card hFne
    refine ⟨I, (minorGcd_ne_zero_iff_linearIndependent V I).mp (Finset.mem_filter.mp hIF).right, ?_⟩
    exact le_antisymm (Finset.le_sup (f := Finset.card) hIF) (Finset.sup_le hImax)

/-- Membership in the closed `t`-dilated zonotope `t · Z(V) ⊂ ℚ^d`. -/
@[expose] def InZonotope {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) : Prop :=
  ∃ lam : Fin m → ℚ, (∀ i : Fin m, 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
    ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ)

/-- Membership in the strict relative interior `(t · Z(V))° ⊂ ℚ^d`. -/
@[expose] def InZonotopeRelInt {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) : Prop :=
  ∃ lam : Fin m → ℚ, (∀ i : Fin m, 0 < lam i ∧ lam i < (t : ℚ)) ∧
    ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ)

/-! #### Computable Rational Fourier–Motzkin Decision & Fiber Projection Engine -/

private structure FMConstraint (n : ℕ) where
  coeff : Fin n → ℚ
  rhs : ℚ
  strict : Bool

private def FMConstraint.holds {n : ℕ} (c : FMConstraint n) (x : Fin n → ℚ) : Prop :=
  let lhs := ∑ i : Fin n, c.coeff i * x i
  if c.strict then lhs < c.rhs else lhs ≤ c.rhs

private def fmSat {n : ℕ} (cs : List (FMConstraint n)) (x : Fin n → ℚ) : Prop :=
  ∀ c ∈ cs, c.holds x

private def fmElimLast {n : ℕ} (cs : List (FMConstraint (n + 1))) : List (FMConstraint n) :=
  let zeros := cs.filterMap fun c =>
    if c.coeff (Fin.last n) = 0 then
      some ⟨fun i => c.coeff i.castSucc, c.rhs, c.strict⟩
    else none
  let pos := cs.filter fun c => decide (0 < c.coeff (Fin.last n))
  let neg := cs.filter fun c => decide (c.coeff (Fin.last n) < 0)
  let pairs := neg.flatMap fun l =>
    pos.map fun u =>
      let a := -l.coeff (Fin.last n)
      let b := u.coeff (Fin.last n)
      ⟨fun i => a * u.coeff i.castSucc + b * l.coeff i.castSucc,
        a * u.rhs + b * l.rhs, l.strict || u.strict⟩
  zeros ++ pairs

private def fmFeasible : ∀ {n : ℕ}, List (FMConstraint n) → Bool
  | 0, cs => cs.all fun c => if c.strict then decide (0 < c.rhs) else decide (0 ≤ c.rhs)
  | _ + 1, cs => fmFeasible (fmElimLast cs)

private theorem fmSat_elimLast_iff {n : ℕ} (cs : List (FMConstraint (n + 1)))
    (x' : Fin n → ℚ) :
    (∃ y : ℚ, fmSat cs (Fin.snoc x' y)) ↔ fmSat (fmElimLast cs) x' := by
  constructor
  · rintro ⟨y, hy⟩ c hc
    simp only [fmElimLast, List.mem_append, List.mem_filterMap, List.mem_flatMap, List.mem_map,
      List.mem_filter, decide_eq_true_eq] at hc
    rcases hc with ⟨c₀, hc₀, hmatch⟩ | ⟨l, ⟨hl_mem, hl_neg⟩, u, ⟨hu_mem, hu_pos⟩, rfl⟩
    · split_ifs at hmatch with h0
      cases hmatch
      have hholds := hy c₀ hc₀
      simp only [FMConstraint.holds, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        h0, zero_mul, add_zero] at hholds ⊢
      exact hholds
    · have hl := hy l hl_mem
      have hu := hy u hu_mem
      simp only [FMConstraint.holds, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        at hl hu ⊢
      set a := -l.coeff (Fin.last n)
      set b := u.coeff (Fin.last n)
      have ha : 0 < a := neg_pos.mpr hl_neg
      have hcomb : ∑ i : Fin n, (a * u.coeff i.castSucc + b * l.coeff i.castSucc) * x' i =
          a * (∑ i : Fin n, u.coeff i.castSucc * x' i + b * y) +
            b * (∑ i : Fin n, l.coeff i.castSucc * x' i + l.coeff (Fin.last n) * y) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
        have h1 : ∑ i : Fin n, a * u.coeff i.castSucc * x' i =
            ∑ i : Fin n, a * (u.coeff i.castSucc * x' i) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have h2 : ∑ i : Fin n, b * l.coeff i.castSucc * x' i =
            ∑ i : Fin n, b * (l.coeff i.castSucc * x' i) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2]
        have hcancel : a * (b * y) + b * (l.coeff (Fin.last n) * y) = 0 := by
          dsimp only [a]; ring
        linarith
      rw [hcomb]
      cases hls : l.strict <;> cases hus : u.strict <;>
        simp only [hls, hus, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at hl hu ⊢
      · linarith [mul_le_mul_of_nonneg_left hu ha.le, mul_le_mul_of_nonneg_left hl hu_pos.le]
      · linarith [mul_lt_mul_of_pos_left hu ha, mul_le_mul_of_nonneg_left hl hu_pos.le]
      · linarith [mul_le_mul_of_nonneg_left hu ha.le, mul_lt_mul_of_pos_left hl hu_pos]
      · linarith [mul_lt_mul_of_pos_left hu ha, mul_lt_mul_of_pos_left hl hu_pos]
  · intro helim
    let pos := cs.filter fun c => decide (0 < c.coeff (Fin.last n))
    let neg := cs.filter fun c => decide (c.coeff (Fin.last n) < 0)
    let loVal (l : FMConstraint (n + 1)) : ℚ :=
      ((∑ i : Fin n, l.coeff i.castSucc * x' i) - l.rhs) / (-l.coeff (Fin.last n))
    let hiVal (u : FMConstraint (n + 1)) : ℚ :=
      (u.rhs - ∑ i : Fin n, u.coeff i.castSucc * x' i) / u.coeff (Fin.last n)
    have hpair_ineq : ∀ l ∈ neg, ∀ u ∈ pos,
        (if l.strict || u.strict then loVal l < hiVal u else loVal l ≤ hiVal u) := by
      intro l hl u hu
      have hl' := List.mem_filter.mp hl
      have hu' := List.mem_filter.mp hu
      have hl_neg : l.coeff (Fin.last n) < 0 := of_decide_eq_true hl'.right
      have hu_pos : 0 < u.coeff (Fin.last n) := of_decide_eq_true hu'.right
      have ha : 0 < -l.coeff (Fin.last n) := neg_pos.mpr hl_neg
      have hmem : (⟨fun i => (-l.coeff (Fin.last n)) * u.coeff i.castSucc +
            u.coeff (Fin.last n) * l.coeff i.castSucc,
          (-l.coeff (Fin.last n)) * u.rhs + u.coeff (Fin.last n) * l.rhs,
          l.strict || u.strict⟩ : FMConstraint n) ∈ fmElimLast cs := by
        simp only [fmElimLast, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        right
        exact ⟨l, ⟨hl'.left, hl_neg⟩, u, ⟨hu'.left, hu_pos⟩, rfl⟩
      have hcond := helim _ hmem
      simp only [FMConstraint.holds] at hcond
      have hsum_eq : ∑ i : Fin n, ((-l.coeff (Fin.last n)) * u.coeff i.castSucc +
            u.coeff (Fin.last n) * l.coeff i.castSucc) * x' i =
          (-l.coeff (Fin.last n)) * (∑ i : Fin n, u.coeff i.castSucc * x' i) +
            u.coeff (Fin.last n) * (∑ i : Fin n, l.coeff i.castSucc * x' i) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsum_eq] at hcond
      dsimp only [loVal, hiVal]
      cases hst : l.strict || u.strict <;>
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
      · rw [div_le_div_iff₀ ha hu_pos]; linarith
      · rw [div_lt_div_iff₀ ha hu_pos]; linarith
    have hex_y : ∃ y : ℚ,
        (∀ l ∈ neg, if l.strict then loVal l < y else loVal l ≤ y) ∧
        (∀ u ∈ pos, if u.strict then y < hiVal u else y ≤ hiVal u) := by
      let _ : DecidableEq (FMConstraint (n + 1)) := Classical.decEq _
      let Lset : Finset (FMConstraint (n + 1)) := neg.toFinset
      let Uset : Finset (FMConstraint (n + 1)) := pos.toFinset
      by_cases hL : Lset.Nonempty
      · obtain ⟨l₀, hl₀L, hl₀_max⟩ := Finset.exists_max_image Lset loVal hL
        have hl₀_neg : l₀ ∈ neg := List.mem_toFinset.mp hl₀L
        by_cases hU : Uset.Nonempty
        · obtain ⟨u₀, hu₀U, hu₀_min⟩ := Finset.exists_min_image Uset hiVal hU
          have hu₀_pos : u₀ ∈ pos := List.mem_toFinset.mp hu₀U
          by_cases hlt : loVal l₀ < hiVal u₀
          · refine ⟨(loVal l₀ + hiVal u₀) / 2, fun l hl => ?_, fun u hu => ?_⟩
            · have hle := hl₀_max l (List.mem_toFinset.mpr hl)
              cases l.strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
            · have hle := hu₀_min u (List.mem_toFinset.mpr hu)
              cases u.strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
          · have hle0 : loVal l₀ ≤ hiVal u₀ := by
              have hp := hpair_ineq l₀ hl₀_neg u₀ hu₀_pos
              cases hst : l₀.strict || u₀.strict <;>
                simp only [hst, Bool.false_eq_true, ↓reduceIte] at hp <;> linarith
            have heq : loVal l₀ = hiVal u₀ := le_antisymm hle0 (not_lt.mp hlt)
            refine ⟨loVal l₀, fun l hl => ?_, fun u hu => ?_⟩
            · have hle := hl₀_max l (List.mem_toFinset.mpr hl)
              cases hls : l.strict
              · simpa using hle
              · simp only [↓reduceIte]
                have hp := hpair_ineq l hl u₀ hu₀_pos
                simp only [hls, Bool.true_or, ↓reduceIte] at hp
                linarith
            · have hle := hu₀_min u (List.mem_toFinset.mpr hu)
              cases hus : u.strict
              · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
              · simp only [↓reduceIte]
                have hp := hpair_ineq l₀ hl₀_neg u hu
                simp only [hus, Bool.or_true, ↓reduceIte] at hp
                exact hp
        · rw [Finset.not_nonempty_iff_eq_empty] at hU
          refine ⟨loVal l₀ + 1, fun l hl => ?_, fun u hu => ?_⟩
          · have hle := hl₀_max l (List.mem_toFinset.mpr hl)
            cases l.strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
          · have : u ∈ Uset := List.mem_toFinset.mpr hu
            rw [hU] at this; exact (Finset.notMem_empty _ this).elim
      · rw [Finset.not_nonempty_iff_eq_empty] at hL
        by_cases hU : Uset.Nonempty
        · obtain ⟨u₀, hu₀U, hu₀_min⟩ := Finset.exists_min_image Uset hiVal hU
          refine ⟨hiVal u₀ - 1, fun l hl => ?_, fun u hu => ?_⟩
          · have : l ∈ Lset := List.mem_toFinset.mpr hl
            rw [hL] at this; exact (Finset.notMem_empty _ this).elim
          · have hle := hu₀_min u (List.mem_toFinset.mpr hu)
            cases u.strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hU
          refine ⟨0, fun l hl => ?_, fun u hu => ?_⟩
          · have : l ∈ Lset := List.mem_toFinset.mpr hl
            rw [hL] at this; exact (Finset.notMem_empty _ this).elim
          · have : u ∈ Uset := List.mem_toFinset.mpr hu
            rw [hU] at this; exact (Finset.notMem_empty _ this).elim
    obtain ⟨y, hy_lo, hy_hi⟩ := hex_y
    refine ⟨y, fun c hc => ?_⟩
    simp only [FMConstraint.holds, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rcases lt_trichotomy (c.coeff (Fin.last n)) 0 with hneg | hzero | hpos
    · have hc_neg : c ∈ neg := List.mem_filter.mpr ⟨hc, decide_eq_true hneg⟩
      have hlo := hy_lo c hc_neg
      have ha : 0 < -c.coeff (Fin.last n) := neg_pos.mpr hneg
      dsimp only [loVal] at hlo
      cases hcs : c.strict <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hlo ⊢
      · have h1 := (div_le_iff₀ ha).mp hlo; linarith
      · have h1 := (div_lt_iff₀ ha).mp hlo; linarith
    · have hmem : (⟨fun i => c.coeff i.castSucc, c.rhs, c.strict⟩ : FMConstraint n) ∈
          fmElimLast cs := by
        simp only [fmElimLast, List.mem_append, List.mem_filterMap]
        left
        exact ⟨c, hc, by simp [hzero]⟩
      have hcond := helim _ hmem
      simp only [FMConstraint.holds] at hcond
      simpa [hzero] using hcond
    · have hc_pos : c ∈ pos := List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩
      have hhi := hy_hi c hc_pos
      dsimp only [hiVal] at hhi
      cases hcs : c.strict <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hhi ⊢
      · have h1 := (le_div_iff₀ hpos).mp hhi; linarith
      · have h1 := (lt_div_iff₀ hpos).mp hhi; linarith

private theorem fmFeasible_iff : ∀ {n : ℕ} (cs : List (FMConstraint n)),
    fmFeasible cs = true ↔ ∃ x : Fin n → ℚ, fmSat cs x
  | 0, cs => by
    simp only [fmFeasible, List.all_eq_true]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun c hc => ?_⟩
      have h1 := h c hc
      simp only [FMConstraint.holds, Finset.univ_eq_empty, Finset.sum_empty]
      cases hcs : c.strict <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at h1 ⊢ <;> exact h1
    · rintro ⟨x, hx⟩ c hc
      have h1 := hx c hc
      simp only [FMConstraint.holds, Finset.univ_eq_empty, Finset.sum_empty] at h1
      cases hcs : c.strict <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at h1 ⊢ <;> exact h1
  | n + 1, cs => by
    rw [fmFeasible, fmFeasible_iff]
    constructor
    · rintro ⟨x', hx'⟩
      obtain ⟨y, hy⟩ := (fmSat_elimLast_iff cs x').mpr hx'
      exact ⟨Fin.snoc x' y, hy⟩
    · rintro ⟨x, hx⟩
      refine ⟨fun i => x i.castSucc, (fmSat_elimLast_iff cs _).mp ⟨x (Fin.last n), ?_⟩⟩
      have hsnoc : Fin.snoc (fun i : Fin n => x i.castSucc) (x (Fin.last n)) = x := by
        ext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      rwa [hsnoc]

private def zonotopeConstraints {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ)
    (strict : Bool) : List (FMConstraint m) :=
  let loBounds := (List.finRange m).map fun i =>
    ⟨fun k => if k = i then -1 else 0, 0, strict⟩
  let hiBounds := (List.finRange m).map fun i =>
    ⟨fun k => if k = i then 1 else 0, (t : ℚ), strict⟩
  let eqPos := (List.finRange d).map fun j =>
    ⟨fun i => (V i j : ℚ), (z j : ℚ), false⟩
  let eqNeg := (List.finRange d).map fun j =>
    ⟨fun i => -(V i j : ℚ), -(z j : ℚ), false⟩
  loBounds ++ hiBounds ++ eqPos ++ eqNeg

private theorem fmSat_zonotopeConstraints {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) (strict : Bool) (lam : Fin m → ℚ) :
    fmSat (zonotopeConstraints V t z strict) lam ↔
      (∀ i : Fin m, if strict then 0 < lam i ∧ lam i < (t : ℚ)
        else 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ) := by
  simp only [fmSat, zonotopeConstraints, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have h1 := h _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
      have h2 := h _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
      cases strict
      · simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte, ite_mul, neg_one_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ] at h1 h2 ⊢
        exact ⟨by linarith, h2⟩
      · simp only [FMConstraint.holds, ↓reduceIte, ite_mul, neg_one_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ] at h1 h2 ⊢
        exact ⟨by linarith, h2⟩
    · have hp := h _ (Or.inl (Or.inr ⟨j, rfl⟩))
      have hn := h _ (Or.inr ⟨j, rfl⟩)
      simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte, neg_mul,
        Finset.sum_neg_distrib] at hp hn
      have hcomm : ∑ i : Fin m, lam i * (V i j : ℚ) = ∑ i : Fin m, (V i j : ℚ) * lam i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
      linarith
  · rintro ⟨hlam, heq⟩ c hc
    rcases hc with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · have hi := hlam i
      cases strict <;>
        simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte, ite_mul, neg_one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ] at hi ⊢ <;> linarith [hi.left]
    · have hi := hlam i
      cases strict <;>
        simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ] at hi ⊢ <;> exact hi.right
    · simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte]
      have hcomm : ∑ i : Fin m, (V i j : ℚ) * lam i = ∑ i : Fin m, lam i * (V i j : ℚ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, ← heq j]
    · simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte, neg_mul,
        Finset.sum_neg_distrib]
      have hcomm : ∑ i : Fin m, (V i j : ℚ) * lam i = ∑ i : Fin m, lam i * (V i j : ℚ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, ← heq j]

private def fmToTuple {n : ℕ} (c : FMConstraint n) : (Fin n → ℚ) × ℚ × Bool :=
  (c.coeff, c.rhs, c.strict)

private def fmFeasibleTuple : ∀ n : ℕ, List ((Fin n → ℚ) × ℚ × Bool) → Bool :=
  Nat.rec
    (motive := fun k => List ((Fin k → ℚ) × ℚ × Bool) → Bool)
    (fun ts => ts.all fun (_, rhs, strict) =>
      if strict then decide (0 < rhs) else decide (0 ≤ rhs))
    (fun k ih ts =>
      let zeros := ts.filterMap fun (coeff, rhs, strict) =>
        if coeff (Fin.last k) = 0 then
          some (fun i : Fin k => coeff i.castSucc, rhs, strict)
        else none
      let pos := ts.filter fun (coeff, _, _) => decide (0 < coeff (Fin.last k))
      let neg := ts.filter fun (coeff, _, _) => decide (coeff (Fin.last k) < 0)
      let pairs := neg.flatMap fun (lCoeff, lRhs, lStrict) =>
        pos.map fun (uCoeff, uRhs, uStrict) =>
          let a := -lCoeff (Fin.last k)
          let b := uCoeff (Fin.last k)
          (fun i : Fin k => a * uCoeff i.castSucc + b * lCoeff i.castSucc,
            a * uRhs + b * lRhs, lStrict || uStrict)
      ih (zeros ++ pairs))

private theorem fmElimTuple_map {n : ℕ} (cs : List (FMConstraint (n + 1))) :
    (let ts := cs.map fmToTuple
     let zeros := ts.filterMap fun (coeff, rhs, strict) =>
       if coeff (Fin.last n) = 0 then
         some (fun i : Fin n => coeff i.castSucc, rhs, strict)
       else none
     let pos := ts.filter fun (coeff, _, _) => decide (0 < coeff (Fin.last n))
     let neg := ts.filter fun (coeff, _, _) => decide (coeff (Fin.last n) < 0)
     let pairs := neg.flatMap fun (lCoeff, lRhs, lStrict) =>
       pos.map fun (uCoeff, uRhs, uStrict) =>
         let a := -lCoeff (Fin.last n)
         let b := uCoeff (Fin.last n)
         (fun i : Fin n => a * uCoeff i.castSucc + b * lCoeff i.castSucc,
           a * uRhs + b * lRhs, lStrict || uStrict)
     zeros ++ pairs) = (fmElimLast cs).map fmToTuple := by
  dsimp only [fmElimLast]
  rw [List.map_append]
  congr 1
  · rw [List.filterMap_map, List.map_filterMap]
    congr 1
    funext c
    by_cases h0 : c.coeff (Fin.last n) = 0 <;> simp [h0, fmToTuple]
  · rw [List.filter_map, List.filter_map, List.flatMap_map, List.map_flatMap]
    congr 1
    funext l
    rw [List.map_map, List.map_map]
    rfl

private theorem fmFeasibleTuple_map : ∀ {n : ℕ} (cs : List (FMConstraint n)),
    fmFeasibleTuple n (cs.map fmToTuple) = fmFeasible cs
  | 0, cs => by
    change (cs.map fmToTuple).all _ = _
    rw [List.all_map]
    rfl
  | n + 1, cs => by
    change fmFeasibleTuple n _ = fmFeasible (fmElimLast cs)
    rw [fmElimTuple_map cs]
    exact fmFeasibleTuple_map (fmElimLast cs)

/-- Computable Fourier–Motzkin feasibility test for membership in the closed (`strict = false`)
or relative-interior (`strict = true`) `t`-dilated zonotope. -/
@[expose] def zonotopeFMFeasible {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) (strict : Bool) : Bool :=
  let elim : ∀ n : ℕ, List ((Fin n → ℚ) × ℚ × Bool) → Bool :=
    Nat.rec
      (motive := fun k => List ((Fin k → ℚ) × ℚ × Bool) → Bool)
      (fun ts => ts.all fun (_, rhs, strict) =>
        if strict then decide (0 < rhs) else decide (0 ≤ rhs))
      (fun k ih ts =>
        let zeros := ts.filterMap fun (coeff, rhs, strict) =>
          if coeff (Fin.last k) = 0 then
            some (fun i : Fin k => coeff i.castSucc, rhs, strict)
          else none
        let pos := ts.filter fun (coeff, _, _) => decide (0 < coeff (Fin.last k))
        let neg := ts.filter fun (coeff, _, _) => decide (coeff (Fin.last k) < 0)
        let pairs := neg.flatMap fun (lCoeff, lRhs, lStrict) =>
          pos.map fun (uCoeff, uRhs, uStrict) =>
            let a := -lCoeff (Fin.last k)
            let b := uCoeff (Fin.last k)
            (fun i : Fin k => a * uCoeff i.castSucc + b * lCoeff i.castSucc,
              a * uRhs + b * lRhs, lStrict || uStrict)
        ih (zeros ++ pairs))
  let loBounds : List ((Fin m → ℚ) × ℚ × Bool) := (List.finRange m).map fun i =>
    (fun k : Fin m => if k = i then (-1 : ℚ) else 0, (0 : ℚ), strict)
  let hiBounds : List ((Fin m → ℚ) × ℚ × Bool) := (List.finRange m).map fun i =>
    (fun k : Fin m => if k = i then (1 : ℚ) else 0, (t : ℚ), strict)
  let eqPos : List ((Fin m → ℚ) × ℚ × Bool) := (List.finRange d).map fun j =>
    (fun i : Fin m => (V i j : ℚ), (z j : ℚ), false)
  let eqNeg : List ((Fin m → ℚ) × ℚ × Bool) := (List.finRange d).map fun j =>
    (fun i : Fin m => -(V i j : ℚ), -(z j : ℚ), false)
  elim m (loBounds ++ hiBounds ++ eqPos ++ eqNeg)

/-- Soundness and completeness of `zonotopeFMFeasible`: it returns `true` iff `z` lies in the
closed (`strict = false`) or relative-interior (`strict = true`) `t`-dilated zonotope. -/
theorem zonotopeFMFeasible_eq_true_iff {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) (strict : Bool) :
    zonotopeFMFeasible V t z strict = true ↔
      if strict then InZonotopeRelInt V t z else InZonotope V t z := by
  have hts : zonotopeFMFeasible V t z strict =
      fmFeasibleTuple m ((zonotopeConstraints V t z strict).map fmToTuple) := by
    change fmFeasibleTuple m _ = _
    congr 1
    simp [zonotopeConstraints, fmToTuple, List.map_map, Function.comp_def]
  rw [hts, fmFeasibleTuple_map, fmFeasible_iff]
  cases strict with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, InZonotope]
    exact exists_congr fun lam => by
      simpa only [Bool.false_eq_true, ↓reduceIte] using fmSat_zonotopeConstraints V t z false lam
  | true =>
    simp only [↓reduceIte, InZonotopeRelInt]
    exact exists_congr fun lam => by
      simpa only [↓reduceIte] using fmSat_zonotopeConstraints V t z true lam

/-- Computable Fourier–Motzkin decidability of `InZonotope V t z`. -/
instance instDecidableInZonotope {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) : Decidable (InZonotope V t z) :=
  decidable_of_iff (zonotopeFMFeasible V t z false = true) (by
    simpa using zonotopeFMFeasible_eq_true_iff V t z false)

/-- Computable Fourier–Motzkin decidability of `InZonotopeRelInt V t z`. -/
instance instDecidableInZonotopeRelInt {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) : Decidable (InZonotopeRelInt V t z) :=
  decidable_of_iff (zonotopeFMFeasible V t z true = true) (by
    simpa using zonotopeFMFeasible_eq_true_iff V t z true)

/-- Computable finite set of integer lattice points in the closed `t`-dilated zonotope. -/
@[expose] def zonotopeLatticePts {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) :
    Finset (Fin d → ℤ) :=
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j : Fin d =>
      let B : ℤ := (t : ℤ) * ∑ i : Fin m, |V i j|
      Finset.Icc (-B) B
  box.filter fun z => decide (InZonotope V t z)

/-- Computable finite set of integer lattice points in the relative interior `(t · Z(V))°`. -/
@[expose] def zonotopeRelIntLatticePts {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) :
    Finset (Fin d → ℤ) :=
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j : Fin d =>
      let B : ℤ := (t : ℤ) * ∑ i : Fin m, |V i j|
      Finset.Icc (-B) B
  box.filter fun z => decide (InZonotopeRelInt V t z)

private theorem abs_le_zonotope_box {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ)
    (hz : InZonotope V t z) (j : Fin d) :
    -(t : ℤ) * ∑ i : Fin m, |V i j| ≤ z j ∧ z j ≤ (t : ℤ) * ∑ i : Fin m, |V i j| := by
  obtain ⟨lam, hlam, heq⟩ := hz
  have hQ : |(z j : ℚ)| ≤ ((t : ℤ) * ∑ i : Fin m, |V i j| : ℚ) := by
    rw [heq j]
    calc |∑ i : Fin m, lam i * (V i j : ℚ)|
        ≤ ∑ i : Fin m, |lam i * (V i j : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, lam i * |(V i j : ℚ)| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hlam i).left]
      _ ≤ ∑ i : Fin m, (t : ℚ) * |(V i j : ℚ)| :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlam i).right (abs_nonneg _)
      _ = ((t : ℤ) * ∑ i : Fin m, |V i j| : ℚ) := by
          rw [← Finset.mul_sum]
          push_cast
          rfl
  have hZ : |z j| ≤ (t : ℤ) * ∑ i : Fin m, |V i j| := by
    have h1 : ((|z j| : ℤ) : ℚ) ≤ (((t : ℤ) * ∑ i : Fin m, |V i j| : ℤ) : ℚ) := by
      simpa using hQ
    exact_mod_cast h1
  have hpair := abs_le.mp hZ
  exact ⟨by linarith [hpair.left], hpair.right⟩

/-- Exact membership characterization for `zonotopeLatticePts` and `zonotopeRelIntLatticePts`. -/
theorem mem_zonotopeLatticePts_iff {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) :
    (z ∈ zonotopeLatticePts V t ↔ InZonotope V t z) ∧
    (z ∈ zonotopeRelIntLatticePts V t ↔ InZonotopeRelInt V t z) := by
  constructor
  · simp only [zonotopeLatticePts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      decide_eq_true_eq]
    refine ⟨fun h => h.right, fun hz => ⟨fun j => ?_, hz⟩⟩
    have hb := abs_le_zonotope_box V t z hz j
    exact ⟨by linarith [hb.left], hb.right⟩
  · simp only [zonotopeRelIntLatticePts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      decide_eq_true_eq]
    refine ⟨fun h => h.right, fun hz => ⟨fun j => ?_, hz⟩⟩
    have hz_cl : InZonotope V t z := by
      obtain ⟨lam, hlam, heq⟩ := hz
      exact ⟨lam, fun i => ⟨(hlam i).left.le, (hlam i).right.le⟩, heq⟩
    have hb := abs_le_zonotope_box V t z hz_cl j
    exact ⟨by linarith [hb.left], hb.right⟩

/-! #### Fiber Intervals, Unimodular Reduction, & Laplace Deletion–Contraction -/

private def fmElimMany {k : ℕ} : ∀ {n : ℕ}, List (FMConstraint (k + n)) → List (FMConstraint k)
  | 0, cs => cs
  | _ + 1, cs => fmElimMany (fmElimLast cs)

private theorem fmElimLast_all_nonstrict {n : ℕ} (cs : List (FMConstraint (n + 1)))
    (hns : ∀ c ∈ cs, c.strict = false) :
    ∀ c ∈ fmElimLast cs, c.strict = false := by
  intro c hc
  simp only [fmElimLast, List.mem_append, List.mem_filterMap, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hc
  rcases hc with ⟨c₀, hc₀, hmatch⟩ | ⟨l, ⟨hl_mem, _⟩, u, ⟨hu_mem, _⟩, rfl⟩
  · split_ifs at hmatch with h0
    cases hmatch
    exact hns c₀ hc₀
  · simp [hns l hl_mem, hns u hu_mem]

private theorem fmElimMany_all_nonstrict {k : ℕ} :
    ∀ {n : ℕ} (cs : List (FMConstraint (k + n))),
      (∀ c ∈ cs, c.strict = false) → ∀ c ∈ fmElimMany cs, c.strict = false
  | 0, _, hns => hns
  | _ + 1, cs, hns => fmElimMany_all_nonstrict (fmElimLast cs) (fmElimLast_all_nonstrict cs hns)

private def fmAppend {k : ℕ} : ∀ {n : ℕ}, (Fin k → ℚ) → (Fin n → ℚ) → Fin (k + n) → ℚ
  | 0, x, _ => x
  | _ + 1, x, w => Fin.snoc (fmAppend x fun i => w i.castSucc) (w (Fin.last _))

private theorem fmAppend_castAdd {k : ℕ} :
    ∀ {n : ℕ} (x : Fin k → ℚ) (w : Fin n → ℚ) (j : Fin k),
      fmAppend x w (Fin.castAdd n j) = x j
  | 0, _, _, _ => rfl
  | n + 1, x, w, j => by
    have hidx : Fin.castAdd (n + 1) j = (Fin.castAdd n j).castSucc := by
      apply Fin.ext; rfl
    rw [hidx, fmAppend, Fin.snoc_castSucc]
    exact fmAppend_castAdd x (fun i => w i.castSucc) j

private theorem fmAppend_natAdd {k : ℕ} :
    ∀ {n : ℕ} (x : Fin k → ℚ) (w : Fin n → ℚ) (i : Fin n),
      fmAppend x w (Fin.natAdd k i) = w i
  | 0, _, _, i => i.elim0
  | n + 1, x, w, i => by
    refine Fin.lastCases ?_ ?_ i
    · have hidx : Fin.natAdd k (Fin.last n) = Fin.last (k + n) := by
        apply Fin.ext; simp
      rw [hidx, fmAppend]
      exact Fin.snoc_last _ _
    · intro i'
      have hidx : Fin.natAdd k i'.castSucc = (Fin.natAdd k i').castSucc := by
        apply Fin.ext; simp
      rw [hidx, fmAppend, Fin.snoc_castSucc]
      exact fmAppend_natAdd x (fun j => w j.castSucc) i'

private theorem fmSat_elimMany_iff {k : ℕ} :
    ∀ {n : ℕ} (cs : List (FMConstraint (k + n))) (x : Fin k → ℚ),
      (∃ w : Fin n → ℚ, fmSat cs (fmAppend x w)) ↔ fmSat (fmElimMany cs) x
  | 0, cs, x => by
    simp only [fmElimMany, fmAppend]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
  | n + 1, cs, x => by
    rw [fmElimMany, ← fmSat_elimMany_iff (fmElimLast cs) x]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun i => w i.castSucc, (fmSat_elimLast_iff cs _).mp ⟨w (Fin.last n), hw⟩⟩
    · rintro ⟨w', hw'⟩
      obtain ⟨y, hy⟩ := (fmSat_elimLast_iff cs (fmAppend x w')).mpr hw'
      refine ⟨Fin.snoc w' y, ?_⟩
      have heq : fmAppend x (Fin.snoc w' y) = Fin.snoc (fmAppend x w') y := by
        rw [fmAppend]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rwa [heq]

private def zonotopeFiberConstraints {m d' : ℕ} (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ)
    (x' : Fin d' → ℤ) (strict : Bool) : List (FMConstraint (1 + m)) :=
  let loBounds := (List.finRange m).map fun i =>
    ⟨fun k : Fin (1 + m) => if k = Fin.natAdd 1 i then -1 else 0, 0, strict⟩
  let hiBounds := (List.finRange m).map fun i =>
    ⟨fun k : Fin (1 + m) => if k = Fin.natAdd 1 i then 1 else 0, (t : ℚ), strict⟩
  let projPos := (List.finRange d').map fun j =>
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then 0 else (V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ),
      (x' j : ℚ), false⟩
  let projNeg := (List.finRange d').map fun j =>
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then 0 else -(V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ),
      -(x' j : ℚ), false⟩
  let lastPos : FMConstraint (1 + m) :=
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then -1 else (V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ), 0, false⟩
  let lastNeg : FMConstraint (1 + m) :=
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then 1 else -(V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ), 0, false⟩
  loBounds ++ hiBounds ++ projPos ++ projNeg ++ [lastPos, lastNeg]

private theorem sum_fin_one_add {m : ℕ} (f : Fin (1 + m) → ℚ) :
    ∑ k : Fin (1 + m), f k = f (Fin.castAdd m 0) + ∑ i : Fin m, f (Fin.natAdd 1 i) := by
  let e : Fin (1 + m) ≃ Fin (m + 1) := finCongr (Nat.add_comm 1 m)
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply Fin.ext
    simp [e, Nat.add_comm]

private theorem fmSat_zonotopeFiberConstraints {m d' : ℕ} (V' : Fin m → Fin (d' + 1) → ℤ)
    (t : ℕ) (x' : Fin d' → ℤ) (strict : Bool) (y : ℚ) (lam : Fin m → ℚ) :
    fmSat (zonotopeFiberConstraints V' t x' strict) (fmAppend (fun _ : Fin 1 => y) lam) ↔
      (∀ i : Fin m, if strict then 0 < lam i ∧ lam i < (t : ℚ)
        else 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
      (∀ j : Fin d', (x' j : ℚ) = ∑ i : Fin m, lam i * (V' i j.castSucc : ℚ)) ∧
      y = ∑ i : Fin m, lam i * (V' i (Fin.last d') : ℚ) := by
  let v := fmAppend (fun _ : Fin 1 => y) lam
  have hv0 : v (Fin.castAdd m 0) = y := fmAppend_castAdd _ _ 0
  have hvi : ∀ i : Fin m, v (Fin.natAdd 1 i) = lam i := fun i => fmAppend_natAdd _ _ i
  have hsum_proj : ∀ (j : Fin d'),
      ∑ k : Fin (1 + m),
        (if h : k.val = 0 then (0 : ℚ) else (V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ)) * v k =
      ∑ i : Fin m, lam i * (V' i j.castSucc : ℚ) := by
    intro j
    rw [sum_fin_one_add]
    simp only [Fin.val_castAdd, Fin.val_zero, ↓reduceDIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (Fin.natAdd 1 i).val ≠ 0 := by simp
    rw [dite_eq_right hne, hvi i]
    have hidx : (⟨(Fin.natAdd 1 i).val - 1, by simp⟩ : Fin m) = i := by
      apply Fin.ext; simp
    rw [hidx, mul_comm]
  have hsum_proj_neg : ∀ (j : Fin d'),
      ∑ k : Fin (1 + m),
        (if h : k.val = 0 then (0 : ℚ) else -(V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ)) * v k =
      -(∑ i : Fin m, lam i * (V' i j.castSucc : ℚ)) := by
    intro j
    rw [← hsum_proj j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hsum_last :
      ∑ k : Fin (1 + m),
        (if h : k.val = 0 then (-1 : ℚ)
          else (V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ)) * v k =
      -y + ∑ i : Fin m, lam i * (V' i (Fin.last d') : ℚ) := by
    rw [sum_fin_one_add, hv0]
    simp only [Fin.val_castAdd, Fin.val_zero, ↓reduceDIte, neg_one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (Fin.natAdd 1 i).val ≠ 0 := by simp
    rw [dite_eq_right hne, hvi i]
    have hidx : (⟨(Fin.natAdd 1 i).val - 1, by simp⟩ : Fin m) = i := by
      apply Fin.ext; simp
    rw [hidx, mul_comm]
  have hsum_last_neg :
      ∑ k : Fin (1 + m),
        (if h : k.val = 0 then (1 : ℚ)
          else -(V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ)) * v k =
      y - ∑ i : Fin m, lam i * (V' i (Fin.last d') : ℚ) := by
    have hneg : ∑ k : Fin (1 + m),
        (if h : k.val = 0 then (1 : ℚ)
          else -(V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ)) * v k =
        -(∑ k : Fin (1 + m),
          (if h : k.val = 0 then (-1 : ℚ)
            else (V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ)) * v k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hneg, hsum_last]; ring
  simp only [fmSat, zonotopeFiberConstraints, List.mem_append, List.mem_map, List.mem_finRange,
    List.mem_cons, List.not_mem_nil, or_false, true_and]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_, ?_⟩
    · have h1 := h _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
      have h2 := h _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
      simp only [FMConstraint.holds, ite_mul, neg_one_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, fmAppend_natAdd] at h1 h2
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
        exact ⟨by linarith, h2⟩
    · have hp := h _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
      have hn := h _ (Or.inl (Or.inr ⟨j, rfl⟩))
      simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte] at hp hn
      change (∑ k : Fin (1 + m), _) ≤ (x' j : ℚ) at hp
      change (∑ k : Fin (1 + m), _) ≤ -(x' j : ℚ) at hn
      rw [hsum_proj j] at hp
      rw [hsum_proj_neg j] at hn
      linarith
    · have hp := h _ (Or.inr (Or.inl rfl))
      have hn := h _ (Or.inr (Or.inr rfl))
      simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte] at hp hn
      change (∑ k : Fin (1 + m), _) ≤ 0 at hp
      change (∑ k : Fin (1 + m), _) ≤ 0 at hn
      rw [hsum_last] at hp
      rw [hsum_last_neg] at hn
      linarith
  · rintro ⟨hlam, hproj, hlast⟩ c hc
    rcases hc with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | (rfl | rfl)
    · simp only [FMConstraint.holds, ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, fmAppend_natAdd]
      have hi := hlam i
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> linarith [hi.left]
    · simp only [FMConstraint.holds, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, fmAppend_natAdd]
      have hi := hlam i
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> exact hi.right
    · simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte]
      change (∑ k : Fin (1 + m), _) ≤ (x' j : ℚ)
      rw [hsum_proj j, ← hproj j]
    · simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte]
      change (∑ k : Fin (1 + m), _) ≤ -(x' j : ℚ)
      rw [hsum_proj_neg j, ← hproj j]
    · simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte]
      change (∑ k : Fin (1 + m), _) ≤ 0
      rw [hsum_last, hlast]; linarith
    · simp only [FMConstraint.holds, Bool.false_eq_true, ↓reduceIte]
      change (∑ k : Fin (1 + m), _) ≤ 0
      rw [hsum_last_neg, hlast]; linarith

private theorem fmSat_oneVar_bounds (cs₁ : List (FMConstraint 1))
    (hne : ∃ y₀ : ℚ, fmSat cs₁ (fun _ => y₀))
    (hbdd : ∃ B : ℚ, ∀ y : ℚ, fmSat cs₁ (fun _ => y) → |y| ≤ B) :
    ∃ a b : ℚ, a ≤ b ∧
      (∀ y : ℚ, fmSat cs₁ (fun _ => y) → a ≤ y ∧ y ≤ b) ∧
      (∀ y : ℚ, a < y → y < b → fmSat cs₁ (fun _ => y)) ∧
      ((∀ c ∈ cs₁, c.strict = false) → ∀ y : ℚ, a ≤ y → y ≤ b → fmSat cs₁ (fun _ => y)) := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨B, hB⟩ := hbdd
  let _ : DecidableEq (FMConstraint 1) := Classical.decEq _
  let neg := cs₁.filter fun c => decide (c.coeff 0 < 0)
  let pos := cs₁.filter fun c => decide (0 < c.coeff 0)
  let loVal (c : FMConstraint 1) : ℚ := c.rhs / c.coeff 0
  let hiVal (c : FMConstraint 1) : ℚ := c.rhs / c.coeff 0
  have hneg_ne : neg.toFinset.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let y₁ := min (y₀ - 1) (-B - 1)
    have hy₁ : fmSat cs₁ (fun _ => y₁) := by
      intro c hc
      have hc0 := hy₀ c hc
      simp only [FMConstraint.holds, Fin.sum_univ_one] at hc0 ⊢
      have hnotneg : ¬ c.coeff 0 < 0 := fun hlt => by
        have hmem : c ∈ neg.toFinset := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc, by simpa⟩)
        rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
      have hge0 : 0 ≤ c.coeff 0 := not_lt.mp hnotneg
      have hyle : y₁ ≤ y₀ := le_trans (min_le_left _ _) (by linarith)
      have hmul : c.coeff 0 * y₁ ≤ c.coeff 0 * y₀ := mul_le_mul_of_nonneg_left hyle hge0
      cases hcs : c.strict <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢ <;> linarith
    have habs := hB y₁ hy₁
    have hle1 : y₁ ≤ -B - 1 := min_le_right _ _
    have hle2 := (abs_le.mp habs).left
    linarith
  have hpos_ne : pos.toFinset.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let y₁ := max (y₀ + 1) (B + 1)
    have hy₁ : fmSat cs₁ (fun _ => y₁) := by
      intro c hc
      have hc0 := hy₀ c hc
      simp only [FMConstraint.holds, Fin.sum_univ_one] at hc0 ⊢
      have hnotpos : ¬ 0 < c.coeff 0 := fun hgt => by
        have hmem : c ∈ pos.toFinset := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc, by simpa⟩)
        rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
      have hle0 : c.coeff 0 ≤ 0 := not_lt.mp hnotpos
      have hyge : y₀ ≤ y₁ := le_trans (by linarith) (le_max_left _ _)
      have hmul : c.coeff 0 * y₁ ≤ c.coeff 0 * y₀ := mul_le_mul_of_nonpos_left hyge hle0
      cases hcs : c.strict <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢ <;> linarith
    have habs := hB y₁ hy₁
    have hge1 : B + 1 ≤ y₁ := le_max_right _ _
    have hle2 := (abs_le.mp habs).right
    linarith
  obtain ⟨l₀, hl₀_mem, hl₀_max⟩ := Finset.exists_max_image neg.toFinset loVal hneg_ne
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := Finset.exists_min_image pos.toFinset hiVal hpos_ne
  have hbound : ∀ y : ℚ, fmSat cs₁ (fun _ => y) → loVal l₀ ≤ y ∧ y ≤ hiVal u₀ := by
    intro y hy
    have hl' := List.mem_filter.mp (List.mem_toFinset.mp hl₀_mem)
    have hu' := List.mem_filter.mp (List.mem_toFinset.mp hu₀_mem)
    have hl_neg : l₀.coeff 0 < 0 := of_decide_eq_true hl'.right
    have hu_pos : 0 < u₀.coeff 0 := of_decide_eq_true hu'.right
    have hly := hy l₀ hl'.left
    have huy := hy u₀ hu'.left
    simp only [FMConstraint.holds, Fin.sum_univ_one] at hly huy
    have hly_le : l₀.coeff 0 * y ≤ l₀.rhs := by
      cases hl₀s : l₀.strict <;>
        simp only [hl₀s, Bool.false_eq_true, ↓reduceIte] at hly <;> linarith
    have huy_le : u₀.coeff 0 * y ≤ u₀.rhs := by
      cases hu₀s : u₀.strict <;>
        simp only [hu₀s, Bool.false_eq_true, ↓reduceIte] at huy <;> linarith
    refine ⟨?_, ?_⟩
    · dsimp only [loVal]
      rw [div_le_iff_of_neg hl_neg]
      linarith
    · dsimp only [hiVal]
      rw [le_div_iff₀ hu_pos]
      linarith
  have hy₀_bnd := hbound y₀ hy₀
  refine ⟨loVal l₀, hiVal u₀, le_trans hy₀_bnd.left hy₀_bnd.right, hbound, ?_, ?_⟩
  · intro y hlo hhi c hc
    have hc0 := hy₀ c hc
    simp only [FMConstraint.holds, Fin.sum_univ_one] at hc0 ⊢
    rcases lt_trichotomy (c.coeff 0) 0 with hneg | hzero | hpos
    · have hle : loVal c ≤ loVal l₀ :=
        hl₀_max c (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc, decide_eq_true hneg⟩))
      have hlt : c.rhs / c.coeff 0 < y := lt_of_le_of_lt hle hlo
      have hmul : c.coeff 0 * y < c.rhs := by
        have h1 := (div_lt_iff_of_neg hneg).mp hlt
        linarith
      cases c.strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    · rw [hzero, zero_mul] at hc0 ⊢; exact hc0
    · have hle : hiVal u₀ ≤ hiVal c :=
        hu₀_min c (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩))
      have hlt : y < c.rhs / c.coeff 0 := lt_of_lt_of_le hhi hle
      have hmul : c.coeff 0 * y < c.rhs := by
        have h1 := (lt_div_iff₀ hpos).mp hlt
        linarith
      cases c.strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  · intro hns y hlo hhi c hc
    have hc0 := hy₀ c hc
    have hcs : c.strict = false := hns c hc
    simp only [FMConstraint.holds, Fin.sum_univ_one, hcs, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
    rcases lt_trichotomy (c.coeff 0) 0 with hneg | hzero | hpos
    · have hle : loVal c ≤ loVal l₀ :=
        hl₀_max c (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc, decide_eq_true hneg⟩))
      have hle' : c.rhs / c.coeff 0 ≤ y := le_trans hle hlo
      have h1 := (div_le_iff_of_neg hneg).mp hle'
      linarith
    · rw [hzero, zero_mul] at hc0 ⊢; exact hc0
    · have hle : hiVal u₀ ≤ hiVal c :=
        hu₀_min c (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩))
      have hle' : y ≤ c.rhs / c.coeff 0 := le_trans hhi hle
      have h1 := (le_div_iff₀ hpos).mp hle'
      linarith

private theorem zonotope_fiber_fmElim_spec {m d' : ℕ}
    (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ) (x' : Fin d' → ℤ) (strict : Bool)
    (hx' : ∃ lam : Fin m → ℚ,
      (∀ i, if strict then 0 < lam i ∧ lam i < (t : ℚ) else 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
      ∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) :
    let cs₁ := fmElimMany (zonotopeFiberConstraints V' t x' strict)
    (∀ y : ℚ, fmSat cs₁ (fun _ => y) ↔
      ∃ lam : Fin m → ℚ,
        (∀ i, if strict then 0 < lam i ∧ lam i < (t : ℚ) else 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ)) ∧
    (∃ y₀ : ℚ, fmSat cs₁ (fun _ => y₀)) ∧
    (∃ B : ℚ, ∀ y : ℚ, fmSat cs₁ (fun _ => y) → |y| ≤ B) := by
  let cs := zonotopeFiberConstraints V' t x' strict
  let cs₁ := fmElimMany cs
  have hiff : ∀ y : ℚ, fmSat cs₁ (fun _ => y) ↔
      ∃ lam : Fin m → ℚ,
        (∀ i, if strict then 0 < lam i ∧ lam i < (t : ℚ) else 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ) := by
    intro y
    rw [← fmSat_elimMany_iff cs (fun _ => y)]
    refine exists_congr fun lam => ?_
    simpa using fmSat_zonotopeFiberConstraints V' t x' strict y lam
  refine ⟨hiff, ?_, ?_⟩
  · obtain ⟨lam, hlam, heq⟩ := hx'
    exact ⟨∑ i, lam i * (V' i (Fin.last d') : ℚ), (hiff _).mpr ⟨lam, hlam, heq, rfl⟩⟩
  · refine ⟨(t : ℚ) * ∑ i : Fin m, |(V' i (Fin.last d') : ℚ)|, fun y hy => ?_⟩
    obtain ⟨lam, hlam, _, rfl⟩ := (hiff y).mp hy
    have hlo : ∀ i : Fin m, 0 ≤ lam i := fun i => by
      have hi := hlam i
      cases strict with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hi; exact hi.left
      | true => simp only [↓reduceIte] at hi; exact hi.left.le
    have hhi : ∀ i : Fin m, lam i ≤ (t : ℚ) := fun i => by
      have hi := hlam i
      cases strict with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hi; exact hi.right
      | true => simp only [↓reduceIte] at hi; exact hi.right.le
    calc |∑ i, lam i * (V' i (Fin.last d') : ℚ)|
        ≤ ∑ i, |lam i * (V' i (Fin.last d') : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, lam i * |(V' i (Fin.last d') : ℚ)| :=
          Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hlo i)]
      _ ≤ ∑ i, (t : ℚ) * |(V' i (Fin.last d') : ℚ)| :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (abs_nonneg _)
      _ = (t : ℚ) * ∑ i, |(V' i (Fin.last d') : ℚ)| := (Finset.mul_sum _ _ _).symm

private theorem exists_zonotope_fiber_closed_bounds {m d' : ℕ}
    (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ) (x' : Fin d' → ℤ)
    (hx' : InZonotope (fun i j => V' i j.castSucc) t x') :
    ∃ a b : ℚ, a ≤ b ∧ ∀ y : ℚ,
      (∃ lam : Fin m → ℚ, (∀ i, 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ)) ↔
      (a ≤ y ∧ y ≤ b) := by
  let cs := zonotopeFiberConstraints V' t x' false
  let cs₁ := fmElimMany cs
  obtain ⟨hiff, hne, hbdd⟩ := zonotope_fiber_fmElim_spec V' t x' false
    (by simpa only [InZonotope, Bool.false_eq_true, ↓reduceIte] using hx')
  have hns : ∀ c ∈ cs₁, c.strict = false := by
    refine fmElimMany_all_nonstrict cs fun c hc => ?_
    simp only [cs, zonotopeFiberConstraints, List.mem_append, List.mem_map, List.mem_finRange,
      List.mem_cons, List.not_mem_nil, or_false, true_and] at hc
    rcases hc with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | (rfl | rfl) <;> rfl
  obtain ⟨a, b, hab, hfwd, _, hbwd⟩ := fmSat_oneVar_bounds cs₁ hne hbdd
  refine ⟨a, b, hab, fun y => ?_⟩
  have hiff' := hiff y
  simp only [Bool.false_eq_true, ↓reduceIte] at hiff'
  rw [← hiff']
  exact ⟨hfwd y, fun h => hbwd hns y h.left h.right⟩

private theorem exists_zonotope_fiber_open_bounds_noncoloop {m d' : ℕ}
    (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ) (x' : Fin d' → ℤ)
    (hx' : InZonotopeRelInt (fun i j => V' i j.castSucc) t x')
    (hnc : ∃ c : Fin m → ℚ,
      (∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0) ∧
      ∑ i, c i * (V' i (Fin.last d') : ℚ) ≠ 0) :
    ∃ a b : ℚ, a < b ∧ ∀ y : ℚ,
      (∃ lam : Fin m → ℚ, (∀ i, 0 < lam i ∧ lam i < (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ)) ↔
      (a < y ∧ y < b) := by
  obtain ⟨c₀, hc₀_proj, hc₀_last⟩ := hnc
  let s := ∑ i, c₀ i * (V' i (Fin.last d') : ℚ)
  let c : Fin m → ℚ := fun i => c₀ i / s
  have hc_proj : ∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0 := by
    intro j
    have h1 : ∑ i, c i * (V' i j.castSucc : ℚ) = (∑ i, c₀ i * (V' i j.castSucc : ℚ)) / s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [c]; ring
    rw [h1, hc₀_proj j, zero_div]
  have hc_last : ∑ i, c i * (V' i (Fin.last d') : ℚ) = 1 := by
    have h1 : ∑ i, c i * (V' i (Fin.last d') : ℚ) = s / s := by
      dsimp only [s]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [c]; ring
    rw [h1, div_self hc₀_last]
  let cs := zonotopeFiberConstraints V' t x' true
  let cs₁ := fmElimMany cs
  obtain ⟨hiff₀, hne, hbdd⟩ := zonotope_fiber_fmElim_spec V' t x' true
    (by simpa only [InZonotopeRelInt, ↓reduceIte] using hx')
  have hiff : ∀ y : ℚ, fmSat cs₁ (fun _ => y) ↔
      ∃ lam : Fin m → ℚ, (∀ i, 0 < lam i ∧ lam i < (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ) := fun y => by
    simpa using hiff₀ y
  obtain ⟨a, b, _, hfwd, hbwd, _⟩ := fmSat_oneVar_bounds cs₁ hne hbdd
  have hopen : ∀ y : ℚ, fmSat cs₁ (fun _ => y) →
      ∃ ε : ℚ, 0 < ε ∧ fmSat cs₁ (fun _ => y - ε) ∧ fmSat cs₁ (fun _ => y + ε) := by
    intro y hy
    obtain ⟨lam, hlam, hproj, rfl⟩ := (hiff y).mp hy
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      simp at hc_last
    have hne_m : (univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let margin (i : Fin m) : ℚ := min (lam i) ((t : ℚ) - lam i) / (|c i| + 1)
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image univ margin hne_m
    let ε := margin i₀ / 2
    have hε_pos : 0 < ε := by
      have hm0 : 0 < margin i₀ := by
        dsimp only [margin]
        apply div_pos
        · exact lt_min (hlam i₀).left (sub_pos.mpr (hlam i₀).right)
        · linarith [abs_nonneg (c i₀)]
      dsimp only [ε]
      linarith
    have hpert : ∀ δ : ℚ, |δ| ≤ ε →
        fmSat cs₁ (fun _ => (∑ i, lam i * (V' i (Fin.last d') : ℚ)) + δ) := by
      intro δ hδ
      rw [hiff]
      refine ⟨fun i => lam i + δ * c i, fun i => ?_, fun j => ?_, ?_⟩
      · have hmi : margin i₀ ≤ margin i := hi₀_min i (Finset.mem_univ _)
        have hpos_den : 0 < |c i| + 1 := by linarith [abs_nonneg (c i)]
        have hbound_c : |δ * c i| < min (lam i) ((t : ℚ) - lam i) := by
          rw [abs_mul]
          have h1 : |δ| * |c i| ≤ ε * |c i| :=
            mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
          have h2 : ε * |c i| < margin i * (|c i| + 1) := by
            have hlt_ε : ε < margin i := by
              have hε_pos' : 0 < margin i₀ / 2 := hε_pos
              dsimp only [ε]
              linarith [hmi, hε_pos']
            calc ε * |c i| ≤ ε * (|c i| + 1) := by nlinarith [hε_pos]
              _ < margin i * (|c i| + 1) :=
                  mul_lt_mul_of_pos_right hlt_ε hpos_den
          have h3 : margin i * (|c i| + 1) = min (lam i) ((t : ℚ) - lam i) :=
            div_mul_cancel₀ _ hpos_den.ne'
          linarith
        have habs := abs_lt.mp hbound_c
        have hm1 : min (lam i) ((t : ℚ) - lam i) ≤ lam i := min_le_left _ _
        have hm2 : min (lam i) ((t : ℚ) - lam i) ≤ (t : ℚ) - lam i := min_le_right _ _
        exact ⟨by linarith [habs.left, hm1], by linarith [habs.right, hm2]⟩
      · simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hc_proj j, mul_zero, add_zero, hproj j]
      · simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hc_last, mul_one]
    refine ⟨ε, hε_pos, ?_, hpert ε (by rw [abs_of_pos hε_pos])⟩
    simpa [sub_eq_add_neg] using hpert (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hstrict : ∀ y : ℚ, fmSat cs₁ (fun _ => y) → a < y ∧ y < b := by
    intro y hy
    obtain ⟨ε, hε, hlo, hhi⟩ := hopen y hy
    exact ⟨by linarith [(hfwd _ hlo).left], by linarith [(hfwd _ hhi).right]⟩
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀_st := hstrict y₀ hy₀
  refine ⟨a, b, lt_trans hy₀_st.left hy₀_st.right, fun y => ?_⟩
  rw [← hiff y]
  exact ⟨hstrict y, fun h => hbwd y h.left h.right⟩

/-! #### Exact Integer Interval Counting Helpers -/

private theorem card_int_Icc_rat (a b : ℚ) (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := by
  have hle : ⌈a⌉ ≤ ⌊b⌋ + 1 := by
    have h1 : (⌈a⌉ : ℚ) - 1 < a := by linarith [Int.ceil_lt_add_one a]
    have h2 : b < (⌊b⌋ : ℚ) + 1 := Int.lt_floor_add_one b
    have h3 : (⌈a⌉ : ℚ) - 1 < (⌊b⌋ : ℚ) + 1 := lt_of_lt_of_le h1 (le_trans hab h2.le)
    have h4 : (⌈a⌉ : ℤ) - 1 < ⌊b⌋ + 1 := by exact_mod_cast h3
    omega
  rw [Int.card_Icc]
  omega

private theorem card_int_Ioo_rat (a b : ℚ) (hab : a < b) :
    ((Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1)).card : ℤ) = ⌈b⌉ - ⌊a⌋ - 1 := by
  have hle : ⌊a⌋ + 1 ≤ ⌈b⌉ := by
    have h1 : (⌊a⌋ : ℚ) ≤ a := Int.floor_le a
    have h2 : b ≤ (⌈b⌉ : ℚ) := Int.le_ceil b
    have h3 : (⌊a⌋ : ℚ) < (⌈b⌉ : ℚ) := lt_of_le_of_lt h1 (lt_of_lt_of_le hab h2)
    have h4 : ⌊a⌋ < ⌈b⌉ := by exact_mod_cast h3
    omega
  rw [Int.card_Icc]
  omega

private theorem mem_Icc_ceil_floor_iff (a b : ℚ) (n : ℤ) :
    n ∈ Finset.Icc ⌈a⌉ ⌊b⌋ ↔ a ≤ (n : ℚ) ∧ (n : ℚ) ≤ b := by
  simp only [Finset.mem_Icc, Int.ceil_le, Int.le_floor]

private theorem mem_Icc_floor_ceil_open_iff (a b : ℚ) (n : ℤ) :
    n ∈ Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1) ↔ a < (n : ℚ) ∧ (n : ℚ) < b := by
  simp only [Finset.mem_Icc]
  have h1 : ⌊a⌋ + 1 ≤ n ↔ a < (n : ℚ) := by
    rw [← Int.floor_lt]
    omega
  have h2 : n ≤ ⌈b⌉ - 1 ↔ (n : ℚ) < b := by
    rw [← Int.lt_ceil]
    omega
  rw [h1, h2]

/-! #### Unimodular Matrix Action, Invariance, & `2 × 2` Bézout Reduction -/

private def applyMat {m d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) (V : Fin m → Fin d → ℤ) :
    Fin m → Fin d → ℤ :=
  fun i => U.mulVec (V i)

private theorem minorGcd_applyMat_dvd {m d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ)
    (V : Fin m → Fin d → ℤ) (I : Finset (Fin m)) :
    minorGcd V I ∣ minorGcd (applyMat U V) I := by
  conv_rhs => unfold minorGcd
  rw [Finset.dvd_gcd_iff]
  intro C hCmem
  have hCcard : C.card = I.card := (Finset.mem_filter.mp hCmem).right
  rw [dite_eq_left hCcard]
  let k := I.card
  let eI : Fin k ↪o Fin m := I.orderEmbOfFin rfl
  let eC : Fin k ↪o Fin d := C.orderEmbOfFin hCcard
  let M : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun r c => (applyMat U V) (eI r) (eC c)
  suffices hdvd : (minorGcd V I : ℤ) ∣ M.det by
    simpa [Int.natCast_dvd] using hdvd
  have hdet_exp : M.det = ∑ f : Fin k → Fin d,
      (∏ c : Fin k, U (eC c) (f c)) * (Matrix.of fun r c => V (eI r) (f c)).det := by
    rw [Matrix.det_apply]
    have hstep1 : ∀ σ : Equiv.Perm (Fin k),
        ∏ c : Fin k, M (σ c) c =
          ∑ f : Fin k → Fin d,
            (∏ c : Fin k, U (eC c) (f c)) * (∏ c : Fin k, V (eI (σ c)) (f c)) := by
      intro σ
      have hM : ∀ c : Fin k, M (σ c) c = ∑ l : Fin d, U (eC c) l * V (eI (σ c)) l := by
        intro c
        change (U.mulVec (V (eI (σ c)))) (eC c) = _
        rfl
      calc ∏ c : Fin k, M (σ c) c
          = ∏ c : Fin k, ∑ l : Fin d, U (eC c) l * V (eI (σ c)) l :=
            Finset.prod_congr rfl fun c _ => hM c
        _ = ∑ f : Fin k → Fin d, ∏ c : Fin k, U (eC c) (f c) * V (eI (σ c)) (f c) :=
            Fintype.prod_sum (fun c l => U (eC c) l * V (eI (σ c)) l)
        _ = ∑ f : Fin k → Fin d,
              (∏ c : Fin k, U (eC c) (f c)) * (∏ c : Fin k, V (eI (σ c)) (f c)) :=
            Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
    have hstep2 : ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ c : Fin k, M (σ c) c =
        ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → Fin d,
          (Equiv.Perm.sign σ : ℤ) *
            ((∏ c : Fin k, U (eC c) (f c)) * (∏ c : Fin k, V (eI (σ c)) (f c))) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hstep1 σ, Units.smul_def, zsmul_eq_mul, Int.cast_id, Finset.mul_sum]
    rw [hstep2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Int.cast_id]
    ring
  rw [hdet_exp]
  refine Finset.dvd_sum fun f _ => dvd_mul_of_dvd_right ?_ _
  by_cases hinj : Function.Injective f
  · let C' : Finset (Fin d) := univ.image f
    have hC'card : C'.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let eC' := C'.orderEmbOfFin hC'card
    have hmem_range : ∀ c : Fin k, f c ∈ Set.range eC' := by
      intro c
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem f (Finset.mem_univ c)
    let τFun : Fin k → Fin k := fun c => Classical.choose (hmem_range c)
    have hτSpec : ∀ c : Fin k, eC' (τFun c) = f c := fun c => Classical.choose_spec (hmem_range c)
    have hτInj : Function.Injective τFun := fun c₁ c₂ h => by
      apply hinj
      rw [← hτSpec c₁, ← hτSpec c₂, h]
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτInj)
    let A' : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r c => V (eI r) (eC' c)
    have hsub : (Matrix.of fun r c => V (eI r) (f c)) = A'.submatrix id τ := by
      ext r c
      simp [A', τ, hτSpec c]
    rw [hsub, Matrix.det_permute']
    refine dvd_mul_of_dvd_right ?_ _
    have hnat : minorGcd V I ∣ A'.det.natAbs := by
      unfold minorGcd
      have hmemC' : C' ∈ univ.filter (fun D : Finset (Fin d) => D.card = I.card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ C', hC'card⟩
      have h1 := Finset.gcd_dvd
        (f := fun D : Finset (Fin d) =>
          if h : D.card = I.card then
            (Matrix.of fun (r c : Fin I.card) =>
              V (I.orderEmbOfFin rfl r) (D.orderEmbOfFin h c)).det.natAbs
          else 0)
        hmemC'
      have hC'I : C'.card = I.card := hC'card
      rw [dite_eq_left hC'I] at h1
      exact h1
    exact Int.natCast_dvd.mpr hnat
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨c₁, c₂, heq, hne⟩ := hinj
    have hzero : (Matrix.of fun r c => V (eI r) (f c)).det = 0 :=
      Matrix.det_zero_of_column_eq hne fun r => by simp [heq]
    rw [hzero]
    exact dvd_zero _

private theorem minorGcd_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (I : Finset (Fin m)) :
    minorGcd (applyMat U V) I = minorGcd V I := by
  have hback : applyMat Uinv (applyMat U V) = V := by
    funext i
    simp [applyMat, Matrix.mulVec_mulVec, hUinvU]
  have h1 := minorGcd_applyMat_dvd U V I
  have h2 := minorGcd_applyMat_dvd Uinv (applyMat U V) I
  rw [hback] at h2
  exact Nat.dvd_antisymm h2 h1

private theorem generatorRank_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) :
    generatorRank (applyMat U V) = generatorRank V := by
  unfold generatorRank
  congr 1
  ext I
  simp [minorGcd_applyMat hUinvU V I]

private theorem zonotopeEhrhartPoly_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) :
    zonotopeEhrhartPoly (applyMat U V) = zonotopeEhrhartPoly V := by
  unfold zonotopeEhrhartPoly
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [minorGcd_applyMat hUinvU V I]

private theorem applyMat_linComb_iff {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (z : Fin d → ℤ) (lam : Fin m → ℚ) :
    (∀ j : Fin d, ((U.mulVec z) j : ℚ) = ∑ i : Fin m, lam i * ((applyMat U V) i j : ℚ)) ↔
      (∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ)) := by
  have hmulQ : ∀ (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℤ) (j : Fin d),
      ((A.mulVec w) j : ℚ) = ∑ k : Fin d, (A j k : ℚ) * (w k : ℚ) := by
    intro A w j
    simp [Matrix.mulVec, dotProduct]
  constructor
  · intro heq j
    have hz : z = Uinv.mulVec (U.mulVec z) := by
      rw [Matrix.mulVec_mulVec, hUinvU, Matrix.one_mulVec]
    conv_lhs => rw [hz]
    rw [hmulQ Uinv]
    have hsub : ∀ k : Fin d, ((U.mulVec z) k : ℚ) =
        ∑ i : Fin m, lam i * ((U.mulVec (V i)) k : ℚ) := heq
    simp_rw [hsub, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hvi : V i = Uinv.mulVec (U.mulVec (V i)) := by
      rw [Matrix.mulVec_mulVec, hUinvU, Matrix.one_mulVec]
    conv_rhs => rw [hvi, hmulQ Uinv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · intro heq j
    rw [hmulQ U]
    simp_rw [heq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [applyMat, hmulQ U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

private theorem inZonotope_applyMat_iff {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (_ : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) :
    InZonotope (applyMat U V) t (U.mulVec z) ↔ InZonotope V t z :=
  exists_congr fun lam => and_congr_right fun _ => applyMat_linComb_iff hUinvU V z lam

private theorem inZonotopeRelInt_applyMat_iff {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (_ : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) :
    InZonotopeRelInt (applyMat U V) t (U.mulVec z) ↔ InZonotopeRelInt V t z :=
  exists_congr fun lam => and_congr_right fun _ => applyMat_linComb_iff hUinvU V z lam

private theorem card_zonotopeLatticePts_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (t : ℕ) :
    (zonotopeLatticePts (applyMat U V) t).card = (zonotopeLatticePts V t).card := by
  symm
  refine Finset.card_bij (fun z _ => U.mulVec z) ?_ ?_ ?_
  · intro z hz
    rw [(mem_zonotopeLatticePts_iff _ _ _).left] at hz ⊢
    exact (inZonotope_applyMat_iff hUUinv hUinvU V t z).mpr hz
  · intro z₁ _ z₂ _ heq
    have h := congrArg Uinv.mulVec heq
    simpa [Matrix.mulVec_mulVec, hUinvU] using h
  · intro w hw
    refine ⟨Uinv.mulVec w, ?_, by simp [Matrix.mulVec_mulVec, hUUinv]⟩
    rw [(mem_zonotopeLatticePts_iff _ _ _).left] at hw ⊢
    have hw' : InZonotope (applyMat U V) t (U.mulVec (Uinv.mulVec w)) := by
      simpa [Matrix.mulVec_mulVec, hUUinv] using hw
    exact (inZonotope_applyMat_iff hUUinv hUinvU V t (Uinv.mulVec w)).mp hw'

private theorem card_zonotopeRelIntLatticePts_applyMat {m d : ℕ}
    {U Uinv : Matrix (Fin d) (Fin d) ℤ} (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (V : Fin m → Fin d → ℤ) (t : ℕ) :
    (zonotopeRelIntLatticePts (applyMat U V) t).card = (zonotopeRelIntLatticePts V t).card := by
  symm
  refine Finset.card_bij (fun z _ => U.mulVec z) ?_ ?_ ?_
  · intro z hz
    rw [(mem_zonotopeLatticePts_iff _ _ _).right] at hz ⊢
    exact (inZonotopeRelInt_applyMat_iff hUUinv hUinvU V t z).mpr hz
  · intro z₁ _ z₂ _ heq
    have h := congrArg Uinv.mulVec heq
    simpa [Matrix.mulVec_mulVec, hUinvU] using h
  · intro w hw
    refine ⟨Uinv.mulVec w, ?_, by simp [Matrix.mulVec_mulVec, hUUinv]⟩
    rw [(mem_zonotopeLatticePts_iff _ _ _).right] at hw ⊢
    have hw' : InZonotopeRelInt (applyMat U V) t (U.mulVec (Uinv.mulVec w)) := by
      simpa [Matrix.mulVec_mulVec, hUUinv] using hw
    exact (inZonotopeRelInt_applyMat_iff hUUinv hUinvU V t (Uinv.mulVec w)).mp hw'

private theorem exists_unimodular_vec_to_last :
    ∀ {d' : ℕ} (v : Fin (d' + 1) → ℤ), v ≠ 0 →
      ∃ (U Uinv : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ) (g : ℕ),
        U * Uinv = 1 ∧ Uinv * U = 1 ∧ 0 < g ∧
        U.mulVec v = fun j => if j = Fin.last d' then (g : ℤ) else 0
  | 0, v, hv => by
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun j => by fin_cases j; exact h0)
    by_cases hpos : 0 < v 0
    · refine ⟨1, 1, (v 0).natAbs, by simp, by simp, Int.natAbs_pos.mpr hv0, ?_⟩
      funext j; fin_cases j
      simp [Int.natAbs_of_nonneg hpos.le]
    · have hneg : v 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv0
      refine ⟨-1, -1, (v 0).natAbs, by simp, by simp, Int.natAbs_pos.mpr hv0, ?_⟩
      funext j; fin_cases j
      simp [Matrix.neg_mulVec, Int.ofNat_natAbs_of_nonpos hneg.le]
  | d' + 1, v, hv => by
    let v' : Fin (d' + 1) → ℤ := fun j => v j.succ
    by_cases hv' : v' = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        funext j
        refine Fin.cases h0 ?_ j
        intro j'
        exact congrFun hv' j'
      let s : ℤ := if 0 < v 0 then 1 else -1
      have hs2 : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
      have hsv0 : s * v 0 = ((v 0).natAbs : ℤ) := by
        dsimp only [s]
        split_ifs with hp
        · rw [one_mul, Int.natAbs_of_nonneg hp.le]
        · have hn : v 0 ≤ 0 := not_lt.mp hp
          rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos hn]
      let L := Fin.last (d' + 1)
      have h0neL : (0 : Fin (d' + 2)) ≠ L := by
        intro h; have := congrArg Fin.val h; simp [L] at this
      let U : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ :=
        Matrix.of fun i j =>
          if i = 0 then if j = L then s else 0
          else if i = L then if j = 0 then s else 0
          else if i = j then 1 else 0
      have hU2 : U * U = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.one_apply, U, Matrix.of_apply]
        by_cases hi0 : i = 0
        · subst hi0
          rw [Finset.sum_eq_single L]
          · by_cases hj0 : j = 0
            · subst hj0; simp [h0neL.symm, hs2]
            · simp [h0neL.symm, hj0, Ne.symm hj0]
          · intro k _ hk; simp [hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · by_cases hiL : i = L
          · subst hiL
            rw [Finset.sum_eq_single 0]
            · by_cases hjL : j = L
              · subst hjL; simp [h0neL.symm, hs2]
              · simp [h0neL.symm, hjL, Ne.symm hjL]
            · intro k _ hk; simp [h0neL.symm, hk]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_single i]
            · by_cases hij : i = j
              · subst hij; simp [hi0, hiL]
              · simp [hi0, hiL, hij]
            · intro k _ hk; simp [hi0, hiL, hk.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
      refine ⟨U, U, (v 0).natAbs, hU2, hU2, Int.natAbs_pos.mpr hv0, ?_⟩
      funext i
      simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply]
      have hv_succ : ∀ j : Fin (d' + 1), v j.succ = 0 := fun j => congrFun hv' j
      have hv_ne0 : ∀ k : Fin (d' + 2), k ≠ 0 → v k = 0 := fun k hk => by
        refine Fin.cases (fun h => (h rfl).elim) (fun j _ => hv_succ j) k hk
      by_cases hi0 : i = 0
      · subst hi0
        rw [Finset.sum_eq_single L]
        · simp [L, h0neL, hv_ne0 L h0neL.symm]
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hiL : i = L
        · subst hiL
          rw [Finset.sum_eq_single 0]
          · simp [L, h0neL.symm, hsv0]
          · intro k _ hk; simp [h0neL.symm, hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single i]
          · simp [L, hi0, hiL, hv_ne0 i hi0]
          · intro k _ hk; simp [hi0, hiL, hk.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
    · obtain ⟨U', Uinv', g', hU'inv, hUinv'U, hg'pos, hU'v⟩ :=
        exists_unimodular_vec_to_last v' hv'
      let lift (M : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ) :
          Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j)
            (fun i' => Fin.cases 0 (fun j' => M i' j') j) i
      have hlift_mul : ∀ A B : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ,
          lift A * lift B = lift (A * B) := by
        intro A B
        ext i j
        simp only [Matrix.mul_apply, lift, Matrix.of_apply]
        rw [Fin.sum_univ_succ]
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp
      have hlift_one : lift 1 = 1 := by
        ext i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
          simp [lift, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero,
            Ne.symm (Fin.succ_ne_zero _)]
      let B := lift U'
      let Binv := lift Uinv'
      have hBBinv : B * Binv = 1 := by rw [hlift_mul, hU'inv, hlift_one]
      have hBinvB : Binv * B = 1 := by rw [hlift_mul, hUinv'U, hlift_one]
      let L := Fin.last (d' + 1)
      have h0neL : (0 : Fin (d' + 2)) ≠ L := by
        intro h; have := congrArg Fin.val h; simp [L] at this
      have hBv : B.mulVec v = fun j : Fin (d' + 2) =>
          if j = 0 then v 0 else if j = L then (g' : ℤ) else 0 := by
        funext j
        simp only [Matrix.mulVec, dotProduct, B, lift, Matrix.of_apply]
        rw [Fin.sum_univ_succ]
        refine Fin.cases ?_ ?_ j
        · simp
        · intro j'
          have hlast_eq : (j'.succ = L) ↔ (j' = Fin.last d') := by
            constructor
            · intro h; apply Fin.ext
              have := congrArg Fin.val h
              simp only [L, Fin.val_succ, Fin.val_last] at this ⊢
              omega
            · intro h; subst h; apply Fin.ext; simp [L]
          have h1 : ∑ k : Fin (d' + 1), U' j' k * v k.succ = (U'.mulVec v') j' := rfl
          simp only [Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add, h1, hU'v,
            Fin.succ_ne_zero, ↓reduceIte, hlast_eq]
      let a : ℤ := v 0
      let b : ℤ := (g' : ℤ)
      let g : ℕ := a.gcd b
      have hb_ne : b ≠ 0 := Int.natCast_ne_zero.mpr hg'pos.ne'
      have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right a hb_ne
      have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
      have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
      have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
      let p : ℤ := a / (g : ℤ)
      let q : ℤ := b / (g : ℤ)
      have hp : p * (g : ℤ) = a := Int.ediv_mul_cancel hga
      have hq : q * (g : ℤ) = b := Int.ediv_mul_cancel hgb
      let x : ℤ := Int.gcdA a b
      let y : ℤ := Int.gcdB a b
      have hbez : a * x + b * y = (g : ℤ) := (Int.gcd_eq_gcd_ab a b).symm
      have hpxqy : p * x + q * y = 1 := by
        apply mul_right_cancel₀ hg_ne
        calc (p * x + q * y) * (g : ℤ) = (p * (g : ℤ)) * x + (q * (g : ℤ)) * y := by ring
          _ = a * x + b * y := by rw [hp, hq]
          _ = 1 * (g : ℤ) := by rw [hbez, one_mul]
      let E : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ :=
        Matrix.of fun i j =>
          if i = 0 then if j = 0 then q else if j = L then -p else 0
          else if i = L then if j = 0 then x else if j = L then y else 0
          else if i = j then 1 else 0
      let Einv : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ :=
        Matrix.of fun i j =>
          if i = 0 then if j = 0 then y else if j = L then p else 0
          else if i = L then if j = 0 then -x else if j = L then q else 0
          else if i = j then 1 else 0
      have hsum_0L : ∀ (f : Fin (d' + 2) → ℤ),
          (∀ k, k ≠ 0 → k ≠ L → f k = 0) → ∑ k, f k = f 0 + f L := by
        intro f hf
        have h1 : ∑ k : Fin (d' + 2), f k = ∑ k ∈ ({0, L} : Finset (Fin (d' + 2))), f k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact hf k hk.left hk.right
        rw [h1, Finset.sum_pair h0neL]
      have hEEinv : E * Einv = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.one_apply, E, Einv, Matrix.of_apply]
        by_cases hi0 : i = 0
        · subst hi0
          rw [hsum_0L _ (fun k hk0 hkL => by simp [hk0, hkL])]
          by_cases hj0 : j = 0
          · subst hj0; simp [h0neL.symm]; linarith
          · by_cases hjL : j = L
            · subst hjL; simp [h0neL, h0neL.symm]; ring
            · simp [h0neL.symm, hj0, Ne.symm hj0, hjL]
        · by_cases hiL : i = L
          · subst hiL
            rw [hsum_0L _ (fun k hk0 hkL => by simp [h0neL.symm, hk0, hkL])]
            by_cases hj0 : j = 0
            · subst hj0; simp [h0neL.symm]; ring
            · by_cases hjL : j = L
              · subst hjL; simp [h0neL.symm]; linarith
              · simp [h0neL.symm, hj0, hjL, Ne.symm hjL]
          · rw [Finset.sum_eq_single i]
            · by_cases hij : i = j
              · subst hij; simp [hi0, hiL]
              · simp [hi0, hiL, hij]
            · intro k _ hk; simp [hi0, hiL, hk.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
      have hEinvE : Einv * E = 1 := mul_eq_one_comm.mp hEEinv
      refine ⟨E * B, Binv * Einv, g, ?_, ?_, hg_pos, ?_⟩
      · calc (E * B) * (Binv * Einv) = E * (B * Binv) * Einv := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hBBinv, Matrix.mul_one, hEEinv]
      · calc (Binv * Einv) * (E * B) = Binv * (Einv * E) * B := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hEinvE, Matrix.mul_one, hBinvB]
      · rw [← Matrix.mulVec_mulVec, hBv]
        funext i
        simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply]
        by_cases hi0 : i = 0
        · subst hi0
          rw [hsum_0L _ (fun k hk0 hkL => by simp [hk0, hkL])]
          simp only [↓reduceIte, h0neL.symm]
          have hcalc : q * a + -p * b = 0 := by
            calc q * a + -p * b = q * (p * (g : ℤ)) + -p * (q * (g : ℤ)) := by rw [hp, hq]
              _ = 0 := by ring
          exact hcalc
        · by_cases hiL : i = L
          · subst hiL
            rw [hsum_0L _ (fun k hk0 hkL => by simp [h0neL.symm, hk0, hkL])]
            simp only [L, h0neL.symm, ↓reduceIte]
            have hcalc : x * a + y * b = (g : ℤ) := by linarith [hbez]
            exact hcalc
          · rw [Finset.sum_eq_single i]
            · simp [L, hi0, hiL]
            · intro k _ hk; simp [hi0, hiL, hk.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim

/-! #### Laplace Deletion–Contraction & Rank Formulas -/

private theorem orderEmbOfFin_finCongr {α : Type*} [LinearOrder α] {s : Finset α} {k₁ k₂ : ℕ}
    (h₁ : s.card = k₁) (h₂ : s.card = k₂) (hk : k₁ = k₂) (r : Fin k₂) :
    s.orderEmbOfFin h₁ ((finCongr hk).symm r) = s.orderEmbOfFin h₂ r := by
  subst hk; rfl

private theorem orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s t : Finset α} {k : ℕ}
    (hst : s = t) (hs : s.card = k) (ht : t.card = k) (r : Fin k) :
    s.orderEmbOfFin hs r = t.orderEmbOfFin ht r := by
  subst hst; rfl

private theorem orderEmbOfFin_map_castSucc {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k)
    (hmap : (J.map Fin.castSuccEmb).card = k) (r : Fin k) :
    (J.map Fin.castSuccEmb).orderEmbOfFin hmap r =
      Fin.castSucc (J.orderEmbOfFin hJ r) := by
  let g : Fin k ↪o Fin (n + 1) :=
    OrderEmbedding.ofStrictMono (fun r => Fin.castSucc (J.orderEmbOfFin hJ r))
      (fun a b h => Fin.castSucc_lt_castSucc_iff.mpr ((J.orderEmbOfFin hJ).strictMono h))
  have hrange : Set.range g = (J.map Fin.castSuccEmb : Set (Fin (n + 1))) := by
    ext x
    simp only [Set.mem_range, g, Finset.coe_map, Set.mem_image, Finset.mem_coe,
      Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨r', rfl⟩
      exact ⟨J.orderEmbOfFin hJ r', J.orderEmbOfFin_mem hJ r', rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have hmem : a ∈ Set.range (J.orderEmbOfFin hJ) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨r', hr'⟩ := hmem
      exact ⟨r', congrArg Fin.castSucc hr'⟩
  have heq : (g : Fin k → Fin (n + 1)) = (J.map Fin.castSuccEmb).orderEmbOfFin hmap :=
    Finset.orderEmbOfFin_unique hmap (fun r' => by
      have : g r' ∈ Set.range g := ⟨r', rfl⟩
      rw [hrange] at this; exact this) g.strictMono
  exact (congrFun heq r).symm

private theorem orderEmbOfFin_insert_last {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k)
    (hins : (insert (Fin.last n) (J.map Fin.castSuccEmb)).card = k + 1) :
    (∀ r : Fin k,
      (insert (Fin.last n) (J.map Fin.castSuccEmb)).orderEmbOfFin hins r.castSucc =
        Fin.castSucc (J.orderEmbOfFin hJ r)) ∧
    (insert (Fin.last n) (J.map Fin.castSuccEmb)).orderEmbOfFin hins (Fin.last k) =
      Fin.last n := by
  let f : Fin (k + 1) → Fin (n + 1) :=
    Fin.lastCases (Fin.last n) fun r => Fin.castSucc (J.orderEmbOfFin hJ r)
  have hf_strict : StrictMono f := by
    intro a b hab
    revert hab
    refine Fin.lastCases ?_ ?_ a
    · intro hab
      exact (not_lt_of_ge (Fin.le_last b) hab).elim
    · intro a'
      refine Fin.lastCases ?_ ?_ b
      · intro _
        simp only [f, Fin.lastCases_castSucc, Fin.lastCases_last]
        exact Fin.castSucc_lt_last _
      · intro b' hab
        simp only [f, Fin.lastCases_castSucc]
        have hab' : a' < b' := Fin.castSucc_lt_castSucc_iff.mp hab
        exact Fin.castSucc_lt_castSucc_iff.mpr ((J.orderEmbOfFin hJ).strictMono hab')
  have hf_mem : ∀ i : Fin (k + 1),
      f i ∈ insert (Fin.last n) (J.map Fin.castSuccEmb) := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [f]
    · intro r
      simp only [f, Fin.lastCases_castSucc, Finset.mem_insert, Finset.mem_map,
        Fin.castSuccEmb_apply]
      right
      exact ⟨J.orderEmbOfFin hJ r, J.orderEmbOfFin_mem hJ r, rfl⟩
  have heq : f = (insert (Fin.last n) (J.map Fin.castSuccEmb)).orderEmbOfFin hins :=
    Finset.orderEmbOfFin_unique hins hf_mem hf_strict
  refine ⟨fun r => ?_, ?_⟩
  · rw [← heq]; simp [f]
  · rw [← heq]; simp [f]

private theorem minorGcd_map_castSucc {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (J : Finset (Fin m)) :
    minorGcd V (J.map Fin.castSuccEmb) = minorGcd (fun i => V i.castSucc) J := by
  unfold minorGcd
  have hcard : (J.map Fin.castSuccEmb).card = J.card := Finset.card_map _
  have hfilt : (univ.filter fun C : Finset (Fin d) =>
      C.card = (J.map Fin.castSuccEmb).card) =
      (univ.filter fun C : Finset (Fin d) => C.card = J.card) := by
    ext C; simp [hcard]
  rw [hfilt]
  refine Finset.gcd_congr rfl fun C hC => ?_
  have hCcard : C.card = J.card := (Finset.mem_filter.mp hC).right
  have hCcard' : C.card = (J.map Fin.castSuccEmb).card := hCcard.trans hcard.symm
  rw [dite_eq_left hCcard', dite_eq_left hCcard]
  have hmat_det :
      (Matrix.of fun (r c : Fin (J.map Fin.castSuccEmb).card) =>
        V ((J.map Fin.castSuccEmb).orderEmbOfFin rfl r)
          (C.orderEmbOfFin hCcard' c)).det =
      (Matrix.of fun (r c : Fin J.card) =>
        V (J.orderEmbOfFin rfl r).castSucc (C.orderEmbOfFin hCcard c)).det := by
    let e : Fin (J.map Fin.castSuccEmb).card ≃ Fin J.card := finCongr hcard
    rw [← Matrix.det_reindex_self e]
    congr 1
    ext r c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    have hrow : (J.map Fin.castSuccEmb).orderEmbOfFin rfl (e.symm r) =
        (J.orderEmbOfFin rfl r).castSucc := by
      rw [orderEmbOfFin_finCongr rfl hcard hcard r, orderEmbOfFin_map_castSucc J rfl hcard r]
    have hcol : C.orderEmbOfFin hCcard' (e.symm c) = C.orderEmbOfFin hCcard c :=
      orderEmbOfFin_finCongr hCcard' hCcard hcard c
    rw [hrow, hcol]
  rw [hmat_det]

private theorem minorGcd_insert_last_zero {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hzero : V (Fin.last m) = 0) (I : Finset (Fin (m + 1))) (hmem : Fin.last m ∈ I) :
    minorGcd V I = 0 := by
  unfold minorGcd
  rw [Finset.gcd_eq_zero_iff]
  intro C hC
  have hCcard : C.card = I.card := (Finset.mem_filter.mp hC).right
  rw [dite_eq_left hCcard]
  have hr : ∃ r : Fin I.card, I.orderEmbOfFin rfl r = Fin.last m := by
    have hmem' : Fin.last m ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    exact hmem'
  obtain ⟨r, hr⟩ := hr
  have hdet0 : (Matrix.of fun (r' c : Fin I.card) =>
      V (I.orderEmbOfFin rfl r') (C.orderEmbOfFin hCcard c)).det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero r fun c => ?_
    simp [hr, hzero]
  rw [hdet0]
  rfl

private theorem minorGcd_insert_last_basis {m d' : ℕ} (V : Fin (m + 1) → Fin (d' + 1) → ℤ)
    (g : ℕ) (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (J : Finset (Fin m)) :
    minorGcd V (insert (Fin.last m) (J.map Fin.castSuccEmb)) =
      g * minorGcd (fun i j => V i.castSucc j.castSucc) J := by
  let I := insert (Fin.last m) (J.map Fin.castSuccEmb)
  have hnotmem : Fin.last m ∉ J.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro i _ h
    exact (Fin.castSucc_lt_last i).ne h
  have hIcard : I.card = J.card + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map]
  let πV' : Fin m → Fin d' → ℤ := fun i j => V i.castSucc j.castSucc
  have hterm : ∀ (C : Finset (Fin (d' + 1))) (hC : C.card = I.card),
      (Matrix.of fun (r c : Fin I.card) =>
        V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hC c)).det.natAbs =
      if Fin.last d' ∈ C then
        let C' : Finset (Fin d') := univ.filter fun j : Fin d' => j.castSucc ∈ C
        g * (if hC' : C'.card = J.card then
          (Matrix.of fun (r c : Fin J.card) =>
            πV' (J.orderEmbOfFin rfl r) (C'.orderEmbOfFin hC' c)).det.natAbs
        else 0)
      else 0 := by
    intro C hC
    have hCsucc : C.card = J.card + 1 := hC.trans hIcard
    let eI : Fin I.card ≃ Fin (J.card + 1) := finCongr hIcard
    have hdet_reindex :
        (Matrix.of fun (r c : Fin I.card) =>
          V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hC c)).det =
        (Matrix.of fun (r c : Fin (J.card + 1)) =>
          V (I.orderEmbOfFin hIcard r) (C.orderEmbOfFin hCsucc c)).det := by
      rw [← Matrix.det_reindex_self eI]
      apply congrArg Matrix.det
      ext r c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
      rw [orderEmbOfFin_finCongr rfl hIcard hIcard r, orderEmbOfFin_finCongr hC hCsucc hIcard c]
    rw [hdet_reindex]
    have hIemb := orderEmbOfFin_insert_last J rfl hIcard
    split_ifs with hlastC
    · let C' : Finset (Fin d') := univ.filter fun j : Fin d' => j.castSucc ∈ C
      have hC_eq : C = insert (Fin.last d') (C'.map Fin.castSuccEmb) := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hlastC]
        · intro x'
          have hne : x'.castSucc ≠ Fin.last d' := (Fin.castSucc_lt_last x').ne
          simp [C', hne]
      have hnotmemC' : Fin.last d' ∉ C'.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro j _ h
        exact (Fin.castSucc_lt_last j).ne h
      have hC'card : C'.card = J.card := by
        have h1 : C.card = C'.card + 1 := by
          rw [hC_eq, Finset.card_insert_of_notMem hnotmemC', Finset.card_map]
        omega
      dsimp only
      rw [dite_eq_left hC'card]
      have hCemb_aux := orderEmbOfFin_insert_last C' hC'card (by rwa [← hC_eq])
      have hCemb_cast : ∀ c : Fin J.card,
          C.orderEmbOfFin hCsucc c.castSucc = (C'.orderEmbOfFin hC'card c).castSucc := by
        intro c
        rw [orderEmbOfFin_congr hC_eq hCsucc (by rwa [← hC_eq]) c.castSucc, hCemb_aux.left c]
      have hCemb_last : C.orderEmbOfFin hCsucc (Fin.last J.card) = Fin.last d' := by
        rw [orderEmbOfFin_congr hC_eq hCsucc (by rwa [← hC_eq]) (Fin.last J.card), hCemb_aux.right]
      let A : Matrix (Fin (J.card + 1)) (Fin (J.card + 1)) ℤ :=
        Matrix.of fun r c => V (I.orderEmbOfFin hIcard r) (C.orderEmbOfFin hCsucc c)
      have hdet_A : A.det = (g : ℤ) * (Matrix.of fun (r c : Fin J.card) =>
          πV' (J.orderEmbOfFin rfl r) (C'.orderEmbOfFin hC'card c)).det := by
        rw [Matrix.det_succ_row A (Fin.last J.card)]
        rw [Finset.sum_eq_single (Fin.last J.card)]
        · have hsign : (-1 : ℤ) ^ ((Fin.last J.card : ℕ) + (Fin.last J.card : ℕ)) = 1 := by
            have heven : Even ((Fin.last J.card : ℕ) + (Fin.last J.card : ℕ)) :=
              ⟨J.card, by simp⟩
            exact Even.neg_one_pow heven
          have hentry : A (Fin.last J.card) (Fin.last J.card) = (g : ℤ) := by
            simp [A, I, hIemb.right, hCemb_last, hlast]
          have hsub : A.submatrix (Fin.last J.card).succAbove (Fin.last J.card).succAbove =
              Matrix.of fun (r c : Fin J.card) =>
                πV' (J.orderEmbOfFin rfl r) (C'.orderEmbOfFin hC'card c) := by
            ext r c
            simp [A, I, Fin.succAbove_last, hIemb.left r, hCemb_cast c, πV']
          rw [hsign, one_mul, hentry, hsub]
        · intro c _ hc
          have hclt : c ≠ Fin.last J.card := hc
          have hval : C.orderEmbOfFin hCsucc c ≠ Fin.last d' := by
            intro h
            apply hclt
            apply (C.orderEmbOfFin hCsucc).injective
            rw [h, hCemb_last]
          have hentry0 : A (Fin.last J.card) c = 0 := by
            simp [A, I, hIemb.right, hlast, hval]
          simp [hentry0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      change A.det.natAbs = _
      rw [hdet_A, Int.natAbs_mul, Int.natAbs_natCast]
    · have hdet0 : (Matrix.of fun (r c : Fin (J.card + 1)) =>
          V (I.orderEmbOfFin hIcard r) (C.orderEmbOfFin hCsucc c)).det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last J.card) fun c => ?_
        have hne : C.orderEmbOfFin hCsucc c ≠ Fin.last d' := fun h =>
          hlastC (h ▸ C.orderEmbOfFin_mem hCsucc c)
        simp [I, hIemb.right, hlast, hne]
      rw [hdet0]
      rfl
  apply Nat.dvd_antisymm
  · conv_rhs => unfold minorGcd
    rw [← normalize_eq g, ← Finset.gcd_mul_left, Finset.dvd_gcd_iff]
    intro C' hC'
    have hC'card : C'.card = J.card := (Finset.mem_filter.mp hC').right
    let C := insert (Fin.last d') (C'.map Fin.castSuccEmb)
    have hnotmemC' : Fin.last d' ∉ C'.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro j _ h
      exact (Fin.castSucc_lt_last j).ne h
    have hCcard : C.card = I.card := by
      rw [Finset.card_insert_of_notMem hnotmemC', Finset.card_map, hC'card, hIcard]
    have hdvd : minorGcd V I ∣
        (Matrix.of fun (r c : Fin I.card) =>
          V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)).det.natAbs := by
      unfold minorGcd
      have hmemC : C ∈ univ.filter (fun D : Finset (Fin (d' + 1)) => D.card = I.card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ C, hCcard⟩
      have h1 := Finset.gcd_dvd
        (f := fun D : Finset (Fin (d' + 1)) =>
          if h : D.card = I.card then
            (Matrix.of fun (r c : Fin I.card) =>
              V (I.orderEmbOfFin rfl r) (D.orderEmbOfFin h c)).det.natAbs
          else 0)
        hmemC
      simpa [dite_eq_left hCcard] using h1
    rw [hterm C hCcard, ite_eq_left (Finset.mem_insert_self _ _)] at hdvd
    have hC'_recover : (univ.filter fun j : Fin d' => j.castSucc ∈ C) = C' := by
      ext j
      simp [C]
    simp only [hC'_recover, dite_eq_left hC'card] at hdvd ⊢
    exact hdvd
  · conv_rhs => unfold minorGcd
    rw [Finset.dvd_gcd_iff]
    intro C hC
    have hCcard : C.card = I.card := (Finset.mem_filter.mp hC).right
    rw [dite_eq_left hCcard, hterm C hCcard]
    split_ifs with hlastC
    · dsimp only
      split_ifs with hC'card
      · refine Nat.mul_dvd_mul_left g ?_
        let C' : Finset (Fin d') := univ.filter fun j : Fin d' => j.castSucc ∈ C
        have hmemC' : C' ∈ univ.filter (fun D : Finset (Fin d') => D.card = J.card) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ C', hC'card⟩
        have h1 := Finset.gcd_dvd
          (f := fun D : Finset (Fin d') =>
            if h : D.card = J.card then
              (Matrix.of fun (r c : Fin J.card) =>
                πV' (J.orderEmbOfFin rfl r) (D.orderEmbOfFin h c)).det.natAbs
            else 0)
          hmemC'
        rw [dite_eq_left hC'card] at h1
        exact h1
      · exact dvd_zero _
    · exact dvd_zero _

private theorem sum_zonotopeEhrhartPoly_notMem_last {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ) :
    ∑ I ∈ univ.filter (fun I : Finset (Fin (m + 1)) => Fin.last m ∉ I),
      Polynomial.C (minorGcd V I : ℤ) * Polynomial.X ^ I.card =
    zonotopeEhrhartPoly (fun i => V i.castSucc) := by
  unfold zonotopeEhrhartPoly
  refine Finset.sum_bij (fun I _ => univ.filter fun i : Fin m => i.castSucc ∈ I) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro I₁ hI₁ I₂ hI₂ heq
    have hn1 : Fin.last m ∉ I₁ := (Finset.mem_filter.mp hI₁).right
    have hn2 : Fin.last m ∉ I₂ := (Finset.mem_filter.mp hI₂).right
    ext x
    refine Fin.lastCases ?_ ?_ x
    · simp [hn1, hn2]
    · intro i
      have := Finset.ext_iff.mp heq i
      simpa using this
  · intro J _
    refine ⟨J.map Fin.castSuccEmb, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply, not_exists, not_and]
      intro i _ h; exact (Fin.castSucc_lt_last i).ne h
    · ext i; simp
  · intro I hI
    have hn : Fin.last m ∉ I := (Finset.mem_filter.mp hI).right
    let J := univ.filter fun i : Fin m => i.castSucc ∈ I
    have hIeq : I = J.map Fin.castSuccEmb := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp only [hn, Finset.mem_map, Fin.castSuccEmb_apply, false_iff, not_exists, not_and]
        intro i _ h; exact (Fin.castSucc_lt_last i).ne h
      · intro i; simp [J]
    conv_lhs => rw [hIeq]
    rw [minorGcd_map_castSucc V J, Finset.card_map]

private theorem zonotopeEhrhartPoly_snoc_zero {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hzero : V (Fin.last m) = 0) :
    zonotopeEhrhartPoly V = zonotopeEhrhartPoly (fun i => V i.castSucc) := by
  unfold zonotopeEhrhartPoly
  let P : Finset (Fin (m + 1)) → Prop := fun I => Fin.last m ∈ I
  rw [← Finset.sum_filter_add_sum_filter_not univ P]
  have h1 : ∑ I ∈ univ.filter P, Polynomial.C (minorGcd V I : ℤ) * Polynomial.X ^ I.card = 0 := by
    refine Finset.sum_eq_zero fun I hI => ?_
    rw [minorGcd_insert_last_zero V hzero I (Finset.mem_filter.mp hI).right]
    simp
  rw [h1, zero_add]
  exact sum_zonotopeEhrhartPoly_notMem_last V

private theorem zonotopeEhrhartPoly_snoc_last_basis {m d' : ℕ}
    (V : Fin (m + 1) → Fin (d' + 1) → ℤ) (g : ℕ)
    (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0) :
    zonotopeEhrhartPoly V =
      zonotopeEhrhartPoly (fun i => V i.castSucc) +
        Polynomial.C (g : ℤ) * Polynomial.X *
          zonotopeEhrhartPoly (fun i j => V i.castSucc j.castSucc) := by
  unfold zonotopeEhrhartPoly
  let P : Finset (Fin (m + 1)) → Prop := fun I => Fin.last m ∉ I
  rw [← Finset.sum_filter_add_sum_filter_not univ P]
  congr 1
  · exact sum_zonotopeEhrhartPoly_notMem_last V
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun I _ => univ.filter fun i : Fin m => i.castSucc ∈ I) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro I₁ hI₁ I₂ hI₂ heq
      have hm1 : Fin.last m ∈ I₁ := not_not.mp (Finset.mem_filter.mp hI₁).right
      have hm2 : Fin.last m ∈ I₂ := not_not.mp (Finset.mem_filter.mp hI₂).right
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [hm1, hm2]
      · intro i
        have := Finset.ext_iff.mp heq i
        simpa using this
    · intro J _
      refine ⟨insert (Fin.last m) (J.map Fin.castSuccEmb), ?_, ?_⟩
      · simp [P]
      · ext i
        simp
    · intro I hI
      have hm : Fin.last m ∈ I := not_not.mp (Finset.mem_filter.mp hI).right
      let J := univ.filter fun i : Fin m => i.castSucc ∈ I
      have hIeq : I = insert (Fin.last m) (J.map Fin.castSuccEmb) := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hm]
        · intro i
          have hne : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
          simp [J, hne]
      have hnotmem : Fin.last m ∉ J.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists,
          not_and]
        intro i _ h; exact (Fin.castSucc_lt_last i).ne h
      conv_lhs => rw [hIeq]
      rw [minorGcd_insert_last_basis V g hlast J, Finset.card_insert_of_notMem hnotmem,
        Finset.card_map]
      push_cast
      rw [map_mul, pow_succ]
      ring

private theorem generatorRank_eq_finrank_span {m d : ℕ} (V : Fin m → Fin d → ℤ) :
    generatorRank V =
      Module.finrank ℚ
        (Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin d) => (V i j : ℚ))) := by
  let rows : Fin m → Fin d → ℚ := fun i j => (V i j : ℚ)
  obtain ⟨_, hmax, I, hIli, hIcard⟩ := generatorRank_spec V
  have hle1 : generatorRank V ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range rows)) := by
    rw [← hIcard]
    have hsub : Submodule.span ℚ (Set.range fun i : I => rows i.val) ≤
        Submodule.span ℚ (Set.range rows) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
    have hfr := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hIli, Fintype.card_coe] at hfr
  have hle2 : Module.finrank ℚ (Submodule.span ℚ (Set.range rows)) ≤ generatorRank V := by
    have hsub : Submodule.span ℚ (Set.range rows) ≤
        Submodule.span ℚ (Set.range fun i : I => rows i.val) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i₀, rfl⟩
      by_cases hi₀ : i₀ ∈ I
      · exact Submodule.subset_span ⟨⟨i₀, hi₀⟩, rfl⟩
      · by_contra hnot
        have hli_ins : LinearIndependent ℚ (fun i : ↥(insert i₀ I) => rows i.val) :=
          linearIndependent_insert_of_not_mem_span rows hIli hi₀ hnot
        have hle := hmax (insert i₀ I) hli_ins
        rw [Finset.card_insert_of_notMem hi₀, hIcard] at hle
        omega
    have hfr := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hIli, Fintype.card_coe, hIcard] at hfr
  exact le_antisymm hle1 hle2

private theorem generatorRank_snoc_zero {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hzero : V (Fin.last m) = 0) :
    generatorRank V = generatorRank (fun i => V i.castSucc) := by
  rw [generatorRank_eq_finrank_span, generatorRank_eq_finrank_span]
  have hspan : Submodule.span ℚ (Set.range fun (i : Fin (m + 1)) (j : Fin d) => (V i j : ℚ)) =
      Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin d) => (V i.castSucc j : ℚ)) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · have : (fun j : Fin d => (V (Fin.last m) j : ℚ)) = 0 := by
          funext j; simp [hzero]
        dsimp only
        rw [this]; exact Submodule.zero_mem _
      · intro i'
        exact Submodule.subset_span ⟨i', rfl⟩
    · refine Submodule.span_mono ?_
      rintro _ ⟨i', rfl⟩
      exact ⟨i'.castSucc, rfl⟩
  rw [hspan]

private theorem generatorRank_snoc_last_basis_cases {m d' : ℕ}
    (V : Fin (m + 1) → Fin (d' + 1) → ℤ) (g : ℕ) (hg : 0 < g)
    (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0) :
    let V' : Fin m → Fin (d' + 1) → ℤ := fun i => V i.castSucc
    let πV' : Fin m → Fin d' → ℤ := fun i j => V' i j.castSucc
    ((∃ c : Fin m → ℚ, (∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0) ∧
        ∑ i, c i * (V' i (Fin.last d') : ℚ) ≠ 0) →
      generatorRank V = generatorRank V' ∧ generatorRank V' = generatorRank πV' + 1) ∧
    ((¬ ∃ c : Fin m → ℚ, (∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0) ∧
        ∑ i, c i * (V' i (Fin.last d') : ℚ) ≠ 0) →
      generatorRank V = generatorRank V' + 1 ∧ generatorRank V' = generatorRank πV') := by
  intro V' πV'
  let eL : Fin (d' + 1) → ℚ := fun j => if j = Fin.last d' then 1 else 0
  have heL_ne : eL ≠ 0 := fun h0 => by
    have := congrFun h0 (Fin.last d'); simp [eL] at this
  let SV := Submodule.span ℚ (Set.range fun (i : Fin (m + 1)) (j : Fin (d' + 1)) => (V i j : ℚ))
  let SV' := Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin (d' + 1)) => (V' i j : ℚ))
  let Sπ := Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin d') => (πV' i j : ℚ))
  have hSV_eq : SV = SV' ⊔ Submodule.span ℚ {eL} := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · apply Submodule.mem_sup_right
        have hvec : (fun j : Fin (d' + 1) => (V (Fin.last m) j : ℚ)) = (g : ℚ) • eL := by
          funext j
          simp only [hlast, eL, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> simp
        dsimp only
        rw [hvec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · intro i'
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨i', rfl⟩)
    · refine sup_le ?_ ?_
      · refine Submodule.span_mono ?_
        rintro _ ⟨i', rfl⟩; exact ⟨i'.castSucc, rfl⟩
      · refine Submodule.span_le.mpr ?_
        rintro _ rfl
        have hvec : eL = ((g : ℚ)⁻¹) • (fun j : Fin (d' + 1) => (V (Fin.last m) j : ℚ)) := by
          funext j
          have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
          simp only [hlast, eL, Pi.smul_apply, smul_eq_mul]
          split_ifs
          · simp only [Int.cast_natCast]
            exact (inv_mul_cancel₀ hgQ).symm
          · simp only [Int.cast_zero, mul_zero]
        rw [hvec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, rfl⟩)
  let πLin : SV' →ₗ[ℚ] (Fin d' → ℚ) :=
    { toFun := fun v j => v.val j.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : LinearMap.range πLin = Sπ := by
    apply le_antisymm
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; exact Submodule.smul_mem _ a hx
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨fun j => (V' i j : ℚ), Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
  have hker_char : ∀ v : SV', v ∈ LinearMap.ker πLin ↔ ∃ a : ℚ, v.val = a • eL := by
    intro v
    simp only [LinearMap.mem_ker, πLin, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h0
      refine ⟨v.val (Fin.last d'), ?_⟩
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [eL]
      · intro j'
        have hj' := congrFun h0 j'
        simp [eL, (Fin.castSucc_lt_last j').ne, hj']
    · rintro ⟨a, ha⟩
      funext j'
      have hj' := congrFun ha j'.castSucc
      simp only [eL, Pi.smul_apply, smul_eq_mul, (Fin.castSucc_lt_last j').ne, ↓reduceIte,
        mul_zero] at hj'
      exact hj'
  have hrank_nullity := LinearMap.finrank_range_add_finrank_ker πLin
  rw [hrange] at hrank_nullity
  have heL_mem_iff : eL ∈ SV' ↔ ∃ c : Fin m → ℚ,
      (∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0) ∧
      ∑ i, c i * (V' i (Fin.last d') : ℚ) ≠ 0 := by
    constructor
    · intro hmem
      have hex : ∀ v ∈ SV', ∃ c : Fin m → ℚ,
          v = ∑ i : Fin m, c i • (fun j => (V' i j : ℚ)) := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, rfl⟩
          refine ⟨fun k => if k = i then 1 else 0, ?_⟩
          funext j
          simp [Finset.sum_apply, apply_ite (fun f : Fin (d' + 1) → ℚ => f j)]
        · exact ⟨0, by simp⟩
        · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          refine ⟨c₁ + c₂, ?_⟩
          funext j; simp [add_mul, Finset.sum_add_distrib]
        · rintro a _ _ ⟨c, rfl⟩
          refine ⟨a • c, ?_⟩
          funext j; simp [mul_assoc, Finset.mul_sum]
      obtain ⟨c, hc⟩ := hex eL hmem
      refine ⟨c, fun j => ?_, ?_⟩
      · have hj := congrFun hc.symm j.castSucc
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eL,
          (Fin.castSucc_lt_last j).ne, ↓reduceIte] at hj
        exact hj
      · have hL := congrFun hc.symm (Fin.last d')
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eL, ↓reduceIte] at hL
        rw [hL]; exact one_ne_zero
    · rintro ⟨c, hc_proj, hc_last⟩
      let s := ∑ i, c i * (V' i (Fin.last d') : ℚ)
      have heL_comb : ∑ i : Fin m, (c i / s) • (fun j => (V' i j : ℚ)) = eL := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eL]
        refine Fin.lastCases ?_ ?_ j
        · simp only [↓reduceIte]
          have h1 : ∑ i : Fin m, c i / s * (V' i (Fin.last d') : ℚ) = s / s := by
            dsimp only [s]; rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1, div_self hc_last]
        · intro j'
          simp only [(Fin.castSucc_lt_last j').ne, ↓reduceIte]
          have h1 : ∑ i : Fin m, c i / s * (V' i j'.castSucc : ℚ) =
              (∑ i : Fin m, c i * (V' i j'.castSucc : ℚ)) / s := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1, hc_proj j', zero_div]
      rw [← heL_comb]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [generatorRank_eq_finrank_span V, generatorRank_eq_finrank_span V',
    generatorRank_eq_finrank_span πV']
  change ((_ → Module.finrank ℚ SV = Module.finrank ℚ SV' ∧
      Module.finrank ℚ SV' = Module.finrank ℚ Sπ + 1) ∧
    (_ → Module.finrank ℚ SV = Module.finrank ℚ SV' + 1 ∧
      Module.finrank ℚ SV' = Module.finrank ℚ Sπ))
  constructor
  · intro hnc
    have heL_in : eL ∈ SV' := heL_mem_iff.mpr hnc
    have hSV_eq' : SV = SV' := by
      rw [hSV_eq, sup_eq_left]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heL_in)
    have hker_eq : LinearMap.ker πLin = Submodule.span ℚ {⟨eL, heL_in⟩} := by
      ext v
      rw [hker_char, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha.symm⟩
      · rintro ⟨a, ha⟩; exact ⟨a, (congrArg Subtype.val ha).symm⟩
    have hker_dim : Module.finrank ℚ (LinearMap.ker πLin) = 1 := by
      rw [hker_eq]
      exact finrank_span_singleton (fun h => heL_ne (congrArg Subtype.val h))
    rw [hker_dim] at hrank_nullity
    exact ⟨by rw [hSV_eq'], by omega⟩
  · intro hcol
    have heL_notin : eL ∉ SV' := fun h => hcol (heL_mem_iff.mp h)
    have hker_bot : LinearMap.ker πLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      obtain ⟨a, ha⟩ := (hker_char v).mp hv
      have ha0 : a = 0 := by
        by_contra hne0
        apply heL_notin
        have hmem : a⁻¹ • v.val ∈ SV' := Submodule.smul_mem _ _ v.property
        rwa [ha, smul_smul, inv_mul_cancel₀ hne0, one_smul] at hmem
      apply Subtype.ext
      rw [ha, ha0, zero_smul]; rfl
    have hker_dim : Module.finrank ℚ (LinearMap.ker πLin) = 0 := by
      rw [hker_bot, finrank_bot]
    rw [hker_dim, add_zero] at hrank_nullity
    have hdisj : SV' ⊓ Submodule.span ℚ {eL} = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv.right
      by_cases ha0 : a = 0
      · simp [ha0]
      · exfalso
        apply heL_notin
        have hmem : a⁻¹ • (a • eL) ∈ SV' := Submodule.smul_mem _ _ hv.left
        rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at hmem
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq SV' (Submodule.span ℚ {eL})
    rw [← hSV_eq, hdisj, finrank_bot, add_zero, finrank_span_singleton heL_ne] at hsup
    exact ⟨hsup, hrank_nullity.symm⟩

private theorem eval_zonotopeEhrhartPoly {m d : ℕ} (V : Fin m → Fin d → ℤ) (x : ℤ) :
    (zonotopeEhrhartPoly V).eval x =
      ∑ I : Finset (Fin m), (minorGcd V I : ℤ) * x ^ I.card := by
  unfold zonotopeEhrhartPoly
  change (Polynomial.evalRingHom x) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => by
    simp [Polynomial.evalRingHom]

private theorem eval_zonotopeEhrhartPoly_fin0 {d : ℕ} (V : Fin 0 → Fin d → ℤ) (x : ℤ) :
    (zonotopeEhrhartPoly V).eval x = 1 := by
  rw [eval_zonotopeEhrhartPoly]
  have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Finset.eq_empty_of_isEmpty I
  rw [huniv, Finset.sum_singleton, minorGcd_empty]
  simp

private theorem card_fiber_eq_of_iff_last {d' : ℕ} (S : Finset (Fin (d' + 1) → ℤ))
    (x' : Fin d' → ℤ) (T : Finset ℤ)
    (hfwd : ∀ z ∈ S, (fun j : Fin d' => z j.castSucc) = x' → z (Fin.last d') ∈ T)
    (hbwd : ∀ n ∈ T, Fin.snoc x' n ∈ S) :
    (S.filter fun z => (fun j : Fin d' => z j.castSucc) = x').card = T.card := by
  refine Finset.card_bij (fun z _ => z (Fin.last d')) ?_ ?_ ?_
  · intro z hz
    have hzm := Finset.mem_filter.mp hz
    exact hfwd z hzm.left hzm.right
  · intro z₁ hz₁ z₂ hz₂ hlast_eq
    have h1 := (Finset.mem_filter.mp hz₁).right
    have h2 := (Finset.mem_filter.mp hz₂).right
    funext j
    refine Fin.lastCases hlast_eq (fun j' => ?_) j
    exact congrFun (h1.trans h2.symm) j'
  · intro n hn
    refine ⟨Fin.snoc x' n, Finset.mem_filter.mpr ⟨hbwd n hn, ?_⟩, by simp⟩
    funext j'; simp

private theorem snoc_last_basis_decomp {m d' : ℕ} {W : Fin (m + 1) → Fin (d' + 1) → ℤ} {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    {lam : Fin (m + 1) → ℚ} {z : Fin (d' + 1) → ℤ}
    (heq : ∀ j : Fin (d' + 1), (z j : ℚ) = ∑ i : Fin (m + 1), lam i * (W i j : ℚ)) :
    (∀ j : Fin d', (z j.castSucc : ℚ) =
      ∑ i : Fin m, lam i.castSucc * (W i.castSucc j.castSucc : ℚ)) ∧
    (z (Fin.last d') : ℚ) =
      (∑ i : Fin m, lam i.castSucc * (W i.castSucc (Fin.last d') : ℚ)) +
        lam (Fin.last m) * (g : ℚ) := by
  constructor
  · intro j
    have hj := heq j.castSucc
    rw [Fin.sum_univ_castSucc, hWlast] at hj
    simpa [(Fin.castSucc_lt_last j).ne] using hj
  · have hL := heq (Fin.last d')
    rw [Fin.sum_univ_castSucc, hWlast] at hL
    simpa using hL

private theorem snoc_last_basis_build {m d' : ℕ} {W : Fin (m + 1) → Fin (d' + 1) → ℤ} {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    {lam' : Fin m → ℚ} {s : ℚ} {x' : Fin d' → ℤ} {n : ℤ}
    (hproj : ∀ j : Fin d', (x' j : ℚ) =
      ∑ i : Fin m, lam' i * (W i.castSucc j.castSucc : ℚ))
    (hlast : (n : ℚ) =
      (∑ i : Fin m, lam' i * (W i.castSucc (Fin.last d') : ℚ)) + s * (g : ℚ)) :
    ∀ j : Fin (d' + 1),
      ((Fin.snoc x' n : Fin (d' + 1) → ℤ) j : ℚ) =
        ∑ i : Fin (m + 1), (Fin.snoc lam' s : Fin (m + 1) → ℚ) i * (W i j : ℚ) := by
  intro j
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, hWlast]
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte]
    exact hlast
  · intro j'
    simp only [Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne, ↓reduceIte,
      Int.cast_zero, mul_zero, add_zero]
    exact hproj j'

private theorem snoc_coord_build {m d' : ℕ} {W' : Fin m → Fin (d' + 1) → ℤ}
    {lam : Fin m → ℚ} {x' : Fin d' → ℤ} {n : ℤ}
    (hproj : ∀ j : Fin d', (x' j : ℚ) = ∑ i : Fin m, lam i * (W' i j.castSucc : ℚ))
    (hlast : (n : ℚ) = ∑ i : Fin m, lam i * (W' i (Fin.last d') : ℚ)) :
    ∀ j : Fin (d' + 1),
      ((Fin.snoc x' n : Fin (d' + 1) → ℤ) j : ℚ) = ∑ i : Fin m, lam i * (W' i j : ℚ) := by
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simpa using hlast
  · intro j'; simpa using hproj j'

private theorem fin0_zonotope_eq_singleton {d : ℕ} (V : Fin 0 → Fin d → ℤ)
    (S : Finset (Fin d → ℤ)) (P : (Fin 0 → ℚ) → Prop) (hP0 : P Fin.elim0)
    (hmem : ∀ z, z ∈ S ↔ ∃ lam : Fin 0 → ℚ, P lam ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin 0, lam i * (V i j : ℚ)) :
    S = {0} := by
  ext z
  rw [hmem z, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, heq⟩
    funext j
    have hj := heq j
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hj
    exact_mod_cast hj
  · rintro rfl
    exact ⟨Fin.elim0, hP0, fun j => by simp⟩

private theorem snoc_zero_zonotope_eq {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hv0 : V (Fin.last m) = 0) (S S' : Finset (Fin d → ℤ)) (Q : ℚ → Prop)
    (s0 : ℚ) (hs0 : Q s0)
    (hmem : ∀ z, z ∈ S ↔ ∃ lam : Fin (m + 1) → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin (m + 1), lam i * (V i j : ℚ))
    (hmem' : ∀ z, z ∈ S' ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i.castSucc j : ℚ)) :
    S = S' := by
  ext z
  rw [hmem z, hmem' z]
  constructor
  · rintro ⟨lam, hlam, heq⟩
    refine ⟨fun i => lam i.castSucc, fun i => hlam i.castSucc, fun j => ?_⟩
    have hj := heq j
    rw [Fin.sum_univ_castSucc, hv0] at hj
    simpa using hj
  · rintro ⟨lam', hlam', heq⟩
    refine ⟨Fin.snoc lam' s0, fun i => ?_, fun j => ?_⟩
    · refine Fin.lastCases (by simpa using hs0) (fun i' => by simpa using hlam' i') i
    · rw [Fin.sum_univ_castSucc, hv0]
      simp [Fin.snoc_castSucc, Fin.snoc_last, heq j]

private theorem zonotope_proj_maps_of_last_basis {m d' : ℕ}
    {W : Fin (m + 1) → Fin (d' + 1) → ℤ} {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (S_W S_W' : Finset (Fin (d' + 1) → ℤ)) (S_pi : Finset (Fin d' → ℤ)) (Q : ℚ → Prop)
    (hW : ∀ z, z ∈ S_W ↔ ∃ lam : Fin (m + 1) → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin (d' + 1), (z j : ℚ) = ∑ i : Fin (m + 1), lam i * (W i j : ℚ))
    (hW' : ∀ z, z ∈ S_W' ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin (d' + 1), (z j : ℚ) = ∑ i : Fin m, lam i * (W i.castSucc j : ℚ))
    (hpi : ∀ x', x' ∈ S_pi ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin d', (x' j : ℚ) = ∑ i : Fin m, lam i * (W i.castSucc j.castSucc : ℚ)) :
    (∀ z ∈ S_W, (fun j : Fin d' => z j.castSucc) ∈ S_pi) ∧
    (∀ z ∈ S_W', (fun j : Fin d' => z j.castSucc) ∈ S_pi) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨lam, hlam, heq⟩ := (hW z).mp hz
    exact (hpi _).mpr ⟨fun i => lam i.castSucc, fun i => hlam i.castSucc,
      (snoc_last_basis_decomp hWlast heq).left⟩
  · obtain ⟨lam, hlam, heq⟩ := (hW' z).mp hz
    exact (hpi _).mpr ⟨lam, hlam, fun j => heq j.castSucc⟩

/-- Shephard (1974)–Stanley (1991, Theorem 2.2) [Stanley1991] Zonotope Ehrhart Theorem for every
integer generator matrix `V : Fin m → Fin d → ℤ` and every `t ≥ 1`. -/
theorem card_zonotopeLatticePts_eq_eval {m d : ℕ} (V : Fin m → Fin d → ℤ) {t : ℕ}
    (ht : 1 ≤ t) :
    ((zonotopeLatticePts V t).card : ℤ) = (zonotopeEhrhartPoly V).eval (t : ℤ) := by
  induction m generalizing d with
  | zero =>
    have hpts : zonotopeLatticePts V t = {0} :=
      fin0_zonotope_eq_singleton V _ (fun lam => ∀ i, 0 ≤ lam i ∧ lam i ≤ (t : ℚ))
        (fun i => i.elim0) fun z => (mem_zonotopeLatticePts_iff V t z).left
    rw [hpts, Finset.card_singleton, Nat.cast_one, eval_zonotopeEhrhartPoly_fin0]
  | succ m ih =>
    by_cases hv0 : V (Fin.last m) = 0
    · let V' : Fin m → Fin d → ℤ := fun i => V i.castSucc
      have hpts : zonotopeLatticePts V t = zonotopeLatticePts V' t :=
        snoc_zero_zonotope_eq V hv0 _ _ (fun r => 0 ≤ r ∧ r ≤ (t : ℚ)) 0
          ⟨le_rfl, Nat.cast_nonneg t⟩
          (fun z => (mem_zonotopeLatticePts_iff V t z).left)
          (fun z => (mem_zonotopeLatticePts_iff V' t z).left)
      rw [hpts, zonotopeEhrhartPoly_snoc_zero V hv0]
      exact ih V'
    · cases d with
      | zero =>
        exfalso
        exact hv0 (funext fun j => j.elim0)
      | succ d' =>
        obtain ⟨U, Uinv, g, hUUinv, hUinvU, hg_pos, hUv⟩ :=
          exists_unimodular_vec_to_last (V (Fin.last m)) hv0
        let W := applyMat U V
        rw [← card_zonotopeLatticePts_applyMat hUUinv hUinvU V t,
          ← zonotopeEhrhartPoly_applyMat hUinvU V]
        have hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0 := hUv
        let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
        let πW' : Fin m → Fin d' → ℤ := fun i j => W' i j.castSucc
        let π : (Fin (d' + 1) → ℤ) → (Fin d' → ℤ) := fun z j => z j.castSucc
        obtain ⟨hmapsW, hmapsW'⟩ := zonotope_proj_maps_of_last_basis hWlast
          (zonotopeLatticePts W t) (zonotopeLatticePts W' t) (zonotopeLatticePts πW' t)
          (fun r => 0 ≤ r ∧ r ≤ (t : ℚ))
          (fun z => (mem_zonotopeLatticePts_iff W t z).left)
          (fun z => (mem_zonotopeLatticePts_iff W' t z).left)
          (fun x' => (mem_zonotopeLatticePts_iff πW' t x').left)
        have hfib_diff : ∀ x' ∈ zonotopeLatticePts πW' t,
            (((zonotopeLatticePts W t).filter fun z => π z = x').card : ℤ) =
              (((zonotopeLatticePts W' t).filter fun z => π z = x').card : ℤ) +
                (t : ℤ) * (g : ℤ) := by
          intro x' hx'
          have hx'_in := (mem_zonotopeLatticePts_iff πW' t x').left.mp hx'
          obtain ⟨a, b, hab, hfib⟩ := exists_zonotope_fiber_closed_bounds W' t x' hx'_in
          have hfibW' : ((zonotopeLatticePts W' t).filter fun z => π z = x').card =
              (Finset.Icc ⌈a⌉ ⌊b⌋).card := by
            refine card_fiber_eq_of_iff_last _ x' _ (fun z hz hπ => ?_) (fun n hn => ?_)
            · obtain ⟨lam, hlam, heq⟩ := (mem_zonotopeLatticePts_iff W' t z).left.mp hz
              rw [mem_Icc_ceil_floor_iff, ← hfib]
              exact ⟨lam, hlam, fun j => by rw [← hπ]; exact heq j.castSucc, heq (Fin.last d')⟩
            · rw [mem_Icc_ceil_floor_iff, ← hfib] at hn
              obtain ⟨lam, hlam, hproj, hlast_eq⟩ := hn
              exact (mem_zonotopeLatticePts_iff W' t _).left.mpr
                ⟨lam, hlam, snoc_coord_build hproj hlast_eq⟩
          have hfibW : ((zonotopeLatticePts W t).filter fun z => π z = x').card =
              (Finset.Icc ⌈a⌉ ⌊b + ((t * g : ℕ) : ℚ)⌋).card := by
            have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
            refine card_fiber_eq_of_iff_last _ x' _ (fun z hz hπ => ?_) (fun n hn => ?_)
            · obtain ⟨lam, hlam, heq⟩ := (mem_zonotopeLatticePts_iff W t z).left.mp hz
              obtain ⟨hproj, hlast_z⟩ := snoc_last_basis_decomp hWlast heq
              let y := ∑ i : Fin m, lam i.castSucc * (W' i (Fin.last d') : ℚ)
              have hy_bnd : a ≤ y ∧ y ≤ b := (hfib y).mp
                ⟨fun i => lam i.castSucc, fun i => hlam i.castSucc,
                  fun j => by rw [← hπ]; exact hproj j, rfl⟩
              have hlamL := hlam (Fin.last m)
              rw [mem_Icc_ceil_floor_iff, hlast_z]
              refine ⟨by nlinarith [hy_bnd.left, hlamL.left, hgQ], ?_⟩
              push_cast; nlinarith [hy_bnd.right, hlamL.right, hgQ]
            · rw [mem_Icc_ceil_floor_iff] at hn
              let y : ℚ := min b (n : ℚ)
              obtain ⟨lam', hlam', hproj, hy_eq⟩ :=
                (hfib y).mpr ⟨le_min hab hn.left, min_le_left _ _⟩
              let s : ℚ := ((n : ℚ) - y) / (g : ℚ)
              have hs_lo : 0 ≤ s := div_nonneg (sub_nonneg.mpr (min_le_right _ _)) hgQ.le
              have hs_hi : s ≤ (t : ℚ) := by
                rw [div_le_iff₀ hgQ]
                rcases le_total b (n : ℚ) with hbn | hnb
                · have hhi := hn.right; push_cast at hhi
                  have : y = b := min_eq_left hbn; linarith
                · have : y = (n : ℚ) := min_eq_right hnb; rw [this, sub_self]; positivity
              refine (mem_zonotopeLatticePts_iff W t _).left.mpr ⟨Fin.snoc lam' s, fun i => ?_,
                snoc_last_basis_build hWlast hproj ?_⟩
              · refine Fin.lastCases (by simpa using ⟨hs_lo, hs_hi⟩) (fun i' => by
                  simpa using hlam' i') i
              · have hsg : s * (g : ℚ) = (n : ℚ) - y := div_mul_cancel₀ _ hgQ.ne'
                change (n : ℚ) = (∑ i, lam' i * (W' i (Fin.last d') : ℚ)) + s * (g : ℚ)
                rw [← hy_eq, hsg]; ring
          rw [hfibW, hfibW']
          have hab' : a ≤ b + ((t * g : ℕ) : ℚ) := by linarith [Nat.cast_nonneg (α := ℚ) (t * g)]
          rw [card_int_Icc_rat a (b + ((t * g : ℕ) : ℚ)) hab', card_int_Icc_rat a b hab]
          have hfl : ⌊b + ((t * g : ℕ) : ℚ)⌋ = ⌊b⌋ + ((t * g : ℕ) : ℤ) := by
            simpa using Int.floor_add_intCast b ((t * g : ℕ) : ℤ)
          rw [hfl]; push_cast; ring
        have hcount : ((zonotopeLatticePts W t).card : ℤ) =
            ((zonotopeLatticePts W' t).card : ℤ) +
              (g : ℤ) * (t : ℤ) * ((zonotopeLatticePts πW' t).card : ℤ) := by
          rw [Finset.card_eq_sum_card_fiberwise hmapsW, Finset.card_eq_sum_card_fiberwise hmapsW',
            Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl fun x' hx' => hfib_diff x' hx',
            Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hcount, ih W', ih πW', zonotopeEhrhartPoly_snoc_last_basis W g hWlast]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring

/-- Unimodularity predicate on integer generator families `V : Fin m → Fin d → ℤ`. -/
@[expose] def IsUnimodularGenerators {m d : ℕ} (V : Fin m → Fin d → ℤ) : Prop :=
  ∀ I : Finset (Fin m),
    LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) → minorGcd V I = 1

/-- Unimodular zonotope Ehrhart specialization: `|(t · Z(V)) ∩ ℤ^d| = ∑_{I indep} t^{|I|}`. -/
theorem card_zonotopeLatticePts_of_isUnimodular {m d : ℕ} {V : Fin m → Fin d → ℤ}
    (hu : IsUnimodularGenerators V) {t : ℕ} (ht : 1 ≤ t) {S : Finset (Finset (Fin m))}
    (hS : ∀ I : Finset (Fin m), I ∈ S ↔
      LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ))) :
    (zonotopeLatticePts V t).card = ∑ I ∈ S, t ^ I.card := by
  have hZ : ((zonotopeLatticePts V t).card : ℤ) = ((∑ I ∈ S, t ^ I.card : ℕ) : ℤ) := by
    rw [card_zonotopeLatticePts_eq_eval V ht, eval_zonotopeEhrhartPoly, Nat.cast_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun I hI => ?_
      have hli := (hS I).mp hI
      rw [hu I hli]
      simp
    · intro I _ hInotS
      have hnotli : ¬ LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) :=
        fun h => hInotS ((hS I).mpr h)
      have h0 : minorGcd V I = 0 := by
        by_contra hne
        exact hnotli ((minorGcd_ne_zero_iff_linearIndependent V I).mp hne)
      rw [h0]
      simp
  exact_mod_cast hZ

/-- Zonotope Ehrhart–Macdonald Reciprocity (Macdonald 1971) for every `V : Fin m → Fin d → ℤ`
and every `t ≥ 1`. -/
theorem card_zonotopeRelIntLatticePts_reciprocity {m d : ℕ} (V : Fin m → Fin d → ℤ)
    {t : ℕ} (ht : 1 ≤ t) :
    ((zonotopeRelIntLatticePts V t).card : ℤ) =
      (-1 : ℤ) ^ generatorRank V * (zonotopeEhrhartPoly V).eval (-(t : ℤ)) := by
  induction m generalizing d with
  | zero =>
    have hpts : zonotopeRelIntLatticePts V t = {0} :=
      fin0_zonotope_eq_singleton V _ (fun lam => ∀ i, 0 < lam i ∧ lam i < (t : ℚ))
        (fun i => i.elim0) fun z => (mem_zonotopeLatticePts_iff V t z).right
    have hrk : generatorRank V = 0 := by
      obtain ⟨_, _, I, _, hIcard⟩ := generatorRank_spec V
      rw [← hIcard, Finset.eq_empty_of_isEmpty I, Finset.card_empty]
    rw [hpts, Finset.card_singleton, Nat.cast_one, hrk, pow_zero, one_mul,
      eval_zonotopeEhrhartPoly_fin0]
  | succ m ih =>
    by_cases hv0 : V (Fin.last m) = 0
    · let V' : Fin m → Fin d → ℤ := fun i => V i.castSucc
      have htQ : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
      have hpts : zonotopeRelIntLatticePts V t = zonotopeRelIntLatticePts V' t :=
        snoc_zero_zonotope_eq V hv0 _ _ (fun r => 0 < r ∧ r < (t : ℚ)) (1 / 2 : ℚ)
          ⟨by norm_num, by linarith⟩
          (fun z => (mem_zonotopeLatticePts_iff V t z).right)
          (fun z => (mem_zonotopeLatticePts_iff V' t z).right)
      rw [hpts, generatorRank_snoc_zero V hv0, zonotopeEhrhartPoly_snoc_zero V hv0]
      exact ih V'
    · cases d with
      | zero =>
        exfalso
        exact hv0 (funext fun j => j.elim0)
      | succ d' =>
        obtain ⟨U, Uinv, g, hUUinv, hUinvU, hg_pos, hUv⟩ :=
          exists_unimodular_vec_to_last (V (Fin.last m)) hv0
        let W := applyMat U V
        rw [← card_zonotopeRelIntLatticePts_applyMat hUUinv hUinvU V t,
          ← generatorRank_applyMat hUinvU V,
          ← zonotopeEhrhartPoly_applyMat hUinvU V]
        have hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0 := hUv
        let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
        let πW' : Fin m → Fin d' → ℤ := fun i j => W' i j.castSucc
        let π : (Fin (d' + 1) → ℤ) → (Fin d' → ℤ) := fun z j => z j.castSucc
        obtain ⟨hmapsW, hmapsW'⟩ := zonotope_proj_maps_of_last_basis hWlast
          (zonotopeRelIntLatticePts W t) (zonotopeRelIntLatticePts W' t)
          (zonotopeRelIntLatticePts πW' t) (fun r => 0 < r ∧ r < (t : ℚ))
          (fun z => (mem_zonotopeLatticePts_iff W t z).right)
          (fun z => (mem_zonotopeLatticePts_iff W' t z).right)
          (fun x' => (mem_zonotopeLatticePts_iff πW' t x').right)
        have hrk_cases := generatorRank_snoc_last_basis_cases W g hg_pos hWlast
        have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
        have htgQ : (0 : ℚ) < ((t * g : ℕ) : ℚ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (by omega) hg_pos)
        by_cases hnc : ∃ c : Fin m → ℚ,
            (∀ j : Fin d', ∑ i, c i * (W' i j.castSucc : ℚ) = 0) ∧
            ∑ i, c i * (W' i (Fin.last d') : ℚ) ≠ 0
        · have hrk := hrk_cases.left hnc
          have hfib_diff : ∀ x' ∈ zonotopeRelIntLatticePts πW' t,
              (((zonotopeRelIntLatticePts W t).filter fun z => π z = x').card : ℤ) =
                (((zonotopeRelIntLatticePts W' t).filter fun z => π z = x').card : ℤ) +
                  (t : ℤ) * (g : ℤ) := by
            intro x' hx'
            have hx'_in := (mem_zonotopeLatticePts_iff πW' t x').right.mp hx'
            obtain ⟨a, b, hab, hfib⟩ :=
              exists_zonotope_fiber_open_bounds_noncoloop W' t x' hx'_in hnc
            have hfibW' : ((zonotopeRelIntLatticePts W' t).filter fun z => π z = x').card =
                (Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1)).card := by
              refine card_fiber_eq_of_iff_last _ x' _ (fun z hz hπ => ?_) (fun n hn => ?_)
              · obtain ⟨lam, hlam, heq⟩ := (mem_zonotopeLatticePts_iff W' t z).right.mp hz
                rw [mem_Icc_floor_ceil_open_iff, ← hfib]
                exact ⟨lam, hlam, fun j => by rw [← hπ]; exact heq j.castSucc, heq (Fin.last d')⟩
              · rw [mem_Icc_floor_ceil_open_iff, ← hfib] at hn
                obtain ⟨lam, hlam, hproj, hlast_eq⟩ := hn
                exact (mem_zonotopeLatticePts_iff W' t _).right.mpr
                  ⟨lam, hlam, snoc_coord_build hproj hlast_eq⟩
            have hfibW : ((zonotopeRelIntLatticePts W t).filter fun z => π z = x').card =
                (Finset.Icc (⌊a⌋ + 1) (⌈b + ((t * g : ℕ) : ℚ)⌉ - 1)).card := by
              refine card_fiber_eq_of_iff_last _ x' _ (fun z hz hπ => ?_) (fun n hn => ?_)
              · obtain ⟨lam, hlam, heq⟩ := (mem_zonotopeLatticePts_iff W t z).right.mp hz
                obtain ⟨hproj, hlast_z⟩ := snoc_last_basis_decomp hWlast heq
                let y := ∑ i : Fin m, lam i.castSucc * (W' i (Fin.last d') : ℚ)
                have hy_bnd : a < y ∧ y < b := (hfib y).mp
                  ⟨fun i => lam i.castSucc, fun i => hlam i.castSucc,
                    fun j => by rw [← hπ]; exact hproj j, rfl⟩
                have hlamL := hlam (Fin.last m)
                rw [mem_Icc_floor_ceil_open_iff, hlast_z]
                refine ⟨by nlinarith [hy_bnd.left, hlamL.left, hgQ], ?_⟩
                push_cast; nlinarith [hy_bnd.right, hlamL.right, hgQ]
              · rw [mem_Icc_floor_ceil_open_iff] at hn
                let lo := max a ((n : ℚ) - ((t * g : ℕ) : ℚ))
                let hi := min b (n : ℚ)
                have hlo_lt_hi : lo < hi := by
                  dsimp only [lo, hi]
                  rw [max_lt_iff, lt_min_iff, lt_min_iff]
                  exact ⟨⟨hab, hn.left⟩, ⟨by linarith [hn.right], by linarith [htgQ]⟩⟩
                let y := (lo + hi) / 2
                have hy_gt : a < y := by
                  have h1 : a ≤ lo := le_max_left a _; dsimp only [y]; linarith
                have hy_lt : y < b := by
                  have h1 : hi ≤ b := min_le_left b _; dsimp only [y]; linarith
                obtain ⟨lam', hlam', hproj, hy_eq⟩ := (hfib y).mpr ⟨hy_gt, hy_lt⟩
                let s : ℚ := ((n : ℚ) - y) / (g : ℚ)
                have hs_pos : 0 < s := by
                  apply div_pos _ hgQ
                  have h1 : hi ≤ (n : ℚ) := min_le_right b _; dsimp only [y]; linarith
                have hs_lt : s < (t : ℚ) := by
                  rw [div_lt_iff₀ hgQ]
                  have h1 : (n : ℚ) - ((t * g : ℕ) : ℚ) ≤ lo := le_max_right a _
                  have h2 : (n : ℚ) - ((t * g : ℕ) : ℚ) < y := by dsimp only [y]; linarith
                  push_cast at h2; linarith
                refine (mem_zonotopeLatticePts_iff W t _).right.mpr ⟨Fin.snoc lam' s, fun i => ?_,
                  snoc_last_basis_build hWlast hproj ?_⟩
                · refine Fin.lastCases (by simpa using ⟨hs_pos, hs_lt⟩) (fun i' => by
                    simpa using hlam' i') i
                · have hsg : s * (g : ℚ) = (n : ℚ) - y := div_mul_cancel₀ _ hgQ.ne'
                  change (n : ℚ) = (∑ i, lam' i * (W' i (Fin.last d') : ℚ)) + s * (g : ℚ)
                  rw [← hy_eq, hsg]; ring
            rw [hfibW, hfibW']
            have hab' : a < b + ((t * g : ℕ) : ℚ) := by linarith [htgQ]
            rw [card_int_Ioo_rat a (b + ((t * g : ℕ) : ℚ)) hab', card_int_Ioo_rat a b hab]
            have hcl : ⌈b + ((t * g : ℕ) : ℚ)⌉ = ⌈b⌉ + ((t * g : ℕ) : ℤ) := by
              simpa using Int.ceil_add_intCast b ((t * g : ℕ) : ℤ)
            rw [hcl]; push_cast; ring
          have hcount : ((zonotopeRelIntLatticePts W t).card : ℤ) =
              ((zonotopeRelIntLatticePts W' t).card : ℤ) +
                (g : ℤ) * (t : ℤ) * ((zonotopeRelIntLatticePts πW' t).card : ℤ) := by
            rw [Finset.card_eq_sum_card_fiberwise hmapsW, Finset.card_eq_sum_card_fiberwise hmapsW',
              Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl fun x' hx' => hfib_diff x' hx',
              Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            ring
          rw [hcount, ih W', ih πW', zonotopeEhrhartPoly_snoc_last_basis W g hWlast,
            hrk.left, hrk.right]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, pow_succ]
          ring
        · have hrk := hrk_cases.right hnc
          have hfib_col : ∀ x' ∈ zonotopeRelIntLatticePts πW' t,
              (((zonotopeRelIntLatticePts W t).filter fun z => π z = x').card : ℤ) =
                (t : ℤ) * (g : ℤ) -
                  (((zonotopeRelIntLatticePts W' t).filter fun z => π z = x').card : ℤ) := by
            intro x' hx'
            obtain ⟨lam₀, hlam₀, hproj₀⟩ := (mem_zonotopeLatticePts_iff πW' t x').right.mp hx'
            let r : ℚ := ∑ i : Fin m, lam₀ i * (W' i (Fin.last d') : ℚ)
            have huniq : ∀ lam : Fin m → ℚ,
                (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (W' i j.castSucc : ℚ)) →
                ∑ i, lam i * (W' i (Fin.last d') : ℚ) = r := by
              intro lam hproj
              by_contra hne
              apply hnc
              refine ⟨fun i => lam i - lam₀ i, fun j => ?_, ?_⟩
              · simp_rw [sub_mul, Finset.sum_sub_distrib]
                have h0 : (x' j : ℚ) = ∑ i, lam₀ i * (W' i j.castSucc : ℚ) := hproj₀ j
                rw [← hproj j, ← h0, sub_self]
              · simp_rw [sub_mul, Finset.sum_sub_distrib]
                exact sub_ne_zero.mpr hne
            have hfibW' : ((zonotopeRelIntLatticePts W' t).filter fun z => π z = x').card =
                (Finset.Icc ⌈r⌉ ⌊r⌋).card := by
              refine card_fiber_eq_of_iff_last _ x' _ (fun z hz hπ => ?_) (fun n hn => ?_)
              · obtain ⟨lam, _, heq⟩ := (mem_zonotopeLatticePts_iff W' t z).right.mp hz
                rw [mem_Icc_ceil_floor_iff, heq (Fin.last d'),
                  huniq lam fun j => by rw [← hπ]; exact heq j.castSucc]
                exact ⟨le_rfl, le_rfl⟩
              · rw [mem_Icc_ceil_floor_iff] at hn
                exact (mem_zonotopeLatticePts_iff W' t _).right.mpr
                  ⟨lam₀, hlam₀, snoc_coord_build hproj₀ (le_antisymm hn.right hn.left)⟩
            have hfibW : ((zonotopeRelIntLatticePts W t).filter fun z => π z = x').card =
                (Finset.Icc (⌊r⌋ + 1) (⌈r + ((t * g : ℕ) : ℚ)⌉ - 1)).card := by
              refine card_fiber_eq_of_iff_last _ x' _ (fun z hz hπ => ?_) (fun n hn => ?_)
              · obtain ⟨lam, hlam, heq⟩ := (mem_zonotopeLatticePts_iff W t z).right.mp hz
                obtain ⟨hproj, hlast_z⟩ := snoc_last_basis_decomp hWlast heq
                have hy_eq : ∑ i : Fin m, lam i.castSucc * (W' i (Fin.last d') : ℚ) = r :=
                  huniq (fun i => lam i.castSucc) fun j => by rw [← hπ]; exact hproj j
                have hlamL := hlam (Fin.last m)
                rw [mem_Icc_floor_ceil_open_iff, hlast_z, hy_eq]
                refine ⟨by nlinarith [hlamL.left, hgQ], ?_⟩
                push_cast; nlinarith [hlamL.right, hgQ]
              · rw [mem_Icc_floor_ceil_open_iff] at hn
                let s : ℚ := ((n : ℚ) - r) / (g : ℚ)
                have hs_pos : 0 < s := div_pos (sub_pos.mpr hn.left) hgQ
                have hs_lt : s < (t : ℚ) := by
                  rw [div_lt_iff₀ hgQ]
                  have hhi := hn.right; push_cast at hhi; linarith
                refine (mem_zonotopeLatticePts_iff W t _).right.mpr ⟨Fin.snoc lam₀ s, fun i => ?_,
                  snoc_last_basis_build hWlast hproj₀ ?_⟩
                · refine Fin.lastCases (by simpa using ⟨hs_pos, hs_lt⟩) (fun i' => by
                    simpa using hlam₀ i') i
                · have hsg : s * (g : ℚ) = (n : ℚ) - r := div_mul_cancel₀ _ hgQ.ne'
                  change (n : ℚ) = r + s * (g : ℚ); rw [hsg]; ring
            rw [hfibW, hfibW']
            have hlt : r < r + ((t * g : ℕ) : ℚ) := by linarith [htgQ]
            rw [card_int_Ioo_rat r (r + ((t * g : ℕ) : ℚ)) hlt, card_int_Icc_rat r r le_rfl]
            have hcl : ⌈r + ((t * g : ℕ) : ℚ)⌉ = ⌈r⌉ + ((t * g : ℕ) : ℤ) := by
              simpa using Int.ceil_add_intCast r ((t * g : ℕ) : ℤ)
            rw [hcl]; push_cast; ring
          have hcount : ((zonotopeRelIntLatticePts W t).card : ℤ) =
              (g : ℤ) * (t : ℤ) * ((zonotopeRelIntLatticePts πW' t).card : ℤ) -
                ((zonotopeRelIntLatticePts W' t).card : ℤ) := by
            rw [Finset.card_eq_sum_card_fiberwise hmapsW, Finset.card_eq_sum_card_fiberwise hmapsW',
              Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl fun x' hx' => hfib_col x' hx',
              Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            ring
          rw [hcount, ih W', ih πW', zonotopeEhrhartPoly_snoc_last_basis W g hWlast,
            hrk.left, hrk.right]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, pow_succ]
          ring

/-! #### 2D Pick's Theorem for Full-Rank Zonogons and Lattice Triangles -/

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

private theorem minorGcd_singleton_fin2 {m : ℕ} (V : Fin m → Fin 2 → ℤ) (k : Fin m) :
    minorGcd V {k} = (V k 0).gcd (V k 1) := by
  unfold minorGcd
  have hfilt : (univ.filter fun C : Finset (Fin 2) =>
      C.card = ({k} : Finset (Fin m)).card) = {{0}, {1}} := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_singleton,
      Finset.mem_insert, Finset.mem_singleton, Finset.card_eq_one]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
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

private theorem minorGcd_pair_fin2 {m : ℕ} (V : Fin m → Fin 2 → ℤ) {a b : Fin m}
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
    rw [hcard]; simp
  rw [dite_eq_left hu]
  let e : Fin ({a, b} : Finset (Fin m)).card ≃ Fin 2 := finCongr hcard
  have hab_emb : ∀ r : Fin 2, ({a, b} : Finset (Fin m)).orderEmbOfFin hcard r = ![a, b] r := by
    have hstrict : StrictMono (![a, b] : Fin 2 → Fin m) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hmem : ∀ i : Fin 2, (![a, b] : Fin 2 → Fin m) i ∈ ({a, b} : Finset (Fin m)) := by
      intro i; fin_cases i <;> simp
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
    rw [orderEmbOfFin_finCongr rfl hcard hcard 0, orderEmbOfFin_finCongr rfl hcard hcard 1,
      orderEmbOfFin_finCongr hu hu2 hcard 0, orderEmbOfFin_finCongr hu hu2 hcard 1,
      hab_emb 0, hab_emb 1, hu_emb 0, hu_emb 1]
    simp
  rw [hdet]

/-- Exact 2D Pick's Theorem for all full-rank integer zonogons (`2 A t² + 2 = 2 i + b`). -/
theorem pick_zonogon {m : ℕ} (V : Fin m → Fin 2 → ℤ) (hrk : generatorRank V = 2)
    {t : ℕ} (ht : 1 ≤ t) :
    let area := ∑ p ∈ univ.filter (fun p : Fin m × Fin m => p.fst < p.snd),
      (V p.fst 0 * V p.snd 1 - V p.fst 1 * V p.snd 0).natAbs
    let iCnt := (zonotopeRelIntLatticePts V t).card
    let bCnt := (zonotopeLatticePts V t).card - iCnt
    bCnt = 2 * t * (∑ k : Fin m, (V k 0).gcd (V k 1)) ∧
    2 * area * t ^ 2 + 2 = 2 * iCnt + bCnt := by
  intro area iCnt bCnt
  let perim : ℕ := ∑ k : Fin m, (V k 0).gcd (V k 1)
  have heval : ∀ x : ℤ,
      (zonotopeEhrhartPoly V).eval x = 1 + (perim : ℤ) * x + (area : ℤ) * x ^ 2 := by
    intro x
    rw [eval_zonotopeEhrhartPoly]
    let f : Finset (Fin m) → ℤ := fun I => (minorGcd V I : ℤ) * x ^ I.card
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
        ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [hu, Finset.sum_union, Finset.sum_union]
      · rw [Finset.disjoint_filter]; intro I _ h0 h1; omega
      · rw [Finset.disjoint_left]
        intro I h01 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2
        omega
    rw [hsplit]
    have h0 : ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 0), f I = 1 := by
      have hf0 : univ.filter (fun I : Finset (Fin m) => I.card = 0) = {∅} := by
        ext I; simp [Finset.card_eq_zero]
      rw [hf0, Finset.sum_singleton]
      simp [f, minorGcd_empty]
    have h1 : ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 1), f I =
        (perim : ℤ) * x := by
      dsimp only [perim]
      rw [Nat.cast_sum, Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun k _ => ({k} : Finset (Fin m))) ?_ ?_ ?_ ?_
      · intro k _; simp
      · intro k₁ _ k₂ _ heq; exact Finset.singleton_injective heq
      · intro I hI
        obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hI).right
        exact ⟨k, Finset.mem_univ k, rfl⟩
      · intro k _
        simp [f, minorGcd_singleton_fin2 V k]
    have h2 : ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 2), f I =
        (area : ℤ) * x ^ 2 := by
      dsimp only [area]
      rw [Nat.cast_sum, Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun p _ => ({p.fst, p.snd} : Finset (Fin m))) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.fst < p.snd := (Finset.mem_filter.mp hp).right
        simp [Finset.card_pair hlt.ne]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hlt1 : p₁.fst < p₁.snd := (Finset.mem_filter.mp hp₁).right
        have hlt2 : p₂.fst < p₂.snd := (Finset.mem_filter.mp hp₂).right
        have hm1 : p₁.fst ∈ ({p₂.fst, p₂.snd} : Finset (Fin m)) := by rw [← heq]; simp
        have hm2 : p₁.snd ∈ ({p₂.fst, p₂.snd} : Finset (Fin m)) := by rw [← heq]; simp
        have hm3 : p₂.fst ∈ ({p₁.fst, p₁.snd} : Finset (Fin m)) := by rw [heq]; simp
        have hm4 : p₂.snd ∈ ({p₁.fst, p₁.snd} : Finset (Fin m)) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
        ext <;> rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22 <;>
          rcases hm3 with h31 | h32 <;> rcases hm4 with h41 | h42 <;> omega
      · intro I hI
        have hcard2 : I.card = 2 := (Finset.mem_filter.mp hI).right
        obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hcard2
        rcases lt_or_gt_of_ne hne with hab | hba
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, Finset.pair_comm b a⟩
      · intro p hp
        have hlt : p.fst < p.snd := (Finset.mem_filter.mp hp).right
        simp [f, minorGcd_pair_fin2 V hlt, Finset.card_pair hlt.ne]
    rw [h0, h1, h2]
  have hcl : ((zonotopeLatticePts V t).card : ℤ) =
      1 + (perim : ℤ) * (t : ℤ) + (area : ℤ) * (t : ℤ) ^ 2 := by
    rw [card_zonotopeLatticePts_eq_eval V ht, heval (t : ℤ)]
  have hop : (iCnt : ℤ) =
      1 - (perim : ℤ) * (t : ℤ) + (area : ℤ) * (t : ℤ) ^ 2 := by
    dsimp only [iCnt]
    rw [card_zonotopeRelIntLatticePts_reciprocity V ht, hrk, heval (-(t : ℤ))]
    ring
  have hsub : zonotopeRelIntLatticePts V t ⊆ zonotopeLatticePts V t := by
    intro z hz
    rw [(mem_zonotopeLatticePts_iff V t z).right] at hz
    rw [(mem_zonotopeLatticePts_iff V t z).left]
    obtain ⟨lam, hlam, heq⟩ := hz
    exact ⟨lam, fun i => ⟨(hlam i).left.le, (hlam i).right.le⟩, heq⟩
  have hle : iCnt ≤ (zonotopeLatticePts V t).card := Finset.card_le_card hsub
  have hbZ : (bCnt : ℤ) = ((zonotopeLatticePts V t).card : ℤ) - (iCnt : ℤ) :=
    Int.ofNat_sub hle
  constructor
  · have h1 : (bCnt : ℤ) = ((2 * t * perim : ℕ) : ℤ) := by
      rw [hbZ, hcl, hop]; push_cast; ring
    exact_mod_cast h1
  · have h2 : ((2 * area * t ^ 2 + 2 : ℕ) : ℤ) = ((2 * iCnt + bCnt : ℕ) : ℤ) := by
      push_cast; rw [hbZ, hcl, hop]; ring
    exact_mod_cast h2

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

private theorem triangle_cramer_iff (p₀ p₁ p₂ z : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    let det : ℤ := (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)
    let s : ℤ := if 0 < det then 1 else -1
    let u : ℤ := (z 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (z 1 - p₀ 1) * (p₂ 0 - p₀ 0)
    let v : ℤ := (p₁ 0 - p₀ 0) * (z 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (z 0 - p₀ 0)
    (InTriangle p₀ p₁ p₂ z ↔ 0 ≤ s * u ∧ 0 ≤ s * v ∧ s * u + s * v ≤ s * det) ∧
    (InTriangleInt p₀ p₁ p₂ z ↔ 0 < s * u ∧ 0 < s * v ∧ s * u + s * v < s * det) := by
  intro det s u v
  have hs_pos : 0 < s * det := by
    dsimp only [s]
    split_ifs with hp
    · linarith
    · have : det < 0 := lt_of_le_of_ne (not_lt.mp hp) hdet
      linarith
  have hs_posQ : (0 : ℚ) < ((s * det : ℤ) : ℚ) := Int.cast_pos.mpr hs_pos
  have hdetQ : (det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hs2 : (s : ℚ) * (s : ℚ) = 1 := by
    dsimp only [s]; split_ifs <;> norm_num
  have huniq : ∀ (a b c : ℚ), a + b + c = 1 →
      ((∀ j : Fin 2, (z j : ℚ) = a * (p₀ j : ℚ) + b * (p₁ j : ℚ) + c * (p₂ j : ℚ)) ↔
      (b = ((s * u : ℤ) : ℚ) / ((s * det : ℤ) : ℚ) ∧
       c = ((s * v : ℤ) : ℚ) / ((s * det : ℤ) : ℚ))) := by
    intro a b c habc
    have ha : a = 1 - b - c := by linarith
    have hsQ : (s : ℚ) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hs2; exact zero_ne_one hs2
    constructor
    · intro hz
      have h0 := hz 0
      have h1 := hz 1
      have hbu : b * (det : ℚ) = (u : ℚ) := by
        dsimp only [det, u]; push_cast; rw [ha] at h0 h1; linear_combination
          -(p₂ 1 - p₀ 1 : ℚ) * h0 + (p₂ 0 - p₀ 0 : ℚ) * h1
      have hcv : c * (det : ℚ) = (v : ℚ) := by
        dsimp only [det, v]; push_cast; rw [ha] at h0 h1; linear_combination
          (p₁ 1 - p₀ 1 : ℚ) * h0 - (p₁ 0 - p₀ 0 : ℚ) * h1
      refine ⟨?_, ?_⟩
      · rw [eq_div_iff hs_posQ.ne']; push_cast; linear_combination (s : ℚ) * hbu
      · rw [eq_div_iff hs_posQ.ne']; push_cast; linear_combination (s : ℚ) * hcv
    · rintro ⟨hb, hc⟩ j
      have hbu : b * (det : ℚ) = (u : ℚ) := by
        have h1 : b * ((s * det : ℤ) : ℚ) = ((s * u : ℤ) : ℚ) :=
          (eq_div_iff hs_posQ.ne').mp hb
        push_cast at h1
        apply mul_left_cancel₀ hsQ
        linear_combination h1
      have hcv : c * (det : ℚ) = (v : ℚ) := by
        have h1 : c * ((s * det : ℤ) : ℚ) = ((s * v : ℤ) : ℚ) :=
          (eq_div_iff hs_posQ.ne').mp hc
        push_cast at h1
        apply mul_left_cancel₀ hsQ
        linear_combination h1
      fin_cases j
      · change (z 0 : ℚ) = a * (p₀ 0 : ℚ) + b * (p₁ 0 : ℚ) + c * (p₂ 0 : ℚ)
        apply mul_right_cancel₀ hdetQ
        have hid : (z 0 : ℚ) * (det : ℚ) =
            (p₀ 0 : ℚ) * (det : ℚ) + (u : ℚ) * (p₁ 0 - p₀ 0 : ℚ) +
              (v : ℚ) * (p₂ 0 - p₀ 0 : ℚ) := by
          dsimp only [det, u, v]; push_cast; ring
        rw [hid, ← hbu, ← hcv, ha]; ring
      · change (z 1 : ℚ) = a * (p₀ 1 : ℚ) + b * (p₁ 1 : ℚ) + c * (p₂ 1 : ℚ)
        apply mul_right_cancel₀ hdetQ
        have hid : (z 1 : ℚ) * (det : ℚ) =
            (p₀ 1 : ℚ) * (det : ℚ) + (u : ℚ) * (p₁ 1 - p₀ 1 : ℚ) +
              (v : ℚ) * (p₂ 1 - p₀ 1 : ℚ) := by
          dsimp only [det, u, v]; push_cast; ring
        rw [hid, ← hbu, ← hcv, ha]; ring
  let b0 : ℚ := ((s * u : ℤ) : ℚ) / ((s * det : ℤ) : ℚ)
  let c0 : ℚ := ((s * v : ℤ) : ℚ) / ((s * det : ℤ) : ℚ)
  have hsum_div : b0 + c0 = (((s * u : ℤ) : ℚ) + ((s * v : ℤ) : ℚ)) / ((s * det : ℤ) : ℚ) :=
    (add_div _ _ _).symm
  constructor
  · constructor
    · rintro ⟨a, b, c, ha, hb, hc, habc, hz⟩
      obtain ⟨rfl, rfl⟩ := (huniq a b c habc).mp hz
      have hsuQ : (0 : ℚ) ≤ ((s * u : ℤ) : ℚ) := (div_nonneg_iff.mp hb).resolve_right
        (fun h => not_le.mpr hs_posQ h.right) |>.left
      have hsvQ : (0 : ℚ) ≤ ((s * v : ℤ) : ℚ) := (div_nonneg_iff.mp hc).resolve_right
        (fun h => not_le.mpr hs_posQ h.right) |>.left
      have hsumQ : ((s * u : ℤ) : ℚ) + ((s * v : ℤ) : ℚ) ≤ ((s * det : ℤ) : ℚ) :=
        (div_le_one hs_posQ).mp (by rw [← hsum_div]; linarith)
      exact ⟨by exact_mod_cast hsuQ, by exact_mod_cast hsvQ, by exact_mod_cast hsumQ⟩
    · rintro ⟨hsu, hsv, hsum⟩
      refine ⟨1 - b0 - c0, b0, c0, ?_, div_nonneg (by exact_mod_cast hsu) hs_posQ.le,
        div_nonneg (by exact_mod_cast hsv) hs_posQ.le, by ring,
        (huniq (1 - b0 - c0) b0 c0 (by ring)).mpr ⟨rfl, rfl⟩⟩
      have h2 : b0 + c0 ≤ 1 := by
        rw [hsum_div, div_le_one hs_posQ]; exact_mod_cast hsum
      linarith
  · constructor
    · rintro ⟨a, b, c, ha, hb, hc, habc, hz⟩
      obtain ⟨rfl, rfl⟩ := (huniq a b c habc).mp hz
      have hsuQ : (0 : ℚ) < ((s * u : ℤ) : ℚ) := (div_pos_iff.mp hb).resolve_right
        (fun h => not_lt.mpr hs_posQ.le h.right) |>.left
      have hsvQ : (0 : ℚ) < ((s * v : ℤ) : ℚ) := (div_pos_iff.mp hc).resolve_right
        (fun h => not_lt.mpr hs_posQ.le h.right) |>.left
      have hsumQ : ((s * u : ℤ) : ℚ) + ((s * v : ℤ) : ℚ) < ((s * det : ℤ) : ℚ) :=
        (div_lt_one hs_posQ).mp (by rw [← hsum_div]; linarith)
      exact ⟨by exact_mod_cast hsuQ, by exact_mod_cast hsvQ, by exact_mod_cast hsumQ⟩
    · rintro ⟨hsu, hsv, hsum⟩
      refine ⟨1 - b0 - c0, b0, c0, ?_, div_pos (Int.cast_pos.mpr hsu) hs_posQ,
        div_pos (Int.cast_pos.mpr hsv) hs_posQ, by ring,
        (huniq (1 - b0 - c0) b0 c0 (by ring)).mpr ⟨rfl, rfl⟩⟩
      have h2 : b0 + c0 < 1 := by
        rw [hsum_div, div_lt_one hs_posQ]; exact_mod_cast hsum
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
    · intro h
      exact ⟨hcram.left.mpr h.right.left, fun hi => h.right.right (hcram.right.mp hi)⟩
    · intro h
      exact ⟨inTriangle_mem_box p₀ p₁ p₂ z h.left,
        hcram.left.mp h.left, fun hi => h.right (hcram.right.mpr hi)⟩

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
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  have hgQ_pos : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
  let v0 : ℤ := v 0 / (g : ℤ)
  let v1 : ℤ := v 1 / (g : ℤ)
  have hv0 : v0 * (g : ℤ) = v 0 := Int.ediv_mul_cancel (Int.gcd_dvd_left (v 0) (v 1))
  have hv1 : v1 * (g : ℤ) = v 1 := Int.ediv_mul_cancel (Int.gcd_dvd_right (v 0) (v 1))
  let x : ℤ := Int.gcdA (v 0) (v 1)
  let y : ℤ := Int.gcdB (v 0) (v 1)
  have hbez : v 0 * x + v 1 * y = (g : ℤ) := (Int.gcd_eq_gcd_ab (v 0) (v 1)).symm
  let f : ℕ → Fin 2 → ℤ := fun k j => (k : ℤ) * (if j = 0 then v0 else v1)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [f, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h0 h1
    have hv'_or : v0 ≠ 0 ∨ v1 ≠ 0 := by
      rcases hv_or with hne0 | hne1
      · left; intro hz; rw [hz, zero_mul] at hv0; exact hne0 hv0.symm
      · right; intro hz; rw [hz, zero_mul] at hv1; exact hne1 hv1.symm
    rcases hv'_or with hne0 | hne1
    · exact Int.ofNat.inj (mul_right_cancel₀ hne0 h0)
    · exact Int.ofNat.inj (mul_right_cancel₀ hne1 h1)
  refine ⟨(Finset.range (g + 1)).image f, fun w => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(k : ℚ) / (g : ℚ), div_nonneg (Nat.cast_nonneg k) hgQ_pos.le,
        (div_le_one hgQ_pos).mpr (Nat.cast_le.mpr (by omega)), fun j => ?_⟩
      fin_cases j
      · change ((f k 0 : ℤ) : ℚ) = (k : ℚ) / (g : ℚ) * (v 0 : ℚ)
        simp only [f, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have hv0Q : (v0 : ℚ) * (g : ℚ) = (v 0 : ℚ) := by exact_mod_cast hv0
        rw [← hv0Q]; field_simp [hgQ_pos.ne']
      · change ((f k 1 : ℤ) : ℚ) = (k : ℚ) / (g : ℚ) * (v 1 : ℚ)
        simp only [f, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul,
          Int.cast_natCast]
        have hv1Q : (v1 : ℚ) * (g : ℚ) = (v 1 : ℚ) := by exact_mod_cast hv1
        rw [← hv1Q]; field_simp [hgQ_pos.ne']
    · rintro ⟨c, hc0, hc1, hw⟩
      let kZ : ℤ := x * w 0 + y * w 1
      have hkZ_eq : (kZ : ℚ) = c * (g : ℚ) := by
        have hbezQ : (v 0 : ℚ) * (x : ℚ) + (v 1 : ℚ) * (y : ℚ) = (g : ℚ) := by
          exact_mod_cast hbez
        dsimp only [kZ]
        push_cast
        rw [hw 0, hw 1]
        linear_combination c * hbezQ
      have hkZ_ge : 0 ≤ kZ := by
        have h1 : (0 : ℚ) ≤ (kZ : ℚ) := by rw [hkZ_eq]; exact mul_nonneg hc0 hgQ_pos.le
        exact_mod_cast h1
      have hkZ_le : kZ ≤ (g : ℤ) := by
        have h1 : (kZ : ℚ) ≤ (g : ℚ) := by
          rw [hkZ_eq]; nlinarith [hc1, hgQ_pos]
        exact_mod_cast h1
      let k : ℕ := kZ.toNat
      have hk_eq : (k : ℤ) = kZ := Int.toNat_of_nonneg hkZ_ge
      refine ⟨k, by omega, ?_⟩
      have hc_eq : c = (k : ℚ) / (g : ℚ) := by
        rw [eq_div_iff hgQ_pos.ne', ← hkZ_eq, ← hk_eq]; simp
      funext j
      fin_cases j
      · have h0 : ((f k 0 : ℤ) : ℚ) = (w 0 : ℚ) := by
          simp only [f, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
          rw [hw 0, hc_eq]
          have hv0Q : (v0 : ℚ) * (g : ℚ) = (v 0 : ℚ) := by exact_mod_cast hv0
          rw [← hv0Q]; field_simp [hgQ_pos.ne']
        exact_mod_cast h0
      · have h1 : ((f k 1 : ℤ) : ℚ) = (w 1 : ℚ) := by
          simp only [f, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul,
            Int.cast_natCast]
          rw [hw 1, hc_eq]
          have hv1Q : (v1 : ℚ) * (g : ℚ) = (v 1 : ℚ) := by exact_mod_cast hv1
          rw [← hv1Q]; field_simp [hgQ_pos.ne']
        exact_mod_cast h1
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]

private theorem card_lattice_segment_open (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    ∃ S : Finset (Fin 2 → ℤ),
      (∀ w, w ∈ S ↔ ∃ c : ℚ, 0 < c ∧ c < 1 ∧ ∀ j : Fin 2, (w j : ℚ) = c * (v j : ℚ)) ∧
      S.card = (v 0).gcd (v 1) - 1 := by
  obtain ⟨Scl, hScl_mem, hScl_card⟩ := card_lattice_segment_closed v hv
  have h0_mem : (0 : Fin 2 → ℤ) ∈ Scl :=
    (hScl_mem 0).mpr ⟨0, le_rfl, zero_le_one, fun j => by simp⟩
  have hv_mem : v ∈ Scl :=
    (hScl_mem v).mpr ⟨1, zero_le_one, le_rfl, fun j => by simp⟩
  have h0_ne_v : (0 : Fin 2 → ℤ) ≠ v := hv.symm
  let S := (Scl.erase 0).erase v
  have hv_mem' : v ∈ Scl.erase 0 := Finset.mem_erase.mpr ⟨hv, hv_mem⟩
  have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv (funext fun j => by fin_cases j <;> simp [hall.left, hall.right])
  have hg_pos : 0 < (v 0).gcd (v 1) := by
    rcases hv_or with h0 | h1
    · exact Int.gcd_pos_of_ne_zero_left (v 1) h0
    · exact Int.gcd_pos_of_ne_zero_right (v 0) h1
  refine ⟨S, fun w => ?_, ?_⟩
  · simp only [S, Finset.mem_erase, hScl_mem]
    constructor
    · rintro ⟨hwv, hw0, c, hc0, hc1, hweq⟩
      have hc_ne0 : c ≠ 0 := fun h0 => hw0 (funext fun j => by
        have := hweq j; rw [h0, zero_mul] at this; exact_mod_cast this)
      have hc_ne1 : c ≠ 1 := fun h1 => hwv (funext fun j => by
        have := hweq j; rw [h1, one_mul] at this; exact_mod_cast this)
      exact ⟨c, lt_of_le_of_ne hc0 hc_ne0.symm, lt_of_le_of_ne hc1 hc_ne1, hweq⟩
    · rintro ⟨c, hc0, hc1, hweq⟩
      refine ⟨fun hwv => ?_, fun hw0 => ?_, c, hc0.le, hc1.le, hweq⟩
      · rcases hv_or with hne0 | hne1
        · have h := hweq 0; rw [hwv] at h
          have hvQ : (v 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hne0
          have hc1' : c = 1 := mul_right_cancel₀ hvQ (by linarith)
          linarith
        · have h := hweq 1; rw [hwv] at h
          have hvQ : (v 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hne1
          have hc1' : c = 1 := mul_right_cancel₀ hvQ (by linarith)
          linarith
      · rcases hv_or with hne0 | hne1
        · have h := hweq 0; rw [hw0] at h
          have hvQ : (v 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hne0
          have hc0' : c = 0 := mul_right_cancel₀ hvQ (by simpa using h.symm)
          linarith
        · have h := hweq 1; rw [hw0] at h
          have hvQ : (v 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hne1
          have hc0' : c = 0 := mul_right_cancel₀ hvQ (by simpa using h.symm)
          linarith
  · rw [Finset.card_erase_of_mem hv_mem', Finset.card_erase_of_mem h0_mem, hScl_card]
    omega

/-- Exact 2D Pick's Theorem (Pick 1899) for every nondegenerate lattice triangle
`conv{p₀, p₁, p₂} ⊂ ℚ²`. -/
theorem pick_lattice_triangle (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (triangleBdryPts p₀ p₁ p₂).card =
      (p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1) +
        (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) ∧
    ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)).natAbs + 2 =
      2 * (triangleIntPts p₀ p₁ p₂).card + (triangleBdryPts p₀ p₁ p₂).card := by
  let v₁ : Fin 2 → ℤ := fun j => p₁ j - p₀ j
  let v₂ : Fin 2 → ℤ := fun j => p₂ j - p₀ j
  let v₃ : Fin 2 → ℤ := fun j => p₂ j - p₁ j
  let V : Fin 2 → Fin 2 → ℤ := ![v₁, v₂]
  have hv₁_ne : v₁ ≠ 0 := fun h0 => by
    have h00 : p₁ 0 - p₀ 0 = 0 := congrFun h0 0
    have h01 : p₁ 1 - p₀ 1 = 0 := congrFun h0 1
    apply hdet; rw [h00, h01]; ring
  have hv₂_ne : v₂ ≠ 0 := fun h0 => by
    have h00 : p₂ 0 - p₀ 0 = 0 := congrFun h0 0
    have h01 : p₂ 1 - p₀ 1 = 0 := congrFun h0 1
    apply hdet; rw [h00, h01]; ring
  have hv₃_ne : v₃ ≠ 0 := fun h0 => by
    have h00 : p₂ 0 = p₁ 0 := sub_eq_zero.mp (congrFun h0 0)
    have h01 : p₂ 1 = p₁ 1 := sub_eq_zero.mp (congrFun h0 1)
    apply hdet; rw [h00, h01]; ring
  have hV_det : V 0 0 * V 1 1 - V 0 1 * V 1 0 =
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) := rfl
  have hrk : generatorRank V = 2 := by
    have huniv_eq : (univ : Finset (Fin 2)) = {0, 1} := by
      ext i; fin_cases i <;> simp
    have hmg : minorGcd V univ ≠ 0 := by
      rw [huniv_eq, minorGcd_pair_fin2 V (by decide : (0 : Fin 2) < 1), hV_det]
      exact Int.natAbs_ne_zero.mpr hdet
    have hli := (minorGcd_ne_zero_iff_linearIndependent V univ).mp hmg
    obtain ⟨hle, hmax, _⟩ := generatorRank_spec V
    have hge := hmax univ hli
    simp only [Finset.card_univ, Fintype.card_fin] at hge
    omega
  have hzon := pick_zonogon V hrk (t := 1) le_rfl
  have harea : (∑ p ∈ univ.filter (fun p : Fin 2 × Fin 2 => p.fst < p.snd),
      (V p.fst 0 * V p.snd 1 - V p.fst 1 * V p.snd 0).natAbs) =
      ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)).natAbs := by
    have hfilt : univ.filter (fun p : Fin 2 × Fin 2 => p.fst < p.snd) = {(0, 1)} := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
    rw [hfilt, Finset.sum_singleton, hV_det]
  have hperim : (∑ k : Fin 2, (V k 0).gcd (V k 1)) =
      (p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1) := by
    rw [Fin.sum_univ_two]; rfl
  let g₁ := (v₁ 0).gcd (v₁ 1)
  let g₂ := (v₂ 0).gcd (v₂ 1)
  let g₃ := (v₃ 0).gcd (v₃ 1)
  have hg₃_pos : 0 < g₃ := by
    by_contra h0
    have h0' : g₃ = 0 := by omega
    have hpair := Int.gcd_eq_zero_iff.mp h0'
    exact hv₃_ne (funext fun j => by fin_cases j <;> simp [hpair.left, hpair.right])
  have hZ_b : (zonotopeLatticePts V 1).card - (zonotopeRelIntLatticePts V 1).card =
      2 * (g₁ + g₂) := by
    have h1 := hzon.left
    rw [hperim] at h1
    simpa [g₁, g₂, v₁, v₂] using h1
  have hZ_pick : 2 * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)).natAbs + 2 =
      2 * (zonotopeRelIntLatticePts V 1).card +
        ((zonotopeLatticePts V 1).card - (zonotopeRelIntLatticePts V 1).card) := by
    have h2 := hzon.right
    rw [harea] at h2
    simpa using h2
  -- Unique rational coordinates for w ∈ ℚ² in basis {v₁, v₂}
  let det : ℤ := (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)
  have hdetQ : (det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  let coord1 (w : Fin 2 → ℤ) : ℚ := ((w 0 * v₂ 1 - w 1 * v₂ 0 : ℤ) : ℚ) / (det : ℚ)
  let coord2 (w : Fin 2 → ℤ) : ℚ := ((v₁ 0 * w 1 - v₁ 1 * w 0 : ℤ) : ℚ) / (det : ℚ)
  have hcoord_iff : ∀ (w : Fin 2 → ℤ) (a b : ℚ),
      (∀ j : Fin 2, (w j : ℚ) = a * (v₁ j : ℚ) + b * (v₂ j : ℚ)) ↔
      (a = coord1 w ∧ b = coord2 w) := by
    intro w a b
    constructor
    · intro hw
      have h0 := hw 0
      have h1 := hw 1
      dsimp only [v₁, v₂] at h0 h1
      push_cast at h0 h1
      refine ⟨?_, ?_⟩
      · rw [eq_div_iff hdetQ]; dsimp only [det, v₁, v₂]; push_cast
        linear_combination -(p₂ 1 - p₀ 1 : ℚ) * h0 + (p₂ 0 - p₀ 0 : ℚ) * h1
      · rw [eq_div_iff hdetQ]; dsimp only [det, v₁, v₂]; push_cast
        linear_combination (p₁ 1 - p₀ 1 : ℚ) * h0 - (p₁ 0 - p₀ 0 : ℚ) * h1
    · rintro ⟨rfl, rfl⟩ j
      fin_cases j
      · apply mul_right_cancel₀ hdetQ
        dsimp only [coord1, coord2]
        field_simp [hdetQ]
        dsimp only [det, v₁, v₂]; push_cast; ring
      · apply mul_right_cancel₀ hdetQ
        dsimp only [coord1, coord2]
        field_simp [hdetQ]
        dsimp only [det, v₁, v₂]; push_cast; ring
  have hZint_iff : ∀ w : Fin 2 → ℤ, w ∈ zonotopeRelIntLatticePts V 1 ↔
      0 < coord1 w ∧ coord1 w < 1 ∧ 0 < coord2 w ∧ coord2 w < 1 := by
    intro w
    rw [(mem_zonotopeLatticePts_iff V 1 w).right]
    constructor
    · rintro ⟨lam, hlam, heq⟩
      have hrep : ∀ j : Fin 2, (w j : ℚ) = lam 0 * (v₁ j : ℚ) + lam 1 * (v₂ j : ℚ) := by
        intro j; simpa [V, Fin.sum_univ_two] using heq j
      obtain ⟨h1, h2⟩ := (hcoord_iff w (lam 0) (lam 1)).mp hrep
      rw [← h1, ← h2]
      exact ⟨(hlam 0).left, by simpa using (hlam 0).right,
             (hlam 1).left, by simpa using (hlam 1).right⟩
    · rintro ⟨h1l, h1r, h2l, h2r⟩
      refine ⟨![coord1 w, coord2 w], fun i => ?_, fun j => ?_⟩
      · fin_cases i
        · exact ⟨h1l, by simpa using h1r⟩
        · exact ⟨h2l, by simpa using h2r⟩
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, V]
        exact (hcoord_iff w (coord1 w) (coord2 w)).mpr ⟨rfl, rfl⟩ j
  have hbary_iff : ∀ (z : Fin 2 → ℤ) (a b c : ℚ), a + b + c = 1 →
      ((∀ j : Fin 2, (z j : ℚ) = a * (p₀ j : ℚ) + b * (p₁ j : ℚ) + c * (p₂ j : ℚ)) ↔
        (b = coord1 (z - p₀) ∧ c = coord2 (z - p₀))) := by
    intro z a b c habc
    rw [← hcoord_iff (z - p₀) b c]
    refine forall_congr' fun j => ?_
    have ha : a = 1 - b - c := by linarith
    simp only [Pi.sub_apply, Int.cast_sub, v₁, v₂, ha]
    constructor <;> intro h <;> linarith
  have hTint_iff : ∀ z : Fin 2 → ℤ, z ∈ triangleIntPts p₀ p₁ p₂ ↔
      0 < coord1 (z - p₀) ∧ 0 < coord2 (z - p₀) ∧ coord1 (z - p₀) + coord2 (z - p₀) < 1 := by
    intro z
    rw [(mem_trianglePts_iff p₀ p₁ p₂ hdet z).left]
    constructor
    · rintro ⟨a, b, c, ha, hb, hc, habc, heq⟩
      obtain ⟨rfl, rfl⟩ := (hbary_iff z a b c habc).mp heq
      exact ⟨hb, hc, by linarith⟩
    · rintro ⟨hb, hc, hsum⟩
      exact ⟨1 - coord1 (z - p₀) - coord2 (z - p₀), coord1 (z - p₀), coord2 (z - p₀),
        by linarith, hb, hc, by ring, (hbary_iff z _ _ _ (by ring)).mpr ⟨rfl, rfl⟩⟩
  have hTcl_iff : ∀ z : Fin 2 → ℤ, InTriangle p₀ p₁ p₂ z ↔
      0 ≤ coord1 (z - p₀) ∧ 0 ≤ coord2 (z - p₀) ∧ coord1 (z - p₀) + coord2 (z - p₀) ≤ 1 := by
    intro z
    constructor
    · rintro ⟨a, b, c, ha, hb, hc, habc, heq⟩
      obtain ⟨rfl, rfl⟩ := (hbary_iff z a b c habc).mp heq
      exact ⟨hb, hc, by linarith⟩
    · rintro ⟨hb, hc, hsum⟩
      exact ⟨1 - coord1 (z - p₀) - coord2 (z - p₀), coord1 (z - p₀), coord2 (z - p₀),
        by linarith, hb, hc, by ring, (hbary_iff z _ _ _ (by ring)).mpr ⟨rfl, rfl⟩⟩
  -- Step 1: Partition zonotopeRelIntLatticePts V 1 into lower triangle, upper triangle, open diag
  obtain ⟨S3_open, hS3_open_mem, hS3_open_card⟩ := card_lattice_segment_open v₃ hv₃_ne
  let Zint := zonotopeRelIntLatticePts V 1
  let Zlo := Zint.filter fun w => coord1 w + coord2 w < 1
  let Zeq := Zint.filter fun w => coord1 w + coord2 w = 1
  let Zhi := Zint.filter fun w => 1 < coord1 w + coord2 w
  have hZint_part : Zint.card = Zlo.card + Zeq.card + Zhi.card := by
    have hunion : Zint = (Zlo ∪ Zeq) ∪ Zhi := by
      ext w
      simp only [Finset.mem_union, Zlo, Zeq, Zhi, Finset.mem_filter]
      constructor
      · intro hw
        rcases lt_trichotomy (coord1 w + coord2 w) 1 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hw, hlt⟩)
        · exact Or.inl (Or.inr ⟨hw, heq⟩)
        · exact Or.inr ⟨hw, hgt⟩
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    rw [hunion, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · rw [Finset.disjoint_filter]; intro w _ h1 h2; linarith
    · rw [Finset.disjoint_left]
      intro w h12 h3
      simp only [Finset.mem_union, Zlo, Zeq, Zhi, Finset.mem_filter] at h12 h3
      rcases h12 with ⟨_, hlt⟩ | ⟨_, heq⟩ <;> linarith [h3.right]
  have hZlo_card : Zlo.card = (triangleIntPts p₀ p₁ p₂).card := by
    refine Finset.card_bij (fun w _ => p₀ + w) ?_ ?_ ?_
    · intro w hw
      simp only [Zlo, Finset.mem_filter, Zint, hZint_iff] at hw
      rw [hTint_iff]
      have hsub : p₀ + w - p₀ = w := add_sub_cancel_left p₀ w
      rw [hsub]
      exact ⟨hw.left.left, hw.left.right.right.left, hw.right⟩
    · intro w₁ _ w₂ _ h; exact add_left_cancel h
    · intro z hz
      rw [hTint_iff] at hz
      refine ⟨z - p₀, ?_, add_sub_cancel p₀ z⟩
      simp only [Zlo, Finset.mem_filter, Zint, hZint_iff]
      exact ⟨⟨hz.left, by linarith, hz.right.left, by linarith⟩, hz.right.right⟩
  have hflip_coord : ∀ w : Fin 2 → ℤ,
      coord1 (v₁ + v₂ - w) = 1 - coord1 w ∧ coord2 (v₁ + v₂ - w) = 1 - coord2 w := fun w => by
    have hrep : ∀ j : Fin 2, ((v₁ + v₂ - w) j : ℚ) =
        (1 - coord1 w) * (v₁ j : ℚ) + (1 - coord2 w) * (v₂ j : ℚ) := by
      intro j
      have hj := (hcoord_iff w (coord1 w) (coord2 w)).mpr ⟨rfl, rfl⟩ j
      simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
      linarith
    have h := (hcoord_iff (v₁ + v₂ - w) (1 - coord1 w) (1 - coord2 w)).mp hrep
    exact ⟨h.left.symm, h.right.symm⟩
  have hZhi_card : Zhi.card = Zlo.card := by
    refine Finset.card_bij (fun w _ => v₁ + v₂ - w) ?_ ?_ ?_
    · intro w hw
      simp only [Zhi, Finset.mem_filter, Zint, hZint_iff] at hw
      simp only [Zlo, Finset.mem_filter, Zint, hZint_iff, (hflip_coord w).left,
        (hflip_coord w).right]
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
    · intro w₁ _ w₂ _ h
      have h1 := congrArg (fun u => v₁ + v₂ - u) h
      simpa using h1
    · intro w hw
      simp only [Zlo, Finset.mem_filter, Zint, hZint_iff] at hw
      refine ⟨v₁ + v₂ - w, ?_, by simp⟩
      simp only [Zhi, Finset.mem_filter, Zint, hZint_iff, (hflip_coord w).left,
        (hflip_coord w).right]
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
  have hZeq_card : Zeq.card = g₃ - 1 := by
    rw [← hS3_open_card]
    refine Finset.card_bij (fun w _ => w - v₁) ?_ ?_ ?_
    · intro w hw
      simp only [Zeq, Finset.mem_filter, Zint, hZint_iff] at hw
      rw [hS3_open_mem]
      refine ⟨coord2 w, hw.left.right.right.left, hw.left.right.right.right, fun j => ?_⟩
      have hj := (hcoord_iff w (coord1 w) (coord2 w)).mpr ⟨rfl, rfl⟩ j
      have h1 : coord1 w = 1 - coord2 w := by linarith [hw.right]
      rw [h1] at hj
      simp only [Pi.sub_apply, Int.cast_sub, v₁, v₂, v₃] at hj ⊢
      linarith
    · intro w₁ _ w₂ _ h; exact sub_left_inj.mp h
    · intro u hu
      rw [hS3_open_mem] at hu
      obtain ⟨c, hc0, hc1, hu_eq⟩ := hu
      refine ⟨v₁ + u, ?_, add_sub_cancel_left v₁ u⟩
      simp only [Zeq, Finset.mem_filter, Zint, hZint_iff]
      have hrep : ∀ j : Fin 2, ((v₁ + u) j : ℚ) =
          (1 - c) * (v₁ j : ℚ) + c * (v₂ j : ℚ) := by
        intro j
        have hj := hu_eq j
        simp only [Pi.add_apply, Int.cast_add, v₁, v₂, v₃] at hj ⊢
        push_cast at hj ⊢
        linarith
      obtain ⟨h1, h2⟩ := (hcoord_iff (v₁ + u) (1 - c) c).mp hrep
      rw [← h1, ← h2]
      exact ⟨⟨by linarith, by linarith, hc0, hc1⟩, by ring⟩
  have hZint_eq : (zonotopeRelIntLatticePts V 1).card =
      2 * (triangleIntPts p₀ p₁ p₂).card + (g₃ - 1) := by
    change Zint.card = _
    rw [hZint_part, hZhi_card, hZlo_card, hZeq_card]
    omega
  -- Step 2: Count triangleBdryPts p₀ p₁ p₂ = g₁ + g₂ + g₃
  obtain ⟨S1_cl, hS1_cl_mem, hS1_cl_card⟩ := card_lattice_segment_closed v₁ hv₁_ne
  obtain ⟨S2_cl, hS2_cl_mem, hS2_cl_card⟩ := card_lattice_segment_closed v₂ hv₂_ne
  let B := triangleBdryPts p₀ p₁ p₂
  let B_diag := B.filter fun z => 0 < coord1 (z - p₀) ∧ 0 < coord2 (z - p₀)
  let B_sides := B.filter fun z => ¬ (0 < coord1 (z - p₀) ∧ 0 < coord2 (z - p₀))
  have hB_split : B.card = B_diag.card + B_sides.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      by_cases h : 0 < coord1 (z - p₀) ∧ 0 < coord2 (z - p₀)
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hB_diag_card : B_diag.card = g₃ - 1 := by
    rw [← hS3_open_card]
    refine Finset.card_bij (fun z _ => z - p₁) ?_ ?_ ?_
    · intro z hz
      simp only [B_diag, Finset.mem_filter, B, (mem_trianglePts_iff p₀ p₁ p₂ hdet z).right,
        hTcl_iff, (mem_trianglePts_iff p₀ p₁ p₂ hdet z).left.symm, hTint_iff] at hz
      have hsum1 : coord1 (z - p₀) + coord2 (z - p₀) = 1 := by
        have hle := hz.left.left.right.right
        have hnotlt : ¬ coord1 (z - p₀) + coord2 (z - p₀) < 1 := fun hlt =>
          hz.left.right ⟨hz.right.left, hz.right.right, hlt⟩
        linarith
      rw [hS3_open_mem]
      refine ⟨coord2 (z - p₀), hz.right.right, by linarith [hz.right.left], fun j => ?_⟩
      have hj := (hcoord_iff (z - p₀) (coord1 (z - p₀)) (coord2 (z - p₀))).mpr ⟨rfl, rfl⟩ j
      have h1 : coord1 (z - p₀) = 1 - coord2 (z - p₀) := by linarith
      rw [h1] at hj
      simp only [Pi.sub_apply, Int.cast_sub, v₁, v₂, v₃] at hj ⊢
      linarith
    · intro z₁ _ z₂ _ h; exact sub_left_inj.mp h
    · intro u hu
      rw [hS3_open_mem] at hu
      obtain ⟨c, hc0, hc1, hu_eq⟩ := hu
      refine ⟨p₁ + u, ?_, add_sub_cancel_left p₁ u⟩
      simp only [B_diag, Finset.mem_filter, B, (mem_trianglePts_iff p₀ p₁ p₂ hdet _).right,
        hTcl_iff, (mem_trianglePts_iff p₀ p₁ p₂ hdet _).left.symm, hTint_iff]
      have hrep : ∀ j : Fin 2, ((p₁ + u - p₀) j : ℚ) =
          (1 - c) * (v₁ j : ℚ) + c * (v₂ j : ℚ) := by
        intro j
        have hj := hu_eq j
        simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, v₁, v₂, v₃] at hj ⊢
        linarith
      obtain ⟨h1, h2⟩ := (hcoord_iff (p₁ + u - p₀) (1 - c) c).mp hrep
      rw [← h1, ← h2]
      refine ⟨⟨⟨by linarith, hc0.le, by linarith⟩, fun h => by linarith [h.right.right]⟩,
        by linarith, hc0⟩
  have hB_sides_eq : B_sides = S1_cl.image (fun w => p₀ + w) ∪ S2_cl.image (fun w => p₀ + w) := by
    ext z
    simp only [B_sides, Finset.mem_filter, B, (mem_trianglePts_iff p₀ p₁ p₂ hdet z).right,
      hTcl_iff, (mem_trianglePts_iff p₀ p₁ p₂ hdet z).left.symm, hTint_iff, Finset.mem_union,
      Finset.mem_image, hS1_cl_mem, hS2_cl_mem]
    constructor
    · rintro ⟨⟨⟨h1, h2, hsum⟩, _⟩, hnot⟩
      have hor : coord1 (z - p₀) = 0 ∨ coord2 (z - p₀) = 0 := by
        by_contra hne
        push Not at hne
        exact hnot ⟨lt_of_le_of_ne h1 hne.left.symm, lt_of_le_of_ne h2 hne.right.symm⟩
      rcases hor with hc1 | hc2
      · right
        refine ⟨z - p₀, ⟨coord2 (z - p₀), h2, by linarith, fun j => ?_⟩, add_sub_cancel p₀ z⟩
        have hj := (hcoord_iff (z - p₀) (coord1 (z - p₀)) (coord2 (z - p₀))).mpr ⟨rfl, rfl⟩ j
        rw [hc1, zero_mul, zero_add] at hj
        exact hj
      · left
        refine ⟨z - p₀, ⟨coord1 (z - p₀), h1, by linarith, fun j => ?_⟩, add_sub_cancel p₀ z⟩
        have hj := (hcoord_iff (z - p₀) (coord1 (z - p₀)) (coord2 (z - p₀))).mpr ⟨rfl, rfl⟩ j
        rw [hc2, zero_mul, add_zero] at hj
        exact hj
    · rintro (⟨w, ⟨c, hc0, hc1, hweq⟩, rfl⟩ | ⟨w, ⟨c, hc0, hc1, hweq⟩, rfl⟩)
      · have hsub : p₀ + w - p₀ = w := add_sub_cancel_left p₀ w
        rw [hsub]
        have hrep : ∀ j : Fin 2, (w j : ℚ) = c * (v₁ j : ℚ) + 0 * (v₂ j : ℚ) := fun j => by
          rw [zero_mul, add_zero]; exact hweq j
        obtain ⟨h1, h2⟩ := (hcoord_iff w c 0).mp hrep
        rw [← h1, ← h2]
        exact ⟨⟨⟨hc0, le_rfl, by linarith⟩, fun h => by linarith [h.right.left]⟩,
          fun h => by linarith [h.right]⟩
      · have hsub : p₀ + w - p₀ = w := add_sub_cancel_left p₀ w
        rw [hsub]
        have hrep : ∀ j : Fin 2, (w j : ℚ) = 0 * (v₁ j : ℚ) + c * (v₂ j : ℚ) := fun j => by
          rw [zero_mul, zero_add]; exact hweq j
        obtain ⟨h1, h2⟩ := (hcoord_iff w 0 c).mp hrep
        rw [← h1, ← h2]
        exact ⟨⟨⟨le_rfl, hc0, by linarith⟩, fun h => by linarith [h.left]⟩,
          fun h => by linarith [h.left]⟩
  have hB_sides_inter :
      S1_cl.image (fun w => p₀ + w) ∩ S2_cl.image (fun w => p₀ + w) = {p₀} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, hS1_cl_mem, hS2_cl_mem, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨w₁, ⟨c₁, _, _, hw₁⟩, rfl⟩, ⟨w₂, ⟨c₂, _, _, hw₂⟩, hweq⟩⟩
      have hw : w₂ = w₁ := add_left_cancel hweq
      subst hw
      have hrep1 : ∀ j : Fin 2, (w₂ j : ℚ) = c₁ * (v₁ j : ℚ) + 0 * (v₂ j : ℚ) := fun j => by
        rw [zero_mul, add_zero]; exact hw₁ j
      have hrep2 : ∀ j : Fin 2, (w₂ j : ℚ) = 0 * (v₁ j : ℚ) + c₂ * (v₂ j : ℚ) := fun j => by
        rw [zero_mul, zero_add]; exact hw₂ j
      obtain ⟨h1, _⟩ := (hcoord_iff w₂ c₁ 0).mp hrep1
      obtain ⟨h2, _⟩ := (hcoord_iff w₂ 0 c₂).mp hrep2
      have hc1_0 : c₁ = 0 := h1.trans h2.symm
      have hw0 : w₂ = 0 := funext fun j => by
        have := hw₁ j; rw [hc1_0, zero_mul] at this; exact_mod_cast this
      rw [hw0, add_zero]
    · rintro rfl
      exact ⟨⟨0, ⟨0, le_rfl, zero_le_one, fun j => by simp⟩, add_zero _⟩,
             ⟨0, ⟨0, le_rfl, zero_le_one, fun j => by simp⟩, add_zero _⟩⟩
  have hB_sides_card : B_sides.card = g₁ + g₂ + 1 := by
    have hinc := Finset.card_union_add_card_inter
      (S1_cl.image fun w => p₀ + w) (S2_cl.image fun w => p₀ + w)
    rw [← hB_sides_eq, hB_sides_inter, Finset.card_singleton,
      Finset.card_image_of_injective _ (add_right_injective p₀),
      Finset.card_image_of_injective _ (add_right_injective p₀),
      hS1_cl_card, hS2_cl_card] at hinc
    omega
  have hB_card : (triangleBdryPts p₀ p₁ p₂).card = g₁ + g₂ + g₃ := by
    change B.card = _
    rw [hB_split, hB_diag_card, hB_sides_card]
    omega
  refine ⟨hB_card, ?_⟩
  omega

end Cslib.Combinatorics.OrderedFieldConvexity
