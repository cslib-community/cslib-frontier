/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

assert_not_exists Real

/-!
# Verification tests for `OrderedFieldTverbergAndZonotopeEhrhart`

Concrete non-vacuity checks, `assert_not_exists Real` verification, and computable `decide` checks
on `InZonotope`, `InZonotopeRelInt`, `zonotopeLatticePts`, `zonotopeRelIntLatticePts`,
`triangleIntPts`, and `triangleBdryPts`.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.Convexity.TverbergEhrhart

open Cslib.Combinatorics.OrderedFieldConvexity

/-! ### Part I: Ordered-Field Discrete Convexity Non-Vacuity Checks -/

/-- Wolfe minimum-squared-distance projection onto a simplex in `ℚ²`. -/
example :
    let v : Fin 3 → Fin 2 → ℚ := ![![0, 0], ![1, 0], ![0, 1]]
    let p : Fin 2 → ℚ := ![2, 2]
    ∃ q : Fin 2 → ℚ, InIndexedHull v Finset.univ q ∧
      (∀ i : Fin 3, dotProduct (q - p) (q - p) ≤ dotProduct (q - p) (v i - p)) ∧
      ∀ y : Fin 2 → ℚ, InIndexedHull v Finset.univ y →
        dotProduct (q - p) (q - p) ≤ dotProduct (y - p) (y - p) :=
  exists_simplex_min_sqDist (K := ℚ) (d := 2) (k := 3) (by decide)
    ![![0, 0], ![1, 0], ![0, 1]] ![2, 2]

/-- Kirchberger separation (`.left` AND `.right` on a 5-point configuration `|A ∪ B| = 5 ≥ d + 3`
at `d = 2`) paired with `d + 1` sharpness over `ℚ`. -/
example :
    let A : Finset (Fin 2 → ℚ) := {![0, 0], ![0, 1], ![0, 2]}
    let B : Finset (Fin 2 → ℚ) := {![2, 0], ![2, 1]}
    5 ≤ (A ∪ B).card ∧
    StrictlySeparated A B ∧
    Disjoint (convexHull ℚ (A : Set (Fin 2 → ℚ))) (convexHull ℚ (B : Set (Fin 2 → ℚ))) ∧
    ∃ A' B' : Finset (Fin 2 → ℚ), ¬ StrictlySeparated A' B' ∧
      ∀ S ⊆ A' ∪ B', S.card ≤ 3 → StrictlySeparated (A' ∩ S) (B' ∩ S) := by
  intro A B
  have hcard : 5 ≤ (A ∪ B).card := by decide
  have hsub : ∀ S ⊆ A ∪ B, S.card ≤ 2 + 2 → StrictlySeparated (A ∩ S) (B ∩ S) := by
    intro S _ _
    refine ⟨![1, 0], 1, fun x hx => ?_, fun y hy => ?_⟩
    · have hxA : x ∈ A := (Finset.mem_inter.mp hx).left
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl <;> norm_num [dotProduct, Fin.sum_univ_two]
    · have hyB : y ∈ B := (Finset.mem_inter.mp hy).left
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hyB
      rcases hyB with rfl | rfl <;> norm_num [dotProduct, Fin.sum_univ_two]
  have hsep : StrictlySeparated A B := (kirchberger_separation (K := ℚ) (d := 2) A B).right.mpr hsub
  have hdisj : Disjoint (convexHull ℚ (A : Set (Fin 2 → ℚ)))
      (convexHull ℚ (B : Set (Fin 2 → ℚ))) :=
    (kirchberger_separation (K := ℚ) (d := 2) A B).left.mpr hsep
  exact ⟨hcard, hsep, hdisj,
    exists_not_strictlySeparated_with_all_sub_d_add_one ℚ (d := 2) (by decide)⟩

/-- Bárány Colorful Carathéodory on 3 concrete color classes in `ℚ²` containing the origin. -/
example :
    let C : Fin 3 → Set (Fin 2 → ℚ) :=
      ![{![1, 0], ![-1, 0]}, {![0, 1], ![0, -1]}, {![1, 1], ![-1, -1]}]
    ∃ (c : Fin 3 → Fin 2 → ℚ) (w : Fin 3 → ℚ),
      (∀ i, c i ∈ C i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (0 : Fin 2 → ℚ) = ∑ i, w i • c i := by
  intro C
  have hmid : ∀ x y : Fin 2 → ℚ,
      (1 / 2 : ℚ) • x + (1 / 2 : ℚ) • y ∈ convexHull ℚ ({x, y} : Set (Fin 2 → ℚ)) :=
    fun x y => convex_convexHull ℚ _ (subset_convexHull ℚ _ (by simp))
      (subset_convexHull ℚ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  refine colorful_caratheodory (K := ℚ) (d := 2) C 0 fun i => ?_
  fin_cases i
  · have h0 : (0 : Fin 2 → ℚ) = (1 / 2 : ℚ) • ![1, 0] + (1 / 2 : ℚ) • ![-1, 0] := by
      funext k; fin_cases k <;> norm_num
    rw [h0]; exact hmid ![1, 0] ![-1, 0]
  · have h0 : (0 : Fin 2 → ℚ) = (1 / 2 : ℚ) • ![0, 1] + (1 / 2 : ℚ) • ![0, -1] := by
      funext k; fin_cases k <;> norm_num
    rw [h0]; exact hmid ![0, 1] ![0, -1]
  · have h0 : (0 : Fin 2 → ℚ) = (1 / 2 : ℚ) • ![1, 1] + (1 / 2 : ℚ) • ![-1, -1] := by
      funext k; fin_cases k <;> norm_num
    rw [h0]; exact hmid ![1, 1] ![-1, -1]

/-- Composite `r = 6, d = 2` (`N = 16`) Tverberg partition on moment-curve points in `ℚ²`. -/
example :
    let p : Fin ((6 - 1) * (2 + 1) + 1) → Fin 2 → ℚ :=
      fun i => ![(i.val : ℚ), (i.val : ℚ) ^ 2]
    ∃ (P : Fin 6 → Finset (Fin ((6 - 1) * (2 + 1) + 1))) (z : Fin 2 → ℚ),
      (∀ k : Fin 6, (P k).Nonempty) ∧
      (∀ k₁ k₂ : Fin 6, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) ∧
      ∀ k : Fin 6, InIndexedHull p (P k) z :=
  tverberg_partition (K := ℚ) (d := 2) (r := 6) (by decide)
    (fun i => ![(i.val : ℚ), (i.val : ℚ) ^ 2])

/-- Strictly injective sharpness counterexample at `(r - 1)(d + 1) = 6` (`d = 2, r = 3`). -/
example :
    ∃ p : Fin ((3 - 1) * (2 + 1)) → Fin 2 → ℚ, Function.Injective p ∧
      ¬ ∃ (P : Fin 3 → Finset (Fin ((3 - 1) * (2 + 1)))) (z : Fin 2 → ℚ),
        (∀ k : Fin 3, (P k).Nonempty) ∧
        (∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) ∧
        ∀ k : Fin 3, InIndexedHull p (P k) z :=
  exists_injective_no_tverberg_partition ℚ (d := 2) (r := 3) (by decide) (by decide)

/-- Rado centerpoint on 7 concrete moment-curve points in `ℚ²` (`(7 + 2) / 3 = 3`). -/
example :
    let p : Fin 7 → Fin 2 → ℚ := fun i => ![(i.val : ℚ), (i.val : ℚ) ^ 2]
    ∃ c : Fin 2 → ℚ, ∀ (a : Fin 2 → ℚ) (γ : ℚ), dotProduct a c ≤ γ →
      3 ≤ (Finset.univ.filter fun i : Fin 7 => dotProduct a (p i) ≤ γ).card :=
  exists_rado_centerpoint (K := ℚ) (d := 2) (n := 7) (by decide)
    (fun i => ![(i.val : ℚ), (i.val : ℚ) ^ 2])

/-! ### Part II: Zonotope Ehrhart, Reciprocity, Computable `decide`, & 2D Pick Checks -/

/-- Computable `decide` checks on `InZonotope`, `InZonotopeRelInt`, `zonotopeFMFeasible`,
`zonotopeLatticePts`, `zonotopeRelIntLatticePts`, and `mem_zonotopeLatticePts_iff`. -/
example :
    let V : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![0, 1]]
    InZonotope V 2 ![1, 1] ∧ InZonotopeRelInt V 2 ![1, 1] ∧
    InZonotope V 2 ![2, 0] ∧ ¬ InZonotopeRelInt V 2 ![2, 0] ∧
    ¬ InZonotope V 2 ![3, 0] ∧
    zonotopeFMFeasible V 2 ![1, 1] true = true ∧
    (![1, 1] : Fin 2 → ℤ) ∈ zonotopeRelIntLatticePts V 2 ∧
    (![2, 0] : Fin 2 → ℤ) ∈ zonotopeLatticePts V 2 ∧
    (![2, 0] : Fin 2 → ℤ) ∉ zonotopeRelIntLatticePts V 2 ∧
    (zonotopeLatticePts V 1).card = 4 ∧
    (zonotopeRelIntLatticePts V 2).card = 1 := by
  intro V
  have h1 : InZonotope V 2 ![1, 1] := by decide +kernel
  have h2 : InZonotopeRelInt V 2 ![1, 1] := by decide +kernel
  have h3 : InZonotope V 2 ![2, 0] := by decide +kernel
  have h4 : ¬ InZonotopeRelInt V 2 ![2, 0] := by decide +kernel
  have h5 : ¬ InZonotope V 2 ![3, 0] := by decide +kernel
  have hfm : zonotopeFMFeasible V 2 ![1, 1] true = true :=
    (zonotopeFMFeasible_eq_true_iff V 2 ![1, 1] true).mpr h2
  exact ⟨h1, h2, h3, h4, h5, hfm,
    (mem_zonotopeLatticePts_iff V 2 ![1, 1]).right.mpr h2,
    (mem_zonotopeLatticePts_iff V 2 ![2, 0]).left.mpr h3,
    fun hm => h4 ((mem_zonotopeLatticePts_iff V 2 ![2, 0]).right.mp hm),
    by decide +kernel, by decide +kernel⟩

/-- Unimodular 3-generator 2D zonotope (`V = ![![1, 0], ![0, 1], ![1, 1]]`) witnessing
`IsUnimodularGenerators` and `card_zonotopeLatticePts_of_isUnimodular` (`1 + 3·2 + 3·2² = 19`). -/
example :
    let V : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1]]
    IsUnimodularGenerators V ∧ (zonotopeLatticePts V 2).card = 19 := by
  intro V
  let S : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}
  have hnot_univ : ¬ LinearIndependent ℚ
      (fun (i : (Finset.univ : Finset (Fin 3))) (j : Fin 2) => (V i.val j : ℚ)) := by
    intro hli
    have hdep := Fintype.linearIndependent_iff.mp hli
      (fun i => if i.val = 2 then (-1 : ℚ) else 1) ?_
    · have h0 := hdep ⟨0, Finset.mem_univ 0⟩
      norm_num at h0
    · funext j
      have hu : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 3))) =
          {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩, ⟨2, Finset.mem_univ 2⟩} := by decide
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hu, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      fin_cases j <;> norm_num [V]
  have hS_iff : ∀ I : Finset (Fin 3), I ∈ S ↔
      LinearIndependent ℚ (fun (i : I) (j : Fin 2) => (V i.val j : ℚ)) := by
    intro I
    have hcases : I ∈ S ∨ I = Finset.univ := by decide +revert
    constructor
    · intro hI
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (Finset.notMem_empty i.val i.property).elim
      · have hu : (Finset.univ : Finset ↥({0} : Finset (Fin 3))) = {⟨0, by decide⟩} := by decide
        rw [hu, Finset.sum_singleton] at h0
        simp only [V, Matrix.cons_val_zero, Int.cast_one, mul_one] at h0
        have hi : i = ⟨0, by decide⟩ := Subtype.ext (Finset.mem_singleton.mp i.property)
        rw [hi]; exact h0
      · have hu : (Finset.univ : Finset ↥({1} : Finset (Fin 3))) = {⟨1, by decide⟩} := by decide
        rw [hu, Finset.sum_singleton] at h1
        simp only [V, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_one, mul_one] at h1
        have hi : i = ⟨1, by decide⟩ := Subtype.ext (Finset.mem_singleton.mp i.property)
        rw [hi]; exact h1
      · have hu : (Finset.univ : Finset ↥({2} : Finset (Fin 3))) = {⟨2, by decide⟩} := by decide
        rw [hu, Finset.sum_singleton] at h0
        simp only [V, Matrix.cons_val, Int.cast_one, mul_one] at h0
        have hi : i = ⟨2, by decide⟩ := Subtype.ext (Finset.mem_singleton.mp i.property)
        rw [hi]; exact h0
      · have hu : (Finset.univ : Finset ↥({0, 1} : Finset (Fin 3))) =
            {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
        rw [hu, Finset.sum_pair (by decide)] at h0 h1
        simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
          mul_one, mul_zero, add_zero, zero_add] at h0 h1
        rcases i with ⟨i, hi⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      · have hu : (Finset.univ : Finset ↥({0, 2} : Finset (Fin 3))) =
            {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
        rw [hu, Finset.sum_pair (by decide)] at h0 h1
        simp only [V, Matrix.cons_val, Int.cast_one, Int.cast_zero,
          mul_one, mul_zero, zero_add] at h0 h1
        rcases i with ⟨i, hi⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · linarith
        · exact h1
      · have hu : (Finset.univ : Finset ↥({1, 2} : Finset (Fin 3))) =
            {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
        rw [hu, Finset.sum_pair (by decide)] at h0 h1
        simp only [V, Matrix.cons_val, Int.cast_one, Int.cast_zero,
          mul_one, mul_zero, zero_add] at h0 h1
        rcases i with ⟨i, hi⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · linarith
        · exact h0
    · intro hli
      rcases hcases with hI | rfl
      · exact hI
      · exact (hnot_univ hli).elim
  have hu : IsUnimodularGenerators V := by
    intro I hli
    have hI : I ∈ S := (hS_iff I).mpr hli
    have hmg1 : ∀ a : Fin 3, minorGcd V {a} = (V a 0).natAbs.gcd (V a 1).natAbs := by
      intro a
      unfold minorGcd
      have hfilt : (Finset.univ.filter fun C : Finset (Fin 2) =>
          C.card = ({a} : Finset (Fin 3)).card) = {{0}, {1}} := by
        ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_singleton,
          Finset.mem_insert, Finset.mem_singleton, Finset.card_eq_one]
        constructor
        · rintro ⟨x, rfl⟩; fin_cases x <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [hfilt, Finset.gcd_insert, Finset.gcd_singleton]
      have h01 : ∀ (c : Fin 2),
          (if h : ({c} : Finset (Fin 2)).card = ({a} : Finset (Fin 3)).card then
            (Matrix.of fun (r k : Fin ({a} : Finset (Fin 3)).card) =>
              V (({a} : Finset (Fin 3)).orderEmbOfFin rfl r)
                (({c} : Finset (Fin 2)).orderEmbOfFin h k)).det.natAbs
          else 0) = (V a c).natAbs := by
        intro c
        have hcard : ({c} : Finset (Fin 2)).card = ({a} : Finset (Fin 3)).card := by simp
        rw [dite_eq_left hcard]
        let e : Fin ({a} : Finset (Fin 3)).card ≃ Fin 1 := finCongr (Finset.card_singleton a)
        have hdet : (Matrix.of fun (r k : Fin ({a} : Finset (Fin 3)).card) =>
            V (({a} : Finset (Fin 3)).orderEmbOfFin rfl r)
              (({c} : Finset (Fin 2)).orderEmbOfFin hcard k)).det = V a c := by
          rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
          have ha_eq : ({a} : Finset (Fin 3)).orderEmbOfFin rfl (e.symm 0) = a :=
            Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
          have hc_eq : ({c} : Finset (Fin 2)).orderEmbOfFin hcard (e.symm 0) = c :=
            Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
          rw [ha_eq, hc_eq]
        rw [hdet]
      rw [h01 0, h01 1, normalize_eq]; rfl
    have hmg2 : ∀ {a b : Fin 3}, a < b →
        minorGcd V {a, b} = (V a 0 * V b 1 - V a 1 * V b 0).natAbs := by
      intro a b hab
      unfold minorGcd
      have hcard : ({a, b} : Finset (Fin 3)).card = 2 := Finset.card_pair hab.ne
      have hfilt : (Finset.univ.filter fun C : Finset (Fin 2) =>
          C.card = ({a, b} : Finset (Fin 3)).card) = {Finset.univ} := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard, Finset.mem_singleton]
        rw [← Finset.card_eq_iff_eq_univ]; simp
      rw [hfilt, Finset.gcd_singleton, normalize_eq]
      have hu2 : (Finset.univ : Finset (Fin 2)).card = ({a, b} : Finset (Fin 3)).card := by
        rw [hcard]; simp
      rw [dite_eq_left hu2]
      let e : Fin ({a, b} : Finset (Fin 3)).card ≃ Fin 2 := finCongr hcard
      have hab_emb : ∀ (r : Fin 2),
          ({a, b} : Finset (Fin 3)).orderEmbOfFin rfl (e.symm r) = ![a, b] r := by
        have hlt : ({a, b} : Finset (Fin 3)).orderEmbOfFin rfl (e.symm 0) <
            ({a, b} : Finset (Fin 3)).orderEmbOfFin rfl (e.symm 1) :=
          (({a, b} : Finset (Fin 3)).orderEmbOfFin rfl).strictMono (by
            change (e.symm 0).val < (e.symm 1).val; simp [e])
        have h0m := Finset.mem_insert.mp (Finset.orderEmbOfFin_mem _ rfl (e.symm 0))
        have h1m := Finset.mem_insert.mp (Finset.orderEmbOfFin_mem _ rfl (e.symm 1))
        have hpair : ({a, b} : Finset (Fin 3)).orderEmbOfFin rfl (e.symm 0) = a ∧
            ({a, b} : Finset (Fin 3)).orderEmbOfFin rfl (e.symm 1) = b := by
          rcases h0m with h0 | h0 <;> rcases h1m with h1 | h1
          · rw [h0, h1] at hlt; exact (lt_irrefl _ hlt).elim
          · exact ⟨h0, Finset.mem_singleton.mp h1⟩
          · rw [Finset.mem_singleton.mp h0, h1] at hlt; exact (lt_asymm hab hlt).elim
          · rw [Finset.mem_singleton.mp h0, Finset.mem_singleton.mp h1] at hlt
            exact (lt_irrefl _ hlt).elim
        intro r; fin_cases r
        · exact hpair.left
        · exact hpair.right
      have hu_emb : ∀ (c : Fin 2),
          (Finset.univ : Finset (Fin 2)).orderEmbOfFin hu2 (e.symm c) = c := by
        have hlt : (Finset.univ : Finset (Fin 2)).orderEmbOfFin hu2 (e.symm 0) <
            (Finset.univ : Finset (Fin 2)).orderEmbOfFin hu2 (e.symm 1) :=
          ((Finset.univ : Finset (Fin 2)).orderEmbOfFin hu2).strictMono (by
            change (e.symm 0).val < (e.symm 1).val; simp [e])
        have h0lt : ((Finset.univ : Finset (Fin 2)).orderEmbOfFin hu2 (e.symm 0)).val < 2 :=
          Fin.isLt _
        have h1lt : ((Finset.univ : Finset (Fin 2)).orderEmbOfFin hu2 (e.symm 1)).val < 2 :=
          Fin.isLt _
        intro c; fin_cases c
        · change (Finset.univ : Finset (Fin 2)).orderEmbOfFin hu2 (e.symm 0) = 0
          exact Fin.ext (by omega)
        · change (Finset.univ : Finset (Fin 2)).orderEmbOfFin hu2 (e.symm 1) = 1
          exact Fin.ext (by omega)
      have hdet : (Matrix.of fun (r c : Fin ({a, b} : Finset (Fin 3)).card) =>
          V (({a, b} : Finset (Fin 3)).orderEmbOfFin rfl r)
            ((Finset.univ : Finset (Fin 2)).orderEmbOfFin hu2 c)).det =
          V a 0 * V b 1 - V a 1 * V b 0 := by
        rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
          hab_emb, hu_emb, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hdet]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold minorGcd
      have hfilt : (Finset.univ.filter fun C : Finset (Fin 2) =>
          C.card = (∅ : Finset (Fin 3)).card) = {∅} := by
        ext C; simp [Finset.card_eq_zero]
      rw [hfilt, Finset.gcd_singleton, normalize_eq]
      split_ifs with h
      · have hempty : IsEmpty (Fin (∅ : Finset (Fin 3)).card) :=
          ⟨fun x => by have hx := x.isLt; simp at hx⟩
        rw [@Matrix.det_isEmpty _ _ _ _ _ hempty]; rfl
      · exact (h rfl).elim
    · rw [hmg1 0]; decide
    · rw [hmg1 1]; decide
    · rw [hmg1 2]; decide
    · rw [hmg2 (by decide : (0 : Fin 3) < 1)]; decide
    · rw [hmg2 (by decide : (0 : Fin 3) < 2)]; decide
    · rw [hmg2 (by decide : (1 : Fin 3) < 2)]; decide
  have hsum : ∑ I ∈ S, (2 : ℕ) ^ I.card = 19 := by decide
  refine ⟨hu, ?_⟩
  rw [card_zonotopeLatticePts_of_isUnimodular hu (by decide : 1 ≤ 2) hS_iff, hsum]

/-- Non-unimodular full-rank 2D zonotope (`V = ![![2, 0], ![1, 2]]`, `det = 4`, `rank = 2`):
exact `generatorRank_spec`, Ehrhart count, and Ehrhart–Macdonald reciprocity. -/
example :
    let V : Fin 2 → Fin 2 → ℤ := ![![2, 0], ![1, 2]]
    generatorRank V = 2 ∧
    ((zonotopeLatticePts V 1).card : ℤ) = (zonotopeEhrhartPoly V).eval 1 ∧
    ((zonotopeRelIntLatticePts V 1).card : ℤ) =
      (-1 : ℤ) ^ 2 * (zonotopeEhrhartPoly V).eval (-1) := by
  intro V
  have hli : LinearIndependent ℚ
      (fun (i : (Finset.univ : Finset (Fin 2))) (j : Fin 2) => (V i.val j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    have hu : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 2))) =
        {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} := by decide
    rw [hu, Finset.sum_pair (by decide)] at h0 h1
    simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat, Int.cast_zero,
      Int.cast_one, mul_zero, mul_one] at h0 h1
    have hc1 : c ⟨1, Finset.mem_univ 1⟩ = 0 := by linarith
    have hc0 : c ⟨0, Finset.mem_univ 0⟩ = 0 := by linarith
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact hc0
    · exact hc1
  obtain ⟨hle, hmax, _⟩ := generatorRank_spec V
  have hge := hmax Finset.univ hli
  simp only [Finset.card_univ, Fintype.card_fin] at hge
  have hrk : generatorRank V = 2 := by omega
  have hrec := card_zonotopeRelIntLatticePts_reciprocity V (t := 1) le_rfl
  rw [hrk] at hrec
  exact ⟨hrk, card_zonotopeLatticePts_eq_eval V le_rfl, hrec⟩

/-- Low-rank 3D zonotope (`V = ![![2, 0, 0], ![1, 2, 0]]`, `rank = 2 < d = 3`):
Ehrhart–Macdonald reciprocity holds with `(-1)^2 = +1`. -/
example :
    let V : Fin 2 → Fin 3 → ℤ := ![![2, 0, 0], ![1, 2, 0]]
    generatorRank V = 2 ∧
    ((zonotopeRelIntLatticePts V 2).card : ℤ) =
      (-1 : ℤ) ^ 2 * (zonotopeEhrhartPoly V).eval (-2) := by
  intro V
  have hli : LinearIndependent ℚ
      (fun (i : (Finset.univ : Finset (Fin 2))) (j : Fin 3) => (V i.val j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    have hu : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 2))) =
        {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} := by decide
    rw [hu, Finset.sum_pair (by decide)] at h0 h1
    simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat, Int.cast_zero,
      Int.cast_one, mul_zero, mul_one] at h0 h1
    have hc1 : c ⟨1, Finset.mem_univ 1⟩ = 0 := by linarith
    have hc0 : c ⟨0, Finset.mem_univ 0⟩ = 0 := by linarith
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact hc0
    · exact hc1
  obtain ⟨_, hmax, I, _, hIcard⟩ := generatorRank_spec V
  have hge := hmax Finset.univ hli
  have hle : I.card ≤ 2 := by
    calc I.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ I
      _ = 2 := by simp
  simp only [Finset.card_univ, Fintype.card_fin] at hge
  have hrk : generatorRank V = 2 := by omega
  have hrec := card_zonotopeRelIntLatticePts_reciprocity V (t := 2) (by decide)
  rw [hrk] at hrec
  exact ⟨hrk, hrec⟩

/-- Parallel + zero-generator 2D zonotope (`rank = 1`, `(-1)^1 = -1` sign in reciprocity). -/
example :
    let V : Fin 3 → Fin 2 → ℤ := ![![0, 0], ![2, 0], ![4, 0]]
    generatorRank V = 1 ∧
    ((zonotopeRelIntLatticePts V 1).card : ℤ) =
      (-1 : ℤ) ^ 1 * (zonotopeEhrhartPoly V).eval (-1) := by
  intro V
  have hli1 : LinearIndependent ℚ
      (fun (i : ({1} : Finset (Fin 3))) (j : Fin 2) => (V i.val j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have hu : (Finset.univ : Finset ↥({1} : Finset (Fin 3))) =
        {⟨1, Finset.mem_singleton_self 1⟩} := by decide
    rw [hu, Finset.sum_singleton] at h0
    simp only [V, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_ofNat] at h0
    have hc1 : c ⟨1, Finset.mem_singleton_self 1⟩ = 0 := by linarith
    rcases i with ⟨i, hi⟩
    have hi1 : i = 1 := Finset.mem_singleton.mp hi
    subst hi1
    exact hc1
  obtain ⟨_, hmax, I, hIli, hIcard⟩ := generatorRank_spec V
  have hge := hmax {1} hli1
  simp only [Finset.card_singleton] at hge
  have hle : I.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have hdep := Fintype.linearIndependent_iff.mp hIli
    let f : I → ℚ := fun x =>
      if x.val = a then (V b 0 : ℚ) else if x.val = b then -(V a 0 : ℚ) else 0
    have hzero_y : ∀ k : Fin 3, (V k 1 : ℚ) = 0 := by
      intro k; fin_cases k <;> simp [V]
    have hcomb : ∑ x : I, f x • (fun j : Fin 2 => (V x.val j : ℚ)) = 0 := by
      funext j
      fin_cases j
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change ∑ x : I, f x * (V x.val 0 : ℚ) = 0
        have hsub : ∑ x : I, f x * (V x.val 0 : ℚ) =
            ∑ x ∈ ({⟨a, ha⟩, ⟨b, hb⟩} : Finset I), f x * (V x.val 0 : ℚ) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          have hxa : x.val ≠ a := fun h => hx.left (Subtype.ext h)
          have hxb : x.val ≠ b := fun h => hx.right (Subtype.ext h)
          simp [f, hxa, hxb]
        rw [hsub, Finset.sum_pair (fun h => hab (congrArg Subtype.val h))]
        simp [f, hab.symm]
        ring
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change ∑ x : I, f x * (V x.val 1 : ℚ) = 0
        refine Finset.sum_eq_zero fun x _ => by rw [hzero_y x.val, mul_zero]
    have hall := hdep f hcomb
    have ha0 : (V b 0 : ℚ) = 0 := by
      have := hall ⟨a, ha⟩
      simpa [f] using this
    have hb0 : -(V a 0 : ℚ) = 0 := by
      have := hall ⟨b, hb⟩
      simpa [f, hab.symm] using this
    have hVa : V a 0 = 0 := by exact_mod_cast (neg_eq_zero.mp hb0)
    have hVb : V b 0 = 0 := by exact_mod_cast ha0
    fin_cases a <;> fin_cases b <;> simp [V] at hVa hVb hab
  have hrk : generatorRank V = 1 := by omega
  have hrec := card_zonotopeRelIntLatticePts_reciprocity V (t := 1) le_rfl
  rw [hrk] at hrec
  exact ⟨hrk, hrec⟩

/-- Concrete Pick check on a 3-generator non-unimodular zonogon at dilation `t = 2`. -/
example :
    let V : Fin 3 → Fin 2 → ℤ := ![![2, 0], ![0, 2], ![1, 1]]
    let iCnt := (zonotopeRelIntLatticePts V 2).card
    let bCnt := (zonotopeLatticePts V 2).card - iCnt
    bCnt = 20 ∧ 2 * 8 * 2 ^ 2 + 2 = 2 * iCnt + bCnt := by
  intro V iCnt bCnt
  have hli : LinearIndependent ℚ
      (fun (i : ({0, 1} : Finset (Fin 3))) (j : Fin 2) => (V i.val j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    have hu : (Finset.univ : Finset ↥({0, 1} : Finset (Fin 3))) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    rw [hu, Finset.sum_pair (by decide)] at h0 h1
    simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat, Int.cast_zero,
      mul_zero, add_zero, zero_add] at h0 h1
    have hc0 : c ⟨0, by decide⟩ = 0 := by linarith
    have hc1 : c ⟨1, by decide⟩ = 0 := by linarith
    rcases i with ⟨i, hi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hc0
    · exact hc1
  obtain ⟨hle, hmax, _⟩ := generatorRank_spec V
  have hge := hmax {0, 1} hli
  have hpair : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [hpair] at hge
  have hrk : generatorRank V = 2 := by omega
  have h := pick_zonogon V hrk (t := 2) (by decide)
  have hperim : 2 * 2 * (∑ k : Fin 3, (V k 0).gcd (V k 1)) = 20 := by decide
  have harea : (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.fst < p.snd),
      (V p.fst 0 * V p.snd 1 - V p.fst 1 * V p.snd 0).natAbs) = 8 := by decide
  rw [hperim, harea] at h
  exact h

/-- Concrete Pick check and `mem_trianglePts_iff` witnesses on BOTH a counterclockwise
(`det = +10`) and clockwise (`det = -10`) skewed lattice triangle, plus computable `decide`
confirmation of `i = 4, b = 4`. -/
example :
    let p₀ : Fin 2 → ℤ := ![0, 0]
    let p₁ : Fin 2 → ℤ := ![1, 3]
    let p₂ : Fin 2 → ℤ := ![4, 2]
    InTriangleInt p₀ p₁ p₂ ![1, 1] ∧
    (InTriangle p₀ p₁ p₂ ![0, 0] ∧ ¬ InTriangleInt p₀ p₁ p₂ ![0, 0]) ∧
    (triangleIntPts p₀ p₁ p₂).card = 4 ∧ (triangleBdryPts p₀ p₁ p₂).card = 4 ∧
    (triangleIntPts p₀ p₂ p₁).card = 4 ∧ (triangleBdryPts p₀ p₂ p₁).card = 4 ∧
    10 + 2 = 2 * (triangleIntPts p₀ p₁ p₂).card + (triangleBdryPts p₀ p₁ p₂).card := by
  intro p₀ p₁ p₂
  have hdet0 : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0 := by decide
  have hint : InTriangleInt p₀ p₁ p₂ ![1, 1] :=
    (mem_trianglePts_iff p₀ p₁ p₂ hdet0 ![1, 1]).left.mp (by decide)
  have hbdry : InTriangle p₀ p₁ p₂ ![0, 0] ∧ ¬ InTriangleInt p₀ p₁ p₂ ![0, 0] :=
    (mem_trianglePts_iff p₀ p₁ p₂ hdet0 ![0, 0]).right.mp (by decide)
  have hcw := pick_lattice_triangle p₀ p₁ p₂ hdet0
  have hdet : ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)).natAbs = 10 := by
    decide
  rw [hdet] at hcw
  exact ⟨hint, hbdry, by decide, by decide, by decide, by decide, hcw.right⟩

end CslibFrontierTests.Foundations.Combinatorics.Convexity.TverbergEhrhart
