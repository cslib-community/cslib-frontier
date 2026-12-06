/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns
import Mathlib.Data.Finset.Insert
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for Shelah's Hales–Jewett Theorem and Rado's Columns Condition

Zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`) client
tests covering every headline theorem and boundary case:
* computable evaluations of `shelahHJ`, `shelahVDW`, `deuberBound`, and `lastNonzeroBaseDigit`;
* Shelah's Hales–Jewett theorem, exact sharpness (`r = 1` and `k = 2`), van der Waerden, and
  Gallai–Witt (`0D` and `2D`);
* Deuber `(m, p, c)`-sets, Brauer common-difference APs, Folkman–Rado–Sanders, and exact Schur
  `S(2) = 5` vs. `4`;
* Rado's columns condition and single-equation `iff` on Schur (`x + y = z`), 3-AP (`x + y = 2z`),
  rational-span (`2x - 2y + z = 0`), zero-coefficient (`0·x + y - z = 0`), vacuous `s = 0`, 4-AP,
  and non-partition-regular negative controls (`2x = 0`, `0·x + y + z = 0`, `x + y = 3z` with
  single-prime obstruction).
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns

open Cslib.Combinatorics.RamseyAdditive

/-! ### 1. Exact computational thresholds and base-`p` digits -/

example : shelahHJ 1 5 = 1 ∧ shelahHJ 2 4 = 4 ∧ shelahHJ 3 1 = 1 ∧ shelahHJ 2 1 = 1 := by decide
example : shelahVDW 1 5 = 1 ∧ shelahVDW 2 4 = 5 ∧ shelahVDW 3 1 = 3 := by decide
example : deuberBound 0 3 4 2 = 4 ∧ deuberBound 1 2 1 1 = 27 := by decide

example : lastNonzeroBaseDigit 3 18 = 2 ∧ lastNonzeroBaseDigit 5 75 = 3 ∧
    lastNonzeroBaseDigit 7 49 = 1 := by
  simp [lastNonzeroBaseDigit.eq_def]

/-! ### 2. Hales–Jewett, sharpness, van der Waerden, and Gallai–Witt -/

example :
    ∃ (col : Fin 2) (L : Fin 2 → Fin 2 → Fin 2),
      IsCombLine L ∧ ∀ a : Fin 2, (if L a 0 = L a 1 then (0 : Fin 2) else 1) = col :=
  (hales_jewett_combLine (k := 2) (r := 2) (by decide) (by decide)).right
    (fun w : Fin 2 → Fin 2 => if w 0 = w 1 then 0 else 1)

example : shelahHJ 5 1 = 1 ∧ ¬ ∃ L : Fin 5 → Fin 0 → Fin 5, IsCombLine L :=
  hales_jewett_exact_sharpness.left 5 (by decide)

example : shelahHJ 2 4 = 4 ∧
    ∃ c : (Fin 3 → Fin 2) → Fin 4,
      ∀ L : Fin 2 → Fin 3 → Fin 2, IsCombLine L → c (L 0) ≠ c (L 1) :=
  hales_jewett_exact_sharpness.right 4 (by decide)

example :
    ∃ (col : Fin 3) (a d : ℕ) (hb : ∀ j : Fin 2, a + j.val * d < 4),
      1 ≤ d ∧ ∀ j : Fin 2, (![0, 1, 2, 0] : Fin 4 → Fin 3) ⟨a + j.val * d, hb j⟩ = col :=
  van_der_waerden_ap (k := 2) (r := 3) (by decide) (by decide) ![0, 1, 2, 0]

example : ∃ N : ℕ, 1 ≤ N ∧ ∀ c : (Fin 2 → Fin N) → Fin 2,
    ∃ (col : Fin 2) (a : Fin 2 → ℕ) (d : ℕ)
      (hb : ∀ v ∈ ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℕ)), ∀ j : Fin 2,
        a j + d * v j < N),
      1 ≤ d ∧ ∀ v (hv : v ∈ ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℕ))),
        c (fun j => ⟨a j + d * v j, hb v hv j⟩) = col :=
  gallai_witt_multidim (m := 2) (r := 2) (by decide)
    {![0, 0], ![1, 0], ![0, 1]} ⟨![0, 0], by simp⟩

example : ∃ N : ℕ, 1 ≤ N ∧ ∀ c : (Fin 0 → Fin N) → Fin 3,
    ∃ (col : Fin 3) (a : Fin 0 → ℕ) (d : ℕ)
      (hb : ∀ v ∈ ({Fin.elim0} : Finset (Fin 0 → ℕ)), ∀ j : Fin 0, a j + d * v j < N),
      1 ≤ d ∧ ∀ v (hv : v ∈ ({Fin.elim0} : Finset (Fin 0 → ℕ))),
        c (fun j => ⟨a j + d * v j, hb v hv j⟩) = col :=
  gallai_witt_multidim (m := 0) (r := 3) (by decide) {Fin.elim0} ⟨Fin.elim0, by simp⟩

/-! ### 3. Deuber `(m, p, c)`-sets, Brauer, Folkman–Rado–Sanders, and Schur `S(2) = 5` -/

example :
    let c : Fin (deuberBound 1 1 1 2) → Fin 2 := fun u => ⟨u.val % 2, Nat.mod_lt _ (by decide)⟩
    ∃ (col₀ : Fin 2) (x : Fin 2 → ℕ),
      (∀ i : Fin 2, 1 ≤ x i) ∧
      ∀ (i : Fin 2) (lam : Fin 2 → ℤ),
        (∀ j : Fin 2, j ≤ i → lam j = 0) →
        (∀ j : Fin 2, (lam j).natAbs ≤ 1) →
        let val : ℤ := (1 : ℤ) * (x i : ℤ) + ∑ j : Fin 2, lam j * (x j : ℤ)
        ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound 1 1 1 2),
          0 < val ∧ c ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ :=
  deuber_mpc_monochromatic 1 (p := 1) (c := 1) (r := 2) (by decide) (by decide) (by decide)
    (fun u => ⟨u.val % 2, Nat.mod_lt _ (by decide)⟩)

example :
    let N := deuberBound 1 2 1 2 + 1
    let c : Fin N → Fin 2 := fun u => ⟨u.val % 2, Nat.mod_lt _ (by decide)⟩
    ∃ (col : Fin 2) (a d : ℕ) (hd : d < N) (hb : a + 2 * d < N),
      1 ≤ a ∧ 1 ≤ d ∧ c ⟨d, hd⟩ = col ∧
      ∀ (j : ℕ) (hj : j ≤ 2),
        c ⟨a + j * d,
          lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d hj) a) hb⟩ = col :=
  brauer_common_diff_ap (k := 2) (r := 2) (by decide) (by decide)
    (fun u => ⟨u.val % 2, Nat.mod_lt _ (by decide)⟩)

example :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin 2,
      ∃ (col₀ : Fin 2) (x : Fin 2 → ℕ),
        (∀ i : Fin 2, 1 ≤ x i) ∧
        StrictAnti x ∧
        (∑ i : Fin 2, x i ≤ N) ∧
        ∀ S : Finset (Fin 2), S.Nonempty →
          ∃ (hpos : 1 ≤ ∑ i ∈ S, x i) (hub : ∑ i ∈ S, x i ≤ N),
            col ⟨(∑ i ∈ S, x i) - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ :=
  folkman_rado_sanders_and_schur.left (m := 2) (r := 2) (by decide) (by decide)

example :
    (∀ col : Fin 5 → Fin 2, ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 5),
      col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
        col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
      col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
        col ⟨x + y - 1, Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩) ∧
    ∃ col : Fin 4 → Fin 2, ∀ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 4),
      ¬ (col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨x + y - 1, Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩) :=
  folkman_rado_sanders_and_schur.right.right

/-! ### 4. Rado's columns condition, rational-span witness `!![2, -2, 1]`, & prime obstructions -/

/-- `2 x₀ - 2 x₁ + x₂ = 0` requires genuine `ℚ`-span (`1 ∈ ℚ · 2`, `1 ∉ 2ℤ`) and is PR. -/
example : IsNatPosPartitionRegular !![(2 : ℤ), -2, 1] := by
  have heq : !![(2 : ℤ), -2, 1] = Matrix.of fun _ j => ![(2 : ℤ), -2, 1] j := by decide
  rw [heq, rado_singleEquation_iff (by decide)]
  right
  exact ⟨{0, 1}, ⟨0, by simp, by decide⟩, by decide⟩

/-- `0 · x₀ + x₁ - x₂ = 0` with a zero coefficient is partition regular. -/
example : IsNatPosPartitionRegular !![(0 : ℤ), 1, -1] := by
  have heq : !![(0 : ℤ), 1, -1] = Matrix.of fun _ j => ![(0 : ℤ), 1, -1] j := by decide
  rw [heq, rado_singleEquation_iff (by decide)]
  right
  exact ⟨{1, 2}, ⟨1, by simp, by decide⟩, by decide⟩

/-- Vacuous `s = 0` system is partition regular for every `t ≥ 1`. -/
example {t : ℕ} (ht : 1 ≤ t) (A : Matrix (Fin 0) (Fin t) ℤ) : IsNatPosPartitionRegular A := by
  rw [rado_partitionRegular_iff_columns ht]
  refine ⟨1, fun _ => Finset.univ, fun _ => ⟨⟨0, ht⟩, Finset.mem_univ _⟩,
    fun u v hne => absurd (Subsingleton.elim u v) hne, by simp,
    fun _ _ i => Fin.elim0 i, fun u hu => by
      have := u.isLt
      omega⟩

/-- Concrete Rado benchmark cases: `!![2]`, `!![0, 1, 1]`, Schur `!![1, 1, -1]`,
scaled Schur `!![2, 2, -2]`, 3-AP `!![1, 1, -2]`, `!![1, 1, -3]`, and 4-AP. -/
example :
    ¬ IsNatPosPartitionRegular !![(2 : ℤ)] ∧
    ¬ IsNatPosPartitionRegular !![(0 : ℤ), 1, 1] ∧
    IsNatPosPartitionRegular !![(1 : ℤ), 1, -1] ∧
    IsNatPosPartitionRegular !![(2 : ℤ), 2, -2] ∧
    IsNatPosPartitionRegular !![(1 : ℤ), 1, -2] ∧
    ¬ IsNatPosPartitionRegular !![(1 : ℤ), 1, -3] ∧
    IsNatPosPartitionRegular !![(1 : ℤ), -2, 1, 0; 0, 1, -2, 1] := by
  have eq_of_oneRow : ∀ {t : ℕ} (M : Matrix (Fin 1) (Fin t) ℤ),
      M = Matrix.of (fun (_ : Fin 1) (j : Fin t) => M 0 j) := fun M => by
    ext i j
    fin_cases i
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_of_oneRow !![(2 : ℤ)], rado_singleEquation_iff (by decide)]
    decide
  · rw [eq_of_oneRow !![(0 : ℤ), 1, 1], rado_singleEquation_iff (by decide)]
    decide
  · rw [eq_of_oneRow !![(1 : ℤ), 1, -1], rado_singleEquation_iff (by decide)]
    right
    exact ⟨{0, 2}, ⟨0, by simp, by decide⟩, by decide⟩
  · rw [eq_of_oneRow !![(2 : ℤ), 2, -2], rado_singleEquation_iff (by decide)]
    right
    exact ⟨{0, 2}, ⟨0, by simp, by decide⟩, by decide⟩
  · rw [eq_of_oneRow !![(1 : ℤ), 1, -2], rado_singleEquation_iff (by decide)]
    right
    exact ⟨Finset.univ, ⟨0, Finset.mem_univ 0, by decide⟩, by decide⟩
  · rw [eq_of_oneRow !![(1 : ℤ), 1, -3], rado_singleEquation_iff (by decide)]
    decide
  · rw [rado_partitionRegular_iff_columns (by decide)]
    refine ⟨1, fun _ => Finset.univ, fun _ => ⟨0, Finset.mem_univ 0⟩,
      fun u v hne => absurd (Subsingleton.elim u v) hne, by simp,
      fun _ _ i => by
        dsimp only
        fin_cases i
        · decide
        · decide,
      fun u hu => by
        have := u.isLt
        omega⟩

/-- Single-prime Rado obstruction for `x₀ + x₁ - 3 x₂ = 0`. -/
example : ∃ p : ℕ, p.Prime ∧ ∀ x : Fin 3 → ℕ, (∀ j : Fin 3, 1 ≤ x j) →
    (!![(1 : ℤ), 1, -3]).mulVec (fun j => (x j : ℤ)) = 0 →
    ∃ j₁ j₂ : Fin 3, lastNonzeroBaseDigit p (x j₁) ≠ lastNonzeroBaseDigit p (x j₂) := by
  apply exists_prime_radoColoring_no_mono_solution (by decide)
  have heq : !![(1 : ℤ), 1, -3] = Matrix.of fun _ j => ![(1 : ℤ), 1, -3] j := by decide
  rw [← rado_partitionRegular_iff_columns (by decide), heq, rado_singleEquation_iff (by decide)]
  decide

end CslibFrontierTests.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns
