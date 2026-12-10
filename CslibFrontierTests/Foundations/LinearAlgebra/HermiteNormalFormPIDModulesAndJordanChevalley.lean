/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalFormPIDModulesAndJordanChevalley
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `HermiteNormalFormPIDModulesAndJordanChevalley`

Concrete, binder-free full-conjunct verification checks (strict `module`, plain `import`, `0`
`import all`, `0` public declarations, zero `Real`/`Complex`) covering all 28 public declarations:

1. Hermite's (1851) unique integer row-echelon normal form (`IsIntHermiteRowForm`,
   `isIntHermiteRowForm_eq_iff_rowSpan_eq`, `hermite_normal_form_int_existsUnique`): explicit
   `2 × 2` reduction `!![2, 5; 0, 2] ↦ !![2, 1; 0, 2]` exercising uniqueness (`∃!`) and separating
   distinct HNF matrices `!![2, 1; 0, 2] ≠ !![2, 0; 0, 2]` via `ℤ`-row-span `iff`.
2. Non-Euclidean PID Smith normal form (`smithDiagMatrix`, `IsSmithFactorSeq`, `IsUnimodularEquiv`,
   `smith_normal_form_pid`) over `ℤ` (`!![2, 4; 6, 18]`, det `12 ≠ 0`, rank `r = 2`, `d 0 ∣ d 1`)
   and over `ZMod 2` (`2 × 3` rectangular).
3. Complete finitely generated PID module structure and strict uniqueness:
   `pid_fg_module_invariant_factors_exists`, `pid_fg_module_invariant_factors_unique`,
   `pid_fg_module_primary_decomposition_exists`, and `pid_fg_module_primary_decomposition_unique`
   on concrete mixed free + torsion `ℤ`-modules.
4. Jordan–Weyr canonical form, diagonalizability, and all-characteristic Jordan–Chevalley directly
   on Mathlib's `IsConj`, `Module.End.genEigenspace`, `IsNilpotent`, and `Commute`
   (`matrixListBlockDiag`, `matrixListBlockDiag_nil`, `matrixListBlockDiag_cons`,
   `jordanBlockMatrix`, `jordanCanonicalMatrix`, `IsJordanBlockList`, `weyr_genEigenspace_finrank`,
   `jordan_block_count_eq_second_diff`, `exists_jordan_canonical_form_iff`,
   `jordan_canonical_form_existsUnique`, `jordan_canonical_form_algClosed`, `IsGLDiagonalizable`,
   `isGLDiagonalizable_iff_splits_squarefree_minpoly`, `jordan_chevalley_exists_poly`,
   `jordan_chevalley_existsUnique`) on concrete `ZMod 2` (char `2`), `ZMod 3`, and
   `AlgebraicClosure (ZMod 2)` matrices.
5. Exhaustive `#guard_msgs (whitespace := lax) in #print axioms` audits on all 28/28 public
   declarations.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.LinearAlgebra.HermitePIDAndJordanChevalley

open Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

/-! ### 1. Hermite's (1851) integer row normal form (`∃!` + `ℤ`-row-span `iff`) -/

/-- Concrete `2 × 2` integer HNF witness exercising both `∃!` uniqueness and row-span `iff`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 5; 0, 2]
    let H₀ : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 2]
    let H₁ : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 2]
    (∃ U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, U.val * A = H₀) ∧
    (∀ H : Matrix (Fin 2) (Fin 2) ℤ,
      IsIntHermiteRowForm H → (∃ U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, U.val * A = H) → H = H₀) ∧
    Submodule.span ℤ (Set.range (fun i : Fin 2 => H₀ i)) ≠
      Submodule.span ℤ (Set.range (fun i : Fin 2 => H₁ i)) := by
  intro A H₀ H₁
  have hH₀ : IsIntHermiteRowForm H₀ := by
    refine ⟨2, le_rfl, ![0, 1], ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro t
      fin_cases t
      · refine ⟨by decide, fun j hj => by fin_cases j <;> simp at hj,
          fun k hk => by fin_cases k <;> simp at hk⟩
      · refine ⟨by decide, fun j hj => by fin_cases j <;> simp_all [H₀],
          fun k hk => by fin_cases k <;> simp_all [H₀]⟩
    · intro i hi; omega
  have hH₁ : IsIntHermiteRowForm H₁ := by
    refine ⟨2, le_rfl, ![0, 1], ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro t
      fin_cases t
      · refine ⟨by decide, fun j hj => by fin_cases j <;> simp at hj,
          fun k hk => by fin_cases k <;> simp at hk⟩
      · refine ⟨by decide, fun j hj => by fin_cases j <;> simp_all [H₁],
          fun k hk => by fin_cases k <;> simp_all [H₁]⟩
    · intro i hi; omega
  let U₀ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
    { val := !![1, -2; 0, 1]
      inv := !![1, 2; 0, 1]
      val_inv := by decide
      inv_val := by decide }
  have hUA : U₀.val * A = H₀ := by decide
  obtain ⟨H_ex, _, hH_uniq⟩ := hermite_normal_form_int_existsUnique A
  have hEq : H₀ = H_ex := hH_uniq H₀ ⟨hH₀, U₀, hUA⟩
  refine ⟨⟨U₀, hUA⟩, fun H hH hU => (hH_uniq H ⟨hH, hU⟩).trans hEq.symm, ?_⟩
  intro hspan
  have heq : H₀ = H₁ := (isIntHermiteRowForm_eq_iff_rowSpan_eq hH₀ hH₁).mpr hspan
  have h01 : H₀ 0 1 = H₁ 0 1 := congrFun (congrFun heq 0) 1
  simp only [H₀, H₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h01
  omega

/-! ### 2. Smith normal form over arbitrary PIDs (`ℤ` and `ZMod 2`) -/

/-- Concrete `2 × 2` integer SNF witness (`det = 12 ≠ 0` forces rank `r = 2` and `d 0 ∣ d 1`). -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 4; 6, 18]
    ∃ (r : ℕ) (d : Fin r → ℤ),
      r = 2 ∧
      IsSmithFactorSeq 2 2 r d ∧
      IsUnimodularEquiv A (smithDiagMatrix 2 2 r d) := by
  intro A
  obtain ⟨r, d, hseq, hequiv⟩ := smith_normal_form_pid A
  refine ⟨r, d, ?_, hseq, hequiv⟩
  rcases hequiv with ⟨U, V, hUV⟩
  have hdetA : A.det = 12 := by decide
  have hdetU : IsUnit U.val.det := (Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit
  have hdetV : IsUnit V.val.det := (Matrix.isUnit_iff_isUnit_det V.val).mp V.isUnit
  have hdetS : (smithDiagMatrix 2 2 r d).det ≠ 0 := by
    rw [← hUV, Matrix.det_mul, Matrix.det_mul]
    intro h0
    rcases mul_eq_zero.mp h0 with hUV0 | hV0
    · rcases mul_eq_zero.mp hUV0 with hU0 | hA0
      · exact hdetU.ne_zero hU0
      · rw [hdetA] at hA0; norm_num at hA0
    · exact hdetV.ne_zero hV0
  have hr_le : r ≤ 2 := hseq.left
  by_contra hr_ne
  have hr_lt : r < 2 := by omega
  have hrow1 : ∀ j : Fin 2, smithDiagMatrix 2 2 r d 1 j = 0 := by
    intro j
    simp only [smithDiagMatrix]
    have hnot : ¬ ((1 : Fin 2).val = j.val ∧ (1 : Fin 2).val < r) := by
      intro h; have := h.right; simp only [Fin.val_one] at this; omega
    simp only [hnot, ↓reduceDIte]
  have hdet0 : (smithDiagMatrix 2 2 r d).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 2) hrow1
  exact hdetS hdet0

/-- Concrete rectangular `2 × 3` PID Smith normal form witness over `ZMod 2`. -/
example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let A : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1]
    ∃ (r : ℕ) (d : Fin r → ZMod 2),
      IsSmithFactorSeq 2 3 r d ∧ IsUnimodularEquiv A (smithDiagMatrix 2 3 r d) := by
  intro _ A
  exact smith_normal_form_pid A

/-! ### 3. Finitely generated PID module structure & strict uniqueness -/

/-- Concrete mixed torsion+free `ℤ`-module invariant-factor existence & uniqueness witness. -/
example :
    let d₀ : Fin 1 → ℤ := ![6]
    let M := (Fin 1 → ℤ) × (∀ i : Fin 1, ℤ ⧸ Ideal.span {d₀ i})
    ∃ (β s : ℕ) (d : Fin s → ℤ),
      IsPIDInvariantFactorSeq d ∧
      Nonempty (M ≃ₗ[ℤ] (Fin β → ℤ) × (∀ i : Fin s, ℤ ⧸ Ideal.span {d i})) ∧
      β = 1 ∧
      ∃ hs : s = 1,
        Ideal.span {d (⟨0, by omega⟩ : Fin s)} = Ideal.span {(6 : ℤ)} ∧
        Associated (d (⟨0, by omega⟩ : Fin s)) (6 : ℤ) := by
  intro d₀ M
  have hd₀ : IsPIDInvariantFactorSeq d₀ := by
    refine ⟨fun i => ?_, fun i j _ => ?_⟩
    · fin_cases i
      refine ⟨by decide, fun hu => ?_⟩
      rcases Int.isUnit_iff.mp hu with h | h <;> simp [d₀] at h
    · fin_cases i; fin_cases j; exact dvd_refl _
  obtain ⟨β, s, d, hd, ⟨eM⟩⟩ := pid_fg_module_invariant_factors_exists (R := ℤ) (M := M)
  obtain ⟨hβ, hs, hideal⟩ :=
    pid_fg_module_invariant_factors_unique hd hd₀ eM (LinearEquiv.refl ℤ M)
  have h0 := hideal ⟨0, by omega⟩
  exact ⟨β, s, d, hd, ⟨eM⟩, hβ, hs, h0.left, h0.right⟩

/-- Concrete mixed `ℤ`-module primary elementary-divisor existence & uniqueness witness. -/
example :
    let pe₀ : Fin 2 → ℤ × ℕ := ![(2, 2), (3, 1)]
    let M := (Fin 1 → ℤ) × (∀ i : Fin 2, ℤ ⧸ Ideal.span {(pe₀ i).fst ^ (pe₀ i).snd})
    ∃ (β t : ℕ) (pe : Fin t → ℤ × ℕ),
      IsPIDElementaryDivisorSeq pe ∧
      Nonempty (M ≃ₗ[ℤ]
        (Fin β → ℤ) × (∀ i : Fin t, ℤ ⧸ Ideal.span {(pe i).fst ^ (pe i).snd})) ∧
      β = 1 ∧
      ∃ σ : Fin t ≃ Fin 2, ∀ i : Fin t,
        Associated (pe i).fst (pe₀ (σ i)).fst ∧ (pe i).snd = (pe₀ (σ i)).snd := by
  intro pe₀ M
  have hirrZ : ∀ p : ℕ, Nat.Prime p → Irreducible (p : ℤ) := fun p hp =>
    ⟨fun hu => hp.ne_one (Int.isUnit_iff_natAbs_eq.mp hu), fun a b hab => by
      have hab' : p = a.natAbs * b.natAbs := by
        have h := congrArg Int.natAbs hab
        simpa only [Int.natAbs_natCast, Int.natAbs_mul] using h
      rcases hp.eq_one_or_self_of_dvd a.natAbs ⟨b.natAbs, hab'⟩ with ha | ha
      · exact Or.inl (Int.isUnit_iff_natAbs_eq.mpr ha)
      · have hb : b.natAbs = 1 := by
          rw [ha] at hab'
          exact (Nat.mul_left_cancel hp.pos (by rw [mul_one]; exact hab')).symm
        exact Or.inr (Int.isUnit_iff_natAbs_eq.mpr hb)⟩
  have hpe₀ : IsPIDElementaryDivisorSeq pe₀ := by
    intro i
    fin_cases i
    · exact ⟨hirrZ 2 Nat.prime_two, by decide⟩
    · exact ⟨hirrZ 3 Nat.prime_three, by decide⟩
  obtain ⟨β, t, pe, hpe, ⟨eM⟩⟩ := pid_fg_module_primary_decomposition_exists (R := ℤ) (M := M)
  obtain ⟨hβ, σ, hσ⟩ :=
    pid_fg_module_primary_decomposition_unique hpe hpe₀ eM (LinearEquiv.refl ℤ M)
  exact ⟨β, t, pe, hpe, ⟨eM⟩, hβ, σ, hσ⟩

/-! ### 4. Jordan–Weyr canonical form, diagonalizability, and char-2 Jordan–Chevalley -/

/-- Direct `matrixListBlockDiag_nil`/`cons`, `jordanBlockMatrix`, `jordanCanonicalMatrix`,
`weyr_genEigenspace_finrank`, and `jordan_block_count_eq_second_diff` witness over `ZMod 2`
(`J_2(1) ⊕ J_1(0)`). -/
example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let bs : List (ZMod 2 × ℕ) := [(1, 2), (0, 1)]
    let J : Matrix (Fin 3) (Fin 3) (ZMod 2) := jordanCanonicalMatrix bs rfl
    matrixListBlockDiag ([] : List (Σ k : ℕ, Matrix (Fin k) (Fin k) (ZMod 2))) =
      (fun i => Fin.elim0 i) ∧
    J 0 0 = 1 ∧ J 0 1 = 1 ∧ J 1 1 = 1 ∧ J 1 2 = 0 ∧ J 2 2 = 0 ∧
    Module.finrank (ZMod 2) (Module.End.genEigenspace J.mulVecLin 1 (0 : ℕ)) = 0 ∧
    Module.finrank (ZMod 2) (Module.End.genEigenspace J.mulVecLin 1 (1 : ℕ)) = 1 ∧
    Module.finrank (ZMod 2) (Module.End.genEigenspace J.mulVecLin 1 (2 : ℕ)) = 2 ∧
    Module.finrank (ZMod 2) (Module.End.genEigenspace J.mulVecLin 0 (1 : ℕ)) = 1 ∧
    (bs : Multiset (ZMod 2 × ℕ)).count (1, 2) =
      2 * Module.finrank (ZMod 2) (Module.End.genEigenspace J.mulVecLin 1 (2 : ℕ)) -
        Module.finrank (ZMod 2) (Module.End.genEigenspace J.mulVecLin 1 ((2 - 1 : ℕ) : ℕ∞)) -
        Module.finrank (ZMod 2) (Module.End.genEigenspace J.mulVecLin 1 ((2 + 1 : ℕ) : ℕ∞)) ∧
    (bs : Multiset (ZMod 2 × ℕ)).count (0, 1) =
      2 * Module.finrank (ZMod 2) (Module.End.genEigenspace J.mulVecLin 0 (1 : ℕ)) -
        Module.finrank (ZMod 2) (Module.End.genEigenspace J.mulVecLin 0 ((1 - 1 : ℕ) : ℕ∞)) -
        Module.finrank (ZMod 2) (Module.End.genEigenspace J.mulVecLin 0 ((1 + 1 : ℕ) : ℕ∞)) := by
  intro _ bs J
  have hbs : IsJordanBlockList 3 bs :=
    ⟨by
      intro b hb
      simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega, rfl⟩
  have hsim : IsConj J (jordanCanonicalMatrix bs hbs.right) := IsConj.refl J
  have hJ00 : J 0 0 = 1 :=
    (matrixListBlockDiag_cons (jordanBlockMatrix (1 : ZMod 2) 2) [⟨1, jordanBlockMatrix 0 1⟩]
      ⟨0, Nat.zero_lt_succ 2⟩ ⟨0, Nat.zero_lt_succ 2⟩).trans (by decide)
  have hJ01 : J 0 1 = 1 := by decide
  have hJ11 : J 1 1 = 1 := by decide
  have hJ12 : J 1 2 = 0 := by decide
  have hJ22 : J 2 2 = 0 := by decide
  refine ⟨matrixListBlockDiag_nil, hJ00, hJ01, hJ11, hJ12, hJ22,
    ?_, ?_, ?_, ?_,
    jordan_block_count_eq_second_diff J hbs hsim 1 (by omega),
    jordan_block_count_eq_second_diff J hbs hsim 0 (by omega)⟩
  · rw [weyr_genEigenspace_finrank J hbs hsim 1 0]; decide
  · rw [weyr_genEigenspace_finrank J hbs hsim 1 1]; decide
  · rw [weyr_genEigenspace_finrank J hbs hsim 1 2]; decide
  · rw [weyr_genEigenspace_finrank J hbs hsim 0 1]; decide

/-- Concrete char-2 `exists_jordan_canonical_form_iff` and `jordan_canonical_form_existsUnique`
positive (`!![0, 1; 1, 0] ~ J_2(1)`) and negative (`!![0, 1; 1, 1]` nonsplitting over `ZMod 2`)
witness. -/
example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]
    A.charpoly.Splits ∧
    (∀ M : Multiset (ZMod 2 × ℕ),
      (∃ (bs : List (ZMod 2 × ℕ)) (hbs : IsJordanBlockList 2 bs),
        (bs : Multiset (ZMod 2 × ℕ)) = M ∧ IsConj A (jordanCanonicalMatrix bs hbs.right)) →
      M = ({(1, 2)} : Multiset (ZMod 2 × ℕ))) ∧
    ¬ (∃ (bs : List (ZMod 2 × ℕ)) (hbs : IsJordanBlockList 2 bs),
      IsConj B (jordanCanonicalMatrix bs hbs.right)) := by
  intro _ A B
  have hsimA : IsConj A (jordanCanonicalMatrix ([(1, 2)] : List (ZMod 2 × ℕ)) rfl) := by
    let G : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ :=
      { val := !![1, 0; 1, 1]
        inv := !![1, 0; 1, 1]
        val_inv := by decide
        inv_val := by decide }
    refine ⟨G, by change G.val * A = _ * G.val; decide⟩
  have hbsA : IsJordanBlockList 2 ([(1, 2)] : List (ZMod 2 × ℕ)) :=
    ⟨by intro b hb; simp only [List.mem_singleton] at hb; subst hb; omega, rfl⟩
  have hsplitA : A.charpoly.Splits :=
    (exists_jordan_canonical_form_iff A).mp ⟨[(1, 2)], hbsA, hsimA⟩
  obtain ⟨M₀, _, hM₀_u⟩ := jordan_canonical_form_existsUnique A hsplitA
  have hM₀_eq : ({(1, 2)} : Multiset (ZMod 2 × ℕ)) = M₀ :=
    hM₀_u _ ⟨[(1, 2)], hbsA, rfl, hsimA⟩
  refine ⟨hsplitA, fun M hM => (hM₀_u M hM).trans hM₀_eq.symm, ?_⟩
  rw [exists_jordan_canonical_form_iff B]
  intro hsplitB
  have hcpB : B.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [Matrix.charpoly_fin_two]
    have htr : B.trace = 1 := by decide
    have hdet : B.det = 1 := by decide
    rw [htr, hdet, map_one, one_mul]
    have hsub : (Polynomial.X ^ 2 - Polynomial.X : Polynomial (ZMod 2)) =
        Polynomial.X ^ 2 + Polynomial.X := by
      have hneg : -(Polynomial.X : Polynomial (ZMod 2)) = Polynomial.X := by
        ext k; simp only [Polynomial.coeff_neg]; exact CharTwo.neg_eq _
      rw [sub_eq_add_neg, hneg]
    rw [hsub]
  rw [hcpB] at hsplitB
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
    compute_degree!
  have hroot : ∃ r : ZMod 2,
      Polynomial.IsRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) r :=
    hsplitB.exists_eval_eq_zero (by rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega), hdeg]; decide)
  rcases hroot with ⟨r, hr⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hr
  fin_cases r <;> revert hr <;> decide

/-- Concrete algebraically closed field witness (`AlgebraicClosure (ZMod 2)`) for
`jordan_canonical_form_algClosed` on `!![0, 1; 1, 1]`. -/
example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let K := AlgebraicClosure (ZMod 2)
    let B : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 1]
    ∃! M : Multiset (K × ℕ), ∃ (bs : List (K × ℕ)) (hbs : IsJordanBlockList 2 bs),
      (bs : Multiset (K × ℕ)) = M ∧ IsConj B (jordanCanonicalMatrix bs hbs.right) := by
  intro _ K B
  exact jordan_canonical_form_algClosed B

/-- Concrete positive (`ZMod 3`, `!![1, 1; 0, 2]`) and negative (`ZMod 2`, `!![0, 1; 1, 0]`)
witnesses for `isGLDiagonalizable_iff_splits_squarefree_minpoly`. -/
example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let S : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 0, 2]
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
    ((minpoly (ZMod 3) S).Splits ∧ Squarefree (minpoly (ZMod 3) S)) ∧
    ¬ IsGLDiagonalizable A := by
  intro _ _ S A
  constructor
  · rw [← isGLDiagonalizable_iff_splits_squarefree_minpoly]
    let G : (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ :=
      { val := !![1, 2; 0, 1]
        inv := !![1, 1; 0, 1]
        val_inv := by decide
        inv_val := by decide }
    refine ⟨![1, 2], G, ?_⟩
    change G.val * S = Matrix.diagonal ![1, 2] * G.val
    decide
  · rw [isGLDiagonalizable_iff_splits_squarefree_minpoly]
    rintro ⟨_, hsq⟩
    have hann : Polynomial.aeval A ((Polynomial.X - 1) ^ 2 : Polynomial (ZMod 2)) = 0 := by
      simp only [map_pow, map_sub, Polynomial.aeval_X, map_one]
      decide
    have hdvd : minpoly (ZMod 2) A ∣ (Polynomial.X - 1) ^ 2 := minpoly.dvd (ZMod 2) A hann
    have hirr : Irreducible (Polynomial.X - 1 : Polynomial (ZMod 2)) := by
      simpa only [map_one] using Polynomial.irreducible_X_sub_C (1 : ZMod 2)
    have hnot1 : Polynomial.aeval A (Polynomial.X - 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro h0
      simp only [map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at h0
      have h01 := congrFun (congrFun h0 0) 1
      simp [A] at h01
    have hnot_lin : ¬ (minpoly (ZMod 2) A ∣ (Polynomial.X - 1 : Polynomial (ZMod 2))) := fun hd =>
      hnot1 (by
        rcases hd with ⟨q, hq⟩
        rw [hq, map_mul, minpoly.aeval, zero_mul])
    have hmon2 : ((Polynomial.X - 1 : Polynomial (ZMod 2)) ^ 2).Monic := by
      simpa only [map_one] using (Polynomial.monic_X_sub_C (1 : ZMod 2)).pow 2
    have hint : IsIntegral (ZMod 2) A := ⟨(Polynomial.X - 1) ^ 2, hmon2, by
      simpa only [Polynomial.aeval_def] using hann⟩
    have hpow2 : (Polynomial.X - 1 : Polynomial (ZMod 2)) ^ 2 ∣ minpoly (ZMod 2) A := by
      have hdeg2_poly : ((Polynomial.X - 1 : Polynomial (ZMod 2)) ^ 2).natDegree = 2 := by
        compute_degree!
      have hdeg_le : (minpoly (ZMod 2) A).natDegree ≤ 2 := by
        have hle := Polynomial.natDegree_le_of_dvd hdvd hmon2.ne_zero
        omega
      have hpos : 0 < (minpoly (ZMod 2) A).natDegree := minpoly.natDegree_pos hint
      have hdeg_ne1 : (minpoly (ZMod 2) A).natDegree ≠ 1 := by
        intro hdeg1
        have hirr_m : Irreducible (minpoly (ZMod 2) A) :=
          Polynomial.irreducible_of_degree_eq_one (by
            rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hdeg1]; rfl)
        have hdiv : minpoly (ZMod 2) A ∣ (Polynomial.X - 1 : Polynomial (ZMod 2)) := by
          rw [sq] at hdvd
          rcases hirr_m.prime.dvd_or_dvd hdvd with h | h <;> exact h
        exact hnot_lin hdiv
      have hdeg2 : (minpoly (ZMod 2) A).natDegree = 2 := by omega
      have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic hint) hmon2 hdvd (by omega)
      rw [heq]
    rw [sq] at hpow2
    exact hirr.not_isUnit (hsq _ hpow2)

/-- Concrete **char-2** (`ZMod 2`) full-conjunct Jordan–Chevalley witness on `J_2(1) ⊕ J_1(0)`:
exercises `jordan_chevalley_exists_poly` and `jordan_chevalley_existsUnique` (`∃!` uniqueness
pinning `S` and `N`, `N ^ 3 = 0`, `P(0) = Q(0) = 0`, `S = P(A)`, `N = Q(A)`, and centralizer
commutation with a nontrivial matrix `B`). -/
example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 0; 0, 0, 0]
    let S₀ : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
    let N₀ : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    let B : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 0, 0, 0; 0, 0, 1]
    ∃ (P Q : Polynomial (ZMod 2)),
      A = S₀ + N₀ ∧
      IsGLDiagonalizable S₀ ∧
      N₀ ^ 3 = 0 ∧
      Commute S₀ N₀ ∧
      P.coeff 0 = 0 ∧
      Q.coeff 0 = 0 ∧
      S₀ = Polynomial.aeval A P ∧
      N₀ = Polynomial.aeval A Q ∧
      Commute S₀ B ∧
      Commute N₀ B := by
  intro _ A S₀ N₀ B
  have hsplit : A.charpoly.Splits := by
    have hbs : IsJordanBlockList 3 ([(1, 2), (0, 1)] : List (ZMod 2 × ℕ)) :=
      ⟨by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> omega, rfl⟩
    have hsim :
        IsConj A (jordanCanonicalMatrix ([(1, 2), (0, 1)] : List (ZMod 2 × ℕ)) rfl) :=
      ⟨1, by change (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) * A = _ * 1; decide⟩
    exact (exists_jordan_canonical_form_iff A).mp ⟨[(1, 2), (0, 1)], hbs, hsim⟩
  obtain ⟨S, N, P, Q, hA, hS, hN3, hSN, hP0, hQ0, hSP, hNQ, hcommB⟩ :=
    jordan_chevalley_exists_poly A hsplit
  obtain ⟨_, _, huniq⟩ := jordan_chevalley_existsUnique A hsplit
  have hS₀_diag : IsGLDiagonalizable S₀ :=
    ⟨![1, 1, 0], ⟨1, by change (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) * S₀ = _ * 1; decide⟩⟩
  have hsn₀ : A = S₀ + N₀ ∧ IsGLDiagonalizable S₀ ∧ IsNilpotent N₀ ∧ Commute S₀ N₀ :=
    ⟨by decide, hS₀_diag, ⟨2, by decide⟩, by change S₀ * N₀ = N₀ * S₀; decide⟩
  have hpair_eq : (S, N) = (S₀, N₀) :=
    (huniq (S, N) ⟨hA, hS, ⟨3, hN3⟩, hSN⟩).trans (huniq (S₀, N₀) hsn₀).symm
  have hSeq : S = S₀ := congrArg Prod.fst hpair_eq
  have hNeq : N = N₀ := congrArg Prod.snd hpair_eq
  subst hSeq; subst hNeq
  have hAB : Commute A B := by change A * B = B * A; decide
  obtain ⟨hSB, hNB⟩ := hcommB B hAB
  exact ⟨P, Q, hA, hS, hN3, hSN, hP0, hQ0, hSP, hNQ, hSB, hNB⟩

/-! ### 5. Exhaustive axiom audits on all 28 public declarations -/

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.IsIntHermiteRowForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsIntHermiteRowForm

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.isIntHermiteRowForm_eq_iff_rowSpan_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isIntHermiteRowForm_eq_iff_rowSpan_eq

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.hermite_normal_form_int_existsUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hermite_normal_form_int_existsUnique

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.smithDiagMatrix' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms smithDiagMatrix

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.IsSmithFactorSeq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsSmithFactorSeq

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.IsUnimodularEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsUnimodularEquiv

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.smith_normal_form_pid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smith_normal_form_pid

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.IsPIDInvariantFactorSeq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsPIDInvariantFactorSeq

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.IsPIDElementaryDivisorSeq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsPIDElementaryDivisorSeq

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.pid_fg_module_invariant_factors_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pid_fg_module_invariant_factors_exists

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.pid_fg_module_invariant_factors_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pid_fg_module_invariant_factors_unique

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.pid_fg_module_primary_decomposition_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pid_fg_module_primary_decomposition_exists

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.pid_fg_module_primary_decomposition_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pid_fg_module_primary_decomposition_unique

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.matrixListBlockDiag' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrixListBlockDiag

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.jordanBlockMatrix' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms jordanBlockMatrix

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.jordanCanonicalMatrix' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jordanCanonicalMatrix

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.matrixListBlockDiag_nil' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrixListBlockDiag_nil

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.matrixListBlockDiag_cons' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrixListBlockDiag_cons

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.IsJordanBlockList' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsJordanBlockList

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.weyr_genEigenspace_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weyr_genEigenspace_finrank

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.jordan_block_count_eq_second_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jordan_block_count_eq_second_diff

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.exists_jordan_canonical_form_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_jordan_canonical_form_iff

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.jordan_canonical_form_existsUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jordan_canonical_form_existsUnique

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.jordan_canonical_form_algClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jordan_canonical_form_algClosed

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.IsGLDiagonalizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsGLDiagonalizable

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.isGLDiagonalizable_iff_splits_squarefree_minpoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGLDiagonalizable_iff_splits_squarefree_minpoly

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.jordan_chevalley_exists_poly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jordan_chevalley_exists_poly

/--
info: 'Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.jordan_chevalley_existsUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jordan_chevalley_existsUnique

end CslibFrontierTests.Foundations.LinearAlgebra.HermitePIDAndJordanChevalley
