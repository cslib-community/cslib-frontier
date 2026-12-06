/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.SeparatingModule
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Client tests for GCT separating modules and test-polynomial border persistence

Concrete witnesses exercising:
* `GL_2` relative invariance of `discTestPoly` over `ℤ`, and non-membership of `X 0 * X 1` in the
  border closure of binary linear squares over `ℚ` and `ZMod 2`;
* `lt_borderDeterminantalComplexity_of_testPoly` witnessing
  `(1 : ℕ∞) < borderDeterminantalComplexity (X 0 * X 1)` over `ℚ`;
* `exists_finite_testModule_of_isInvariant_vanishingSet` for the finite permutation group
  `Equiv.Perm (Fin 2)` acting on test polynomials;
* `IsSeparatingModule.pullback` under the identity pullback;
* minor test-polynomial rank characterization and `Approximates` transfer on the `2 × 2` binary
  quadratic catalecticant matrix.
-/

-- This test module exports no API; its anonymous examples are intentionally private.
set_option linter.privateModule false

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped LaurentSeries

namespace CslibFrontierTests.SeparatingModule

/-! ### 1. `GL_2` binary quadratic discriminant separating module (char `0`, char `2`, `ℤ`) -/

example : ¬ ∃ L : MvPolynomial (Fin 2) ℚ⸨X⸩,
    L.IsHomogeneous 1 ∧ Approximates (L ^ 2) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) :=
  not_exists_approximates_sq_X_mul_X

example : ¬ ∃ L : MvPolynomial (Fin 2) (ZMod 2)⸨X⸩,
    L.IsHomogeneous 1 ∧ Approximates (L ^ 2) (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) :=
  not_exists_approximates_sq_X_mul_X

example (A : Matrix (Fin 2) (Fin 2) ℤ) :
    testLinearAct A (discTestPoly ℤ) = C (A.det ^ 2) * discTestPoly ℤ :=
  testLinearAct_discTestPoly A

/-! ### 2. Border determinantal obstruction via a degree-2 test polynomial -/

example : (1 : ℕ∞) < borderDeterminantalComplexity (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
  let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  refine lt_borderDeterminantalComplexity_of_testPoly (T := X e11) (fun A hA => ?_) ?_
  · rw [evalTestAlg, aeval_X, Matrix.det_fin_one]
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (mem_support_iff.2 hne)
    have hdeg : e11.sum (fun _ k => k) = 2 := by simp [e11, Finsupp.sum_add_index']
    have hA0 := hA 0 0
    omega
  · have hm11 : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = monomial e11 1 := by
      dsimp only [e11]
      rw [X, X, monomial_mul_monomial, one_mul]
    rw [evalTest, eval_X, hm11, coeff_monomial, ite_eq_left rfl]
    norm_num

/-! ### 3. Finite-group test module correspondence and pullback functoriality -/

private noncomputable def permTestAct :
    Equiv.Perm (Fin 2) →* (MvPolynomial (Fin 2 →₀ ℕ) ℚ →ₐ[ℚ] MvPolynomial (Fin 2 →₀ ℕ) ℚ) where
  toFun g := MvPolynomial.rename (Finsupp.mapDomain g)
  map_one' := MvPolynomial.algHom_ext fun e => by simp
  map_mul' g h := MvPolynomial.algHom_ext fun e => by
    simp only [AlgHom.mul_apply, rename_X, Equiv.Perm.coe_mul, Finsupp.mapDomain_comp]

private theorem permTestAct_dual (g : Equiv.Perm (Fin 2)) (T : MvPolynomial (Fin 2 →₀ ℕ) ℚ)
    (f : MvPolynomial (Fin 2) ℚ) :
    evalTest (permTestAct g T) f = evalTest T (MvPolynomial.rename g.symm f) := by
  rw [← evalTestAlg_self, ← evalTestAlg_self, evalTestAlg, evalTestAlg]
  change MvPolynomial.aeval f.coeff (MvPolynomial.rename (Finsupp.mapDomain g) T) = _
  rw [MvPolynomial.aeval_rename]
  have hfn : (⇑f.coeff ∘ Finsupp.mapDomain ⇑g) = ⇑(MvPolynomial.rename ⇑g.symm f).coeff := by
    funext e
    change f.coeff (e.mapDomain g) = (MvPolynomial.rename g.symm f).coeff e
    have h := MvPolynomial.coeff_rename_mapDomain g.symm g.symm.injective f (e.mapDomain g)
    have hcomp : (e.mapDomain g).mapDomain g.symm = e := by
      rw [← Finsupp.mapDomain_comp]
      simp
    rw [hcomp] at h
    exact h.symm
  rw [hfn]

private theorem permTestAct_discTestPoly (g : Equiv.Perm (Fin 2)) :
    permTestAct g (discTestPoly ℚ) = discTestPoly ℚ := by
  have hg : g = 1 ∨ g = Equiv.swap 0 1 := by
    rcases eq_or_ne (g 0) 0 with h0 | h0
    · left
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · have h1 : g 1 ≠ 0 := h0 ▸ g.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        change (g 1).val = 1
        omega
    · right
      have hg0 : g 0 = 1 := Fin.ext (by omega)
      have hg1 : g 1 = 0 := by
        have h1 : g 1 ≠ g 0 := g.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        rw [hg0] at h1
        exact Fin.ext (by omega)
      ext i
      fin_cases i <;> simp [hg0, hg1]
  rcases hg with rfl | rfl
  · simp
  · simp only [permTestAct, MonoidHom.coe_mk, OneHom.coe_mk, discTestPoly, map_sub, map_pow,
      map_mul, rename_X, rename_C, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
    ring

example :
    ∃ M : Submodule ℚ (MvPolynomial (Fin 2 →₀ ℕ) ℚ),
      IsTestModule permTestAct M ∧ Module.Finite ℚ M ∧
      vanishingSet (M : Set (MvPolynomial (Fin 2 →₀ ℕ) ℚ)) =
        vanishingSet ({discTestPoly ℚ} : Set (MvPolynomial (Fin 2 →₀ ℕ) ℚ)) := by
  have hinv : ∀ (g : Equiv.Perm (Fin 2)),
      ∀ f ∈ vanishingSet (({discTestPoly ℚ} : Finset _) : Set (MvPolynomial (Fin 2 →₀ ℕ) ℚ)),
        MvPolynomial.rename g.symm f ∈
          vanishingSet (({discTestPoly ℚ} : Finset _) : Set (MvPolynomial (Fin 2 →₀ ℕ) ℚ)) := by
    intro g f hf T hT
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hT
    subst hT
    rw [← permTestAct_dual g, permTestAct_discTestPoly g]
    exact hf _ (by simp)
  simpa using exists_finite_testModule_of_isInvariant_vanishingSet permTestAct permTestAct_dual
    {discTestPoly ℚ} hinv

example :
    IsSeparatingModule (glTestAct ℚ (Fin 2))
      ((Submodule.span ℚ {discTestPoly ℚ}).map (AlgHom.id ℚ _).toLinearMap)
      (borderClosure {Q : MvPolynomial (Fin 2) ℚ⸨X⸩ | ∃ L, L.IsHomogeneous 1 ∧ Q = L ^ 2})
      {X 0 * X 1} := by
  have hsep :
      IsSeparatingModule (glTestAct ℚ (Fin 2)) (Submodule.span ℚ {discTestPoly ℚ})
        (id '' borderClosure {Q : MvPolynomial (Fin 2) ℚ⸨X⸩ | ∃ L, L.IsHomogeneous 1 ∧ Q = L ^ 2})
        (id '' {X 0 * X 1}) := by
    simpa only [Set.image_id] using isSeparatingModule_discTestPoly (K := ℚ)
  exact hsep.pullback (φ := id) (AlgHom.id ℚ _) (fun _ _ => rfl) (fun _ _ => rfl)

/-! ### 4. Catalecticant `2 × 2` minor test-polynomial rank obstruction under `Approximates` -/

example {Q : MvPolynomial (Fin 2) ℚ⸨X⸩}
    (hQ : Approximates Q (X 0 * X 1 : MvPolynomial (Fin 2) ℚ)) :
    let e20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let e02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 →₀ ℕ) ℚ) :=
      ![![X e20, X e11], ![X e11, X e02]]
    ¬ (M.map fun T => evalTestAlg T Q).rank ≤ 1 := by
  intro e20 e11 e02 M hr
  have hf := rank_map_evalTest_le_of_approximates M hQ hr
  have hdet0 := (rank_map_evalTest_le_iff_forall_minor_eq_zero M _ 1).1 hf id id
  have hval : evalTest (matrixMinorTestPoly M id id) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = -1 := by
    have hm11 : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = monomial e11 1 := by
      dsimp only [e11]
      rw [X, X, monomial_mul_monomial, one_mul]
    have h11_20 : e11 ≠ e20 := fun h => by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp [e20, e11] at this
    have h11_02 : e11 ≠ e02 := fun h => by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp [e02, e11] at this
    rw [matrixMinorTestPoly, Matrix.submatrix_id_id, Matrix.det_fin_two]
    simp [M, evalTest, hm11, coeff_monomial, h11_20, h11_02]
  rw [hval] at hdet0
  norm_num at hdet0

end CslibFrontierTests.SeparatingModule
