/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (concrete unit tests and axiom checks for NodeBound)

public import CslibFrontier.Computability.Circuit.Arithmetic.NodeBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Concrete Unit Tests for `NodeBound`

Concrete witnesses over `ℤ` and `ℚ` exercising `ArithOp.mapConst`, `NodeBound`, `nodeBound_X`,
`nodeBound_C`, `NodeBound.add`, `NodeBound.mul`, `NodeBound.sum`, `NodeBound.prod`,
`NodeBound.exists_steps`, `NodeBound.exists_finset_lift`, `IsAffinePoly`, `IsAffineProj`,
`IsProjection.isAffineProj`, `NodeBound.of_isAffineProjection`, and `mem_VP_iff_nodeBound`,
together with `#print axioms` guards.
-/

public section

namespace CslibFrontierTests.NodeBound

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-- `ArithOp.mapConst` is computable and maps constant gates while fixing addition and
multiplication. -/
example : ArithOp.mapConst (fun n : ℤ => (n : ℚ)) (.const 3) = .const (3 : ℚ) := rfl

example : ArithOp.mapConst (fun n : ℤ => (n : ℚ)) .add = .add := rfl

/-- Functoriality of `ArithOp.mapConst` and coefficient-mapping of formal polynomials from `ℤ`
to `ℚ`. -/
theorem test_mapConst_ringHom :
    let c : Circuit (arithSignature ℤ) 1 1 :=
      Circuit.oneGate (σ := arithSignature ℤ) (.const 5) Fin.elim0
    (c.mapOp (ArithOp.mapConst (Int.castRingHom ℚ))).polynomial 0 =
      MvPolynomial.map (Int.castRingHom ℚ) (c.polynomial 0) :=
  Circuit.polynomial_mapConst_ringHom (Int.castRingHom ℚ) _ 0

/-- Concrete node bounds over `ℤ` for `X 0`, `C 3`, `X 0 * X 1 + C 3`, and its `ℚ` lift via
`NodeBound.map`. -/
theorem test_nodeBound_basic_int_and_rat :
    NodeBound ((X 0 : MvPolynomial (Fin 2) ℤ) * X 1 + C 3) 5 ∧
      NodeBound ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1 + C 3) 5 := by
  have hZ : NodeBound ((X 0 : MvPolynomial (Fin 2) ℤ) * X 1 + C 3) 5 :=
    ((nodeBound_X (0 : Fin 2)).mul (nodeBound_X 1)).add (nodeBound_C 3)
  have hQ : NodeBound ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1 + C 3) 5 := by
    have hmap := hZ.map (Int.castRingHom ℚ)
    simpa only [map_add, map_mul, map_X, map_C, map_ofNat] using hmap
  exact ⟨hZ, hQ⟩

/-- Concrete `NodeBound.sum` and `NodeBound.prod` bounds over `ℤ` on `Fin 3`. -/
theorem test_nodeBound_sum_and_prod :
    NodeBound (∑ i : Fin 3, (X i : MvPolynomial (Fin 3) ℤ)) 7 ∧
      NodeBound (∏ i : Fin 3, (X i : MvPolynomial (Fin 3) ℤ)) 7 := by
  have hsum := NodeBound.sum (Finset.univ : Finset (Fin 3))
    (f := fun i => (X i : MvPolynomial (Fin 3) ℤ)) (fun i _ => nodeBound_X i)
  have hprod := NodeBound.prod (Finset.univ : Finset (Fin 3))
    (f := fun i => (X i : MvPolynomial (Fin 3) ℤ)) (fun i _ => nodeBound_X i)
  exact ⟨hsum, hprod⟩

/-- Concrete straight-line witness (`NodeBound.exists_steps`) and positivity (`NodeBound.pos`) for
`X 0 * X 1 + C 3` over `ℤ`. -/
theorem test_nodeBound_exists_steps :
    ∃ l : ℕ → MvPolynomial (Fin 2) ℤ,
      (∀ k < 5,
        (∃ i, l k = X i) ∨
        (∃ a, l k = C a) ∨
        (∃ i < k, ∃ j < k, l k = l i + l j) ∨
        (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
      ∃ k < 5, l k = X 0 * X 1 + C 3 :=
  test_nodeBound_basic_int_and_rat.1.exists_steps

/-- Concrete `NodeBound.exists_finset_lift`: `C 3 + X 0` over `ℚ` lifts from `ℤ`. -/
theorem test_nodeBound_exists_finset_lift :
    ∃ S : Finset ℚ, ∀ {B : Type} [CommSemiring B] (ι : B →+* ℚ),
      (S : Set ℚ) ⊆ Set.range ι →
        ∃ Q : MvPolynomial (Fin 1) B, NodeBound Q 3 ∧ MvPolynomial.map ι Q = C 3 + X 0 :=
  ((nodeBound_C (K := ℚ) (σ := Fin 1) 3).add (nodeBound_X 0)).exists_finset_lift

/-- Concrete `IsAffinePoly`, `IsAffinePoly.totalDegree_le`, and `IsAffinePoly.aeval` over `ℚ`. -/
theorem test_isAffinePoly_and_aeval :
    let P : MvPolynomial (Fin 1) ℚ := C 2 * X 0 + C 5
    let ρ : Fin 1 → MvPolynomial (Fin 2) ℚ := fun _ => C 3 * X 1 + C 7
    IsAffinePoly P ∧ P.totalDegree ≤ 1 ∧ IsAffinePoly (MvPolynomial.aeval ρ P) := by
  have hP : IsAffinePoly (C (2 : ℚ) * X (0 : Fin 1) + C 5) := Or.inr ⟨0, 2, 5, rfl⟩
  have hρ : ∀ i : Fin 1, IsAffinePoly (C (3 : ℚ) * X (1 : Fin 2) + C 7) :=
    fun _ => Or.inr ⟨1, 3, 7, rfl⟩
  exact ⟨hP, hP.totalDegree_le, hP.aeval hρ⟩

/-- Concrete `IsProjection.isAffineProj`, `IsAffineProj`, and `NodeBound.of_isAffineProjection`
over `ℚ`, including the empty-variable-type boundary case (`σ = PEmpty`). -/
theorem test_affine_projection_and_empty_boundary :
    NodeBound ((C 2 * X (0 : Fin 1) + C 1 : MvPolynomial (Fin 1) ℚ) * (C 3 * X 0 + C 4)) 15 ∧
      NodeBound (C (6 : ℚ) : MvPolynomial PEmpty ℚ) 15 := by
  have hQ : NodeBound ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1) 3 :=
    (nodeBound_X (0 : Fin 2)).mul (nodeBound_X 1)
  have haff1 : IsAffineProj
      ((C 2 * X (0 : Fin 1) + C 1 : MvPolynomial (Fin 1) ℚ) * (C 3 * X 0 + C 4))
      ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1) := by
    refine ⟨![C 2 * X 0 + C 1, C 3 * X 0 + C 4], fun i => ?_, ?_⟩
    · fin_cases i
      · exact Or.inr ⟨0, 2, 1, rfl⟩
      · exact Or.inr ⟨0, 3, 4, rfl⟩
    · simp
  have hproj0 : IsProjection (C (6 : ℚ) : MvPolynomial PEmpty ℚ)
      ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1) := by
    refine ⟨![Sum.inr 2, Sum.inr 3], ?_⟩
    simp only [map_mul, projection_X, Matrix.cons_val_zero, Sum.elim_inr, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← map_mul]
    norm_num
  exact ⟨hQ.of_isAffineProjection haff1, hQ.of_isAffineProjection hproj0.isAffineProj⟩

/-- Concrete `mem_VP_iff_nodeBound` check for the constant-size family `n ↦ X 0 + C 1` over `ℤ`. -/
theorem test_mem_VP_iff_nodeBound :
    ({ vars := fun _ => 1, poly := fun _ => X 0 + C 1 } : PolynomialFamily ℤ) ∈ VP ℤ := by
  refine mem_VP_iff_nodeBound.mpr ⟨⟨Cslib.PolynomiallyBounded.const 1, ?_⟩, fun _ => 3,
    Cslib.PolynomiallyBounded.const 3, fun _ => (nodeBound_X (0 : Fin 1)).add (nodeBound_C 1)⟩
  exact (Cslib.PolynomiallyBounded.const 1).mono_of_le fun _ =>
    (IsAffinePoly.totalDegree_le (P := X (0 : Fin 1) + C (1 : ℤ))
      (Or.inr ⟨0, 1, 1, by simp⟩))

/-! ### Axiom guards (`⊆ {propext, Classical.choice, Quot.sound}`) -/

/--
info: 'Cslib.Circuits.Circuit.rename_polynomial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Circuit.rename_polynomial_eq

/--
info: 'Cslib.Circuits.Circuit.polynomial_mapConst_ringHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Circuit.polynomial_mapConst_ringHom

/--
info: 'Cslib.Circuits.Arithmetic.NodeBound.exists_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Arithmetic.NodeBound.exists_steps

/--
info: 'Cslib.Circuits.Arithmetic.NodeBound.exists_finset_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Arithmetic.NodeBound.exists_finset_lift

/--
info: 'Cslib.Circuits.Arithmetic.NodeBound.of_isAffineProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Arithmetic.NodeBound.of_isAffineProjection

/--
info: 'Cslib.Circuits.Arithmetic.mem_VP_iff_nodeBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Arithmetic.mem_VP_iff_nodeBound

end CslibFrontierTests.NodeBound
