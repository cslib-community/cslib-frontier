/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRTranslation

/-!
# Algebraic functional PHP on PCR literal coordinates

`algFPHPWithTwins` places the algebraic pigeon, functionality and hole equations in the
positive literal coordinates. The PCR axioms make the two coordinates complementary
idempotents. On a Boolean assignment, a positive coordinate equal to one means that the
pigeon occupies the hole.
-/

public section

namespace Cslib.Logic.PL.Algebraic

/-- The algebraic functional pigeonhole constraints on the positive coordinates, followed by
the complementarity and Boolean axioms on the twin-variable grid (`PC.toPCRSystem`). -/
@[expose] noncomputable def algFPHPWithTwins (m n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (Literal (Fin m × Fin n)) R) :=
  PC.toPCRSystem (algFPHPConstraints m n R)

/-- At complementary Boolean coordinates, the twin system vanishes exactly on the
Boolean solutions of the original algebraic functional pigeonhole system. -/
theorem eval_algFPHPWithTwins_eq_zero_iff {m n : ℕ} {R : Type*} [CommRing R]
    (x : Fin m × Fin n → Bool) :
    (∀ p ∈ algFPHPWithTwins m n R, MvPolynomial.eval (Literal.toPolyAssignment R x) p = 0) ↔
      IsBoolSolution (algFPHP m n R) x := by
  rw [algFPHPWithTwins, PC.eval_toPCRSystem_eq_zero_iff, isBoolSolution_algFPHP_iff_constraints]

/-- Twin-variable `algFPHPWithTwins` has the exact same refutation degree as `algFPHP` over every
commutative ring `R`. -/
theorem refutableInDegree_algFPHPWithTwins_iff {m n d : ℕ} {R : Type*} [CommRing R] :
    PC.RefutableInDegree (algFPHPWithTwins m n R) d ↔
      PC.RefutableInDegree (algFPHP m n R) d := by
  rw [algFPHPWithTwins, PC.refutableInDegree_toPCRSystem_iff, ← algFPHP_eq_append_boolAxioms]

end Cslib.Logic.PL.Algebraic
