/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaRestriction

/-!
# `ΠΣ` circuits as depth-three product gates

A `ΠΣ` circuit over `𝔽₂` (`Cslib.Logic.PL.SemanticPC.PiSigma`) is the cube-valued reading of a
depth-three product gate (`Cslib.Circuits.DepthThree.Term`): both are a product of affine forms.
`PiSigma.toTerm` gives the term with the same forms, and `PiSigma.eval_eq_eval_polynomial` says
that the cube evaluation of the `ΠΣ` circuit is the evaluation, at the bits of the point, of the
polynomial that term represents.

## Main definitions

* `Cslib.Logic.PL.SemanticPC.PiSigma.toTerm`: the depth-three term with the same affine forms.

## Main results

* `Cslib.Logic.PL.SemanticPC.PiSigma.eval_eq_eval_polynomial`: `PiSigma.eval` is the cube
  evaluation of `PiSigma.toTerm`'s polynomial.
-/

@[expose] public section

namespace Cslib.Logic.PL.SemanticPC

open Cslib.Circuits Cslib.BitString

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The depth-three product gate with the same affine forms as a `ΠΣ` circuit: one factor per
form, with the form's linear part as coefficients and its constant term as constant. -/
def PiSigma.toTerm (f : PiSigma V) : DepthThree.Term (ZMod 2) V f.length where
  coefficients j := (f.get j).row
  constants j := (f.get j).const

/-- **A `ΠΣ` circuit is the cube evaluation of the corresponding depth-three term.** Evaluating the
circuit at a point of the Boolean cube agrees with evaluating the polynomial of its
`DepthThree.Term` at the bits of the point. -/
theorem PiSigma.eval_eq_eval_polynomial (f : PiSigma V) (x : V → Bool) :
    f.eval x = MvPolynomial.eval (bits x) f.toTerm.polynomial := by
  simp only [PiSigma.eval, DepthThree.Term.polynomial, PiSigma.toTerm, map_prod, map_add, map_sum,
    MvPolynomial.smul_eval, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [AffineForm.eval_eq_dotProduct, dotProduct]
  simp [List.get_eq_getElem]

end Cslib.Logic.PL.SemanticPC
