/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Binary alphabet membership constraints

An alphabet supplied as coordinate words gives a polynomial that vanishes precisely on its
decoded symbols. It supplies the alphabet polynomial $P_{\hat\Sigma}(y_1)$ used at translated
vertices in [BenSassonSudan2008], §5.2, equation (5.5), p. 583. The local predicates and
the interpolation combining them with the alphabet check remain open under #8457.

## Main definitions

* `Cslib.PCP.alphabetMembershipTerms`: compile an alphabet into the affine verifier's term
  format for one chosen answer variable.

## Main results

* `Cslib.PCP.eval_polynomialOfTerms_alphabetMembershipTerms`: the compiled polynomial
  vanishes exactly on symbols in the decoded alphabet.
* `Cslib.PCP.computableInPolyTime_alphabetMembershipTerms`: the compiler takes polynomial
  time in the explicit input words and the binary variable index.
-/

public section

namespace Cslib.PCP

open BinaryField Turing.MultiTapeTM

/-- The terms for membership of one answer in an explicit alphabet. The modulus tail omits
its leading one, and alphabet words are read at the modulus width. -/
def alphabetMembershipTerms (tail : List Bool) (alphabet : List (List Bool))
    (index : ℕ) : List PolynomialTerm :=
  PolynomialTerm.ofCoefficients index (nodalWords tail alphabet)

/-- The terms vanish exactly when the chosen variable belongs to the decoded alphabet. -/
theorem eval_polynomialOfTerms_alphabetMembershipTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (index : ℕ) (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true]))) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (alphabetMembershipTerms tail alphabet index)) = 0 ↔
      x index ∈ alphabet.map (fieldOfBits (modulusBasis tail)) := by
  rw [alphabetMembershipTerms, polynomialOfTerms_ofCoefficients]
  change MvPolynomial.eval x (Polynomial.toMvPolynomial index _) = 0 ↔ _
  simpa only [MvPolynomial.eval_toMvPolynomial] using
    eval_nodalWords_eq_zero_iff tail alphabet (x index)

/-- Compiling the terms takes polynomial time in the modulus tail, explicitly framed alphabet,
and binary variable index. -/
@[fun_prop]
theorem computableInPolyTime_alphabetMembershipTerms {I : Type} {enc : I ↪ List Bool}
    {tail : I → List Bool} {alphabet : I → List (List Bool)} {index : I → ℕ}
    (htail : ComputableInPolyTime tail enc encBits)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hindex : ComputableInPolyTime index enc encNat) :
    ComputableInPolyTime (fun a => alphabetMembershipTerms (tail a) (alphabet a) (index a))
      enc (encList PolynomialTerm.enc) :=
  computableInPolyTime_ofCoefficients hindex (computableInPolyTime_nodalWords htail halphabet)

end Cslib.PCP
