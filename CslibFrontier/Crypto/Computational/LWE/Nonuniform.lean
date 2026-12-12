/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
import CslibFrontier.Probability.PMF.Subsingleton

/-!
# Decision LWE against adversaries with advice

`DecisionLWE` is equivalent to the computational indistinguishability of the encoded real and
uniform matrices `LWE.realEnsemble` and `LWE.uniformEnsemble` (`decisionLWE_iff_encoded`).
`NonuniformDecisionLWE` asks the same pair to be `NonuniformlyIndistinguishable`: distinguishers
may read a polynomially bounded advice word. It implies `DecisionLWE`
(`NonuniformDecisionLWE.toDecisionLWE`).

This is a definition, not an assertion that the assumption holds.

## Main definitions

* `Cslib.Crypto.NonuniformDecisionLWE`: decision LWE against distinguishers with polynomial
  advice.

## Main results

* `Cslib.Crypto.NonuniformDecisionLWE.toDecisionLWE`: nonuniform decision LWE implies
  `DecisionLWE`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], Sections 2 and 4.
-/

@[expose] public section

namespace Cslib.Crypto

/-- **Nonuniform decision LWE**, novel to this library: the encoded real matrix `[B * t + e | B]`,
with a uniform secret and independent errors from `noise κ`, is `NonuniformlyIndistinguishable`
from a uniform matrix of the same shape, at modulus `2 ^ w κ` with `n κ` secret coordinates and
`m κ` samples. [Regev2009], Section 2, p. 15, and Section 4, Lemma 4.1, p. 30, is the closest
source; this is `DecisionLWE` (through `decisionLWE_iff_encoded`, with all of its deviations from
the source) with distinguishers that also read a polynomially bounded advice word. Admitting these
distinguishers strengthens `DecisionLWE`, which it implies (`NonuniformDecisionLWE.toDecisionLWE`);
the converse is not claimed. Plausible: no nonuniform algorithm is known to beat uniform ones on
the lattice problems behind Regev's worst-case hardness results, and like `DecisionLWE` the
assumption fails for zero noise. -/
def NonuniformDecisionLWE (n m w : ℕ → ℕ) (noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))) : Prop :=
  NonuniformlyIndistinguishable (LWE.realEnsemble n m w noise) (LWE.uniformEnsemble n m w)

/-- Nonuniform decision LWE implies `DecisionLWE`: a uniform distinguisher ignores empty
advice. -/
theorem NonuniformDecisionLWE.toDecisionLWE {n m w : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))} (h : NonuniformDecisionLWE n m w noise) :
    DecisionLWE n m w noise :=
  (decisionLWE_iff_encoded n m w noise).mpr h.computationallyIndistinguishable

/- With no samples, the real and uniform matrices are the same empty matrix, so nonuniform
decision LWE holds. -/
private example (n w : ℕ → ℕ) (noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))) :
    NonuniformDecisionLWE n (fun _ => 0) w noise := by
  have h : LWE.realEnsemble n (fun _ => 0) w noise = LWE.uniformEnsemble n (fun _ => 0) w := by
    funext κ
    exact congrArg (PMF.map _) (Probability.PMF.eq_of_subsingleton _ _)
  rw [NonuniformDecisionLWE, h]
  exact NonuniformlyIndistinguishable.refl _

end Cslib.Crypto
