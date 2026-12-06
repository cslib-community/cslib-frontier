/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, `Mathlib/RingTheory/Teichmuller.lean`)

public import CslibFrontier.Init
public import Mathlib.RingTheory.Teichmuller

/-!
# The Teichmüller section in equal characteristic

Let `R` be an `I`-adically complete ring of prime characteristic `p` with `R ⧸ I` of
characteristic `p`. Mathlib's `Perfection.quotientMulEquiv` identifies the perfections of `R` and
`R ⧸ I` as monoids. Since `R` has characteristic `p`, its forward map
`Perfection.map p (Ideal.Quotient.mk I)` is additive, so the identification is a ring
equivalence. When `R ⧸ I` is perfect, the inverse followed by the zeroth coefficient is a
ring-homomorphism section of `Ideal.Quotient.mk I`: the Teichmüller lift, which is additive in
equal characteristic.

## Main definitions

* `Perfection.quotientRingEquiv` : `Perfection.quotientMulEquiv` as a ring equivalence.
* `Perfection.residueSection` : a ring homomorphism `R ⧸ I →+* R` for perfect `R ⧸ I`.

## Main results

* `Perfection.mk_residueSection` : `residueSection` is a section of the quotient map.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 18.1][OpenAI2026HamiltonianPermanent]: the coefficient field of the completion at a
  place with finite residue field, obtained by lifting the roots of `T ^ q - T`.
-/

public section

namespace Perfection

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  (I : Ideal R) [CharP (R ⧸ I) p] [IsAdicComplete I R]

/-- In equal characteristic, `Perfection.quotientMulEquiv` is additive, hence a ring
equivalence. -/
noncomputable def quotientRingEquiv : Perfection R p ≃+* Perfection (R ⧸ I) p where
  __ := quotientMulEquiv p I
  map_add' := map_add (map p (Ideal.Quotient.mk I))

@[simp] theorem toMulEquiv_quotientRingEquiv :
    (quotientRingEquiv p I : Perfection R p ≃* Perfection (R ⧸ I) p) = quotientMulEquiv p I :=
  MulEquiv.ext fun _ => rfl

/-- For perfect `R ⧸ I`, the Teichmüller lift `R ⧸ I →+* R`, a ring-homomorphism section of the
quotient map. -/
noncomputable def residueSection [PerfectRing (R ⧸ I) p] : (R ⧸ I) →+* R :=
  (coeff R p 0).comp (((quotientRingEquiv p I).symm : _ →+* _).comp
    (lift p _ _ (RingHom.id (R ⧸ I))))

@[simp] theorem mk_residueSection [PerfectRing (R ⧸ I) p] (a : R ⧸ I) :
    Ideal.Quotient.mk I (residueSection p I a) = a :=
  congrArg (coeff (R ⧸ I) p 0) ((quotientRingEquiv p I).apply_symm_apply _)

end Perfection
