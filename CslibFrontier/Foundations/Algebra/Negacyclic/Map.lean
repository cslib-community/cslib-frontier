/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Data.ZMod.Basic

/-!
# Coefficient ring maps for negacyclic rings

Lifts a ring homomorphism `f : R →+* S` coefficientwise to a ring homomorphism
`Negacyclic.mapPoly f : Negacyclic R d →+* Negacyclic S d`, together with its specialization
`Negacyclic.castPoly` reducing integer negacyclic polynomials modulo `q`.

## Main definitions

* `Cslib.Negacyclic.mapPoly`: coefficientwise ring homomorphism `Negacyclic R d →+* Negacyclic S d`.
* `Cslib.Negacyclic.castPoly`: coefficientwise reduction modulo `q`,
  `Negacyclic ℤ d →+* Negacyclic (ZMod q) d`.

## Main results

* `Cslib.Negacyclic.coeffs_mapPoly`, `Cslib.Negacyclic.mapPoly_smul`: coefficient extraction and
  scalar compatibility for `mapPoly`.
-/

@[expose] public section

namespace Cslib.Negacyclic

/-- Lift a coefficient ring homomorphism `f : R →+* S` coefficientwise to a ring homomorphism
`Negacyclic R d →+* Negacyclic S d`. -/
def mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ} (f : R →+* S) :
    Negacyclic R d →+* Negacyclic S d where
  toFun p := Negacyclic.ofCoeffs (f ∘ p.coeffs)
  map_one' := by
    ext i
    simp only [Function.comp_apply, Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' p q := by
    ext i
    simpa only [Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_mul] using
      congrFun (map_negacyclicMul f p.coeffs q.coeffs) i
  map_zero' := by
    ext i
    simp
  map_add' p q := by
    ext i
    simp

@[simp] theorem coeffs_mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (p : Negacyclic R d) (i : Fin d) :
    (mapPoly f p).coeffs i = f (p.coeffs i) := rfl

/-- Coefficientwise reduction of an integer negacyclic polynomial modulo `q`. -/
abbrev castPoly {d q : ℕ} : Negacyclic ℤ d →+* Negacyclic (ZMod q) d :=
  mapPoly (Int.castRingHom (ZMod q))

/-- `mapPoly f` intertwines scalar multiplication in `R` and `S`. -/
theorem mapPoly_smul {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (r : R) (p : Negacyclic R d) :
    mapPoly f (r • p) = f r • mapPoly f p := by
  ext i
  simp

end Cslib.Negacyclic
