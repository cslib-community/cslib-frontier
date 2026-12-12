/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.PairwiseIndependentHash.Toeplitz
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Probability.PairwiseIndependentHash.Shift
import CslibFrontier.Probability.Uniform

/-!
# Toeplitz hashing of bit strings

The Toeplitz hash `Cslib.Probability.toeplitzHash` over `Bool`, the maps `x ↦ T x + v` of bit
strings for a Toeplitz matrix `T` and an offset `v`, is pairwise independent
(`Cslib.BitString.isPairwiseIndependentHash_toeplitzHash_bool`) [Katz and Lindell,
Exercise 4.26][KatzLindell2020]. Mathlib has no `Field Bool` instance, so the field case
`Cslib.Probability.isPairwiseIndependentHash_toeplitzHash` does not apply directly; the
surjectivity of `a ↦ toeplitz a *ᵥ d` for `d ≠ 0` transfers from `ZMod 2` along the ring isomorphism
`Cslib.BitString.bitEquiv` (`Cslib.BitString.toeplitz_mulVec_surjective_bool`). From `n` bits to
`m` bits, its seeds have `n + 2 m - 1` bits, against `m n + m` for the affine family
`Cslib.BitString.LinearHash.affineHash`.

Without the offset, the linear maps `x ↦ T x` (`Cslib.BitString.toeplitzLinearExt`, seed
`m + n - 1` bits) are still two-universal (`Cslib.BitString.isTwoUniversal_toeplitzLinear`).
Both families are images of one additive map `a ↦ (x ↦ T x)` of seeds
(`Cslib.BitString.toeplitzMulVecHom`).

## Main definitions

* `Cslib.BitString.toeplitzMulVecHom`: the seed-to-map homomorphism `a ↦ (x ↦ T x)`.
* `Cslib.BitString.toeplitzLinearExt`: the linear map `x ↦ T x` of bit strings, for the Toeplitz
  matrix `T` with diagonals given by the seed.

## Main results

* `Cslib.BitString.toeplitz_mulVec_surjective_bool`: Boolean Toeplitz matrices reach every vector
  from a nonzero vector.
* `Cslib.BitString.isPairwiseIndependentHash_toeplitzHash_bool`: Toeplitz hashing of bit strings
  is pairwise independent.
* `Cslib.BitString.isTwoUniversal_toeplitzLinear`: linear Toeplitz hashing of bit strings is
  two-universal.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, Section 4.6][KatzLindell2020]
-/

public section

namespace Cslib.BitString

open Cslib.Probability Cslib.Probability.PMF Matrix

variable {m n : ℕ}

/-- **Boolean Toeplitz matrices reach every vector**: for every nonzero bit string `d`, every bit
string is `T d` for some `m × n` Toeplitz matrix `T` over `Bool`. -/
theorem toeplitz_mulVec_surjective_bool {d : Fin n → Bool} (hd : d ≠ 0) :
    Function.Surjective fun a : Fin (m + n - 1) → Bool => toeplitz a *ᵥ d := by
  intro c
  have hd' : (bitEquiv.symm ∘ d : Fin n → ZMod 2) ≠ 0 := fun h =>
    hd (funext fun j => by simpa using congrArg bitEquiv (congrFun h j))
  obtain ⟨a, ha⟩ := toeplitz_mulVec_surjective (m := m) hd' (bitEquiv.symm ∘ c)
  refine ⟨bitEquiv ∘ a, funext fun i => ?_⟩
  simpa only [mulVec, dotProduct, toeplitz_apply, map_sum, map_mul, Function.comp_apply,
    RingEquiv.apply_symm_apply] using congrArg bitEquiv (congrFun ha i)

/-- The Boolean Toeplitz matrix-vector product as an additive map of seeds: the seed
`a : Fin (m + n - 1) → Bool` goes to the map `x ↦ T x` for the `m × n` Toeplitz matrix `T` with
diagonals `a`. -/
def toeplitzMulVecHom :
    (Fin (m + n - 1) → Bool) →+ (Fin n → Bool) → Fin m → Bool :=
  AddMonoidHom.mk' (fun a x => toeplitz a *ᵥ x)
    fun a b => funext fun x => by rw [Pi.add_apply, toeplitz_add, add_mulVec]

/-- **Toeplitz hashing of bit strings is pairwise independent**: the maps `x ↦ T x + v` from
`n`-bit strings to `m`-bit strings, for a uniformly random `m × n` Toeplitz matrix `T` over `Bool`
and an independent uniformly random offset `v`, form a pairwise independent hash family [Katz and
Lindell, Exercise 4.26][KatzLindell2020]. -/
theorem isPairwiseIndependentHash_toeplitzHash_bool :
    IsPairwiseIndependentHash
      (toeplitzHash : (Fin (m + n - 1) → Bool) × (Fin m → Bool) → (Fin n → Bool) → Fin m → Bool) :=
  isPairwiseIndependentHash_add_of_surjective toeplitzMulVecHom
    fun _ _ hx c => (toeplitz_mulVec_surjective_bool (m := m) (sub_ne_zero.2 hx) c).imp
      fun _ ha => by simpa only [toeplitzMulVecHom, AddMonoidHom.mk'_apply, mulVec_sub] using ha

/-- **Linear Toeplitz extractor**: multiplies `x : BitString n` by the `m × n` Boolean Toeplitz
matrix with diagonals `a : BitString (m + n - 1)`. -/
@[expose] def toeplitzLinearExt (n m : ℕ) (x : BitString n) (a : BitString (m + n - 1)) :
    BitString m :=
  Matrix.toeplitz a *ᵥ x

/-- Linear Boolean Toeplitz hashing is `2⁻ᵐ`-Δ-universal (and hence two-universal). -/
theorem isTwoUniversal_toeplitzLinear (n m : ℕ) :
    IsTwoUniversal (PMF.uniformOfFintype (BitString (m + n - 1)))
      (fun a x => toeplitzLinearExt n m x a) := by
  refine (IsDeltaUniversalHash.of_map_sub_eq_uniform fun x y hxy => ?_).isTwoUniversal
  refine Eq.trans ?_ (uniformOfFintype_map_addHom
    ((Pi.evalAddMonoidHom (fun _ : Fin n → Bool => Fin m → Bool) (x - y)).comp toeplitzMulVecHom)
    (toeplitz_mulVec_surjective_bool (m := m) (sub_ne_zero.mpr hxy)))
  congr 1
  funext a
  simp [toeplitzLinearExt, toeplitzMulVecHom, mulVec_sub]

end Cslib.BitString
