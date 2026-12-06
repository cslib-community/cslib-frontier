/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.MinEntropy.LeftoverHash
public import CslibFrontier.Probability.PairwiseIndependentHash.Toeplitz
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
`m + n - 1` bits) are still two-universal (`Cslib.BitString.isTwoUniversal_toeplitzLinear`). By
the leftover hash lemma they extract `m` bits from a source of min-entropy at least `k` with error
`Real.sqrt (2 ^ (m - k)) / 2`, jointly with the public seed
(`Cslib.BitString.toeplitzLinearExt_leftover_hash`).

## Main definitions

* `Cslib.BitString.toeplitzLinearExt`: the linear map `x ↦ T x` of bit strings, for the Toeplitz
  matrix `T` with diagonals given by the seed.

## Main results

* `Cslib.BitString.toeplitz_mulVec_surjective_bool`: Boolean Toeplitz matrices reach every vector
  from a nonzero vector.
* `Cslib.BitString.isPairwiseIndependentHash_toeplitzHash_bool`: Toeplitz hashing of bit strings
  is pairwise independent.
* `Cslib.BitString.isTwoUniversal_toeplitzLinear`: linear Toeplitz hashing of bit strings is
  two-universal.
* `Cslib.BitString.toeplitzLinearExt_leftover_hash`: the leftover hash lemma in bits for linear
  Toeplitz hashing.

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

/-- **Toeplitz hashing of bit strings is pairwise independent**: the maps `x ↦ T x + v` from
`n`-bit strings to `m`-bit strings, for a uniformly random `m × n` Toeplitz matrix `T` over `Bool`
and an independent uniformly random offset `v`, form a pairwise independent hash family [Katz and
Lindell, Exercise 4.26][KatzLindell2020]. -/
theorem isPairwiseIndependentHash_toeplitzHash_bool :
    IsPairwiseIndependentHash
      (toeplitzHash : (Fin (m + n - 1) → Bool) × (Fin m → Bool) → (Fin n → Bool) → Fin m → Bool) :=
  isPairwiseIndependentHash_add_of_surjective
    (AddMonoidHom.mk' (fun (a : Fin (m + n - 1) → Bool) (x : Fin n → Bool) => toeplitz a *ᵥ x)
      fun a b => funext fun x => by rw [Pi.add_apply, toeplitz_add, add_mulVec])
    fun _ _ hx c => (toeplitz_mulVec_surjective_bool (m := m) (sub_ne_zero.2 hx) c).imp
      fun _ ha => by simpa only [AddMonoidHom.mk'_apply, mulVec_sub] using ha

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
  have hsub : (fun a : BitString (m + n - 1) =>
      toeplitzLinearExt n m x a - toeplitzLinearExt n m y a) =
      fun a => Matrix.toeplitz a *ᵥ (x - y) :=
    funext fun a => (Matrix.mulVec_sub (Matrix.toeplitz a) x y).symm
  rw [hsub]
  let hom : BitString (m + n - 1) →+ BitString m :=
    { toFun := fun a => Matrix.toeplitz a *ᵥ (x - y)
      map_zero' := by simp [Matrix.toeplitz_zero]
      map_add' := fun a b => by rw [Matrix.toeplitz_add, Matrix.add_mulVec] }
  exact uniformOfFintype_map_addHom hom (toeplitz_mulVec_surjective_bool (sub_ne_zero.mpr hxy))

/-- **Leftover hashing with a linear Toeplitz matrix, in bits**: multiplying `n` raw bits of
min-entropy at least `k` by a uniformly random `m × n` Boolean Toeplitz matrix, given by an
`(m + n - 1)`-bit public seed, gives `m` bits within `Real.sqrt (2 ^ (m - k)) / 2` of uniform,
jointly with the seed. -/
theorem toeplitzLinearExt_leftover_hash (n m : ℕ) {source : PMF (BitString n)} {k : ℝ}
    (hk : k ≤ minEntropy source) :
    dist (seededHash (PMF.uniformOfFintype (BitString (m + n - 1))) source
        fun a x => toeplitzLinearExt n m x a)
      ((PMF.uniformOfFintype (BitString (m + n - 1))).bind fun s =>
        (PMF.uniformOfFintype (BitString m)).map (s, ·)) ≤
      Real.sqrt (2 ^ ((m : ℝ) - k)) / 2 :=
  (isTwoUniversal_toeplitzLinear n m).leftover_hash_two_pow (by simp) hk

end Cslib.BitString
