/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.PairwiseIndependentHash.Toeplitz
public import CslibFrontier.Probability.UniversalHash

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

Without the offset, the linear maps `w ↦ T w` (`Cslib.BitString.toeplitzMul`, seed `L + M - 1`
bits) map every nonzero input uniformly (`Cslib.BitString.uniform_toeplitzMul_nonzero`) and are
`2 ^ (-L)`-Δ-universal (`Cslib.BitString.isDeltaUniversalHash_toeplitzMul`) and two-universal
(`Cslib.BitString.isTwoUniversal_toeplitzMul`). Both families are images of the shared additive
seed map `Cslib.Probability.toeplitzMulVecHom`.

## Main definitions

* `Cslib.BitString.toeplitzMul`: the binary linear map `w ↦ Matrix.toeplitz a *ᵥ w` from
  `BitString M` to `BitString L`, seeded by `a : BitString (L + M - 1)`.
* `Cslib.BitString.toeplitzMulBits`: executable list-based binary Toeplitz matrix-vector product
  matching `Cslib.BitString.toeplitzMul`.

## Main results

* `Cslib.BitString.toeplitz_mulVec_surjective_bool`: Boolean Toeplitz matrices reach every vector
  from a nonzero vector.
* `Cslib.BitString.isPairwiseIndependentHash_toeplitzHash_bool`: Toeplitz hashing of bit strings
  is pairwise independent.
* `Cslib.BitString.uniform_toeplitzMul_nonzero`: `toeplitzMul a w` is uniform on `BitString L` for
  every nonzero `w : BitString M`.
* `Cslib.BitString.isDeltaUniversalHash_toeplitzMul`: `toeplitzMul` is `2 ^ (-L)`-Δ-universal.
* `Cslib.BitString.isTwoUniversal_toeplitzMul`: linear Toeplitz hashing of bit strings is
  two-universal.
* `Cslib.BitString.toeplitzMulBits_eq`: bit-for-bit equality between `toeplitzMulBits` and
  `toeplitzMul`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, Section 4.6][KatzLindell2020]
-/

public section

namespace Cslib.BitString

open Cslib.Probability Cslib.Probability.PMF Matrix
open scoped ENNReal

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
  isPairwiseIndependentHash_add_of_surjective toeplitzMulVecHom
    fun _ _ hx c => (toeplitz_mulVec_surjective_bool (m := m) (sub_ne_zero.2 hx) c).imp
      fun _ ha => by simpa only [toeplitzMulVecHom_apply, mulVec_sub] using ha

/-- The binary linear Toeplitz hash `w ↦ Matrix.toeplitz a *ᵥ w` from `M`-bit strings to
`L`-bit strings, seeded by `a : BitString (L + M - 1)`. -/
@[expose] def toeplitzMul {L M : ℕ} (a : BitString (L + M - 1)) (w : BitString M) : BitString L :=
  toeplitz a *ᵥ w

/-- Applying `toeplitzMul a` to `w` computes `Matrix.toeplitz a *ᵥ w`. -/
@[simp] theorem toeplitzMul_apply {L M : ℕ} (a : BitString (L + M - 1)) (w : BitString M) :
    toeplitzMul a w = toeplitz a *ᵥ w :=
  rfl

/-- Executable list-based binary Toeplitz matrix-vector product matching
`Cslib.BitString.toeplitzMul`. -/
@[expose] def toeplitzMulBits (L M : ℕ) (aBits wBits : List Bool) : List Bool :=
  (List.range L).map fun i =>
    ((List.range M).map fun j =>
      aBits.getD (i + (M - 1 - j)) false && wBits.getD j false).foldl xor false

/-- `toeplitzMulBits L M aBits wBits` always has length `L`. -/
@[simp, scoped grind =] theorem length_toeplitzMulBits (L M : ℕ) (aBits wBits : List Bool) :
    (toeplitzMulBits L M aBits wBits).length = L := by
  simp [toeplitzMulBits]

/-- Bit-for-bit equality between `toeplitzMulBits` and `Cslib.BitString.toeplitzMul`. -/
theorem toeplitzMulBits_eq {L M : ℕ} (a : BitString (L + M - 1)) (w : BitString M) :
    toeplitzMulBits L M (List.ofFn a) (List.ofFn w) = List.ofFn (toeplitzMul a w) := by
  have hfold : ∀ (i : Fin L) (r : ℕ) (hr : r ≤ M),
      ((List.range r).map fun j =>
        (List.ofFn a).getD (i.val + (M - 1 - j)) false && (List.ofFn w).getD j false).foldl
        xor false =
        ∑ j : Fin r, a ⟨i.val + (M - 1 - j.val), by omega⟩ * w ⟨j.val, by omega⟩ := by
    intro i r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton,
        List.foldl_cons, List.foldl_nil, ih (by omega), Fin.sum_univ_castSucc,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left (by omega), dite_eq_left (by omega)]
      rfl
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [toeplitzMulBits, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    toeplitzMul_apply, Matrix.mulVec, dotProduct, Matrix.toeplitz_apply]
  exact hfold ⟨i, by simpa using hi⟩ M le_rfl

/-- For every nonzero `w : BitString M`, `toeplitzMul a w` is uniformly distributed on `BitString L`
when `a` is uniform. -/
theorem uniform_toeplitzMul_nonzero {L M : ℕ} {w : BitString M} (hw : w ≠ 0) :
    (PMF.uniformOfFintype (BitString (L + M - 1))).map (fun a => toeplitzMul a w) =
      PMF.uniformOfFintype (BitString L) :=
  uniformOfFintype_map_addHom
    ((Pi.evalAddMonoidHom (fun _ : Fin M → Bool => Fin L → Bool) w).comp toeplitzMulVecHom)
    (toeplitz_mulVec_surjective_bool (m := L) hw)

/-- The binary Toeplitz family `toeplitzMul` is `2 ^ (-L)`-Δ-universal. -/
theorem isDeltaUniversalHash_toeplitzMul (L M : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString (L + M - 1)))
      (toeplitzMul (L := L) (M := M)) (Fintype.card (BitString L) : ℝ≥0∞)⁻¹ := by
  refine IsDeltaUniversalHash.of_map_sub_eq_uniform fun w w' hne => ?_
  have hsub (a : BitString (L + M - 1)) :
      toeplitzMul a w - toeplitzMul a w' = toeplitzMul a (w - w') := by
    simp [toeplitzMul, mulVec_sub]
  simp_rw [hsub]
  exact uniform_toeplitzMul_nonzero (sub_ne_zero.2 hne)

/-- **Linear Boolean Toeplitz hashing is two-universal**: without an additive offset, multiplying
`w : BitString M` by a uniformly random `L × M` Boolean Toeplitz matrix has collision probability
at most `2⁻ᴸ` on distinct inputs (via `isDeltaUniversalHash_toeplitzMul`). At the all-zero input a
linear Toeplitz hash always returns zero, so the affine sibling's uniform-marginal conclusion
requires the random offset [Katz and Lindell, 3rd ed., Exercise 4.26, p. 144 (locator not verified
against primary PDF)][KatzLindell2020]. -/
theorem isTwoUniversal_toeplitzMul (L M : ℕ) :
    IsTwoUniversal (PMF.uniformOfFintype (BitString (L + M - 1))) (toeplitzMul (L := L) (M := M)) :=
  (isDeltaUniversalHash_toeplitzMul L M).isTwoUniversal

end Cslib.BitString
