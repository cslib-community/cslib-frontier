/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import CslibFrontier.Probability.BitString
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Probability.Uniform

/-!
# Uniform coordinates in binary polynomial evaluation domains

Read a tape as the coefficients of a binary polynomial, constant term first, and map it
into the quotient by a polynomial modulus. The quotient map can identify different
polynomials, but all fibers over the evaluation domain have the same size.

## Main definitions

* `Cslib.PCP.decodeBinaryEvaluationPoint`: map a bounded prefix to the evaluation domain.

## Main results

* `Cslib.PCP.uniformList_map_decodeBinaryEvaluationPoint`: a uniform tape decodes to a
  uniform point for any modulus.
* `Cslib.PCP.uniformList_map_decodeBinaryEvaluationPoint_modulus`: a prefix at least as
  wide as the monic modulus's degree samples the entire quotient uniformly.

## References

* [BenSassonSudan2008], §5.2, for the binary evaluation domain in the wrapped de Bruijn
  construction.
-/

public section

namespace Cslib.PCP

open Polynomial
open scoped Polynomial

/-- Interpret the first `n` bits of a tape as polynomial coefficients in increasing degree,
then reduce modulo `q`. Short tapes are implicitly padded with zero coefficients. -/
@[expose]
noncomputable def decodeBinaryEvaluationPoint (q : (ZMod 2)[X]) (n : ℕ) (tape : List Bool) :
    (degreeLT (ZMod 2) n).map (AdjoinRoot.mkₐ q).toLinearMap :=
  ⟨AdjoinRoot.mk q (polyOfBits (tape.take n)),
    ⟨_, mem_degreeLT.mpr ((degree_polyOfBits_lt _).trans_le
      (Nat.cast_le.mpr (List.length_take_le ..))), rfl⟩⟩

/-- Decoding `n` fair bits is uniform on the image of the degree-<`n` polynomials
under the quotient map, including when several polynomials give the same point. -/
theorem uniformList_map_decodeBinaryEvaluationPoint (q : (ZMod 2)[X]) (n : ℕ)
    [Fintype ((degreeLT (ZMod 2) n).map (AdjoinRoot.mkₐ q).toLinearMap)] :
    (BitString.uniformList n).map (decodeBinaryEvaluationPoint q n) =
      Probability.PMF.uniformOfFintype
        ((degreeLT (ZMod 2) n).map (AdjoinRoot.mkₐ q).toLinearMap) := by
  let domain := (degreeLT (ZMod 2) n).map (AdjoinRoot.mkₐ q).toLinearMap
  have hpoly (bits : Fin n → Bool) :
      (decodeBinaryEvaluationPoint q n (List.ofFn bits) : AdjoinRoot q) =
        AdjoinRoot.mk q (polyOfBits (List.ofFn bits)) := by
    have ht : (List.ofFn bits).take n = List.ofFn bits := by simp
    simp only [decodeBinaryEvaluationPoint, ht]
  let decode : (Fin n → Bool) →+ domain :=
    AddMonoidHom.mk' (decodeBinaryEvaluationPoint q n ∘ List.ofFn) fun a b => by
      apply Subtype.ext
      change (decodeBinaryEvaluationPoint q n (List.ofFn (a + b))).val =
        (decodeBinaryEvaluationPoint q n (List.ofFn a)).val +
          (decodeBinaryEvaluationPoint q n (List.ofFn b)).val
      rw [hpoly, hpoly, hpoly, ← map_add]
      congr 1
      ext i
      by_cases hi : i < n <;> simp [coeff_polyOfBits, hi, ← map_add]
  have hsurj : Function.Surjective decode := by
    rintro ⟨_, p, hp, rfl⟩
    refine ⟨fun i => BitString.bitEquiv (p.coeff i), Subtype.ext ?_⟩
    change (decodeBinaryEvaluationPoint q n (List.ofFn _)).val = AdjoinRoot.mk q p
    rw [hpoly]
    congr 1
    ext i
    by_cases hi : i < n
    · simp [coeff_polyOfBits, hi]
    · have hz := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hp) i (Nat.le_of_not_gt hi)
      simp [coeff_polyOfBits, hi, hz]
  rw [BitString.uniformList, PMF.map_comp]
  exact Probability.PMF.uniformOfFintype_map_addHom decode hsurj

/-- The decoded prefix is uniform over the entire quotient once it is at least as wide as
the degree of the supplied monic binary modulus. The tape may have an unused suffix. -/
theorem uniformList_map_decodeBinaryEvaluationPoint_modulus (modulusTail : List Bool)
    [Fintype (AdjoinRoot (polyOfBits (modulusTail ++ [true])))]
    {width tapeLength : ℕ} (hwidth : modulusTail.length ≤ width) (htape : width ≤ tapeLength) :
    let g := polyOfBits (modulusTail ++ [true])
    (BitString.uniformList tapeLength).map
        (fun tape => (decodeBinaryEvaluationPoint g width tape : AdjoinRoot g)) =
      Probability.PMF.uniformOfFintype (AdjoinRoot g) := by
  let g := polyOfBits (modulusTail ++ [true])
  let domain := (degreeLT (ZMod 2) width).map (AdjoinRoot.mkₐ g).toLinearMap
  let point (tape : List Bool) : AdjoinRoot g := decodeBinaryEvaluationPoint g width tape
  have hprefix : point ∘ List.take width = point := by
    funext tape
    simp only [point, Function.comp_apply, decodeBinaryEvaluationPoint, List.take_take, min_self]
  have hsurj : Function.Surjective (Subtype.val : domain → AdjoinRoot g) := by
    intro x
    let B := BinaryField.modulusBasis modulusTail
    let bits := BinaryField.fieldBits B x
    have hlen : bits.length = modulusTail.length := BinaryField.length_fieldBits B x
    refine ⟨decodeBinaryEvaluationPoint g width bits, ?_⟩
    change AdjoinRoot.mk g (polyOfBits (bits.take width)) = x
    rw [List.take_of_length_le (hlen.le.trans hwidth)]
    exact (BinaryField.fieldOfBits_modulusBasis_of_length_le _ _ hlen.le).symm.trans
      (BinaryField.fieldOfBits_fieldBits B x)
  let e : domain ≃ AdjoinRoot g := Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, hsurj⟩
  let : Fintype domain := Fintype.ofEquiv _ e.symm
  change (BitString.uniformList tapeLength).map point = _
  rw [← hprefix, ← PMF.map_comp, BitString.uniformList_take htape]
  change (BitString.uniformList width).map (e ∘ decodeBinaryEvaluationPoint g width) = _
  rw [← PMF.map_comp, uniformList_map_decodeBinaryEvaluationPoint]
  exact Probability.PMF.uniformOfFintype_map_equiv e

end Cslib.PCP
