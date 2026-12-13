/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial Bit-Length Bounds for Encoded Group Elements

From the polynomial-time certificates for `order`, `generator`, and `smul` on a
`PrimeOrderGroupFamily`, together with generator surjectivity `smul_generator_surjective`, every
encoded group element `F.encode d x` has bit-length bounded by a fixed polynomial in the
description length `(F.encDesc d).length`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.elemLenBound`: uniform polynomial upper bound on
  `(F.encode d x).length` extracted from `exists_length_encode_le`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_length_encode_le`: uniform polynomial bound on
  `(F.encode d x).length` in terms of `(F.encDesc d).length`.
* `Cslib.Crypto.PrimeOrderGroupFamily.length_encode_le_elemLenBound`: pointwise length bound
  `(F.encode d x).length ≤ F.elemLenBound d`.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_elemLenBound`: unary polynomial-time
  certificate for `F.elemLenBound`.
* `Cslib.Crypto.PrimeOrderGroupFamily.length_smul_encode_le_elemLenBound`: word-level scalar
  multiples of encoded elements also fit in `F.elemLenBound d`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM

variable (F : PrimeOrderGroupFamily)

/-- Every encoded group element `F.encode d x` has bit-length polynomially bounded in
`(F.encDesc d).length`. -/
theorem exists_length_encode_le :
    ∃ c k : ℕ, ∀ d : F.Desc, ∀ x : F.Carrier d,
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ k := by
  obtain ⟨co, ko, hord⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨cg, kg, hgen⟩ := F.computableInPolyTime_generator.polyBounded_length.exists_le
  obtain ⟨cs, ks, hsmul⟩ := F.computableInPolyTime_smul.polyBounded_length.exists_le
  have hpoly : PolynomiallyBounded
      (fun L => cs * (2 * L + 4 * (co * (L + 1) ^ ko) + 4 * (cg * (L + 1) ^ kg) + 7) ^ ks) := by
    fun_prop
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨c, k, fun d x => ?_⟩
  obtain ⟨α, rfl⟩ := F.smul_generator_surjective d x
  have hsmul_eq : F.encode d (α • F.generator d) =
      F.smul (d, α.val, F.encode d (F.generator d)) := by
    rw [F.smul_encode, ZMod.natCast_zmod_val]
  rw [hsmul_eq]
  have h1 := hsmul (d, α.val, F.encode d (F.generator d))
  simp only [encBits_apply] at h1 hgen
  have hα : (encNat α.val).length ≤ co * ((F.encDesc d).length + 1) ^ ko :=
    (length_encNat_mono (Nat.le_of_lt (ZMod.val_lt α))).trans (hord d)
  have hg := hgen d
  have hlen :
      (encProd F.encDesc (encProd encNat encBits)
        (d, α.val, F.encode d (F.generator d))).length + 1 ≤
      2 * (F.encDesc d).length + 4 * (co * ((F.encDesc d).length + 1) ^ ko) +
        4 * (cg * ((F.encDesc d).length + 1) ^ kg) + 7 := by
    enc_len
  calc (F.smul (d, α.val, F.encode d (F.generator d))).length
      ≤ cs * ((encProd F.encDesc (encProd encNat encBits)
          (d, α.val, F.encode d (F.generator d))).length + 1) ^ ks := h1
    _ ≤ cs * (2 * (F.encDesc d).length + 4 * (co * ((F.encDesc d).length + 1) ^ ko) +
          4 * (cg * ((F.encDesc d).length + 1) ^ kg) + 7) ^ ks := by
        gcongr
    _ ≤ c * ((F.encDesc d).length + 1) ^ k := hck (F.encDesc d).length

/-- Uniform polynomial upper bound on `(F.encode d x).length` extracted from
`PrimeOrderGroupFamily.exists_length_encode_le`. -/
noncomputable def elemLenBound (F : PrimeOrderGroupFamily) (desc : F.Desc) : ℕ :=
  let c := F.exists_length_encode_le.choose
  let k := F.exists_length_encode_le.choose_spec.choose
  c * ((F.encDesc desc).length + 1) ^ k

/-- Every encoded group element has length at most `elemLenBound F desc`. -/
theorem length_encode_le_elemLenBound (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x : F.Carrier desc) : (F.encode desc x).length ≤ F.elemLenBound desc :=
  F.exists_length_encode_le.choose_spec.choose_spec desc x

/-- The length bound `elemLenBound F desc` of a computed group description is computable in
polynomial time, in unary. -/
@[fun_prop] theorem computableInPolyTime_elemLenBound {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => F.elemLenBound (d a)) enc encUnary := by
  have hlen : ComputableInPolyTime (fun a => (F.encDesc (d a)).length) enc encUnary :=
    (ComputableInPolyTime.encoding_length F.encDesc).comp hd
  exact (ComputableInPolyTime.const F.exists_length_encode_le.choose).unary_mul'
    ((ComputableInPolyTime.unary_pow F.exists_length_encode_le.choose_spec.choose).comp
      (hlen.unary_add' (.const 1)))

/-- Word-level scalar multiplication of an encoded group element stays within
`F.elemLenBound desc`. -/
theorem length_smul_encode_le_elemLenBound (desc : F.Desc) (a : ℕ) (x : F.Carrier desc) :
    (F.smul (desc, a, F.encode desc x)).length ≤ F.elemLenBound desc := by
  rw [F.smul_encode]
  exact F.length_encode_le_elemLenBound desc _

end Cslib.Crypto.PrimeOrderGroupFamily
