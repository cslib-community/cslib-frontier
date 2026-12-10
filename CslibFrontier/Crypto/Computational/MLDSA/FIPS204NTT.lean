/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204
public import CslibFrontier.Foundations.Algebra.DFT
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Foundations.Data.Option
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Event
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# The FIPS 204 number-theoretic transform and matrix expansion programming

This module develops the roots, inverse NTT equivalence, byte-stream programming, and exhaustion
bounds for ML-DSA public matrix expansion ([FIPS 204][NISTFIPS204], §§2.5 and 7.5, Algorithms 14,
30 and 32, and Appendix C, Table 3):

* **Roots of the FIPS 204 NTT**: [FIPS 204][NISTFIPS204], §§2.5 and 7.5, specifies 1753 as a
  primitive 512th root modulo 8380417. Its odd powers are 256 distinct roots of `X^256 + 1`. The
  index here is the odd exponent's position before the standard's eight-bit reversal.
* **Inverse NTT in matrix expansion**: [FIPS 204][NISTFIPS204], §2.5, equation (2.1), orders the
  odd powers of 1753 by reversing eight bits. Twisting each coefficient by the corresponding power
  of 1753 reduces the forward transform to `Cslib.dft` at `1753²`. Undoing the permutation and
  twist identifies `fromNTT`, the coefficient conversion used by `Xofs.expandA`, with the scaled
  DFT at a negative index. Consequently an entire matrix of uniform NTT entries remains uniform
  after this conversion.
* **Programming the byte stream of RejNTTPoly**: For the bounded matrix sampler in
  [FIPS 204][NISTFIPS204], Algorithms 14 and 30, interchange the first accepted coefficients with
  an external polynomial. The transformation retains the ignored high bits, rejected triples and
  remaining bytes of the XOF prefix. Applying it twice recovers the entire original input,
  including when the sampler exhausts its prefix. This gives an exact coupling on the joint space
  of raw bytes and NTT coefficients.
* **Programming the SHAKE128 addresses of ExpandA**: Algorithm 32 of [FIPS 204][NISTFIPS204] reads
  a different raw SHAKE128 input for each matrix entry. At a fixed public seed the experiment
  samples the prefixes at those inputs, holding the rest of the XOF fixed. Longer reads return the
  original stream after byte 894.
* **Exhaustion of the matrix rejection sampler**: [FIPS 204][NISTFIPS204], Appendix C, Table 3
  allows 894 bytes for each invocation of Algorithm 30. An exhausted stream contains at least 43
  rejected triples. Each such triple has its middle byte at least 224 and the low seven bits of
  its last byte all set.
-/

public section

/-! ## Roots of the FIPS 204 number-theoretic transform -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

/-- The specified generator has multiplicative order 512 in the FIPS field. -/
theorem orderOf_zeta : orderOf (1753 : ZMod 8380417) = 512 :=
  orderOf_eq_prime_pow (p := 2) (n := 8) (by decide +kernel) (by decide +kernel)

/-- The odd roots of `X^256 + 1` in exponent order, before the bit reversal in equation (2.1). -/
@[expose] def nttNode (i : Fin 256) : ZMod 8380417 := 1753 ^ (2 * i.val + 1)

theorem nttNode_pow (i : Fin 256) : nttNode i ^ 256 = -1 := by
  have h : (1753 : ZMod 8380417) ^ 256 = -1 := by decide +kernel
  rw [nttNode, ← pow_mul, Nat.mul_comm, pow_mul, h, pow_add, pow_mul]
  norm_num

theorem nttNode_injective : Function.Injective nttNode := by
  intro i j hij
  have h := pow_injOn_Iio_orderOf (x := (1753 : ZMod 8380417))
    (show 2 * i.val + 1 < orderOf (1753 : ZMod 8380417) by rw [orderOf_zeta]; lia)
    (show 2 * j.val + 1 < orderOf (1753 : ZMod 8380417) by rw [orderOf_zeta]; lia) hij
  apply Fin.ext
  lia

end Cslib.Crypto.MLDSA.FIPS204

end

/-! ## Inverse NTT in ML-DSA matrix expansion -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability

private abbrev F := ZMod 8380417

private local instance : Fact (Nat.Prime 8380417) := ⟨by norm_num1⟩

private theorem bitRev_involutive : Function.Involutive bitRev8 := by
  intro i
  apply Fin.ext
  have h := BitString.lowBits_lsbValue (BitString.lowBits 8 i.val).reverse
  simp only [List.length_reverse, BitString.length_lowBits] at h
  change BitString.lsbValue (BitString.lowBits 8
    (BitString.lsbValue (BitString.lowBits 8 i.val).reverse)).reverse = i.val
  rw [h, List.reverse_reverse]
  exact BitString.lsbValue_lowBits i.isLt

/-- The direct forward NTT of equation (2.1), evaluating the coefficient polynomial at each
bit-reversed odd power of 1753. -/
def toNTT (coeffs : Poly) : Poly := fun i =>
  dft ((1753 : F) ^ 2) (fun j => coeffs j * (1753 : F) ^ j.val) (bitRev8 i)

private theorem fromNTT_get (v : Poly) (j : Fin 256) :
    (fromNTT v).get j = 8347681 * ∑ i, v i * ((nttNode (bitRev8 i))⁻¹) ^ j.val := by
  unfold fromNTT
  simp only [Vector.get_ofFn]
  refine congrArg (8347681 * ·) (Finset.sum_congr rfl fun i _ => congrArg (v i * ·) ?_)
  change (1753 : F) ^ ((511 - 2 * (bitRev8 i).val) * j.val % 512) = _
  rw [← orderOf_zeta, pow_mod_orderOf, pow_mul]
  refine congrArg (· ^ j.val) (eq_inv_of_mul_eq_one_left ?_)
  have h : 511 - 2 * (bitRev8 i).val + (2 * (bitRev8 i).val + 1) = 512 := by
    have := (bitRev8 i).isLt
    lia
  rw [nttNode, ← pow_add, h, ← orderOf_zeta, pow_orderOf_eq_one]

private theorem square_primitive : IsPrimitiveRoot ((1753 : F) ^ 2) 256 :=
  (IsPrimitiveRoot.iff_orderOf.mpr orderOf_zeta).pow_of_dvd (by decide : 2 ≠ 0) (by decide)

private theorem node_inverse_pow (i j : Fin 256) :
    (nttNode i)⁻¹ ^ j.val = ((1753 : F) ^ j.val)⁻¹ *
      ((1753 : F) ^ 2) ^ (i.val * (-j : Fin 256).val) := by
  let ω : F := 1753 ^ 2
  have hinv : ω ^ (-j : Fin 256).val = (ω ^ j.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← pow_mod_orderOf, ← square_primitive.eq_orderOf]
    change ω ^ (((-j : Fin 256).val + j.val) % 256) = 1
    rw [← Fin.val_add, neg_add_cancel]
    exact pow_zero _
  change (nttNode i)⁻¹ ^ j.val = _ * ω ^ _
  rw [nttNode, pow_add, pow_one, pow_mul, mul_inv_rev, mul_pow, inv_pow]
  rw [Nat.mul_comm i.val, pow_mul, hinv, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
  simp only [ω, ← pow_mul, Nat.mul_assoc, Nat.mul_comm j.val i.val]

/-- The executable inverse table is an ordinary DFT at the negative index, with the input
permutation undone and the inverse twist and inverse length applied to the output. -/
theorem fromNTT_eq_dft (v : Poly) (j : Fin 256) :
    (fromNTT v).get j = 8347681 * (((1753 : ZMod 8380417) ^ j.val)⁻¹ *
      dft ((1753 : ZMod 8380417) ^ 2) (fun i => v (bitRev8 i)) (-j)) := by
  rw [fromNTT_get, dft]
  apply congrArg (fun x : F => 8347681 * x)
  rw [Finset.mul_sum]
  let e : Fin 256 ≃ Fin 256 := ⟨bitRev8, bitRev8, bitRev_involutive, bitRev_involutive⟩
  refine Fintype.sum_equiv e _ _ fun i => ?_
  change v i * _ = _ * (v (bitRev8 (bitRev8 i)) * _)
  rw [bitRev_involutive, node_inverse_pow]
  change v i * (_ * ((1753 : F) ^ 2) ^ ((bitRev8 i).val * (-j : Fin 256).val)) =
    _ * (v i * ((1753 : F) ^ 2) ^ ((bitRev8 i).val * (-j : Fin 256).val))
  ac_rfl

/-- Converting the forward transform recovers every coefficient of the original polynomial. -/
theorem fromNTT_toNTT : Function.LeftInverse (fun v => (fromNTT v).get) toNTT := by
  intro v
  funext j
  change (fromNTT (toNTT v)).get j = v j
  rw [fromNTT_eq_dft]
  simp only [toNTT, bitRev_involutive _]
  rw [dft_dft_neg square_primitive.isPrincipalRoot]
  have hζ : ((1753 : F) ^ j.val) ≠ 0 := pow_ne_zero _ (by decide +kernel)
  have hlen : (8347681 : F) * 256 = 1 := by decide +kernel
  push_cast
  field_simp [hζ]
  linear_combination v j * hlen

/-- Evaluating a converted polynomial in the FIPS order recovers all its input NTT values. -/
theorem toNTT_fromNTT : Function.LeftInverse toNTT (fun v => (fromNTT v).get) :=
  fromNTT_toNTT.rightInverse_of_card_le le_rfl

/-- NTT coordinates and coefficient coordinates are equivalent by the two explicit transforms.
The forward direction is the actual inverse transform called for each entry of `Xofs.expandA`. -/
@[expose] def fromNTTEquiv : Poly ≃ Poly where
  toFun v := (fromNTT v).get
  invFun := toNTT
  left_inv := toNTT_fromNTT
  right_inv := fromNTT_toNTT

/-- The equivalence applies the exact coefficient conversion used inside `Xofs.expandA`. -/
theorem fromNTTEquiv_apply (v : Poly) : fromNTTEquiv v = (fromNTT v).get := by
  rw [← fromNTTEquiv.toFun_as_coe]
  rfl

/-- Entrywise application of the FIPS matrix expansion's inverse NTT transports a uniform
NTT matrix to a uniform coefficient matrix, including the joint law of all its entries. -/
theorem uniformOfFintype_map_fromNTT (s : Level) :
    (PMF.uniformOfFintype (PublicMatrix s)).map (fun A i j => (fromNTT (A i j)).get) =
      PMF.uniformOfFintype (PublicMatrix s) := by
  let e : PublicMatrix s ≃ PublicMatrix s := fromNTTEquiv.mapMatrix
  have he (A : PublicMatrix s) : e A = fun i j => (fromNTT (A i j)).get := by
    apply Matrix.ext
    intro i j
    rw [show e A = A.map fromNTTEquiv by exact Equiv.mapMatrix_apply .., Matrix.map_apply]
    exact fromNTTEquiv_apply (A i j)
  rw [← funext he]
  exact Probability.PMF.uniformOfFintype_map_equiv e

end Cslib.Crypto.MLDSA.FIPS204

end

/-! ## Programming the byte stream of RejNTTPoly -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability

private def lowByte (x : F) : Byte := Fin.ofNat 256 x.val

private def midByte (x : F) : Byte := Fin.ofNat 256 (x.val / 256)

private def highByte (x : F) (c : Byte) : Byte :=
  Fin.ofNat 256 (x.val / 65536 + 128 * (c.val / 128))

private theorem candidate_encode (x : F) (c : Byte) :
    nttCandidate (lowByte x) (midByte x) (highByte x c) = x.val := by
  have hx := x.val_lt
  have hc := c.isLt
  simp only [nttCandidate, lowByte, midByte, highByte, Fin.val_ofNat]; omega

private theorem encode_candidate (a b c : Byte) (x : F) (h : nttCandidate a b c < 8380417) :
    lowByte (nttCandidate a b c : F) = a ∧ midByte (nttCandidate a b c : F) = b ∧
      highByte (nttCandidate a b c : F) (highByte x c) = c := by
  have hv : (nttCandidate a b c : F).val = nttCandidate a b c := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hx := x.val_lt
  simp only [lowByte, midByte, highByte, Fin.ext_iff, Fin.val_ofNat, hv]
  unfold nttCandidate at *
  omega

private def exchange : List Byte → List F → List Byte × List F
  | a :: b :: c :: rest, v :: vs =>
    if nttCandidate a b c < 8380417 then
      let p := exchange rest vs
      (lowByte v :: midByte v :: highByte v c :: p.1, (nttCandidate a b c : F) :: p.2)
    else
      let p := exchange rest (v :: vs)
      (a :: b :: c :: p.1, p.2)
  | bytes, [] => (bytes, [])
  | [], target => ([], target)
  | [a], target => ([a], target)
  | [a, b], target => ([a, b], target)

private theorem exchange_lengths (bytes : List Byte) (target : List F) :
    (exchange bytes target).1.length = bytes.length ∧
    (exchange bytes target).2.length = target.length := by
  fun_induction exchange bytes target <;> simp_all +zetaDelta

private theorem exchange_exchange (bytes : List Byte) (target : List F) :
    exchange (exchange bytes target).1 (exchange bytes target).2 = (bytes, target) := by
  fun_induction exchange bytes target with
  | case1 a b c rest v vs h p ih =>
    obtain ⟨ha, hb, hc⟩ := encode_candidate a b c v h
    simp [p, exchange, candidate_encode, ZMod.val_lt, ih, ha, hb, hc]
  | case2 a b c rest v vs h p ih =>
    have hlen := (exchange_lengths rest (v :: vs)).2
    cases he : (exchange rest (v :: vs)).2 with
    | nil => simp [he] at hlen
    | cons w ws => simp [p, exchange, h, ← he, ih]
  | case3 | case4 | case5 | case6 => simp [exchange]

private theorem exchange_coefficients (bytes : List Byte) (target : List F) :
    let original := rejNTTCoefficients bytes
    rejNTTCoefficients (exchange bytes target).1 =
      target.take original.length ++ original.drop target.length ∧
    (exchange bytes target).2 = original.take target.length ++ target.drop original.length := by
  fun_induction exchange bytes target with
  | case1 a b c rest v vs h p ih =>
    simpa [p, rejNTTCoefficients, h, candidate_encode, ZMod.val_lt] using ih
  | case2 a b c rest v vs h p ih =>
    simpa [p, rejNTTCoefficients, h] using ih
  | case3 | case4 | case5 | case6 => simp [rejNTTCoefficients]

private def readFixed {α : Type*} {n : ℕ} (xs : List α) (h : xs.length = n) :
    Fin n → α := fun i => xs[i.val]'(h ▸ i.isLt)

private theorem ofFn_readFixed {α : Type*} {n : ℕ} (xs : List α) (h : xs.length = n) :
    List.ofFn (readFixed xs h) = xs := by
  subst n
  exact List.ofFn_getElem

private def exchangeFixed {n : ℕ} (z : FixedBytes n × Poly) : FixedBytes n × Poly :=
  let p := exchange (List.ofFn z.1) (List.ofFn z.2)
  have h := exchange_lengths (List.ofFn z.1) (List.ofFn z.2)
  (readFixed p.1 (h.1.trans List.length_ofFn),
    readFixed p.2 (h.2.trans List.length_ofFn))

private theorem lists_exchangeFixed {n : ℕ} (z : FixedBytes n × Poly) :
    List.ofFn (exchangeFixed z).1 = (exchange (List.ofFn z.1) (List.ofFn z.2)).1 ∧
    List.ofFn (exchangeFixed z).2 = (exchange (List.ofFn z.1) (List.ofFn z.2)).2 := by
  simp only [exchangeFixed, ofFn_readFixed, and_self]

/-- Interchange the first 256 accepted coefficients of a finite SHAKE128 byte prefix with a
polynomial in NTT order. On exhaustion the exchange stops at the last accepted coefficient. -/
def exchangeRejNTT (n : ℕ) : Equiv.Perm (FixedBytes n × Poly) :=
  let inv : Function.Involutive (exchangeFixed (n := n)) := by
    intro z
    have he := lists_exchangeFixed (exchangeFixed z)
    have he' := lists_exchangeFixed z
    rw [he'.1, he'.2, exchange_exchange] at he
    dsimp only at he
    apply Prod.ext
    · apply List.ofFn_injective
      exact he.1
    · apply List.ofFn_injective
      exact he.2
  ⟨exchangeFixed, exchangeFixed, inv, inv⟩

/-- Two forward exchanges restore the complete byte row and supplied polynomial, also
when too few coefficients were accepted. -/
theorem exchangeRejNTT_involutive (n : ℕ) : Function.Involutive (exchangeRejNTT n) :=
  (exchangeRejNTT n).left_inv

/-- When Algorithm 30 succeeds, the programmed bytes decode to the supplied polynomial and the
exchange returns the original polynomial. -/
theorem exchangeRejNTT_of_some {n : ℕ} {bytes : FixedBytes n} {u : Poly}
    (h : rejNTTPoly (List.ofFn bytes) = some u) (v : Poly) :
    let z := exchangeRejNTT n (bytes, v)
    rejNTTPoly (List.ofFn z.1) = some v ∧ z.2 = u := by
  have hu := (rejNTTPoly_eq_some_iff _ _).mp h
  have enough : 256 ≤ (rejNTTCoefficients (List.ofFn bytes)).length := by
    have hlen := congrArg List.length hu
    simp only [List.length_take, List.length_ofFn] at hlen; omega
  obtain ⟨ha, hb⟩ := exchange_coefficients (List.ofFn bytes) (List.ofFn v)
  have he := lists_exchangeFixed (bytes, v)
  change rejNTTPoly (List.ofFn (exchangeFixed (bytes, v)).1) = some v ∧
    (exchangeFixed (bytes, v)).2 = u
  refine ⟨?_, List.ofFn_injective ?_⟩
  · rw [rejNTTPoly_eq_some_iff, he.1, ha]
    simp only [List.length_ofFn, List.take_of_length_le (List.length_ofFn.trans_le enough),
      List.take_append, List.take_of_length_le List.length_ofFn.le,
      Nat.sub_self, List.take_zero, List.append_nil]
  · rw [he.2, hb, List.length_ofFn, hu,
      List.drop_of_length_le (List.length_ofFn.trans_le enough), List.append_nil]

/-- The bounded sampler exhausts exactly the same prefixes after programming. -/
theorem exchangeRejNTT_of_none {n : ℕ} {bytes : FixedBytes n}
    (h : rejNTTPoly (List.ofFn bytes) = none) (v : Poly) :
    rejNTTPoly (List.ofFn (exchangeRejNTT n (bytes, v)).1) = none := by
  have hlt := (rejNTTPoly_eq_none_iff _).mp h
  change rejNTTPoly (List.ofFn (exchangeFixed (bytes, v)).1) = none
  rw [rejNTTPoly_eq_none_iff, (lists_exchangeFixed (bytes, v)).1,
    (exchange_coefficients (List.ofFn bytes) (List.ofFn v)).1]
  simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]; omega

/-- Joint law of the entire raw SHAKE128 prefix and the bounded Algorithm 30 answer.
Drawing uniform bytes and an independent uniform polynomial, exchanging them and reporting the
external polynomial on success gives the very same law as reading the polynomial from the bytes.
The equality includes the finite-prefix failure event. -/
theorem uniform_exchangeRejNTT (n : ℕ) :
    (PMF.uniformOfFintype (FixedBytes n × Poly)).map (fun (bytes, v) =>
      ((exchangeRejNTT n (bytes, v)).1, (rejNTTPoly (List.ofFn bytes)).map fun _ => v)) =
    (PMF.uniformOfFintype (FixedBytes n)).map (fun bytes =>
      (bytes, rejNTTPoly (List.ofFn bytes))) :=
  PMF.uniformOfFintype_map_exchange_option (exchangeRejNTT n)
    (fun bytes => rejNTTPoly (List.ofFn bytes)) id exchangeRejNTT_of_none
    (fun h v => (exchangeRejNTT_of_some h v).1)

end Cslib.Crypto.MLDSA.FIPS204

end

/-! ## Programming the SHAKE128 addresses used by ExpandA -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability

/-- A row-column entry of the public matrix `A` at FIPS level `s`. -/
abbrev MatrixCell (s : Level) := Fin s.params.k × Fin s.params.ℓ

/-- The raw SHAKE128 input bits for one entry `(i, j)` of `ExpandA` at public seed `rho`. -/
@[expose] def matrixAddress {s : Level} (rho : List Byte) (p : MatrixCell s) : List Bool :=
  Keccak.bytesToBitsLE (rho ++ [Fin.ofNat 256 p.2.val, Fin.ofNat 256 p.1.val])

/-- Recover the matrix entry addressed by raw SHAKE128 input `x` for public seed `rho`, if any. -/
def matrixCellAt (s : Level) (rho : List Byte) (x : List Bool) :
    Option (MatrixCell s) := do
  let tail := x.drop (Keccak.bytesToBitsLE rho).length
  let j := Keccak.bitsToByteLE (tail.take 8)
  let i := Keccak.bitsToByteLE (tail.drop 8)
  if hi : i.val < s.params.k then
    if hj : j.val < s.params.ℓ then
      let p : MatrixCell s := (⟨i.val, hi⟩, ⟨j.val, hj⟩)
      if matrixAddress rho p = x then some p else none
    else none
  else none

/-- Decoding the raw SHAKE128 address of a matrix entry recovers that entry. -/
theorem matrixCellAt_address (s : Level) (rho : List Byte) (p : MatrixCell s) :
    matrixCellAt s rho (matrixAddress rho p) = some p := by
  let i := Fin.ofNat 256 p.1.val
  let j := Fin.ofNat 256 p.2.val
  have hi : i.val = p.1.val := Nat.mod_eq_of_lt (p.1.isLt.trans_le (by cases s <;> decide))
  have hj : j.val = p.2.val := Nat.mod_eq_of_lt (p.2.isLt.trans_le (by cases s <;> decide))
  have haddr : matrixAddress rho p =
      Keccak.bytesToBitsLE rho ++ (Keccak.byteBitsLE j ++ Keccak.byteBitsLE i) := by
    simp [matrixAddress, Keccak.bytesToBitsLE, i, j]
  have h8 : (Keccak.byteBitsLE j).length = 8 := by simp [Keccak.byteBitsLE]
  simp only [matrixCellAt, haddr, List.drop_left, ← h8, List.take_append_length,
    Keccak.bitsToByteLE_byteBitsLE, hi, hj, p.1.isLt, p.2.isLt, dite_true, Fin.eta, Prod.eta,
    ite_true]

/-- Any raw SHAKE128 input decoded by `matrixCellAt` is the address of the returned entry. -/
theorem matrixAddress_of_cellAt {s : Level} {rho : List Byte} {x : List Bool} {p : MatrixCell s}
    (h : matrixCellAt s rho x = some p) : matrixAddress rho p = x := by
  dsimp only [matrixCellAt] at h
  split_ifs at h; simp_all

/-- The SHAKE128 prefixes used by Algorithm 32, indexed by matrix row and column. -/
abbrev MatrixPrefixes (s : Level) := Fin s.params.k → Fin s.params.ℓ → FixedBytes 894

/-- Install 894 bytes at each literal SHAKE128 matrix address for one public seed.
The suffix at each such address and all reads at other inputs are supplied by the original XOF. -/
@[expose] def Xofs.withMatrixPrefixes (H : Xofs) (s : Level) (rho : List Byte)
    (t : MatrixPrefixes s) : Xofs :=
  { H with h128 := H.h128.withPrefixes fun x =>
      (matrixCellAt s rho x).map fun (i, j) => List.ofFn (t i j) }

/-- Programming SHAKE128 matrix prefixes leaves the SHAKE256 oracle unchanged. -/
@[simp] theorem Xofs.withMatrixPrefixes_h256 (H : Xofs) (s : Level) (rho : List Byte)
    (t : MatrixPrefixes s) : (H.withMatrixPrefixes s rho t).h256 = H.h256 := by rfl

/-- Reading a programmed matrix address through the production SHAKE128 interface returns its
full replacement followed by the original suffix, truncated at the requested byte count. -/
theorem read_withMatrixPrefixes (H : Xofs) (s : Level) (rho : List Byte) (t : MatrixPrefixes s)
    (i : Fin s.params.k) (j : Fin s.params.ℓ) (n : ℕ) :
    (H.withMatrixPrefixes s rho t).h128.readBytes
        (rho ++ [Fin.ofNat 256 j.val, Fin.ofNat 256 i.val]) n =
      (List.ofFn (t i j)).take n ++
        (H.h128.readBytes (rho ++ [Fin.ofNat 256 j.val, Fin.ofNat 256 i.val]) n).drop 894 := by
  simp only [Xofs.withMatrixPrefixes, ExtendableOutput.readBytes, ExtendableOutput.withPrefixes]
  change (match (matrixCellAt s rho (matrixAddress rho (i, j))).map _ with
    | none => _
    | some p => H.h128.readWithPrefix _ n p) = _
  rw [matrixCellAt_address]
  simp only [Option.map_some, ExtendableOutput.readWithPrefix, List.length_ofFn]

/-- Every raw input outside the `ρ || column || row` grid retains all its SHAKE128 bytes. -/
theorem read_withMatrixPrefixes_of_ne (H : Xofs) (s : Level) (rho : List Byte)
    (t : MatrixPrefixes s) (x : List Bool)
    (h : ∀ (i : Fin s.params.k) (j : Fin s.params.ℓ),
      Keccak.bytesToBitsLE (rho ++ [Fin.ofNat 256 j.val, Fin.ofNat 256 i.val]) ≠ x) (n : ℕ) :
    (H.withMatrixPrefixes s rho t).h128.read x n = H.h128.read x n := by
  cases ha : matrixCellAt s rho x with
  | none => simp only [Xofs.withMatrixPrefixes, ExtendableOutput.withPrefixes, ha, Option.map_none]
  | some p => exact absurd (matrixAddress_of_cellAt ha) (h p.1 p.2)

/-- Algorithm 32 receives the installed 894 bytes at this public row and column. -/
theorem read_matrixEntry (H : Xofs) (s : Level) (rho : List Byte) (t : MatrixPrefixes s)
    (i : Fin s.params.k) (j : Fin s.params.ℓ) :
    (H.withMatrixPrefixes s rho t).h128.readBytes
        (rho ++ [Fin.ofNat 256 j.val, Fin.ofNat 256 i.val]) 894 = List.ofFn (t i j) := by
  rw [read_withMatrixPrefixes, List.take_of_length_le List.length_ofFn.le,
    List.drop_of_length_le, List.append_nil]
  exact (H.h128.length_read _ _).le

/-- Program all matrix prefixes using an external matrix in coefficient representation.
At each address, exchange the accepted proposals with the forward NTT of that matrix entry. -/
def programMatrixPrefixes (s : Level) (t : MatrixPrefixes s) (A : PublicMatrix s) :
    MatrixPrefixes s := fun i j =>
  (exchangeRejNTT 894 (t i j, fromNTTEquiv.symm (A i j))).1

private theorem sample_programMatrixPrefixes (s : Level) (t : MatrixPrefixes s)
    (A : PublicMatrix s) (i : Fin s.params.k) (j : Fin s.params.ℓ) :
    (rejNTTPoly (List.ofFn (programMatrixPrefixes s t A i j))).map fromNTT =
      ((rejNTTPoly (List.ofFn (t i j))).map fromNTT).map fun _ => Vector.ofFn (A i j) := by
  cases h : rejNTTPoly (List.ofFn (t i j)) with
  | none =>
    rw [programMatrixPrefixes, exchangeRejNTT_of_none h]
    rfl
  | some _ =>
    rw [programMatrixPrefixes, (exchangeRejNTT_of_some h _).1]
    refine congrArg some (Vector.ext fun k hk => ?_)
    simpa only [fromNTTEquiv_apply, Vector.get_eq_getElem, Vector.getElem_ofFn] using
      congrFun (fromNTTEquiv.apply_symm_apply (A i j)) ⟨k, hk⟩

/-- The programmed XOF makes Algorithm 32 return the supplied coefficient matrix on each successful
execution. It exhausts exactly when Algorithm 32 exhausts on the original prefixes. -/
theorem expandA_programMatrixPrefixes (H : Xofs) (s : Level) (rho : List Byte)
    (t : MatrixPrefixes s) (A : PublicMatrix s) :
    (H.withMatrixPrefixes s rho (programMatrixPrefixes s t A)).expandA s rho =
      ((H.withMatrixPrefixes s rho t).expandA s rho).map fun _ => A := by
  let entries (u : MatrixPrefixes s) (i : Fin s.params.k) (j : Fin s.params.ℓ) :=
    (rejNTTPoly (List.ofFn (u i j))).map fromNTT
  let rows (u : MatrixPrefixes s) (i : Fin s.params.k) := Vector.ofFnM (entries u i)
  let target (i : Fin s.params.k) := Vector.ofFn fun j : Fin s.params.ℓ => Vector.ofFn (A i j)
  have hr (i : Fin s.params.k) :
      rows (programMatrixPrefixes s t A) i = (rows t i).map fun _ => target i := by
    simpa only [rows, entries, funext (sample_programMatrixPrefixes s t A i)] using
      Vector.ofFnM_option_replace (entries t i) fun j => Vector.ofFn (A i j)
  let unpack (v : Vector (Vector (Vector (ZMod 8380417) 256) s.params.ℓ) s.params.k) :
      PublicMatrix s := fun i j => ((v.get i).get j).get
  have eval (u : MatrixPrefixes s) : (H.withMatrixPrefixes s rho u).expandA s rho =
      (Vector.ofFnM (rows u)).map unpack := by
    unfold Xofs.expandA
    simp only [read_matrixEntry, bind_pure_comp]
    rfl
  have hm : Vector.ofFnM (rows (programMatrixPrefixes s t A)) =
      (Vector.ofFnM (rows t)).map fun _ => Vector.ofFn target := by
    rw [funext hr, Vector.ofFnM_option_replace]
  rw [eval, eval, hm]
  cases Vector.ofFnM (rows t) with
  | none => rfl
  | some _ =>
    refine congrArg some (funext fun i => funext fun j => funext fun k => ?_)
    simp only [unpack, target, Vector.get_ofFn]

/-- Joint law of the full shared XOF and the optional matrix output of FIPS 204 Algorithm 32,
for each public seed and each FIPS parameter set. Both experiments draw independent uniform
894-byte prefixes at the matrix addresses. The programmed experiment takes an independent
uniform lattice challenge in coefficient form and reports it when the original prefixes suffice. -/
theorem uniform_expandA_programMatrixPrefixes (H : Xofs) (s : Level) (rho : List Byte) :
    (PMF.uniformOfFintype (MatrixPrefixes s × PublicMatrix s)).map (fun (t, A) =>
      (H.withMatrixPrefixes s rho (programMatrixPrefixes s t A),
        ((H.withMatrixPrefixes s rho t).expandA s rho).map fun _ => A)) =
    (PMF.uniformOfFintype (MatrixPrefixes s)).map (fun t =>
      let G := H.withMatrixPrefixes s rho t
      (G, G.expandA s rho)) := by
  let c := (Equiv.refl (FixedBytes 894)).prodCongr fromNTTEquiv.symm
  let entry := (c.trans (exchangeRejNTT 894)).trans c.symm
  let split := Matrix.prodEquiv (Fin s.params.k) (Fin s.params.ℓ) (FixedBytes 894) Poly
  let e : Equiv.Perm (MatrixPrefixes s × PublicMatrix s) :=
    (split.symm.trans entry.mapMatrix).trans split
  conv_rhs => rw [← Probability.PMF.uniformOfFintype_prod_map_fst (β := PublicMatrix s),
    PMF.map_comp, ← Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  apply congrArg (fun f => (PMF.uniformOfFintype (MatrixPrefixes s × PublicMatrix s)).map f)
  funext ⟨t, A⟩
  have he : (e (t, A)).1 = programMatrixPrefixes s t A := funext fun i => funext fun j => by
    change (split (entry.mapMatrix (split.symm (t, A)))).1 i j = _
    simp only [split, entry, c, programMatrixPrefixes, Matrix.prodEquiv_apply, Matrix.map_apply,
      Matrix.prodEquiv_symm_apply, Equiv.mapMatrix_apply, Matrix.of_apply, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.refl_apply, Prod.map]
  simp only [Function.comp_apply, he, expandA_programMatrixPrefixes]

end Cslib.Crypto.MLDSA.FIPS204

end

/-! ## Exhaustion of the matrix rejection sampler -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability Finset

private abbrev Triple := Fin 3 → Byte

private def rejects (b : Triple) := 8380417 ≤ nttCandidate (b 0) (b 1) (b 2)

private local instance (b : Triple) : Decidable (rejects b) :=
  inferInstanceAs (Decidable (_ ≤ _))

private def tripleBytes (b : Triple) : List Byte := [b 0, b 1, b 2]

private theorem count_accepted {n : ℕ} (b : Fin n → Triple) :
    (rejNTTCoefficients ((List.ofFn (fun i => tripleBytes (b i))).flatten)).length +
        ∑ i, (if rejects (b i) then 1 else 0) = n := by
  induction n with
  | zero => simp [rejNTTCoefficients]
  | succ n ih =>
    have ht := ih (fun i => b i.succ)
    rw [List.ofFn_succ, List.flatten_cons, Fin.sum_univ_succ]
    by_cases h : rejects (b 0)
    · simp only [tripleBytes, List.cons_append, List.nil_append, rejNTTCoefficients,
        Nat.not_lt.mpr h, h, ite_false, ite_true] at ht ⊢
      omega
    · simp only [tripleBytes, List.cons_append, List.nil_append, rejNTTCoefficients,
        Nat.lt_of_not_ge h, h, ite_false, ite_true, List.length_cons] at ht ⊢
      omega

private def groupBytes (n : ℕ) : FixedBytes (n * 3) ≃ (Fin n → Triple) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Byte)).trans (Equiv.curry _ _ _)

private theorem flatten_groupBytes {n : ℕ} (t : FixedBytes (n * 3)) :
    (List.ofFn (fun i => tripleBytes (groupBytes n t i))).flatten = List.ofFn t := by
  rw [List.ofFn_mul t]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  have hlt (j : Fin 3) : i.val * 3 + j.val < n * 3 := by
    have := i.isLt
    have := j.isLt
    omega
  have hj (j : Fin 3) : groupBytes n t i j = t ⟨i.val * 3 + j.val, hlt j⟩ := by
    change t ⟨j.val + 3 * i.val, _⟩ = _
    exact congrArg t (Fin.ext (by dsimp only; omega))
  simp [tripleBytes, List.ofFn_succ, hj]

private def tailBytes (j : Fin 3) : Finset Byte :=
  if j = 1 then Icc 224 255 else if j = 2 then {127, 255} else univ

private theorem rejects_mem {b : Triple} (hb : rejects b) (j : Fin 3) :
    b j ∈ tailBytes j := by
  have ha : (b 0).val < 256 := (b 0).isLt
  have hmid : (b 1).val < 256 := (b 1).isLt
  have hc : (b 2).val < 256 := (b 2).isLt
  change 8380417 ≤ (b 0).val + 256 * (b 1).val + 65536 * ((b 2).val % 128) at hb
  fin_cases j
  · simp [tailBytes]
  · simp [tailBytes, mem_Icc, Fin.le_iff_val_le_val]
    omega
  · simp [tailBytes, Fin.ext_iff]
    omega

private def allowed : Finset Triple := Fintype.piFinset tailBytes

private theorem card_allowed : allowed.card = 16384 := by
  rw [allowed, Fintype.card_piFinset, Fin.prod_univ_three]
  norm_num [tailBytes, Fin.card_Icc, Byte, Fin.val_natCast]

private def atPositions {n : ℕ} (J : Finset (Fin n)) : Set (Fin n → Triple) :=
  {b | ∀ i, b i ∈ (if i ∈ J then (allowed : Set Triple) else Set.univ)}

private theorem prob_atPositions {n : ℕ} (J : Finset (Fin n)) :
    ((PMF.uniformOfFintype (Fin n → Triple)).toOuterMeasure (atPositions J)).toReal =
      (1 / 1024 : ℝ) ^ J.card := by
  classical
  have oneTriple : ((PMF.uniformOfFintype Triple).toOuterMeasure
      (allowed : Set Triple)).toReal = 1 / 1024 := by
    have ht : Fintype.card Triple = 16777216 := by simp [Fintype.card_pi, Byte]
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp only [mem_coe, filter_mem_eq_inter, univ_inter, card_allowed, ht]
    norm_num
  rw [← PMF.pi_uniformOfFintype, atPositions, PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod]
  have hall := ((PMF.uniformOfFintype Triple).toOuterMeasure_apply_eq_one_iff Set.univ).2
    (Set.subset_univ _)
  simp only [apply_ite, oneTriple, hall, ENNReal.toReal_one,
    Fintype.prod_ite_mem, prod_const]

private theorem covers_exhaustion (b : Fin 298 → Triple)
    (h : rejNTTPoly (List.ofFn ((groupBytes 298).symm b)) = none) :
    b ∈ ⋃ J ∈ (univ : Finset (Fin 298)).powersetCard 43, atPositions J := by
  have hlt := (rejNTTPoly_eq_none_iff _).mp h
  rw [← flatten_groupBytes ((groupBytes 298).symm b), Equiv.apply_symm_apply] at hlt
  have hc := count_accepted b
  rw [Finset.sum_boole, Nat.cast_id] at hc
  obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq
    (show 43 ≤ (univ.filter fun i => rejects (b i)).card by omega)
  refine Set.mem_iUnion₂.mpr ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, fun i => ?_⟩
  by_cases hi : i ∈ J
  · simpa [hi, allowed, Fintype.mem_piFinset] using rejects_mem (mem_filter.mp (hJ hi)).2
  · simp [hi]

/-- With 894 uniformly sampled bytes, FIPS 204 Algorithm 30 exhausts with probability below
2⁻²⁵⁶. The union counts the possible locations of 43 rejections among 298 three-byte proposals. -/
theorem prob_rejNTTPoly_exhaustion :
    ((PMF.uniformOfFintype (FixedBytes 894)).toOuterMeasure
      {t | rejNTTPoly (List.ofFn t) = none}).toReal < 1 / (2 : ℝ) ^ 256 := by
  let P := PMF.uniformOfFintype (Fin 298 → Triple)
  let J := (univ : Finset (Fin 298)).powersetCard 43
  rw [← PMF.uniformOfFintype_map_equiv (groupBytes 298).symm, PMF.toOuterMeasure_map_apply]
  have hc : J.card < 2 ^ 174 := by
    rw [show J.card = Nat.choose 298 43 by simp [J], Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  calc (P.toOuterMeasure ((groupBytes 298).symm ⁻¹' {t | rejNTTPoly (List.ofFn t) = none})).toReal
      ≤ (P.toOuterMeasure (⋃ j ∈ J, atPositions j)).toReal :=
        PMF.toOuterMeasure_toReal_mono P fun b => covers_exhaustion b
    _ ≤ ∑ j ∈ J, (P.toOuterMeasure (atPositions j)).toReal :=
        PMF.toOuterMeasure_toReal_biUnion_finset_le P J atPositions
    _ = J.card * (1 / 1024 : ℝ) ^ 43 := by
        rw [sum_congr rfl fun j hj => by rw [prob_atPositions, (mem_powersetCard.mp hj).2],
          sum_const, nsmul_eq_mul]
    _ < (2 : ℝ) ^ 174 * (1 / 1024 : ℝ) ^ 43 :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hc) (by positivity)
    _ = 1 / (2 : ℝ) ^ 256 := by norm_num

private theorem isSome_ofFnM {n : ℕ} {α : Type*} (f : Fin n → Option α)
    (h : ∀ i, (f i).isSome) : (Vector.ofFnM f).isSome := by
  have hf : f = fun i => (pure ((f i).get (h i)) : Option α) :=
    funext fun i => (Option.some_get (h i)).symm
  rw [hf, Vector.ofFnM_pure]; rfl

private theorem expandA_exhausts_at_cell (H : Xofs) (s : Level) (rho : List Byte)
    (t : MatrixPrefixes s) (h : (H.withMatrixPrefixes s rho t).expandA s rho = none) :
    ∃ (i : Fin s.params.k) (j : Fin s.params.ℓ), rejNTTPoly (List.ofFn (t i j)) = none := by
  by_contra! cells
  let entry (i : Fin s.params.k) (j : Fin s.params.ℓ) :=
    (rejNTTPoly (List.ofFn (t i j))).map fromNTT
  have ok := isSome_ofFnM (fun i => Vector.ofFnM (entry i)) fun i => isSome_ofFnM (entry i)
    fun j => by simpa only [entry, Option.isSome_map, Option.isSome_iff_ne_none] using cells i j
  have : ((H.withMatrixPrefixes s rho t).expandA s rho).isSome := by
    simp only [Xofs.expandA, read_matrixEntry, bind_pure_comp]
    change (Option.map (fun v i j => ((v.get i).get j).get)
      (Vector.ofFnM fun i => Vector.ofFnM (entry i))).isSome
    rwa [Option.isSome_map]
  simp [h] at this

/-- At a fixed public seed with independent uniform raw SHAKE128 prefixes, the probability
that FIPS 204 Algorithm 32 exhausts at any entry is below the number of entries times 2⁻²⁵⁶. -/
theorem prob_expandA_exhaustion (H : Xofs) (s : Level) (rho : List Byte) :
    ((PMF.uniformOfFintype (MatrixPrefixes s)).toOuterMeasure
      {t | (H.withMatrixPrefixes s rho t).expandA s rho = none}).toReal <
      (s.params.k * s.params.ℓ : ℕ) / (2 : ℝ) ^ 256 := by
  classical
  let P := PMF.uniformOfFintype (MatrixPrefixes s)
  let J := (univ : Finset (Fin s.params.k × Fin s.params.ℓ))
  let bad (p : Fin s.params.k × Fin s.params.ℓ) : Set (MatrixPrefixes s) :=
    {t | rejNTTPoly (List.ofFn (t p.1 p.2)) = none}
  refine (PMF.toOuterMeasure_toReal_mono P (t := ⋃ p ∈ J, bad p) fun t ht => ?_).trans_lt
    ((PMF.toOuterMeasure_toReal_biUnion_finset_le P J bad).trans_lt ?_)
  · obtain ⟨i, j, hij⟩ := expandA_exhausts_at_cell H s rho t ht
    exact Set.mem_iUnion₂.mpr ⟨(i, j), mem_univ _, hij⟩
  · have hne : J.Nonempty :=
      ⟨(⟨0, by cases s <;> decide⟩,
        ⟨0, by cases s <;> decide⟩), mem_univ _⟩
    refine (sum_lt_sum_of_nonempty (g := fun _ => 1 / (2 : ℝ) ^ 256) hne fun p _ => ?_).trans_eq
      (by simp [J, div_eq_mul_inv])
    have hproj : P.map (fun t => t p.1 p.2) = PMF.uniformOfFintype (FixedBytes 894) := by
      change P.map ((fun row => row p.2) ∘ (fun t => t p.1)) = _
      rw [← PMF.map_comp, show P = _ from PMF.pi_uniformOfFintype.symm, PMF.pi_map_eval,
        ← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
    have hb := prob_rejNTTPoly_exhaustion
    rwa [← hproj, PMF.toOuterMeasure_map_apply] at hb

end Cslib.Crypto.MLDSA.FIPS204

end
