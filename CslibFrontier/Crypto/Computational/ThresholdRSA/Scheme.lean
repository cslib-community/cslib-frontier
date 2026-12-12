/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Protocols.ThresholdRSA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic

/-!
# Word-level Shoup `2Δ`-scaled threshold RSA scheme and polynomial-time certificates

This module formalizes word-level encodings, executable polynomial-time algorithms, uniform strict
PPT / polynomial-time certificates, and algebraic completeness bridges from
`CslibFrontier/Crypto/Protocols/ThresholdRSA.lean` for Victor Shoup's `2Δ`-scaled threshold RSA
signature scheme (`[Shoup2000Threshold]`).

## Main definitions

* `Cslib.Crypto.ThresholdRSA.ThresholdRSAPublicKey`, `encThresholdRSAPublicKey`: public RSA key
  `(N, e)` bundled with unary party count `parties` and threshold `threshold`.
* `Cslib.Crypto.ThresholdRSA.ThresholdKeyShare`, `encThresholdKeyShare`: party index and integer
  secret share.
* `Cslib.Crypto.ThresholdRSA.ThresholdPartialSig`, `encThresholdPartialSig`: party index and partial
  signature value modulo `N`.
* `Cslib.Crypto.ThresholdRSA.ThresholdRSASig`, `encThresholdRSASig`: extracted RSA signature word.
* `Cslib.Crypto.ThresholdRSA.ThresholdCoalition`, `encThresholdCoalition`: coalition index list.
* `Cslib.Crypto.ThresholdRSA.thresholdPartialSignWord`,
  `Cslib.Crypto.ThresholdRSA.thresholdCombineWord`,
  `Cslib.Crypto.ThresholdRSA.thresholdExtractSigWord`,
  `Cslib.Crypto.ThresholdRSA.thresholdVerifyWord`: total polynomial-time word algorithms for
  partial signing, Shoup combination, Bézout signature extraction, and verification.

## Main results

* `Cslib.Crypto.ThresholdRSA.computableInPolyTime_thresholdPartialSignWord`,
  `Cslib.Crypto.ThresholdRSA.computableInPolyTime_thresholdCombineWord`,
  `Cslib.Crypto.ThresholdRSA.computableInPolyTime_thresholdExtractSigWord`,
  `Cslib.Crypto.ThresholdRSA.computableInPolyTime_thresholdVerifyWord`: polynomial-time
  certificates for all four scheme algorithms on arbitrary words.
* `Cslib.Crypto.ThresholdRSA.thresholdVerifyWord_thresholdExtractSigWord`,
  `Cslib.Crypto.ThresholdRSA.thresholdExtractSigWord_eq_pow_secret`: end-to-end word-level
  bridges to `Protocols.ThresholdRSA.thresholdRSA_shoup_zmodUnits` and
  `Protocols.ThresholdRSA.thresholdRSA_shoup_zmodUnits_eq_pow`.
-/

public section

namespace Cslib.Crypto.ThresholdRSA

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Protocols.ThresholdRSA

/-! ### 1. Word-level structures and `enc_structure` encodings -/

/-- Public parameters of Shoup's `2Δ`-scaled threshold RSA scheme: the RSA public key `(N, e)`,
total number of parties `parties`, and signing threshold `threshold`. -/
structure ThresholdRSAPublicKey where
  /-- Underlying RSA public key `(N, e)`. -/
  rsa : RSAPublicKey
  /-- Number of signing servers `n` (encoded in unary). -/
  parties : ℕ
  /-- Signing threshold `t` (encoded in unary). -/
  threshold : ℕ

/-- Encoding of `ThresholdRSAPublicKey`: framed `encRSAPublicKey`, unary `parties`, and unary
`threshold`. -/
enc_structure encThresholdRSAPublicKey : ThresholdRSAPublicKey where
  rsa : encRSAPublicKey, parties : encUnary, threshold : encUnary

/-- A server's partial secret-key share: party index `0 ≤ index < parties` and share `share`. -/
structure ThresholdKeyShare where
  /-- Server index (encoded in unary). -/
  index : ℕ
  /-- Secret share integer value (encoded in binary sign-magnitude). -/
  share : ℤ
  deriving DecidableEq, Repr

/-- Encoding of `ThresholdKeyShare`: unary `index` and binary sign-magnitude `share`. -/
enc_structure encThresholdKeyShare : ThresholdKeyShare where
  index : encUnary, share : encIntBin

/-- A partial signature issued by server `index` on a message digest. -/
structure ThresholdPartialSig where
  /-- Server index (encoded in unary). -/
  index : ℕ
  /-- Partial signature residue modulo `N` (encoded in binary). -/
  value : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `ThresholdPartialSig`: unary `index` and binary `value`. -/
enc_structure encThresholdPartialSig : ThresholdPartialSig where
  index : encUnary, value : encNat

/-- A combined/extracted threshold RSA signature residue. -/
structure ThresholdRSASig where
  /-- Extracted RSA signature value modulo `N`. -/
  value : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `ThresholdRSASig`: binary `value`. -/
enc_structure encThresholdRSASig : ThresholdRSASig where
  value : encNat

/-- A coalition of party indices participating in signing or corrupted in security games. -/
structure ThresholdCoalition where
  /-- List of participating or corrupted server indices (encoded in unary). -/
  indices : List ℕ
  deriving DecidableEq, Repr

/-- Framed list encoding of unary party indices. -/
abbrev encUnaryList : List ℕ ↪ List Bool := encList encUnary

/-- Encoding of `ThresholdCoalition`: framed list of unary indices. -/
enc_structure encThresholdCoalition : ThresholdCoalition where
  indices : encUnaryList

/-! ### 2. Signed modular exponentiation and exact integer division -/

/-- Total signed modular exponentiation modulo `N`: returns `0` when `N = 0`, `x ^ z mod N` when
`0 ≤ z`, and `(BinaryGcd.modInv x N) ^ z.natAbs mod N` when `z < 0`. -/
@[expose] def zpowMod (N x : ℕ) (z : ℤ) : ℕ :=
  if N = 0 then 0
  else if z < 0 then powMod N (BinaryGcd.modInv x N) z.natAbs
  else powMod N x z.natAbs

theorem zpowMod_lt {N : ℕ} (hN : 0 < N) (x : ℕ) (z : ℤ) : zpowMod N x z < N := by
  unfold zpowMod
  rw [ite_eq_right hN.ne']
  split_ifs <;> rw [powMod_of_ne_zero hN.ne'] <;> exact Nat.mod_lt _ hN

theorem zpowMod_le (N x : ℕ) (z : ℤ) : zpowMod N x z ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [zpowMod]
  · exact (zpowMod_lt hN x z).le

private theorem modInv_zmod_unit {N : ℕ} [NeZero N] (x : (ZMod N)ˣ) :
    BinaryGcd.modInv (x : ZMod N).val N = ((x⁻¹ : (ZMod N)ˣ) : ZMod N).val := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hcop := ZMod.val_coe_unit_coprime x
  have hlt : BinaryGcd.modInv (x : ZMod N).val N < N := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hpos hcop]
    exact ZMod.val_lt _
  have hmul : (x : ZMod N) * ((BinaryGcd.modInv (x : ZMod N).val N : ℕ) : ZMod N) = 1 := by
    have h1 : (((x : ZMod N).val : ℕ) : ZMod N) *
        ((BinaryGcd.modInv (x : ZMod N).val N : ℕ) : ZMod N) = 1 := by
      rw [← Nat.cast_mul, ← ZMod.natCast_mod,
        show ((x : ZMod N).val * BinaryGcd.modInv (x : ZMod N).val N) % N = 1 % N from
          BinaryGcd.mul_modInv_modEq_one hpos hcop,
        ZMod.natCast_mod, Nat.cast_one]
    rwa [ZMod.natCast_zmod_val] at h1
  have heq : ((BinaryGcd.modInv (x : ZMod N).val N : ℕ) : ZMod N) =
      ((x⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    calc ((BinaryGcd.modInv (x : ZMod N).val N : ℕ) : ZMod N)
        = ((x⁻¹ : (ZMod N)ˣ) : ZMod N) *
            ((x : ZMod N) * ((BinaryGcd.modInv (x : ZMod N).val N : ℕ) : ZMod N)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((x⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [hmul, mul_one]
  rw [← Nat.mod_eq_of_lt hlt, ← ZMod.val_natCast, heq]

/-- On a unit `x : (ZMod N)ˣ` (`N > 0`), `zpowMod N x.val z` computes `(x ^ z : (ZMod N)ˣ).val`. -/
theorem zpowMod_unit {N : ℕ} [NeZero N] (x : (ZMod N)ˣ) (z : ℤ) :
    zpowMod N (x : ZMod N).val z = ((x ^ z : (ZMod N)ˣ) : ZMod N).val := by
  have hN : N ≠ 0 := NeZero.ne N
  unfold zpowMod
  rw [ite_eq_right hN]
  split_ifs with hz
  · have hinv : BinaryGcd.modInv (x : ZMod N).val N = ((x⁻¹ : (ZMod N)ˣ) : ZMod N).val :=
      modInv_zmod_unit x
    have hpow_inv : (x⁻¹ : (ZMod N)ˣ) ^ z.natAbs = (x ^ z.natAbs)⁻¹ := (inv_pow x z.natAbs).symm
    rw [powMod_of_ne_zero hN, hinv, show z = -(z.natAbs : ℤ) by omega, zpow_neg, zpow_natCast,
      Int.natAbs_neg, Int.natAbs_natCast, ← hpow_inv, Units.val_pow_eq_pow_val,
      ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
  · rw [powMod_of_ne_zero hN, show z = (z.natAbs : ℤ) by omega, zpow_natCast, Int.natAbs_natCast,
      Units.val_pow_eq_pow_val, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]

/-- `zpowMod` is computable in polynomial time from binary `N`, binary `x`, and binary
sign-magnitude `z`. -/
@[fun_prop] theorem computableInPolyTime_zpowMod {α : Type} {enc : α ↪ List Bool}
    {N x : α → ℕ} {z : α → ℤ}
    (hN : ComputableInPolyTime N enc encNat)
    (hx : ComputableInPolyTime x enc encNat)
    (hz : ComputableInPolyTime z enc encIntBin) :
    ComputableInPolyTime (fun a => zpowMod (N a) (x a) (z a)) enc encNat := by
  unfold zpowMod
  have hneg : ComputableInPolyTime (fun a => decide (z a < 0)) enc encBool := by
    simpa only [Function.comp_def] using ComputableInPolyTime.intBin_isNeg.comp hz
  have habs : ComputableInPolyTime (fun a => (z a).natAbs) enc encNat :=
    ComputableInPolyTime.intBin_natAbs.comp hz
  have hinv := ComputableInPolyTime.binary_modInv' hx hN
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hN (.const 0)) (.const 0)
    (ComputableInPolyTime.ite_decide hneg
      (computableInPolyTime_powMod hN hinv habs)
      (computableInPolyTime_powMod hN hx habs))

/-- Exact binary integer division matching `a / b` whenever `b ∣ a` and `b ≠ 0`. -/
@[expose] def intDivExact (a b : ℤ) : ℤ :=
  if (decide (a < 0) == decide (b < 0)) then ((a.natAbs / b.natAbs : ℕ) : ℤ)
  else -((a.natAbs / b.natAbs : ℕ) : ℤ)

theorem intDivExact_eq_ediv {a b : ℤ} (hb : b ≠ 0) (hdvd : b ∣ a) :
    intDivExact a b = a / b := by
  rcases hdvd with ⟨k, rfl⟩
  rw [Int.mul_ediv_cancel_left k hb]
  unfold intDivExact
  rw [Int.natAbs_mul, Nat.mul_div_cancel_left _ (Int.natAbs_pos.mpr hb)]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rcases lt_or_gt_of_ne hb with hblt | hbgt <;> rcases lt_or_gt_of_ne hk with hklt | hkgt
    · have hprod : 0 < b * k := Int.mul_pos_of_neg_of_neg hblt hklt
      have hsign : (decide (b * k < 0) == decide (b < 0)) = false := by
        simp [not_lt.mpr hprod.le, hblt]
      rw [ite_eq_right (by simp [hsign])]
      omega
    · have hprod : b * k < 0 := Int.mul_neg_of_neg_of_pos hblt hkgt
      have hsign : (decide (b * k < 0) == decide (b < 0)) = true := by simp [hprod, hblt]
      rw [ite_eq_left (by simp [hsign])]
      omega
    · have hprod : b * k < 0 := Int.mul_neg_of_pos_of_neg hbgt hklt
      have hsign : (decide (b * k < 0) == decide (b < 0)) = false := by
        simp [hprod, not_lt.mpr hbgt.le]
      rw [ite_eq_right (by simp [hsign])]
      omega
    · have hprod : 0 < b * k := Int.mul_pos hbgt hkgt
      have hsign : (decide (b * k < 0) == decide (b < 0)) = true := by
        simp [not_lt.mpr hprod.le, not_lt.mpr hbgt.le]
      rw [ite_eq_left (by simp [hsign])]
      omega

/-- `intDivExact` is computable in polynomial time on binary sign-magnitude integers. -/
@[fun_prop] theorem computableInPolyTime_intDivExact {α : Type} {enc : α ↪ List Bool}
    {a b : α → ℤ}
    (ha : ComputableInPolyTime a enc encIntBin)
    (hb : ComputableInPolyTime b enc encIntBin) :
    ComputableInPolyTime (fun x => intDivExact (a x) (b x)) enc encIntBin := by
  have hsa := ComputableInPolyTime.intBin_isNeg.comp ha
  have hsb := ComputableInPolyTime.intBin_isNeg.comp hb
  have hq := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.intBin_natAbs.comp ha)
    (ComputableInPolyTime.intBin_natAbs.comp hb)
  refine (ComputableInPolyTime.intBin_signMagnitude'
    (ComputableInPolyTime.bool_not.comp (hsa.beq hsb)) hq).of_enc_eq fun x => ?_
  unfold intDivExact
  cases h : (decide (a x < 0) == decide (b x < 0)) <;> simp [h]

/-! ### 3. List-indexed integer Lagrange weights and scheme word algorithms -/

/-- List-indexed Lagrange numerator product `∏ j ∈ indices \ {i}, (j + 1 : ℤ)`. -/
@[expose] def lagrangeNumList (indices : List ℕ) (i : ℕ) : ℤ :=
  ((indices.filter (fun j => j != i)).map (fun (j : ℕ) => (j : ℤ) + 1)).prod

/-- List-indexed Lagrange denominator product `∏ j ∈ indices \ {i}, (j - i : ℤ)`. -/
@[expose] def lagrangeDenomList (indices : List ℕ) (i : ℕ) : ℤ :=
  ((indices.filter (fun j => j != i)).map (fun (j : ℕ) => (j : ℤ) - (i : ℤ))).prod

/-- List-indexed integer-cleared Lagrange weight at `0`: `((n! : ℤ) / denom) * num`. -/
@[expose] def lagrangeIntList (n : ℕ) (indices : List ℕ) (i : ℕ) : ℤ :=
  intDivExact (Nat.factorial n : ℤ) (lagrangeDenomList indices i) * lagrangeNumList indices i

private theorem finset_prod_fin_eq_list_map_prod {n : ℕ} {indices : List ℕ}
    (hnodup : indices.Nodup) (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) (f : ℕ → ℤ) :
    ((indices.filter (fun j => j != i.val)).map f).prod = ∏ j ∈ S.erase i, f j.val := by
  have hfnodup : (indices.filter (fun j => j != i.val)).Nodup := hnodup.filter _
  rw [← List.prod_toFinset f hfnodup]
  have himg : (indices.filter (fun j => j != i.val)).toFinset = (S.erase i).image Fin.val := by
    ext k
    simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, ne_eq, Finset.mem_image,
      Finset.mem_erase]
    constructor
    · rintro ⟨hkmem, hkne⟩
      refine ⟨⟨k, hbound k hkmem⟩, ⟨fun h => hkne (congrArg Fin.val h), (hS _).mpr hkmem⟩, rfl⟩
    · rintro ⟨j, ⟨hjne, hjS⟩, rfl⟩
      exact ⟨(hS j).mp hjS, fun h => hjne (Fin.ext h)⟩
  rw [himg, Finset.prod_image fun a _ b _ h => Fin.ext h]

theorem lagrangeNumList_eq {n : ℕ} {indices : List ℕ} (hnodup : indices.Nodup)
    (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) :
    lagrangeNumList indices i.val = lagrangeNum n S i := by
  unfold lagrangeNumList lagrangeNum
  exact finset_prod_fin_eq_list_map_prod hnodup hbound hS i (fun j => (j : ℤ) + 1)

theorem lagrangeDenomList_eq {n : ℕ} {indices : List ℕ} (hnodup : indices.Nodup)
    (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) :
    lagrangeDenomList indices i.val = lagrangeDenom n S i := by
  unfold lagrangeDenomList lagrangeDenom
  exact finset_prod_fin_eq_list_map_prod hnodup hbound hS i (fun j => (j : ℤ) - (i.val : ℤ))

theorem lagrangeIntList_eq {n : ℕ} {indices : List ℕ} (hnodup : indices.Nodup)
    (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) :
    lagrangeIntList n indices i.val = lagrangeInt n S i := by
  unfold lagrangeIntList lagrangeInt
  rw [lagrangeDenomList_eq hnodup hbound hS i, lagrangeNumList_eq hnodup hbound hS i,
    intDivExact_eq_ediv (lagrangeDenom_ne_zero n S i) (lagrangeDenom_dvd_delta n S i)]

@[fun_prop] theorem computableInPolyTime_lagrangeNumList {α : Type} {enc : α ↪ List Bool}
    {indices : α → List ℕ} {i : α → ℕ}
    (hindices : ComputableInPolyTime indices enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => lagrangeNumList (indices a) (i a)) enc encIntBin := by
  unfold lagrangeNumList
  have hfilt : ComputableInPolyTime (fun a => (indices a).filter (fun j => j != i a))
      enc (encList encUnary) := by
    apply ComputableInPolyTime.filterWithInput hindices
    fun_prop
  have hmap : ComputableInPolyTime
      (fun a => ((indices a).filter (fun j => j != i a)).map (fun j : ℕ => (j : ℤ) + 1))
      enc (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput (f := fun _ (j : ℕ) => (j : ℤ) + 1) hfilt (by fun_prop)
  exact ComputableInPolyTime.intBin_prod.comp hmap

@[fun_prop] theorem computableInPolyTime_lagrangeDenomList {α : Type} {enc : α ↪ List Bool}
    {indices : α → List ℕ} {i : α → ℕ}
    (hindices : ComputableInPolyTime indices enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => lagrangeDenomList (indices a) (i a)) enc encIntBin := by
  unfold lagrangeDenomList
  have hfilt : ComputableInPolyTime (fun a => (indices a).filter (fun j => j != i a))
      enc (encList encUnary) := by
    apply ComputableInPolyTime.filterWithInput hindices
    fun_prop
  have hmap : ComputableInPolyTime
      (fun a => ((indices a).filter (fun j => j != i a)).map (fun j : ℕ => (j : ℤ) - (i a : ℤ)))
      enc (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput (f := fun a (j : ℕ) => (j : ℤ) - (i a : ℤ)) hfilt
      (by fun_prop)
  exact ComputableInPolyTime.intBin_prod.comp hmap

@[fun_prop] theorem computableInPolyTime_lagrangeIntList {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {indices : α → List ℕ} {i : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hindices : ComputableInPolyTime indices enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => lagrangeIntList (n a) (indices a) (i a)) enc encIntBin := by
  unfold lagrangeIntList
  have hfac : ComputableInPolyTime (fun a => (Nat.factorial (n a) : ℤ)) enc encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_factorial.comp hn)
  exact ComputableInPolyTime.intBin_mul'
    (computableInPolyTime_intDivExact hfac
      (computableInPolyTime_lagrangeDenomList hindices hi))
    (computableInPolyTime_lagrangeNumList hindices hi)

/-- Shoup `2Δ`-scaled partial signing on words: computes `digest ^ (2 * n! * sk.share) mod N`. -/
@[expose] def thresholdPartialSignWord (pk : ThresholdRSAPublicKey) (sk : ThresholdKeyShare)
    (digest : ℕ) : ThresholdPartialSig :=
  ⟨sk.index, zpowMod pk.rsa.N digest (2 * (Nat.factorial pk.parties : ℤ) * sk.share)⟩

/-- Look up party `i`'s partial signature value in `partials`, returning `0` if absent. -/
@[expose] def partialSigLookup (partials : List ThresholdPartialSig) (i : ℕ) : ℕ :=
  ((partials.find? (fun p => p.index == i)).map (fun p => p.value)).getD 0

/-- Single accumulation step in Shoup combination over `indices`. -/
@[expose] def thresholdCombineStep (pk : ThresholdRSAPublicKey) (indices : List ℕ)
    (partials : List ThresholdPartialSig) (acc i : ℕ) : ℕ :=
  if pk.rsa.N = 0 then 0
  else acc * zpowMod pk.rsa.N (partialSigLookup partials i)
    (2 * lagrangeIntList pk.parties indices i) % pk.rsa.N

/-- Shoup `2Δ`-scaled partial signature combination across a coalition `coalition`. -/
@[expose] def thresholdCombineWord (pk : ThresholdRSAPublicKey) (coalition : ThresholdCoalition)
    (partials : List ThresholdPartialSig) : ℕ :=
  coalition.indices.foldl (thresholdCombineStep pk coalition.indices partials)
    (if pk.rsa.N = 0 then 0 else 1 % pk.rsa.N)

/-- Bézout signature extraction on words: given `combined = w` and `digest = x` with
`w ^ e ≡ x ^ (4 * n! ^ 2) [MOD N]`, extracts `y` satisfying `y ^ e ≡ x [MOD N]`. -/
@[expose] def thresholdExtractSigWord (pk : ThresholdRSAPublicKey) (combined digest : ℕ) :
    ThresholdRSASig :=
  let c := 4 * Nat.factorial pk.parties ^ 2
  if pk.rsa.N = 0 then ⟨0⟩
  else if pk.rsa.e = 1 then ⟨digest % pk.rsa.N⟩
  else
    let u := BinaryGcd.modInv c pk.rsa.e
    let k := (c * u - 1) / pk.rsa.e
    ⟨powMod pk.rsa.N combined u *
      powMod pk.rsa.N (BinaryGcd.modInv digest pk.rsa.N) k % pk.rsa.N⟩

/-- Word-level threshold RSA verification on digest `digest`: accepts iff `0 < N`, `sig.value < N`,
and `sig.value ^ e % N = digest % N`. -/
@[expose] def thresholdVerifyWord (pk : ThresholdRSAPublicKey) (digest : ℕ)
    (sig : ThresholdRSASig) : Bool :=
  decide (0 < pk.rsa.N ∧ sig.value < pk.rsa.N ∧
    rsaEval pk.rsa.N pk.rsa.e sig.value = digest % pk.rsa.N)

/-! ### 4. Polynomial-time certificates for word algorithms -/

/-- `thresholdPartialSignWord` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_thresholdPartialSignWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ThresholdKeyShare × ℕ =>
        thresholdPartialSignWord p.1 p.2.1 p.2.2)
      (encProd encThresholdRSAPublicKey (encProd encThresholdKeyShare encNat))
      encThresholdPartialSig := by
  let E := encProd encThresholdRSAPublicKey (encProd encThresholdKeyShare encNat)
  have hpk : ComputableInPolyTime (fun p : ThresholdRSAPublicKey × ThresholdKeyShare × ℕ => p.1)
      E encThresholdRSAPublicKey := by fun_prop
  have hsk : ComputableInPolyTime (fun p : ThresholdRSAPublicKey × ThresholdKeyShare × ℕ => p.2.1)
      E encThresholdKeyShare := by fun_prop
  have hdig : ComputableInPolyTime (fun p : ThresholdRSAPublicKey × ThresholdKeyShare × ℕ => p.2.2)
      E encNat := by fun_prop
  have hfac : ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ThresholdKeyShare × ℕ =>
        ((Nat.factorial p.1.parties : ℤ))) E encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_factorial.comp (encThresholdRSAPublicKey_parties_polyTime hpk))
  have hexp : ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ThresholdKeyShare × ℕ =>
        2 * (Nat.factorial p.1.parties : ℤ) * p.2.1.share) E encIntBin :=
    ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2) hfac)
      (encThresholdKeyShare_share_polyTime hsk)
  have hval := computableInPolyTime_zpowMod
    (encRSAPublicKey_N_polyTime (encThresholdRSAPublicKey_rsa_polyTime hpk)) hdig hexp
  have hidx := encThresholdKeyShare_index_polyTime hsk
  exact (encThresholdPartialSig_mk_polyTime hidx hval).of_enc_eq fun p => rfl

@[fun_prop] theorem computableInPolyTime_partialSigLookup {α : Type} {enc : α ↪ List Bool}
    {partials : α → List ThresholdPartialSig} {i : α → ℕ}
    (hp : ComputableInPolyTime partials enc (encList encThresholdPartialSig))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => partialSigLookup (partials a) (i a)) enc encNat := by
  have hfind : ComputableInPolyTime
      (fun a => (partials a).find? (fun p => p.index == i a)) enc
      (encSilentOption encThresholdPartialSig) := by
    apply ComputableInPolyTime.findWithInput hp
    fun_prop
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun _ (p : ThresholdPartialSig) => p.value) hfind (ComputableInPolyTime.const 0)
    (by fun_prop : ComputableInPolyTime (fun q : α × ThresholdPartialSig => q.2.value)
      (encProd enc encThresholdPartialSig) encNat)
  refine helim.of_enc_eq fun a => ?_
  unfold partialSigLookup
  cases h : (partials a).find? (fun p => p.index == i a) <;> simp

/-- `thresholdCombineWord` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_thresholdCombineWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ThresholdCoalition × List ThresholdPartialSig =>
        thresholdCombineWord p.1 p.2.1 p.2.2)
      (encProd encThresholdRSAPublicKey
        (encProd encThresholdCoalition (encList encThresholdPartialSig)))
      encNat := by
  let E := encProd encThresholdRSAPublicKey
    (encProd encThresholdCoalition (encList encThresholdPartialSig))
  have hN : ComputableInPolyTime (fun p : ThresholdRSAPublicKey × ThresholdCoalition ×
      List ThresholdPartialSig => p.1.rsa.N) E encNat := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ThresholdCoalition × List ThresholdPartialSig =>
        if p.1.rsa.N = 0 then 0 else 1 % p.1.rsa.N) E encNat :=
    ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hN (.const 0)) (.const 0)
      (ComputableInPolyTime.binary_mod' (.const 1) hN)
  have hstep : ComputableInPolyTime
      (fun q : ((ThresholdRSAPublicKey × ThresholdCoalition × List ThresholdPartialSig) × ℕ) × ℕ =>
        thresholdCombineStep q.1.1.1 q.1.1.2.1.indices q.1.1.2.2 q.1.2 q.2)
      (encProd (encProd E encNat) encUnary) encNat := by
    unfold thresholdCombineStep
    let E' := encProd (encProd E encNat) encUnary
    have hqN : ComputableInPolyTime
        (fun q : ((ThresholdRSAPublicKey × ThresholdCoalition ×
          List ThresholdPartialSig) × ℕ) × ℕ => q.1.1.1.rsa.N) E' encNat := by fun_prop
    have hacc : ComputableInPolyTime
        (fun q : ((ThresholdRSAPublicKey × ThresholdCoalition ×
          List ThresholdPartialSig) × ℕ) × ℕ => q.1.2) E' encNat := by fun_prop
    have hpar : ComputableInPolyTime
        (fun q : ((ThresholdRSAPublicKey × ThresholdCoalition ×
          List ThresholdPartialSig) × ℕ) × ℕ => q.1.1.1.parties) E' encUnary := by fun_prop
    have hind : ComputableInPolyTime
        (fun q : ((ThresholdRSAPublicKey × ThresholdCoalition ×
          List ThresholdPartialSig) × ℕ) × ℕ => q.1.1.2.1.indices) E' (encList encUnary) := by
      fun_prop
    have hpart : ComputableInPolyTime
        (fun q : ((ThresholdRSAPublicKey × ThresholdCoalition ×
          List ThresholdPartialSig) × ℕ) × ℕ => q.1.1.2.2)
        E' (encList encThresholdPartialSig) := by fun_prop
    have hi : ComputableInPolyTime
        (fun q : ((ThresholdRSAPublicKey × ThresholdCoalition ×
          List ThresholdPartialSig) × ℕ) × ℕ => q.2) E' encUnary := by fun_prop
    have hsig := computableInPolyTime_partialSigLookup hpart hi
    have hlag := computableInPolyTime_lagrangeIntList hpar hind hi
    have hexp : ComputableInPolyTime
        (fun q : ((ThresholdRSAPublicKey × ThresholdCoalition ×
          List ThresholdPartialSig) × ℕ) × ℕ =>
          2 * lagrangeIntList q.1.1.1.parties q.1.1.2.1.indices q.2) E' encIntBin :=
      ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2) hlag
    have hmod := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hacc (computableInPolyTime_zpowMod hqN hsig hexp)) hqN
    exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hqN (.const 0))
      (.const 0) hmod
  refine ComputableInPolyTime.foldlWith_nat_le (par := id)
    (step := fun p acc i => thresholdCombineStep p.1 p.2.1.indices p.2.2 acc i)
    (list := fun p => p.2.1.indices) (bound := fun p => p.1.rsa.N)
    ComputableInPolyTime.id' (by fun_prop) hinit hN hstep ?_ ?_
  · intro p
    split_ifs with h0
    · exact Nat.zero_le _
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le
  · intro p acc i _ _
    unfold thresholdCombineStep
    split_ifs with h0
    · exact Nat.zero_le _
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le

/-- `thresholdExtractSigWord` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_thresholdExtractSigWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ℕ × ℕ => thresholdExtractSigWord p.1 p.2.1 p.2.2)
      (encProd encThresholdRSAPublicKey (encProd encNat encNat)) encThresholdRSASig := by
  let E := encProd encThresholdRSAPublicKey (encProd encNat encNat)
  have hpk : ComputableInPolyTime (fun p : ThresholdRSAPublicKey × ℕ × ℕ => p.1)
      E encThresholdRSAPublicKey := by fun_prop
  have hcomb : ComputableInPolyTime (fun p : ThresholdRSAPublicKey × ℕ × ℕ => p.2.1) E encNat := by
    fun_prop
  have hdig : ComputableInPolyTime (fun p : ThresholdRSAPublicKey × ℕ × ℕ => p.2.2) E encNat := by
    fun_prop
  have hN := encRSAPublicKey_N_polyTime (encThresholdRSAPublicKey_rsa_polyTime hpk)
  have he := encRSAPublicKey_e_polyTime (encThresholdRSAPublicKey_rsa_polyTime hpk)
  have hfac := ComputableInPolyTime.binary_factorial.comp
    (encThresholdRSAPublicKey_parties_polyTime hpk)
  have hc : ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ℕ × ℕ => 4 * Nat.factorial p.1.parties ^ 2) E encNat := by
    simpa only [pow_two, Function.comp_def] using
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.binary_mul' hfac hfac)
  have hu := ComputableInPolyTime.binary_modInv' hc he
  have hk := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_mul' hc hu)
      (ComputableInPolyTime.const 1)) he
  have hprod := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul'
      (computableInPolyTime_powMod hN hcomb hu)
      (computableInPolyTime_powMod hN (ComputableInPolyTime.binary_modInv' hdig hN) hk)) hN
  have hval := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hN (.const 0)) (.const 0)
    (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' he (.const 1))
      (ComputableInPolyTime.binary_mod' hdig hN) hprod)
  refine (encThresholdRSASig_mk_polyTime hval).of_enc_eq fun p => ?_
  unfold thresholdExtractSigWord
  simp only [pow_two]
  split_ifs <;> rfl

/-- `thresholdVerifyWord` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_thresholdVerifyWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ℕ × ThresholdRSASig => thresholdVerifyWord p.1 p.2.1 p.2.2)
      (encProd encThresholdRSAPublicKey (encProd encNat encThresholdRSASig)) encBool := by
  let E := encProd encThresholdRSAPublicKey (encProd encNat encThresholdRSASig)
  have hN : ComputableInPolyTime (fun p : ThresholdRSAPublicKey × ℕ × ThresholdRSASig => p.1.rsa.N)
      E encNat := by fun_prop
  have he : ComputableInPolyTime (fun p : ThresholdRSAPublicKey × ℕ × ThresholdRSASig => p.1.rsa.e)
      E encNat := by fun_prop
  have hdig : ComputableInPolyTime (fun p : ThresholdRSAPublicKey × ℕ × ThresholdRSASig => p.2.1)
      E encNat := by fun_prop
  have hsig : ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ℕ × ThresholdRSASig => p.2.2.value) E encNat := by fun_prop
  have heval := computableInPolyTime_powMod hN hsig he
  have h0 := ComputableInPolyTime.binary_lt' (.const 0) hN
  have h1 := ComputableInPolyTime.binary_lt' hsig hN
  have h2 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hN (.const 0))
      (ComputableInPolyTime.const 0) heval)
    (ComputableInPolyTime.binary_mod' hdig hN)
  refine (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h0 h1) h2).of_enc_eq
    fun p => ?_
  unfold thresholdVerifyWord rsaEval
  by_cases h0p : p.1.rsa.N = 0
  · simp [h0p]
  · simp [h0p, powMod_of_ne_zero h0p, Bool.and_assoc]

/-! ### 5. Algebraic completeness and equivalence bridges to `Protocols.ThresholdRSA` -/

/-- When `x ^ (2 * m) = 1` (e.g. `m = N.totient` or safe-prime `m = p' * q'`), reducing an integer
share modulo `m` leaves `partialSigShoup n x share` unchanged. -/
theorem partialSigShoup_zmod_eq_of_modEq {G : Type*} [CommGroup G] {n m : ℕ} {x : G}
    (hx2m : x ^ (2 * m) = 1) {s s' : ℤ} (hs : s ≡ s' [ZMOD m]) :
    partialSigShoup n x s = partialSigShoup n x s' := by
  have hmod : 2 * (Nat.factorial n : ℤ) * s ≡
      2 * (Nat.factorial n : ℤ) * s' [ZMOD ((2 * m : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hs ⊢
    rcases hs with ⟨k, hk⟩
    refine ⟨(Nat.factorial n : ℤ) * k, ?_⟩
    calc 2 * (Nat.factorial n : ℤ) * s' - 2 * (Nat.factorial n : ℤ) * s
        = 2 * (Nat.factorial n : ℤ) * (s' - s) := by ring
      _ = 2 * (Nat.factorial n : ℤ) * ((m : ℤ) * k) := by rw [hk]
      _ = ((2 * m : ℕ) : ℤ) * ((Nat.factorial n : ℤ) * k) := by push_cast; ring
  exact zpow_eq_zpow_iff_modEq.mpr
    (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx2m)))

/-- `thresholdPartialSignWord` computes the canonical `(ZMod N)ˣ` residue of `partialSigShoup`. -/
theorem thresholdPartialSignWord_eq_partialSigShoup {N : ℕ} [NeZero N] (pk : ThresholdRSAPublicKey)
    (hN : pk.rsa.N = N) (i : ℕ) (s : ℤ) (x : (ZMod N)ˣ) :
    (thresholdPartialSignWord pk ⟨i, s⟩ (x : ZMod N).val).value =
      ((partialSigShoup pk.parties x s : (ZMod N)ˣ) : ZMod N).val := by
  subst hN
  exact zpowMod_unit x _

private theorem foldl_combineStep_eq {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    {coalition : ThresholdCoalition} (hnodup : coalition.indices.Nodup)
    (hbound : ∀ i ∈ coalition.indices, i < pk.parties) {S : Finset (Fin pk.parties)}
    (hS : ∀ i : Fin pk.parties, i ∈ S ↔ i.val ∈ coalition.indices)
    (sigs : Fin pk.parties → (ZMod pk.rsa.N)ˣ)
    (partials : List ThresholdPartialSig)
    (hpart : ∀ i ∈ S, partialSigLookup partials i.val = (sigs i : ZMod pk.rsa.N).val)
    (l : List ℕ) (hl : ∀ i ∈ l, i ∈ coalition.indices) (acc : (ZMod pk.rsa.N)ˣ) :
    l.foldl (thresholdCombineStep pk coalition.indices partials) (acc : ZMod pk.rsa.N).val =
      ((l.foldl (fun a i =>
        if h : i < pk.parties then
          a * sigs ⟨i, h⟩ ^ (2 * lagrangeInt pk.parties S ⟨i, h⟩)
        else a) acc : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  have hN0 : pk.rsa.N ≠ 0 := NeZero.ne pk.rsa.N
  induction l generalizing acc with
  | nil => rfl
  | cons i tl ih =>
    have hi_mem : i ∈ coalition.indices := hl i List.mem_cons_self
    have hi_lt : i < pk.parties := hbound i hi_mem
    have hval := hpart ⟨i, hi_lt⟩ ((hS ⟨i, hi_lt⟩).mpr hi_mem)
    have hlag := lagrangeIntList_eq hnodup hbound hS ⟨i, hi_lt⟩
    have hstep_val : thresholdCombineStep pk coalition.indices partials
          (acc : ZMod pk.rsa.N).val i =
        (((acc * sigs ⟨i, hi_lt⟩ ^ (2 * lagrangeInt pk.parties S ⟨i, hi_lt⟩) :
          (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N)).val := by
      unfold thresholdCombineStep
      rw [ite_eq_right hN0, hval, hlag, zpowMod_unit, Units.val_mul, ← ZMod.val_natCast,
        Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp only [List.foldl_cons, hstep_val]
    split_ifs
    exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _

private theorem foldl_combineGroup_eq_prod {pk : ThresholdRSAPublicKey}
    {S : Finset (Fin pk.parties)} (sigs : Fin pk.parties → (ZMod pk.rsa.N)ˣ)
    (l : List ℕ) (hbound : ∀ i ∈ l, i < pk.parties) (hn : l.Nodup) (acc : (ZMod pk.rsa.N)ˣ) :
    l.foldl (fun a i => if h : i < pk.parties then
        a * sigs ⟨i, h⟩ ^ (2 * lagrangeInt pk.parties S ⟨i, h⟩) else a) acc =
      acc * ∏ i ∈ l.toFinset, if h : i < pk.parties then
        sigs ⟨i, h⟩ ^ (2 * lagrangeInt pk.parties S ⟨i, h⟩) else 1 := by
  induction l generalizing acc with
  | nil => simp
  | cons i tl ih =>
    obtain ⟨hni, hntl⟩ := List.nodup_cons.mp hn
    have hi_lt : i < pk.parties := hbound i List.mem_cons_self
    simp only [List.foldl_cons, List.toFinset_cons]
    split_ifs
    rw [ih (fun j hj => hbound j (List.mem_cons_of_mem _ hj)) hntl,
      Finset.prod_insert (by simpa using hni)]
    split_ifs
    rw [mul_assoc]

/-- `thresholdCombineWord` computes the canonical `(ZMod N)ˣ` residue of `combineShoup`. -/
theorem thresholdCombineWord_eq_combineShoup {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    {coalition : ThresholdCoalition} (hnodup : coalition.indices.Nodup)
    (hbound : ∀ i ∈ coalition.indices, i < pk.parties) {S : Finset (Fin pk.parties)}
    (hS : ∀ i : Fin pk.parties, i ∈ S ↔ i.val ∈ coalition.indices)
    (sigs : Fin pk.parties → (ZMod pk.rsa.N)ˣ)
    (partials : List ThresholdPartialSig)
    (hpart : ∀ i ∈ S, partialSigLookup partials i.val = (sigs i : ZMod pk.rsa.N).val) :
    thresholdCombineWord pk coalition partials =
      ((combineShoup pk.parties S sigs : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  have hN0 : pk.rsa.N ≠ 0 := NeZero.ne pk.rsa.N
  have h1 : (if pk.rsa.N = 0 then 0 else 1 % pk.rsa.N) =
      (((1 : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N)).val := by
    rw [ite_eq_right hN0, Units.val_one, ← ZMod.val_natCast, Nat.cast_one]
  unfold thresholdCombineWord
  rw [h1, foldl_combineStep_eq hnodup hbound hS sigs partials hpart coalition.indices
    (fun _ hi => hi) 1, foldl_combineGroup_eq_prod sigs coalition.indices hbound hnodup 1,
    one_mul]
  have hprod : (∏ i ∈ coalition.indices.toFinset, if h : i < pk.parties then
      sigs ⟨i, h⟩ ^ (2 * lagrangeInt pk.parties S ⟨i, h⟩) else 1) =
      combineShoup pk.parties S sigs := by
    refine Finset.prod_bij (fun i hi => ⟨i, hbound i (List.mem_toFinset.mp hi)⟩)
      (fun i hi => (hS _).mpr (List.mem_toFinset.mp hi))
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j hj => ⟨j.val, List.mem_toFinset.mpr ((hS j).mp hj), Fin.eta j j.isLt⟩)
      fun i hi => by
        rw [dite_eq_left_of_eq_true (eq_true (hbound i (List.mem_toFinset.mp hi)))]
  rw [hprod]

/-- Helper: any two Bézout combinations for `(w, x)` satisfying `w ^ e = x ^ c` with `e.Coprime c`
and `0 < e` are equal in any commutative group. -/
private theorem bezout_extract_unique {G : Type*} [CommGroup G] {e c : ℕ} (hc : Nat.Coprime e c)
    (he0 : 0 < e) {w x : G} (hw : w ^ e = x ^ c) {u v : ℤ}
    (huv : (c : ℤ) * u + (e : ℤ) * v = 1) :
    w ^ u * x ^ v = extractSig e c w x := by
  have hbez : (c : ℤ) * Nat.gcdA c e + (e : ℤ) * Nat.gcdB c e = 1 := by
    have h := Nat.gcd_eq_gcd_ab c e
    rw [hc.symm.gcd_eq_one, Nat.cast_one] at h
    linarith
  have hdiff : (c : ℤ) * (u - Nat.gcdA c e) = (e : ℤ) * (Nat.gcdB c e - v) := by linarith
  have he_dvd : (e : ℤ) ∣ u - Nat.gcdA c e :=
    (Nat.isCoprime_iff_coprime.mpr hc).dvd_of_dvd_mul_left ⟨Nat.gcdB c e - v, hdiff⟩
  rcases he_dvd with ⟨q, hq⟩
  have hq2 : Nat.gcdB c e - v = (c : ℤ) * q := by
    apply Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr he0.ne')
    rw [← hdiff, hq]; ring
  have hkill : w ^ (u - Nat.gcdA c e) * x ^ (v - Nat.gcdB c e) = 1 := by
    rw [hq, show v - Nat.gcdB c e = -((c : ℤ) * q) by linarith, zpow_neg, zpow_mul, zpow_mul,
      show w ^ (e : ℤ) = x ^ (c : ℤ) by exact_mod_cast hw, mul_inv_cancel]
  calc w ^ u * x ^ v
      = (w ^ Nat.gcdA c e * x ^ Nat.gcdB c e) *
          (w ^ (u - Nat.gcdA c e) * x ^ (v - Nat.gcdB c e)) := by
        rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, add_sub_cancel, add_sub_cancel]
    _ = extractSig e c w x := by rw [hkill, mul_one]; rfl

/-- `thresholdExtractSigWord` computes the canonical `(ZMod N)ˣ` residue of `extractSig`. -/
theorem thresholdExtractSigWord_eq_extractSig {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    (he : Nat.Coprime pk.rsa.e (4 * Nat.factorial pk.parties ^ 2))
    {w x : (ZMod pk.rsa.N)ˣ} (hw : w ^ pk.rsa.e = x ^ (4 * Nat.factorial pk.parties ^ 2)) :
    (thresholdExtractSigWord pk (w : ZMod pk.rsa.N).val (x : ZMod pk.rsa.N).val).value =
      ((extractSig pk.rsa.e (4 * Nat.factorial pk.parties ^ 2) w x :
        (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  have hN0 : pk.rsa.N ≠ 0 := NeZero.ne pk.rsa.N
  have hposN : 0 < pk.rsa.N := Nat.pos_of_ne_zero hN0
  set c := 4 * Nat.factorial pk.parties ^ 2
  have hc4 : 4 ≤ c := by
    have := Nat.one_le_pow 2 (Nat.factorial pk.parties) (Nat.factorial_pos pk.parties)
    omega
  unfold thresholdExtractSigWord
  dsimp only
  rw [ite_eq_right hN0]
  by_cases he1 : pk.rsa.e = 1
  · rw [ite_eq_left he1]
    have hxpow : extractSig 1 c w x = x := by
      have hpow1 := extractSig_pow_e (w := w) (x := x) (he1 ▸ hw) (he1 ▸ he)
      simpa only [pow_one] using hpow1
    rw [he1, hxpow, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · rw [ite_eq_right he1]
    have hepos : 0 < pk.rsa.e := Nat.pos_of_ne_zero fun h0 => by
      have hc1 : c = 1 := by simpa [h0] using he
      omega
    have he2 : 2 ≤ pk.rsa.e := by omega
    set u := BinaryGcd.modInv c pk.rsa.e
    have hcu : 1 ≤ c * u ∧ c * u % pk.rsa.e = 1 := by
      have hmod := BinaryGcd.mul_modInv_modEq_one hepos he.symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt he2] at hmod
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hmod⟩
      rw [h0, Nat.zero_mod] at hmod
      cases hmod
    set k := (c * u - 1) / pk.rsa.e
    have hbez : (c : ℤ) * (u : ℤ) + (pk.rsa.e : ℤ) * (-(k : ℤ)) = 1 := by
      have hdiv : pk.rsa.e ∣ c * u - 1 :=
        (Nat.modEq_iff_dvd' hcu.1).mp (BinaryGcd.mul_modInv_modEq_one hepos he.symm).symm
      have hk : k * pk.rsa.e = c * u - 1 := Nat.div_mul_cancel hdiv
      zify [hcu.1] at hk ⊢
      linarith
    have hinv : BinaryGcd.modInv (x : ZMod pk.rsa.N).val pk.rsa.N =
        ((x⁻¹ : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val :=
      modInv_zmod_unit x
    have hprod : powMod pk.rsa.N (w : ZMod pk.rsa.N).val u *
        powMod pk.rsa.N (BinaryGcd.modInv (x : ZMod pk.rsa.N).val pk.rsa.N) k % pk.rsa.N =
        ((w ^ (u : ℤ) * x ^ (-(k : ℤ)) : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
      rw [powMod_of_ne_zero hN0, powMod_of_ne_zero hN0, hinv, zpow_natCast, zpow_neg, zpow_natCast,
        ← inv_pow, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod,
        Nat.cast_pow, Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    rw [hprod, bezout_extract_unique he hepos hw hbez]

/-- Word-level Shoup threshold RSA completeness over `(ZMod N)ˣ`: for any `m` with
`N.totient ∣ 4 * m`, `e * d ≡ 1 [MOD m]`, `Nat.Coprime e (4 * (n!)^2)`, valid coalition
`coalition` matching `S : Finset (Fin n)` with `f.degree < S.card` and `f.eval 0 ≡ d [ZMOD m]`,
and partial signatures matching `partialSigShoup`, combining, extracting, and verifying accepts `x`.
-/
theorem thresholdVerifyWord_thresholdExtractSigWord {m d : ℕ} {pk : ThresholdRSAPublicKey}
    [NeZero pk.rsa.N] (hm : pk.rsa.N.totient ∣ 4 * m) (hed : pk.rsa.e * d ≡ 1 [MOD m])
    (he : Nat.Coprime pk.rsa.e (4 * Nat.factorial pk.parties ^ 2))
    {coalition : ThresholdCoalition} (hnodup : coalition.indices.Nodup)
    (hbound : ∀ i ∈ coalition.indices, i < pk.parties) {S : Finset (Fin pk.parties)}
    (hS : ∀ i : Fin pk.parties, i ∈ S ↔ i.val ∈ coalition.indices)
    (x : (ZMod pk.rsa.N)ˣ) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) (partials : List ThresholdPartialSig)
    (hpart : ∀ i ∈ S, partialSigLookup partials i.val =
      ((partialSigShoup pk.parties x (f.eval ((i.val : ℤ) + 1)) :
        (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val) :
    thresholdVerifyWord pk (x : ZMod pk.rsa.N).val
      (thresholdExtractSigWord pk (thresholdCombineWord pk coalition partials)
        (x : ZMod pk.rsa.N).val) = true := by
  have hNpos : 0 < pk.rsa.N := Nat.pos_of_ne_zero (NeZero.ne pk.rsa.N)
  let sigs : Fin pk.parties → (ZMod pk.rsa.N)ˣ :=
    fun i => partialSigShoup pk.parties x (f.eval ((i.val : ℤ) + 1))
  let w := combineShoup pk.parties S sigs
  have hcomb := thresholdCombineWord_eq_combineShoup hnodup hbound hS sigs partials hpart
  have hpow : w ^ pk.rsa.e = x ^ (4 * Nat.factorial pk.parties ^ 2) := by
    rcases hm with ⟨k, hk⟩
    have hx4m : x ^ (4 * m) = 1 := by rw [hk, pow_mul, ZMod.pow_totient, one_pow]
    have hed4 : (x ^ 4) ^ (pk.rsa.e * d) = x ^ 4 :=
      (pow_eq_pow_of_modEq hed (by rwa [← pow_mul])).trans (pow_one _)
    exact combineShoup_pow_e hx4m hed4 hf hsec
  have hext := thresholdExtractSigWord_eq_extractSig he hpow
  have hy := thresholdRSA_shoup_zmodUnits hm hed he x hf hsec
  change (extractSig pk.rsa.e (4 * Nat.factorial pk.parties ^ 2) w x) ^ pk.rsa.e = x at hy
  unfold thresholdVerifyWord
  rw [hcomb, hext, decide_eq_true_eq]
  refine ⟨hNpos, ZMod.val_lt _, ?_⟩
  rw [rsaEval, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val,
    hy, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- When additionally `e * d ≡ 1 [MOD N.totient]`, `thresholdExtractSigWord` of the combined
word equals `x ^ d`. -/
theorem thresholdExtractSigWord_eq_pow_secret {m d : ℕ} {pk : ThresholdRSAPublicKey}
    [NeZero pk.rsa.N] (hm : pk.rsa.N.totient ∣ 4 * m)
    (hed : pk.rsa.e * d ≡ 1 [MOD pk.rsa.N.totient])
    (he : Nat.Coprime pk.rsa.e (4 * Nat.factorial pk.parties ^ 2))
    {coalition : ThresholdCoalition} (hnodup : coalition.indices.Nodup)
    (hbound : ∀ i ∈ coalition.indices, i < pk.parties) {S : Finset (Fin pk.parties)}
    (hS : ∀ i : Fin pk.parties, i ∈ S ↔ i.val ∈ coalition.indices)
    (x : (ZMod pk.rsa.N)ˣ) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) (partials : List ThresholdPartialSig)
    (hpart : ∀ i ∈ S, partialSigLookup partials i.val =
      ((partialSigShoup pk.parties x (f.eval ((i.val : ℤ) + 1)) :
        (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val) :
    (thresholdExtractSigWord pk (thresholdCombineWord pk coalition partials)
      (x : ZMod pk.rsa.N).val).value =
        ((x ^ d : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  let sigs : Fin pk.parties → (ZMod pk.rsa.N)ˣ :=
    fun i => partialSigShoup pk.parties x (f.eval ((i.val : ℤ) + 1))
  let w := combineShoup pk.parties S sigs
  have hcomb := thresholdCombineWord_eq_combineShoup hnodup hbound hS sigs partials hpart
  have hpow : w ^ pk.rsa.e = x ^ (4 * Nat.factorial pk.parties ^ 2) := by
    rcases hm with ⟨k, hk⟩
    have hx4m : x ^ (4 * m) = 1 := by rw [hk, pow_mul, ZMod.pow_totient, one_pow]
    have hed4 : (x ^ 4) ^ (pk.rsa.e * d) = x ^ 4 :=
      (pow_eq_pow_of_modEq hed (ZMod.pow_totient _)).trans (pow_one _)
    exact combineShoup_pow_e hx4m hed4 hf hsec
  rw [hcomb, thresholdExtractSigWord_eq_extractSig he hpow,
    thresholdRSA_shoup_zmodUnits_eq_pow hm hed he x hf hsec]

end Cslib.Crypto.ThresholdRSA
