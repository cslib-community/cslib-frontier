/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Crypto.Protocols.UOV.Attacks
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleLayout
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.Keccak800Mitm
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.SparseCarryAndRange
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Basic
import CslibFrontier.Probability.PMF.Uniform

/-!
# Shared Byte, Bit, `KP800`, and `OV(256, 119, 45)` Bridges for VOLE-ACT and VOLE-IHAT

This module provides shared finite-domain encodings, permutation bridges, concrete `KP800`
primitive evaluators, `OV(256, 119, 45)` ideal UOV parameters, and boundary guards used by
concrete `VOLE-ACT` ([VOLEACT2026], [VoleMole2026]) and `VOLE-IHAT` ([VOLEIHAT2026],
[VoleMole2026]) instantiations.

## Scope

* **Exact finite encodings and permutation wrappers.** Little-endian `ℕ ↔ FixedBytes k ↔
  (Fin (8 * k) → ZMod 2)` bridges and the exact `FixedBytes 100 ≃ KState (ZMod 2)` lane-packing
  equivalence matching [NISTFIPS202], Section 3.1.2 (`w = 32`).
* **Finite classical ROM and boundary guards for ideal `OV(256, 119, 45)`.** The `UOV`
  instantiation uses `UOV.HashAndSign.idealUOVSystem` over `BinaryField 8` with `v = 74` vinegar
  and `o = 45` oil variables (`|UOVTarget| = 2^360`); concrete round-3 UOV signing and asymptotic
  PPT runtime certificates remain tracked in #4987 and #7068. All security statements here are
  concrete, finite, query-bounded bounds. Two explicit boundary guards establish that raw
  `toRawScheme` is neither perfectly `Correct` (as `P = 0` lies in the ideal key-generator
  support) nor raw EUF-CMA secure (forged with probability `1` in zero queries via
  `UOV.rawZeroForger`), motivating hash-and-sign composition via `hashAndSignScheme` and
  `detScheme`.

## Main definitions

* `zeroBytes`, `natToFixedBytesLE`, `fixedBytesToNatLE`, `fixedBytesToBits`: little-endian byte
  and `ZMod 2` bit conversions.
* `fixedBytes100ToKState`, `kStateToFixedBytes100`, `fixedBytes100EquivKState`,
  `keccakP800Bytes`, `keccakP800Perm`: `FixedBytes 100 ≃ KState (ZMod 2)` bijection and
  `Keccak-p[800, 12]` permutation on `100`-byte buffers.
* `kp800ActTag4OfInput`, `kp800IhatComOfInput`, `kp800IhatDeriveBytes`, `kp800IhatDerive`:
  concrete `KP800` primitive evaluators parameterized by an arbitrary permutation `π`.
* `hashAndSignScheme`: pre-composition of a target-space `Signature.Scheme` with a deterministic
  hash or tag map.
* `uovVinegar`, `uovOil`, `UOVField`, `UOVPubKey`, `UOVSecKey`, `UOVTarget`, `UOVPreimage`,
  `voleMoleUOVSystem`: `OV(256, 119, 45)` parameters and ideal `TrapdoorPreimageSystem`.
* `u64Max`, `ihatMaxShows`, `ihatMaxAnchors`, `d32MaskCount`, `crt128NumMult`,
  `proofFreeIssueSystem`: shared protocol constants and proof-free issuance `PresentationSystem`.

## Main results

* `fixedBytesToNatLE_natToFixedBytesLE`, `natToFixedBytesLE_fixedBytesToNatLE`,
  `fixedBytesToNatLE_lt`, `natToFixedBytesLE_injOn`, `bitsToNat_fixedBytesToBits`: round-trip,
  range, injectivity, and `bitsToNat` compatibility for little-endian byte encodings.
* `kStateToFixedBytes100_left_inv`, `kStateToFixedBytes100_right_inv`, `keccakP800Bytes_bijective`:
  exact invertibility of the `100`-byte-to-`KState` lane map and bijectivity of `keccakP800Bytes`.
* `voleMoleUOV_not_rawCorrect`: no preimage solver makes `(voleMoleUOVSystem d).toRawScheme`
  perfectly `Correct`.
* `voleMoleUOV_rawEufCma_eq_one`: `UOV.rawZeroForger` breaks raw `OV(256, 119, 45)` EUF-CMA with
  probability `1` (specializing `UOV.eval_rawZeroForger`).
* `voleMoleUOV_detRomEufCma_succProbability_le`: concrete classical-ROM EUF-CMA bound for
  `detScheme (voleMoleUOVSystem derivePreimage)` with target birthday term `2^(-360)`
  (specializing `UOV.HashAndSign.detRomWorldEufCma_succProbability_le`).

## References

* [NIST, *SHA-3 Standard*, FIPS PUB 202][NISTFIPS202], Section 3.1.2.
* [W. Beullens et al., *UOV*, v3.0, Appendix A, Definition 2][UOV2026].
* [*VOLE-ACT*][VOLEACT2026]; [*VOLE-IHAT*][VOLEIHAT2026];
  [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

open scoped ENNReal NNReal

namespace Cslib.Crypto.AnonymousToken.VoleMole

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.Circuits
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open Cslib.Crypto.AnonymousToken.Circuits.SparseCarryAndRange
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.Commitment.IdealPerm
open Cslib.Crypto.UOV
open Cslib.Crypto.UOV.HashAndSign

/-! ### Little-endian byte and bit bridges -/

/-- All-zero `k`-byte array. -/
@[expose] def zeroBytes (k : ℕ) : FixedBytes k := fun _ => 0

/-- Little-endian `k`-byte encoding of `n mod 2^(8 * k)`. -/
@[expose] def natToFixedBytesLE (k n : ℕ) : FixedBytes k :=
  fun i => ⟨(n / 2 ^ (8 * i.val)) % 2 ^ 8, Nat.mod_lt _ (by decide)⟩

/-- Little-endian decoding of a `k`-byte array into `[0, 2^(8 * k))`. -/
@[expose] def fixedBytesToNatLE {k : ℕ} (b : FixedBytes k) : ℕ :=
  ∑ i : Fin k, (b i).val * 2 ^ (8 * i.val)

private lemma fixedBytesToNatLE_succ {k : ℕ} (b : FixedBytes (k + 1)) :
    fixedBytesToNatLE b = (b 0).val + 2 ^ 8 * fixedBytesToNatLE (fun i => b i.succ) := by
  simp only [fixedBytesToNatLE, Fin.sum_univ_succ, Fin.val_zero, Nat.mul_zero, pow_zero, mul_one,
    Fin.val_succ, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [show 8 * (i.val + 1) = 8 + 8 * i.val by omega, pow_add, Nat.mul_left_comm]

private lemma sum_testBit_zmod2 (w n : ℕ) (hn : n < 2 ^ w) :
    (∑ j : Fin w, (if n.testBit j.val then (1 : ZMod 2) else 0).val * 2 ^ j.val) = n := by
  have h : (fun j : Fin w => if n.testBit j.val then (1 : ZMod 2) else 0) =
      fun j => BitString.bitVal (ZMod 2) ((BitString.equivFin w).symm ⟨n, hn⟩ j) :=
    funext fun j => by rw [BitString.equivFin_symm_apply]; cases n.testBit j.val <;> rfl
  change bitsToNat w _ = n
  rw [h, bitsToNat_bitVal, Equiv.apply_symm_apply]

private lemma testBit_bitsToNat {w : ℕ} (f : Fin w → ZMod 2) (j : Fin w) :
    (bitsToNat w f).testBit j.val = decide (f j = 1) := by
  have h : bitsToNat w f = (BitString.equivFin w (fun i => decide (f i = 1)) : ℕ) := by
    rw [← bitsToNat_bitVal]
    refine congrArg (bitsToNat w) (funext fun i => ?_)
    have hv : (f i).val < 2 := (f i).val_lt
    have hc : (f i).val = 0 ∨ (f i).val = 1 := by omega
    rcases hc with h0 | h1
    · simp only [(ZMod.val_eq_zero _).mp h0, zero_ne_one, decide_false, BitString.bitVal_false]
    · have hf1 : f i = 1 := ZMod.val_injective 2 (by simpa only [ZMod.val_one] using h1)
      simp only [hf1, decide_true, BitString.bitVal_true]
  rw [h, BitString.testBit_equivFin]

/-- `fixedBytesToNatLE` is a left inverse of `natToFixedBytesLE k` below `2^(8 * k)`. -/
theorem fixedBytesToNatLE_natToFixedBytesLE {k n : ℕ} (hn : n < 2 ^ (8 * k)) :
    fixedBytesToNatLE (natToFixedBytesLE k n) = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.mul_zero, pow_zero] at hn
    simp only [fixedBytesToNatLE, Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ k ih =>
    rw [fixedBytesToNatLE_succ]
    have htail : (fun i : Fin k => natToFixedBytesLE (k + 1) n i.succ) =
        natToFixedBytesLE k (n / 2 ^ 8) := by
      funext i
      refine Fin.ext ?_
      simp only [natToFixedBytesLE, Fin.val_succ,
        show 8 * (i.val + 1) = 8 + 8 * i.val by omega, pow_add, Nat.div_div_eq_div_mul]
    have hdiv : n / 2 ^ 8 < 2 ^ (8 * k) := by
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, pow_add] at hn
      exact Nat.div_lt_of_lt_mul hn
    rw [htail, ih hdiv]
    simp only [natToFixedBytesLE, Fin.val_zero, Nat.mul_zero, pow_zero, Nat.div_one]
    exact Nat.mod_add_div n (2 ^ 8)

/-- `natToFixedBytesLE k` is a left inverse of `fixedBytesToNatLE`. -/
theorem natToFixedBytesLE_fixedBytesToNatLE {k : ℕ} (b : FixedBytes k) :
    natToFixedBytesLE k (fixedBytesToNatLE b) = b := by
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    funext i
    rw [fixedBytesToNatLE_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · refine Fin.ext ?_
      simp only [natToFixedBytesLE, Fin.val_zero, Nat.mul_zero, pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (b 0).isLt]
    · have hdiv : ((b 0).val + 2 ^ 8 * fixedBytesToNatLE (fun m => b m.succ)) / 2 ^ 8 =
          fixedBytesToNatLE (fun m => b m.succ) := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 8),
          Nat.div_eq_of_lt (b 0).isLt, Nat.zero_add]
      have hjv := congrArg Fin.val (congrFun (ih (fun m => b m.succ)) j)
      refine Fin.ext ?_
      simp only [natToFixedBytesLE, Fin.val_succ,
        show 8 * (j.val + 1) = 8 + 8 * j.val by omega, pow_add,
        ← Nat.div_div_eq_div_mul, hdiv] at hjv ⊢
      exact hjv

/-- `fixedBytesToNatLE` always lies strictly below `2^(8 * k)`. -/
theorem fixedBytesToNatLE_lt {k : ℕ} (b : FixedBytes k) :
    fixedBytesToNatLE b < 2 ^ (8 * k) := by
  induction k with
  | zero =>
    simp only [fixedBytesToNatLE, Finset.univ_eq_empty, Finset.sum_empty, Nat.mul_zero,
      pow_zero, Nat.zero_lt_one]
  | succ k ih =>
    rw [fixedBytesToNatLE_succ, show 8 * (k + 1) = 8 + 8 * k by omega, pow_add]
    have h0 : (b 0).val < 2 ^ 8 := (b 0).isLt
    have hmul : 2 ^ 8 * (fixedBytesToNatLE (fun i => b i.succ) + 1) ≤ 2 ^ 8 * 2 ^ (8 * k) :=
      Nat.mul_le_mul_left _ (ih (fun i => b i.succ))
    omega

/-- `natToFixedBytesLE k` is injective on `Set.Iic (2^(8 * k) - 1)` (in particular on `u64` for
`k = 8` and `u16` for `k = 2`). -/
theorem natToFixedBytesLE_injOn (k : ℕ) :
    Set.InjOn (natToFixedBytesLE k) (Set.Iic (2 ^ (8 * k) - 1)) := by
  intro x hx y hy hxy
  have hpos : 0 < 2 ^ (8 * k) := Nat.two_pow_pos _
  have hx' : x < 2 ^ (8 * k) := by
    have hle : x ≤ 2 ^ (8 * k) - 1 := hx
    omega
  have hy' : y < 2 ^ (8 * k) := by
    have hle : y ≤ 2 ^ (8 * k) - 1 := hy
    omega
  rw [← fixedBytesToNatLE_natToFixedBytesLE hx', ← fixedBytesToNatLE_natToFixedBytesLE hy', hxy]

/-- Read the `8 * k` little-endian bits of a `k`-byte array into `ZMod 2`. -/
@[expose] def fixedBytesToBits {k : ℕ} (b : FixedBytes k) : Fin (8 * k) → ZMod 2 :=
  fun i => if (b ⟨i.val / 8, by omega⟩).val.testBit (i.val % 8) then 1 else 0

/-- `bitsToNat` on `fixedBytesToBits` agrees with `fixedBytesToNatLE`. -/
theorem bitsToNat_fixedBytesToBits {k : ℕ} (b : FixedBytes k) :
    bitsToNat (8 * k) (fixedBytesToBits b) = fixedBytesToNatLE b := by
  induction k with
  | zero =>
    simp only [bitsToNat, fixedBytesToNatLE, Nat.mul_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ k ih =>
    rw [fixedBytesToNatLE_succ, ← ih (fun i => b i.succ)]
    have hcast : 8 * (k + 1) = 8 + 8 * k := by omega
    rw [bitsToNat, ← Equiv.sum_comp (finCongr hcast.symm), Fin.sum_univ_add]
    have hhead : (∑ x : Fin 8,
        (fixedBytesToBits b (finCongr hcast.symm (Fin.castAdd (8 * k) x))).val *
          2 ^ (finCongr hcast.symm (Fin.castAdd (8 * k) x)).val) = (b 0).val := by
      refine (Finset.sum_congr rfl fun x _ => ?_).trans (sum_testBit_zmod2 8 (b 0).val (b 0).isLt)
      have hd : (⟨x.val / 8, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (show x.val / 8 = 0 by omega)
      have hm : x.val % 8 = x.val := Nat.mod_eq_of_lt x.isLt
      simp only [fixedBytesToBits, finCongr_apply, Fin.val_cast, Fin.val_castAdd, hd, hm]
    have htail : (∑ x : Fin (8 * k),
        (fixedBytesToBits b (finCongr hcast.symm (Fin.natAdd 8 x))).val *
          2 ^ (finCongr hcast.symm (Fin.natAdd 8 x)).val) =
        2 ^ 8 * bitsToNat (8 * k) (fixedBytesToBits (fun i => b i.succ)) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hd : (⟨(8 + x.val) / 8, by omega⟩ : Fin (k + 1)) =
          (⟨x.val / 8, by omega⟩ : Fin k).succ :=
        Fin.ext (show (8 + x.val) / 8 = x.val / 8 + 1 by omega)
      have hm : (8 + x.val) % 8 = x.val % 8 := by omega
      simp only [fixedBytesToBits, finCongr_apply, Fin.val_cast, Fin.val_natAdd, hd, hm, pow_add,
        Nat.mul_left_comm]
    rw [hhead, htail]

/-! ### `KP800` byte-buffer to `Keccak800Mitm.KState` bridge -/

/-- Map a `100`-byte `KP800` state to a `Keccak800Mitm.KState (ZMod 2)` using FIPS 202
([NISTFIPS202], Section 3.1.2) lane order: lane `(x, y)` is at index `5 * y + x`, and bit `z` is
`stateBit s (32 * (5 * y + x) + z)`. -/
@[expose] def fixedBytes100ToKState (s : FixedBytes 100) : KState (ZMod 2) :=
  fun x y z =>
    if stateBit s (keccakIdx x y z) then 1 else 0

/-- Pack a `KState (ZMod 2)` back into a `100`-byte little-endian `KP800` state. -/
@[expose] def kStateToFixedBytes100 (a : KState (ZMod 2)) : FixedBytes 100 :=
  fun byteIdx =>
    let lane := byteIdx.val / 4
    let sub := byteIdx.val % 4
    let x : Fin 5 := ⟨lane % 5, by omega⟩
    let y : Fin 5 := ⟨lane / 5, by omega⟩
    let val : ℕ := ∑ b : Fin 8, (a x y ⟨8 * sub + b.val, by omega⟩).val * 2 ^ b.val
    ⟨val % 2 ^ 8, Nat.mod_lt _ (by decide)⟩

/-- `kStateToFixedBytes100` is a left inverse of `fixedBytes100ToKState`. -/
theorem kStateToFixedBytes100_left_inv :
    Function.LeftInverse kStateToFixedBytes100 fixedBytes100ToKState := by
  intro s
  funext byteIdx
  refine Fin.ext ?_
  dsimp only [kStateToFixedBytes100]
  have hsum : (∑ b : Fin 8,
      (fixedBytes100ToKState s ⟨byteIdx.val / 4 % 5, by omega⟩
        ⟨byteIdx.val / 4 / 5, by omega⟩ ⟨8 * (byteIdx.val % 4) + b.val, by omega⟩).val *
        2 ^ b.val) = (s byteIdx).val := by
    refine (Finset.sum_congr rfl fun b _ => ?_).trans
      (sum_testBit_zmod2 8 (s byteIdx).val (s byteIdx).isLt)
    have hbit : stateBit s (keccakIdx ⟨byteIdx.val / 4 % 5, by omega⟩
        ⟨byteIdx.val / 4 / 5, by omega⟩ ⟨8 * (byteIdx.val % 4) + b.val, by omega⟩) =
        (s byteIdx).val.testBit b.val := by
      have hdiv : (⟨(32 * (5 * (byteIdx.val / 4 / 5) + byteIdx.val / 4 % 5) +
          (8 * (byteIdx.val % 4) + b.val)) / 8, by omega⟩ : Fin 100) = byteIdx :=
        Fin.ext (show (32 * (5 * (byteIdx.val / 4 / 5) + byteIdx.val / 4 % 5) +
          (8 * (byteIdx.val % 4) + b.val)) / 8 = byteIdx.val by omega)
      have hmod : (32 * (5 * (byteIdx.val / 4 / 5) + byteIdx.val / 4 % 5) +
          (8 * (byteIdx.val % 4) + b.val)) % 8 = b.val := by omega
      simp only [stateBit, keccakIdx, hdiv, hmod]
    simp only [fixedBytes100ToKState, hbit]
  rw [hsum, Nat.mod_eq_of_lt (s byteIdx).isLt]

/-- `kStateToFixedBytes100` is a right inverse of `fixedBytes100ToKState`. -/
theorem kStateToFixedBytes100_right_inv :
    Function.RightInverse kStateToFixedBytes100 fixedBytes100ToKState := by
  intro a
  funext x y z
  dsimp only [fixedBytes100ToKState, stateBit, keccakIdx, kStateToFixedBytes100]
  let idx := 32 * (5 * y.val + x.val) + z.val
  let f : Fin 8 → ZMod 2 := fun b =>
    a ⟨idx / 8 / 4 % 5, by omega⟩ ⟨idx / 8 / 4 / 5, by omega⟩
      ⟨8 * (idx / 8 % 4) + b.val, by omega⟩
  have hbit : (bitsToNat 8 f % 2 ^ 8).testBit (idx % 8) =
      decide (f ⟨idx % 8, by omega⟩ = 1) := by
    rw [Nat.mod_eq_of_lt (bitsToNat_lt 8 f)]
    exact testBit_bitsToNat f ⟨idx % 8, by omega⟩
  have hf : f ⟨idx % 8, by omega⟩ = a x y z := by
    have hx : (⟨idx / 8 / 4 % 5, by omega⟩ : Fin 5) = x :=
      Fin.ext (show idx / 8 / 4 % 5 = x.val by omega)
    have hy : (⟨idx / 8 / 4 / 5, by omega⟩ : Fin 5) = y :=
      Fin.ext (show idx / 8 / 4 / 5 = y.val by omega)
    have hz : (⟨8 * (idx / 8 % 4) + idx % 8, by omega⟩ : Fin 32) = z :=
      Fin.ext (show 8 * (idx / 8 % 4) + idx % 8 = z.val by omega)
    simp only [f, hx, hy, hz]
  change (if (bitsToNat 8 f % 2 ^ 8).testBit (idx % 8) then (1 : ZMod 2) else 0) = a x y z
  rw [hbit, hf]
  have hv : (a x y z).val < 2 := (a x y z).val_lt
  have hcases : (a x y z).val = 0 ∨ (a x y z).val = 1 := by omega
  rcases hcases with h | h
  · have h0 : a x y z = 0 := (ZMod.val_eq_zero _).mp h
    simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
  · have h1 : a x y z = 1 := ZMod.val_injective 2 (by simpa only [ZMod.val_one] using h)
    simp only [h1, decide_true, ↓reduceIte]

/-- Exact bijection between `100`-byte `KP800` buffers and `Keccak800Mitm.KState (ZMod 2)`. -/
@[expose] def fixedBytes100EquivKState : FixedBytes 100 ≃ KState (ZMod 2) where
  toFun := fixedBytes100ToKState
  invFun := kStateToFixedBytes100
  left_inv := kStateToFixedBytes100_left_inv
  right_inv := kStateToFixedBytes100_right_inv

/-- `12`-round `Keccak-p[800, 12]` forward map on `FixedBytes 100` for round constants `rc`. -/
@[expose] def keccakP800Bytes (rc : Fin 12 → Fin 32 → Bool) (s : FixedBytes 100) : FixedBytes 100 :=
  kStateToFixedBytes100 (keccakP800 rc (fixedBytes100ToKState s))

/-- `keccakP800Bytes rc` is bijective on `100`-byte buffers. -/
theorem keccakP800Bytes_bijective (rc : Fin 12 → Fin 32 → Bool) :
    Function.Bijective (keccakP800Bytes rc) :=
  fixedBytes100EquivKState.symm.bijective.comp
    ((keccakP800_bijective rc).comp fixedBytes100EquivKState.bijective)

/-- `Keccak-p[800, 12]` packaged as an `Equiv.Perm (FixedBytes 100)`. -/
@[expose] noncomputable def keccakP800Perm (rc : Fin 12 → Fin 32 → Bool) :
    Equiv.Perm (FixedBytes 100) :=
  Equiv.ofBijective (keccakP800Bytes rc) (keccakP800Bytes_bijective rc)

/-- Three-segment (`4 + 3 + 5` round) unfolding of `keccakP800Perm`. -/
theorem keccakP800Perm_apply (rc : Fin 12 → Fin 32 → Bool) (s : FixedBytes 100) :
    keccakP800Perm rc s =
      kStateToFixedBytes100
        (forward5 rc (middle3 rc (forward4 rc (fixedBytes100ToKState s)))) :=
  congrArg kStateToFixedBytes100 (keccakP800_def rc (fixedBytes100ToKState s))

/-! ### Concrete `KP800` primitive evaluators -/

/-- Exact four-argument `VOLE-ACT` tag on `ActTagInput`: `KP800(actTagState inp)[..45]`. -/
@[expose] def kp800ActTag4OfInput (π : Equiv.Perm (FixedBytes 100)) (inp : ActTagInput) :
    FixedBytes 45 :=
  (uovTargetOutputEquiv (π (actTagState inp))).1

/-- Exact `VOLE-IHAT` commitment on `IhatComInput`: `KP800(ihatComState inp)[..45]`. -/
@[expose] def kp800IhatComOfInput (π : Equiv.Perm (FixedBytes 100)) (inp : IhatComInput) :
    FixedBytes 45 :=
  (uovTargetOutputEquiv (π (ihatComState inp))).1

/-- Exact `VOLE-IHAT` nullifier derivation `KP800(ihatDeriveState(nfKey, ctxRed, idx))[..24]`
on a `2`-byte little-endian show index. -/
@[expose] def kp800IhatDeriveBytes (π : Equiv.Perm (FixedBytes 100))
    (nfKey ctxRed : FixedBytes 16) (showIndex : FixedBytes 2) : FixedBytes 24 :=
  (ihatDeriveOutputEquiv (π (ihatDeriveState ⟨nfKey, ctxRed, showIndex⟩))).1

/-- Exact `VOLE-IHAT` nullifier derivation on `ℕ` (encodes `showIndex` as `u16` LE;
injective for all `showIndex ≤ 65535`). -/
@[expose] def kp800IhatDerive (π : Equiv.Perm (FixedBytes 100))
    (nfKey ctxRed : FixedBytes 16) (showIndex : ℕ) : FixedBytes 24 :=
  kp800IhatDeriveBytes π nfKey ctxRed (natToFixedBytesLE 2 showIndex)

/-! ### Hash-and-sign adapter and `OV(256, 119, 45)` parameters & boundary guards -/

/-- Pre-compose any target-space `Signature.Scheme` with a deterministic hash/tag function
`H : M → Target` to obtain a hash-and-sign `Signature.Scheme` on `M`. -/
@[expose] def hashAndSignScheme {PK SK M Target Sig : Type}
    (H : M → Target) (raw : Signature.Scheme PK SK Target Sig) :
    Signature.Scheme PK SK M Sig where
  keyGen := raw.keyGen
  sign sk m := raw.sign sk (H m)
  verify pk m sig := raw.verify pk (H m) sig

/-- `hashAndSignScheme` preserves `Signature.Scheme.Correct`. -/
theorem hashAndSignScheme_correct {PK SK M Target Sig : Type}
    (H : M → Target) {raw : Signature.Scheme PK SK Target Sig} (h : raw.Correct) :
    (hashAndSignScheme H raw).Correct :=
  fun keys hkeys m σ hσ => h keys hkeys (H m) σ hσ

/-- `OV(256, 119, 45)` UOV vinegar count (`v = 74`, [VoleMole2026]). -/
abbrev uovVinegar : ℕ := 74

/-- `OV(256, 119, 45)` UOV oil / target-byte count (`o = 45`, `360`-bit target, [VoleMole2026]). -/
abbrev uovOil : ℕ := 45

/-- `OV(256, 119, 45)` UOV base field `GF(2^8)`. -/
abbrev UOVField : Type := BinaryField 8

/-- `OV(256, 119, 45)` ideal UOV public key
(`MultivariateQuadraticMap` `GF(256)^119 → GF(256)^45`). -/
abbrev UOVPubKey : Type :=
  MultivariateQuadraticMap UOVField (Fin (uovVinegar + uovOil)) (Fin uovOil)

/-- `OV(256, 119, 45)` ideal UOV secret key material ([UOV2026], Appendix A, Definition 2). -/
abbrev UOVSecKey : Type := IdealKeyMaterial UOVField uovVinegar uovOil

/-- `OV(256, 119, 45)` UOV target vector (`Fin 45 → GF(256)`). -/
abbrev UOVTarget : Type := Fin uovOil → UOVField

/-- `OV(256, 119, 45)` UOV preimage / signature vector (`119` elements in `GF(256)`). -/
abbrev UOVPreimage : Type := Fin (uovVinegar + uovOil) → UOVField

/-- `OV(256, 119, 45)` `TrapdoorPreimageSystem` parameterized by an explicit finite preimage
derivation program `derivePreimage` ([UOV2026], [VoleMole2026]). -/
@[expose] noncomputable def voleMoleUOVSystem
    (derivePreimage : UOVSecKey → UOVTarget → ProbComp (Option UOVPreimage)) :
    TrapdoorPreimageSystem UOVPubKey UOVSecKey UOVTarget UOVPreimage :=
  idealUOVSystem UOVField uovVinegar uovOil derivePreimage

/-- Exact target-space cardinality `|GF(256)^45| = 2^360`. -/
theorem card_uovTarget : Fintype.card UOVTarget = 2 ^ 360 := by
  rw [Fintype.card_fun, BinaryField.card (by decide), Fintype.card_fin, ← pow_mul]
  exact congrArg (2 ^ ·) rfl

/-- Boundary guard: for every preimage solver `derivePreimage`,
`(voleMoleUOVSystem derivePreimage).toRawScheme` does not satisfy perfect
`Signature.Scheme.Correct`, because the all-zero quadratic map `P = 0` lies in
`(idealKeyGen UOVField uovVinegar uovOil).eval.support` and has no preimage for any nonzero
target `y ≠ 0`. -/
theorem voleMoleUOV_not_rawCorrect
    (derivePreimage : UOVSecKey → UOVTarget → ProbComp (Option UOVPreimage)) :
    ¬ (voleMoleUOVSystem derivePreimage).toRawScheme.Correct := by
  intro hcorr
  let sk0 : UOVSecKey := ⟨0, LinearEquiv.refl UOVField _⟩
  have hmem : (sk0.publicMap, sk0) ∈
      (ProbComp.eval (idealKeyGen UOVField uovVinegar uovOil)).support := by
    let _ : Fintype (UOVPreimage ≃ₗ[UOVField] UOVPreimage) := FunLike.fintype _
    let _ : Nonempty (UOVPreimage ≃ₗ[UOVField] UOVPreimage) := ⟨LinearEquiv.refl UOVField _⟩
    simp only [idealKeyGen, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨0, PMF.mem_support_uniformOfFintype _, LinearEquiv.refl UOVField _,
      PMF.mem_support_uniformOfFintype _, rfl⟩
  let y0 : UOVTarget := fun _ => 1
  obtain ⟨opt, hopt⟩ := (ProbComp.eval (derivePreimage sk0 y0)).support_nonempty
  have hver := hcorr (sk0.publicMap, sk0) hmem y0 opt hopt
  cases opt with
  | none =>
    simp only [voleMoleUOVSystem, TrapdoorPreimageSystem.toRawScheme, idealUOVSystem,
      TrapdoorPreimageSystem.check, Bool.false_eq_true] at hver
  | some s =>
    simp only [voleMoleUOVSystem, TrapdoorPreimageSystem.toRawScheme, idealUOVSystem,
      TrapdoorPreimageSystem.check, decide_eq_true_eq] at hver
    have h0 := congrFun hver 0
    have hzero : sk0.publicMap s 0 = 0 := by
      calc sk0.publicMap s 0
          = (sk0.inputEquiv s) ⬝ᵥ Matrix.mulVec
              (fun i j => if i ≤ j ∧ i.val < uovVinegar then sk0.coefficients 0 i j else 0)
              (sk0.inputEquiv s) := MultivariateQuadraticMap.ofMatrices_apply _ _ _
        _ = 0 := Finset.sum_eq_zero fun i _ => by
              simp only [Matrix.mulVec, dotProduct, sk0, Pi.zero_apply, Matrix.zero_apply,
                ite_self, zero_mul, Finset.sum_const_zero, mul_zero]
    exact zero_ne_one (hzero.symm.trans h0)

/-- Boundary guard: unhashed `toRawScheme` fails EUF-CMA with probability `1` in zero signing
queries via `UOV.rawZeroForger` (directly specializing `UOV.eval_rawZeroForger`). Concrete
`VOLE-ACT` and `VOLE-IHAT` unforgeability therefore routes through hash-and-sign composition
(`hashAndSignScheme` / `detScheme`). -/
theorem voleMoleUOV_rawEufCma_eq_one
    (derivePreimage : UOVSecKey → UOVTarget → ProbComp (Option UOVPreimage)) :
    Experiment.succProbability
      ((voleMoleUOVSystem derivePreimage).toRawScheme.eufCmaExperiment
        UOV.rawZeroForger) = 1 := by
  rw [voleMoleUOVSystem, idealUOVSystem_toRawScheme, Experiment.succProbability,
    Game.succProbability, UOV.eval_rawZeroForger, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- Concrete `OV(256, 119, 45)` deterministic classical-ROM hash-and-sign EUF-CMA bound: direct
specialization of `UOV.HashAndSign.detRomWorldEufCma_succProbability_le` with
`|UOVTarget| = 2^360`. Shared by `VOLE-ACT` and `VOLE-IHAT` instantiations. -/
theorem voleMoleUOV_detRomEufCma_succProbability_le
    {M : Type} [DecidableEq M]
    (derivePreimage : UOVSecKey → UOVTarget → ProbComp (Option UOVPreimage))
    (forger : UOVPubKey → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option UOVPreimage) UOVTarget) (M × Option UOVPreimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    let sys := voleMoleUOVSystem derivePreimage
    Game.succProbability (ROMSignature.worldGame (detScheme sys) forger eufCmaAccept) ≤
      (q_H + 1 : ℝ≥0) *
        (Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform UOVTarget)
            (detInverter sys q_H forger)) +
        Experiment.advantage
          (psExperimentReal sys (detPSOneDistinguisher sys q_H forger))
          (psExperimentSim sys (detPSOneDistinguisher sys q_H forger))) +
      Experiment.advantage
        (psExperimentReal sys (detPSDistinguisher sys forger))
        (psExperimentSim sys (detPSDistinguisher sys forger)) +
      ((q_S + q_H).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ 360)⁻¹ := by
  have h := detRomWorldEufCma_succProbability_le (voleMoleUOVSystem derivePreimage) forger hforger
  simpa only [card_uovTarget, Nat.cast_pow, Nat.cast_ofNat] using h

/-! ### Shared protocol constants and proof-free issuance system -/

/-- Concrete `u64` maximum single-field credit (`2^64 - 1`). -/
abbrev u64Max : ℕ := 2 ^ 64 - 1

/-- Concrete `u16` maximum `max_shows` in `VOLE-IHAT` (`65535 = 2^16 - 1`, [VoleMole2026]). -/
abbrev ihatMaxShows : ℕ := 65535

/-- Concrete maximum Anchor-Set cardinality in `VOLE-IHAT` (`2^30`, so `Nat.clog 2 n ≤ 30` and
binary-muxed degree-2 UOV constraints stay `≤ 32`, [VoleMole2026]). -/
abbrev ihatMaxAnchors : ℕ := 2 ^ 30

/-- Exact `VOLE-ACT` / `VOLE-IHAT` degree-`32` CRT mask count: `(32 - 1) + 4 = 35`. -/
abbrev d32MaskCount : ℕ := 35

/-- Exact `128`-bit CRT multiplication-gate count (`N_MULT = 312`, `39` bytes per mask). -/
abbrev crt128NumMult : ℕ := 312

/-- Trivial proof-free issuance `PresentationSystem` (`IssueProof := Unit`, `rel := True`,
`verify := true`), used by proof-free `VOLE-ACT` issuance ([VOLEACT2026], [VoleMole2026]). -/
@[expose] def proofFreeIssueSystem (Stmt Wit : Type) : PresentationSystem Stmt Wit Unit where
  rel _ _ := True
  prove _ _ := pure ()
  verify _ _ := true
  simProve _ := pure ()

/-- `proofFreeIssueSystem` is unconditionally complete. -/
theorem proofFreeIssueSystem_complete (Stmt Wit : Type) :
    (proofFreeIssueSystem Stmt Wit).Complete :=
  fun _ _ _ _ _ => rfl

/-! ### Checked non-vacuity and boundary witnesses -/

private example :
    natToFixedBytesLE 2 0x1234 ⟨0, by decide⟩ = 0x34 ∧
    natToFixedBytesLE 2 0x1234 ⟨1, by decide⟩ = 0x12 ∧
    fixedBytesToNatLE (natToFixedBytesLE 2 0x1234) = 0x1234 ∧
    bitsToNat 16 (fixedBytesToBits (natToFixedBytesLE 2 0x1234)) = 0x1234 ∧
    natToFixedBytesLE 2 (2 ^ 16) = natToFixedBytesLE 2 0 ∧
    ihatMaxShows = 2 ^ 16 - 1 ∧ d32MaskCount = (32 - 1) + 4 := by
  decide

private example :
    let e0 : FixedBytes 100 := fun i => if i.val = 0 then 1 else 0
    let e4 : FixedBytes 100 := fun i => if i.val = 4 then 1 else 0
    let e20 : FixedBytes 100 := fun i => if i.val = 20 then 1 else 0
    fixedBytes100ToKState e0 0 0 0 = 1 ∧ fixedBytes100ToKState e0 0 0 1 = 0 ∧
    fixedBytes100ToKState e4 1 0 0 = 1 ∧ fixedBytes100ToKState e20 0 1 0 = 1 := by
  decide

private example :
    let okScheme : Signature.Scheme Unit Unit Bool Unit :=
      ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
    let badScheme : Signature.Scheme Unit Unit Bool Unit :=
      ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => false⟩
    (hashAndSignScheme (fun n : ℕ => decide (n = 0)) okScheme).Correct ∧
    ¬ (hashAndSignScheme (fun n : ℕ => decide (n = 0)) badScheme).Correct ∧
    (proofFreeIssueSystem Unit Unit).Complete := by
  intro okScheme badScheme
  refine ⟨hashAndSignScheme_correct _ fun _ _ _ _ _ => rfl, fun h => ?_,
    proofFreeIssueSystem_complete Unit Unit⟩
  have hbad := h ((), ()) (by simp only [hashAndSignScheme, badScheme, ProbComp.eval_pure,
    PMF.support_pure, Set.mem_singleton_iff]) 0 () (by simp only [hashAndSignScheme, badScheme,
    ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff])
  simp only [hashAndSignScheme, badScheme, Bool.false_eq_true] at hbad

private example : (((1000 : ℕ).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ 360)⁻¹) < 1 := by
  have h1 : 1000 * (1000 - 1) / 2 < 2 ^ 20 := by decide
  have h2 : (2 : ℕ) ^ 20 ≤ 2 ^ 360 :=
    pow_le_pow_right₀ (a := (2 : ℕ)) (by decide : 1 ≤ 2) (by decide : 20 ≤ 360)
  have hnat : (1000 : ℕ).choose 2 < 2 ^ 360 := by
    rw [Nat.choose_two_right]
    exact lt_of_lt_of_le h1 h2
  have hlt : ((1000 : ℕ).choose 2 : ℝ≥0) < (2 : ℝ≥0) ^ 360 := by
    rw [show (2 : ℝ≥0) = ((2 : ℕ) : ℝ≥0) from Nat.cast_ofNat.symm, ← Nat.cast_pow]
    exact Nat.cast_lt.mpr hnat
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ 360 :=
    pow_pos (show (0 : ℝ≥0) < 2 by exact_mod_cast (by decide : 0 < 2)) 360
  rw [← div_eq_mul_inv, div_lt_one hpos]
  exact hlt

end Cslib.Crypto.AnonymousToken.VoleMole
