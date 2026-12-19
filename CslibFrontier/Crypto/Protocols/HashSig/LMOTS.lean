/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.HashSig.Common
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log

/-!
# Leighton-Micali One-Time Signatures (LM-OTS, RFC 8554 Section 4)

This module formalizes the RFC 8554 Section 4 LM-OTS one-time signature scheme over
`List Cslib.Crypto.Byte`, together with its concrete one-time `EUF-CMA` security reduction and
fixed-parameter strict-PPT efficiency certificates:

1. **Parameters & domain separation:** `LMOTSParams` (`w ∈ {1, 2, 4, 8}`, including standard
   `LMOTS_SHA256_N32_W4` and `LMOTS_SHA256_N32_W8`), constants `lmotsDPblc`, `lmotsDMesg`,
   `lmsDLeaf`, `lmsDIntr`, and `(I, q, i, j)` chain-input injectivity (`lmotsChainInput_injective`).
2. **Algorithms, completeness, and checksum incomparability:** `lmotsChecksum`, `lmotsGenPK`,
   `lmotsSign`, `lmotsPKFromSig`, `lmotsVerify`, honest completeness (`lmotsVerify_lmotsSign`),
   and checksum incomparability (`lmots_msgWithChecksum_exists_gt`).
3. **One-time `EUF-CMA` reduction:** explicit two-stage game (`lmotsOneTimeEufCmaGame`), explicit
   chain-inversion reduction (`lmotsChainInverter`), explicit hash-collision reduction
   (`lmotsTCRFinder`), concrete bound (`lmots_oneTime_eufCma_bound`), and strict-PPT certificates
   (`isPPTOn_lmotsChainInverter`, `isPPTOn_lmotsTCRFinder`).

## References

* D. McGrew, M. Curcio, and S. Fluhrer, *Leighton-Micali Hash-Based Signatures*, IETF RFC 8554
  (April 2019), Sections 3.1 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. RFC 8554 Section 4 domain separation, parameters, and hash chains -/

/-- RFC 8554 Section 4.3 domain separation constant `D_PBLC = 0x8080`. -/
@[expose] def lmotsDPblc : List Byte := [0x80, 0x80]

/-- RFC 8554 Section 4.5 domain separation constant `D_MESG = 0x8181`. -/
@[expose] def lmotsDMesg : List Byte := [0x81, 0x81]

/-- RFC 8554 Section 5.3 domain separation constant `D_LEAF = 0x8282`. -/
@[expose] def lmsDLeaf : List Byte := [0x82, 0x82]

/-- RFC 8554 Section 5.3 domain separation constant `D_INTR = 0x8383`. -/
@[expose] def lmsDIntr : List Byte := [0x83, 0x83]

/-- RFC 8554 Section 4.1 LM-OTS parameter set (`w ∈ {1, 2, 4, 8}` bits per digit, 16-bit checksum
field). -/
structure LMOTSParams where
  /-- Hash output length `n` in bytes (`0 < n`). -/
  n : ℕ
  /-- Winternitz bit width `w ∈ {1, 2, 4, 8}` (`w ∣ 8`). -/
  w : ℕ
  /-- Positive byte length. -/
  n_pos : 0 < n
  /-- Positive bit width. -/
  w_pos : 0 < w
  /-- Bit width divides 8 so `coef` extracts whole sub-byte fields. -/
  w_dvd_eight : w ∣ 8
  /-- Checksum digits fit inside the 16-bit RFC 8554 checksum field (`v * w ≤ 16`). -/
  ls_valid : (Nat.log (2 ^ w) ((8 * n / w) * (2 ^ w - 1)) + 1) * w ≤ 16
  /-- Total chain count `p = u + v` fits in 16 bits (`u16str(i)`). -/
  p_lt : (8 * n / w) + (Nat.log (2 ^ w) ((8 * n / w) * (2 ^ w - 1)) + 1) < 2 ^ 16

namespace LMOTSParams

/-- Radix `2 ^ w` of LM-OTS digits. -/
@[expose] def base (p : LMOTSParams) : ℕ := 2 ^ p.w

/-- Number of message hash digits `u = 8 * n / w` (RFC 8554 Section 4.1). -/
@[expose] def u (p : LMOTSParams) : ℕ := 8 * p.n / p.w

/-- Number of checksum digits `v = ⌊log_{2^w}(u * (2^w - 1))⌋ + 1` (RFC 8554 Section 4.1). -/
@[expose] def v (p : LMOTSParams) : ℕ := Nat.log p.base (p.u * (p.base - 1)) + 1

/-- Total number of LM-OTS chains `p = u + v` (RFC 8554 Section 4.1). -/
abbrev chains (p : LMOTSParams) : ℕ := p.u + p.v

/-- Left shift `ls = 16 - v * w` applied to the 16-bit checksum (RFC 8554 Section 4.4). -/
@[expose] def ls (p : LMOTSParams) : ℕ := 16 - p.v * p.w

/-- `2 ≤ p.base`. -/
theorem two_le_base (p : LMOTSParams) : 2 ≤ p.base := by
  have := p.w_pos
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ p.w := Nat.pow_le_pow_right (by decide) this

/-- `p.base ≤ 256`. -/
theorem base_le_256 (p : LMOTSParams) : p.base ≤ 256 :=
  Nat.pow_le_pow_right (by decide) (Nat.le_of_dvd (by decide) p.w_dvd_eight)

/-- `p.u * p.w = 8 * p.n`. -/
theorem u_mul_w (p : LMOTSParams) : p.u * p.w = 8 * p.n :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_left p.w_dvd_eight p.n)

/-- `p.v * p.w + p.ls = 16`. -/
theorem v_mul_w_add_ls (p : LMOTSParams) : p.v * p.w + p.ls = 16 := by
  have := p.ls_valid
  unfold ls v base u
  omega

/-- `p.chains < 2 ^ 16`. -/
theorem chains_lt (p : LMOTSParams) : p.chains < 2 ^ 16 := p.p_lt

/-- `0 < p.chains`. -/
theorem chains_pos (p : LMOTSParams) : 0 < p.chains := by
  have hmul := p.u_mul_w
  have hn := p.n_pos
  have hu : 0 < p.u := by
    by_contra h
    have h0 : p.u = 0 := by omega
    rw [h0, Nat.zero_mul] at hmul
    omega
  exact Nat.add_pos_left hu _

/-- `0 < p.base - 1`. -/
theorem base_sub_one_pos (p : LMOTSParams) : 0 < p.base - 1 := by
  have := p.two_le_base
  omega

/-- Any LM-OTS chain position `x ≤ p.base - 1` fits strictly below `2 ^ 8`. -/
theorem chain_bound (p : LMOTSParams) {x : ℕ} (h : x ≤ p.base - 1) : x < 2 ^ 8 := by
  have hb := p.base_le_256
  have h2 := p.two_le_base
  omega

/-- Standard RFC 8554 Table 1 `LMOTS_SHA256_N32_W4` (`n = 32, w = 4, p = 67, ls = 4`). -/
@[expose] def sha256N32W4 : LMOTSParams :=
  ⟨32, 4, by decide, by decide, by decide, by decide, by decide⟩

/-- Standard RFC 8554 Table 1 `LMOTS_SHA256_N32_W8` (`n = 32, w = 8, p = 34, ls = 0`). -/
@[expose] def sha256N32W8 : LMOTSParams :=
  ⟨32, 8, by decide, by decide, by decide, by decide, by decide⟩

end LMOTSParams

private example :
    LMOTSParams.sha256N32W4.u = 64 ∧ LMOTSParams.sha256N32W4.v = 3 ∧
      LMOTSParams.sha256N32W4.chains = 67 ∧ LMOTSParams.sha256N32W4.ls = 4 ∧
    LMOTSParams.sha256N32W8.u = 32 ∧ LMOTSParams.sha256N32W8.v = 2 ∧
      LMOTSParams.sha256N32W8.chains = 34 ∧ LMOTSParams.sha256N32W8.ls = 0 := by
  decide

/-- Hash function interface for RFC 8554 LM-OTS and LMS (`H : List Byte → List Byte` with fixed
`n`-byte output). -/
structure LMOTSHashSpec where
  /-- Digest byte length `n`. -/
  n : ℕ
  /-- Hash function `H`. -/
  h : List Byte → List Byte
  /-- Every digest has exact length `n`. -/
  h_length : ∀ x, (h x).length = n

attribute [simp, scoped grind =] LMOTSHashSpec.h_length

/-- RFC 8554 `(I, q, i, j)` domain-separated chain hash input
`I || u32str(q) || u16str(i) || u8str(j) || tmp`. -/
@[expose] def lmotsChainInput (ident : List Byte) (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16))
    (j : Byte) (tmp : List Byte) : List Byte :=
  ident ++ u32Bytes q ++ u16Bytes i ++ [j] ++ tmp

/-- **LM-OTS `(I, q, i, j)` domain separation**: on 16-byte identifiers `I`, `lmotsChainInput`
uniquely determines `(I, q, i, j, tmp)`. -/
theorem lmotsChainInput_injective {ident₁ ident₂ tmp₁ tmp₂ : List Byte}
    (hI₁ : ident₁.length = 16) (hI₂ : ident₂.length = 16)
    {q₁ q₂ : Fin (2 ^ 32)} {i₁ i₂ : Fin (2 ^ 16)} {j₁ j₂ : Byte}
    (h : lmotsChainInput ident₁ q₁ i₁ j₁ tmp₁ = lmotsChainInput ident₂ q₂ i₂ j₂ tmp₂) :
    ident₁ = ident₂ ∧ q₁ = q₂ ∧ i₁ = i₂ ∧ j₁ = j₂ ∧ tmp₁ = tmp₂ := by
  unfold lmotsChainInput at h
  have hpre : (ident₁ ++ u32Bytes q₁ ++ u16Bytes i₁ ++ [j₁]).length =
      (ident₂ ++ u32Bytes q₂ ++ u16Bytes i₂ ++ [j₂]).length := by
    simp only [List.length_append, hI₁, hI₂, u32Bytes_length, u16Bytes_length,
      List.length_singleton]
  obtain ⟨h, htmp⟩ := List.append_inj h hpre
  obtain ⟨h, hj⟩ := List.append_inj' h (by simp)
  obtain ⟨h, hi⟩ := List.append_inj' h (by simp)
  obtain ⟨hI, hq⟩ := List.append_inj' h (by simp)
  exact ⟨hI, u32Bytes_injective hq, u16Bytes_injective hi, (List.cons.inj hj).1, htmp⟩

/-- Single RFC 8554 LM-OTS chain step at `(I, q, i, j)`. -/
@[expose] def lmotsChainStep (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) (j : Byte) (x : List Byte) : List Byte :=
  spec.h (lmotsChainInput ident q i j x)

/-- RFC 8554 LM-OTS hash chain iterating `lmotsChainStep` from `start` for `steps` steps. -/
@[expose] def lmotsChain (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) (x : List Byte) (start steps : ℕ) (h : start + steps < 2 ^ 8) :
    List Byte :=
  match steps with
  | 0 => x
  | s + 1 =>
      lmotsChainStep spec ident q i ⟨start + s, by omega⟩
        (lmotsChain spec ident q i x start s (by omega))

/-- Zero LM-OTS chain steps is the identity. -/
@[simp, scoped grind =] theorem lmotsChain_zero (spec : LMOTSHashSpec) (ident : List Byte)
    (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16)) (x : List Byte) (start : ℕ) (h : start + 0 < 2 ^ 8) :
    lmotsChain spec ident q i x start 0 h = x := rfl

/-- Unfolding the last step of `lmotsChain`. -/
theorem lmotsChain_succ (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) (x : List Byte) (start s : ℕ) (h : start + (s + 1) < 2 ^ 8) :
    lmotsChain spec ident q i x start (s + 1) h =
      lmotsChainStep spec ident q i ⟨start + s, by omega⟩
        (lmotsChain spec ident q i x start s (by omega)) := rfl

/-- Adjacent LM-OTS chain segments compose identically. -/
theorem lmotsChain_add (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) (x : List Byte) (start s t : ℕ) (h : start + (s + t) < 2 ^ 8) :
    lmotsChain spec ident q i (lmotsChain spec ident q i x start s (by omega))
      (start + s) t (by omega) = lmotsChain spec ident q i x start (s + t) h := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lmotsChain_succ, ih (by omega)]
    refine Eq.trans ?_ (lmotsChain_succ spec ident q i x start (s + t) h).symm
    simp only [Nat.add_assoc]

/-- `lmotsChain` outputs `spec.n` bytes whenever `x` has length `spec.n`. -/
theorem lmotsChain_length (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) {x : List Byte} (hx : x.length = spec.n) (start steps : ℕ)
    (h : start + steps < 2 ^ 8) :
    (lmotsChain spec ident q i x start steps h).length = spec.n := by
  cases steps with
  | zero => exact hx
  | succ s => exact spec.h_length _

/-! ### 2. Checksum, incomparability, keygen, signing, verification, and completeness -/

/-- Extract the `u` message-hash digits `coef(Q, i, w)` from an `n`-byte digest `Q` (RFC 8554
Section 3.1.3). -/
@[expose] def lmotsDigestDigits (params : LMOTSParams) (Q : List Byte) (hQ : Q.length = params.n) :
    Fin params.u → Fin params.base :=
  SLHDSA.base2b Q params.w params.u (by
    unfold SLHDSA.Base2bInput
    rw [params.u_mul_w, hQ, ceilDiv_le_iff_le_mul (by decide : 0 < 8), Nat.mul_comm])

/-- RFC 8554 Section 4.4 raw LM-OTS complement checksum
`∑_{i=0}^{u-1} (2^w - 1 - coef(Q, i, w))`. -/
@[expose] def lmotsRawChecksum (params : LMOTSParams) (d : Fin params.u → Fin params.base) : ℕ :=
  ∑ i : Fin params.u, (params.base - 1 - (d i).val)

/-- The raw LM-OTS checksum fits strictly inside `params.base ^ params.v`. -/
theorem lmotsRawChecksum_lt (params : LMOTSParams) (d : Fin params.u → Fin params.base) :
    lmotsRawChecksum params d < params.base ^ params.v := by
  have hle : lmotsRawChecksum params d ≤ params.u * (params.base - 1) := by
    calc lmotsRawChecksum params d
        ≤ ∑ _i : Fin params.u, (params.base - 1) := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = params.u * (params.base - 1) := by simp
  exact hle.trans_lt (Nat.lt_pow_succ_log_self (by have := params.two_le_base; omega) _)

/-- RFC 8554 Section 4.4 shifted 16-bit LM-OTS checksum `rawChecksum * 2 ^ ls`. -/
@[expose] def lmotsChecksum (params : LMOTSParams) (Q : List Byte) (hQ : Q.length = params.n) : ℕ :=
  lmotsRawChecksum params (lmotsDigestDigits params Q hQ) * 2 ^ params.ls

/-- The shifted LM-OTS checksum fits strictly inside 16 bits (`< 2 ^ 16`). -/
theorem lmotsChecksum_lt (params : LMOTSParams) (Q : List Byte) (hQ : Q.length = params.n) :
    lmotsChecksum params Q hQ < 2 ^ 16 := by
  unfold lmotsChecksum
  have hraw : lmotsRawChecksum params (lmotsDigestDigits params Q hQ) < 2 ^ (params.v * params.w) :=
    by rw [Nat.mul_comm, Nat.pow_mul]; exact lmotsRawChecksum_lt params _
  have hbits := params.v_mul_w_add_ls
  rw [← hbits, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right hraw (Nat.two_pow_pos params.ls)

/-- 2-byte big-endian encoding of the RFC 8554 LM-OTS checksum (`u16str(Cksm(Q))`). -/
@[expose] def lmotsChecksumBytes (params : LMOTSParams) (Q : List Byte)
    (hQ : Q.length = params.n) : List Byte :=
  u16Bytes ⟨lmotsChecksum params Q hQ, lmotsChecksum_lt params Q hQ⟩

/-- Checksum digits extracted from `lmotsChecksumBytes` via `base2b`. -/
@[expose] def lmotsChecksumDigits (params : LMOTSParams) (Q : List Byte)
    (hQ : Q.length = params.n) : Fin params.v → Fin params.base :=
  SLHDSA.base2b (lmotsChecksumBytes params Q hQ) params.w params.v (by
    unfold SLHDSA.Base2bInput lmotsChecksumBytes u16Bytes
    rw [FixedBytes.length_toList, ceilDiv_le_iff_le_mul (by decide : 0 < 8)]
    have := params.ls_valid
    unfold LMOTSParams.v LMOTSParams.base LMOTSParams.u
    omega)

/-- The weighted base-`2^w` sum of `lmotsChecksumDigits` recovers `lmotsRawChecksum`. -/
theorem sum_lmotsChecksumDigits (params : LMOTSParams) (Q : List Byte) (hQ : Q.length = params.n) :
    ∑ j : Fin params.v, (lmotsChecksumDigits params Q hQ j).val *
        params.base ^ (params.v - 1 - j.val) =
      lmotsRawChecksum params (lmotsDigestDigits params Q hQ) := by
  have hc : lmotsRawChecksum params (lmotsDigestDigits params Q hQ) < 2 ^ (params.v * params.w) :=
    by rw [Nat.mul_comm, Nat.pow_mul]; exact lmotsRawChecksum_lt params _
  exact sum_base2b_natToFixedBytesBE (numBytes := 2) hc params.v_mul_w_add_ls _

/-- Full `p = u + v` LM-OTS digit vector for an `n`-byte digest `Q` (RFC 8554 Algorithm 3/4b). -/
@[expose] def lmotsMsgWithChecksum (params : LMOTSParams) (Q : List Byte)
    (hQ : Q.length = params.n) : Fin params.chains → Fin params.base :=
  Fin.append (lmotsDigestDigits params Q hQ) (lmotsChecksumDigits params Q hQ)

private theorem lmotsMsgWithChecksum_congr (params : LMOTSParams) {Q₁ Q₂ : List Byte}
    (h₁ : Q₁.length = params.n) (h₂ : Q₂.length = params.n) (heq : Q₁ = Q₂) :
    lmotsMsgWithChecksum params Q₁ h₁ = lmotsMsgWithChecksum params Q₂ h₂ := by
  subst heq; rfl

private theorem lmotsMsgWithChecksum_ofListExact (params : LMOTSParams)
    (Q : List Byte) (h₁ : Q.length = params.n)
    (h₃ : (FixedBytes.ofListExact Q h₁).toList.length = params.n) :
    lmotsMsgWithChecksum params (FixedBytes.ofListExact Q h₁).toList h₃ =
      lmotsMsgWithChecksum params Q h₁ :=
  lmotsMsgWithChecksum_congr params h₃ h₁ (FixedBytes.toList_ofListExact Q h₁)

/-- **LM-OTS checksum incomparability**: for any two distinct `n`-byte digests `Q₁ ≠ Q₂`, there
exists a chain index `i : Fin params.chains` where `lmotsMsgWithChecksum` on `Q₁` strictly exceeds
`lmotsMsgWithChecksum` on `Q₂`. -/
theorem lmots_msgWithChecksum_exists_gt (params : LMOTSParams)
    {Q₁ Q₂ : List Byte} (h₁ : Q₁.length = params.n) (h₂ : Q₂.length = params.n) (hne : Q₁ ≠ Q₂) :
    ∃ i : Fin params.chains,
      (lmotsMsgWithChecksum params Q₁ h₁ i).val > (lmotsMsgWithChecksum params Q₂ h₂ i).val := by
  refine checksum_vectors_exists_gt ?_
    (sum_lmotsChecksumDigits params Q₁ h₁) (sum_lmotsChecksumDigits params Q₂ h₂)
  intro h
  exact hne (base2b_injective_of_mul_eq (h₁.trans h₂.symm)
    (by rw [params.u_mul_w, h₁]) _ _ h)

/-- RFC 8554 Algorithm 3 randomized message hash
`Q = H(I || u32str(q) || D_MESG || C || msg)`. -/
@[expose] def lmotsMessageHash (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (C msg : List Byte) : List Byte :=
  spec.h (ident ++ u32Bytes q ++ lmotsDMesg ++ C ++ msg)

/-- `lmotsMessageHash` always produces `spec.n` bytes. -/
@[simp, scoped grind =] theorem lmotsMessageHash_length (spec : LMOTSHashSpec) (ident : List Byte)
    (q : Fin (2 ^ 32)) (C msg : List Byte) :
    (lmotsMessageHash spec ident q C msg).length = spec.n :=
  spec.h_length _

/-- RFC 8554 Algorithm 1 public-key compression hash
`K = H(I || u32str(q) || D_PBLC || y[0] || ... || y[p-1])`. -/
@[expose] def lmotsPublicKeyHash (spec : LMOTSHashSpec) (params : LMOTSParams)
    (ident : List Byte) (q : Fin (2 ^ 32)) (ys : Fin params.chains → List Byte) : List Byte :=
  spec.h (ident ++ u32Bytes q ++ lmotsDPblc ++ (List.ofFn ys).flatten)

/-- RFC 8554 Section 4.5 LM-OTS signature: the `n`-byte randomizer `C` and `p` chain values `y`. -/
@[ext]
structure LMOTSSignature (params : LMOTSParams) where
  /-- Per-signature `n`-byte randomizer `C`. -/
  c : List Byte
  /-- The `p` chain values `y[0], ..., y[p - 1]`. -/
  y : Fin params.chains → List Byte
  deriving DecidableEq

/-- Compute the `p` chain end values `y[i] = chain(x[i], 0, 2^w - 1)` for RFC 8554 Algorithm 1. -/
@[expose] def lmotsChainEnds (spec : LMOTSHashSpec) (params : LMOTSParams) (ident : List Byte)
    (q : Fin (2 ^ 32)) (sk : Fin params.chains → List Byte) : Fin params.chains → List Byte :=
  fun i =>
    lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i) 0 (params.base - 1)
      (params.chain_bound (by omega))

/-- RFC 8554 Algorithm 1 (`LM-OTS` public key `K`). -/
@[expose] def lmotsGenPK (spec : LMOTSHashSpec) (params : LMOTSParams) (ident : List Byte)
    (q : Fin (2 ^ 32)) (sk : Fin params.chains → List Byte) : List Byte :=
  lmotsPublicKeyHash spec params ident q (lmotsChainEnds spec params ident q sk)

/-- RFC 8554 Algorithm 3 (`LM-OTS` signing given randomizer `C`). -/
@[expose] def lmotsSign (spec : LMOTSHashSpec) (params : LMOTSParams) (hspec : spec.n = params.n)
    (ident : List Byte) (q : Fin (2 ^ 32)) (sk : Fin params.chains → List Byte)
    (C msg : List Byte) : LMOTSSignature params :=
  let Q := lmotsMessageHash spec ident q C msg
  let hQ : Q.length = params.n := (spec.h_length _).trans hspec
  ⟨C, fun i =>
    let a := (lmotsMsgWithChecksum params Q hQ i).val
    lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i) 0 a
      (params.chain_bound (by have := (lmotsMsgWithChecksum params Q hQ i).isLt; omega))⟩

/-- Reconstruct the `p` chain end values from an LM-OTS signature (RFC 8554 Algorithm 4b). -/
@[expose] def lmotsReconstructEnds (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sig : LMOTSSignature params) (msg : List Byte) : Fin params.chains → List Byte :=
  let Q := lmotsMessageHash spec ident q sig.c msg
  let hQ : Q.length = params.n := (spec.h_length _).trans hspec
  fun i =>
    let a := (lmotsMsgWithChecksum params Q hQ i).val
    lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sig.y i) a (params.base - 1 - a)
      (params.chain_bound (by have := (lmotsMsgWithChecksum params Q hQ i).isLt; omega))

/-- RFC 8554 Algorithm 4b: reconstruct the LM-OTS public-key candidate `Kc` from `(sig, msg)`. -/
@[expose] def lmotsPKFromSig (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sig : LMOTSSignature params) (msg : List Byte) : List Byte :=
  lmotsPublicKeyHash spec params ident q
    (lmotsReconstructEnds spec params hspec ident q sig msg)

/-- RFC 8554 Algorithm 4a: verify an LM-OTS signature against public key `K`. -/
@[expose] def lmotsVerify (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (pk msg : List Byte) (sig : LMOTSSignature params) : Bool :=
  decide (sig.c.length = params.n ∧ (∀ i : Fin params.chains, (sig.y i).length = params.n) ∧
    lmotsPKFromSig spec params hspec ident q sig msg = pk)

private theorem lmotsReconstructEnds_lmotsSign (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sk : Fin params.chains → List Byte) (C msg : List Byte) :
    lmotsReconstructEnds spec params hspec ident q
      (lmotsSign spec params hspec ident q sk C msg) msg =
      lmotsChainEnds spec params ident q sk := by
  funext i
  simp only [lmotsReconstructEnds, lmotsSign, lmotsChainEnds]
  set Q := lmotsMessageHash spec ident q C msg
  have hQ : Q.length = params.n := (spec.h_length _).trans hspec
  have ha : (lmotsMsgWithChecksum params Q hQ i).val ≤ params.base - 1 := by
    have := (lmotsMsgWithChecksum params Q hQ i).isLt; omega
  have hsum : (lmotsMsgWithChecksum params Q hQ i).val +
      (params.base - 1 - (lmotsMsgWithChecksum params Q hQ i).val) = params.base - 1 := by omega
  have hadd := lmotsChain_add spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i) 0
    (lmotsMsgWithChecksum params Q hQ i).val
    (params.base - 1 - (lmotsMsgWithChecksum params Q hQ i).val)
    (params.chain_bound (by omega))
  simpa only [Nat.zero_add, hsum] using hadd

/-- **LM-OTS completeness**: every honest signature produced by `lmotsSign` verifies under
`lmotsVerify`. -/
theorem lmotsVerify_lmotsSign (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    {sk : Fin params.chains → List Byte} (hsk : ∀ i, (sk i).length = params.n)
    {C : List Byte} (hC : C.length = params.n) (msg : List Byte) :
    lmotsVerify spec params hspec ident q (lmotsGenPK spec params ident q sk) msg
      (lmotsSign spec params hspec ident q sk C msg) = true := by
  simp only [lmotsVerify, lmotsPKFromSig, lmotsGenPK,
    lmotsReconstructEnds_lmotsSign, decide_eq_true_eq]
  refine ⟨hC, fun i => ?_, trivial⟩
  simp only [lmotsSign]
  exact (lmotsChain_length spec ident q _ (by rw [hspec]; exact hsk i) 0 _ _).trans hspec

/-! ### 3. One-time EUF-CMA reduction for LM-OTS (explicit reductions + PPT witnesses) -/

/-- Typed `FixedBytes`-level LM-OTS signature (`C` and `p` chain elements of length `params.n`). -/
@[ext]
structure LMOTSFixedSig (params : LMOTSParams) where
  /-- Per-signature `n`-byte randomizer `C`. -/
  c : FixedBytes params.n
  /-- The `p` chain values `y[0], ..., y[p - 1]`. -/
  y : Fin params.chains → FixedBytes params.n
  deriving DecidableEq

/-- Framed encoding of `LMOTSFixedSig`. -/
enc_structure encLMOTSFixedSig (params : LMOTSParams) : LMOTSFixedSig params where
  c : (encFixedBytes params.n), y : (encFixedBytesVec params.chains params.n)

/-- `LMOTSFixedSig params` is finite for every fixed parameter set `params`. -/
theorem finite_lmotsFixedSig (params : LMOTSParams) : Finite (LMOTSFixedSig params) :=
  Finite.of_injective (fun s : LMOTSFixedSig params => (s.c, s.y))
    fun a b h => by cases a; cases b; simp_all

/-- Convert an `LMOTSFixedSig` to a byte-list `LMOTSSignature`. -/
@[expose] def LMOTSFixedSig.toByteSig {params : LMOTSParams} (s : LMOTSFixedSig params) :
    LMOTSSignature params :=
  ⟨s.c.toList, toByteListVec s.y⟩

/-- Typed `FixedBytes`-level LM-OTS chaining wrapper. -/
@[expose] def lmotsChainFixed (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16))
    (x : FixedBytes params.n) (start steps : ℕ) (h : start + steps < 2 ^ 8) :
    FixedBytes params.n :=
  FixedBytes.ofListExact (lmotsChain spec ident q i x.toList start steps h)
    ((lmotsChain_length spec ident q i
      (by rw [FixedBytes.length_toList, hspec]) start steps h).trans hspec)

private theorem lmotsChainFixed_congr_args (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16))
    (x : FixedBytes params.n) {s₁ s₂ t₁ t₂ : ℕ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (h₁ : s₁ + t₁ < 2 ^ 8) (h₂ : s₂ + t₂ < 2 ^ 8) :
    lmotsChainFixed spec params hspec ident q i x s₁ t₁ h₁ =
      lmotsChainFixed spec params hspec ident q i x s₂ t₂ h₂ := by
  subst hs; subst ht; rfl

/-- `toList` of `lmotsChainFixed` equals `lmotsChain`. -/
@[simp] theorem toList_lmotsChainFixed (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16))
    (x : FixedBytes params.n) (start steps : ℕ) (h : start + steps < 2 ^ 8) :
    (lmotsChainFixed spec params hspec ident q i x start steps h).toList =
      lmotsChain spec ident q i x.toList start steps h :=
  FixedBytes.toList_ofListExact _ _

/-- Typed `FixedBytes`-level LM-OTS public key `K`. -/
@[expose] def lmotsGenPKFixed (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sk : Fin params.chains → FixedBytes params.n) : FixedBytes params.n :=
  FixedBytes.ofListExact (lmotsGenPK spec params ident q (toByteListVec sk))
    ((spec.h_length _).trans hspec)

/-- Typed `FixedBytes`-level LM-OTS signing given `C` and arbitrary `msg : List Byte`. -/
@[expose] def lmotsSignFixed (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sk : Fin params.chains → FixedBytes params.n) (C : FixedBytes params.n) (msg : List Byte) :
    LMOTSFixedSig params :=
  let Q := lmotsMessageHash spec ident q C.toList msg
  let hQ : Q.length = params.n := (spec.h_length _).trans hspec
  ⟨C, fun i =>
    let a := (lmotsMsgWithChecksum params Q hQ i).val
    lmotsChainFixed spec params hspec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i) 0 a
      (params.chain_bound (by have := (lmotsMsgWithChecksum params Q hQ i).isLt; omega))⟩

/-- Two-stage one-time chosen-message forger against LM-OTS on arbitrary `List Byte` messages. -/
structure LMOTSOneTimeForger (params : LMOTSParams) (State : Type) where
  /-- Stage 1: given public key `K`, choose a message `m₁` to be signed and save `state`. -/
  chooseMsg : FixedBytes params.n → ProbComp (List Byte × State)
  /-- Stage 2: given `(K, state, σ₁)`, output a forgery `(m*, σ*)`. -/
  forge : FixedBytes params.n → State → LMOTSFixedSig params →
    ProbComp (List Byte × LMOTSFixedSig params)

/-- Uniform strict-PPT admissibility for both stages of an `LMOTSOneTimeForger`. -/
structure LMOTSOneTimeForger.IsPPT {params : LMOTSParams} {State : Type}
    (encState : State ↪ List Bool) (A : LMOTSOneTimeForger params State) : Prop where
  /-- Stage 1 is strict PPT on `K`. -/
  chooseMsg : IsPPTOn (encFixedBytes params.n) (encProd encByteString encState) A.chooseMsg
  /-- Stage 2 is strict PPT on `(K, state, σ₁)`. -/
  forge : IsPPTOn
    (encProd (encFixedBytes params.n) (encProd encState (encLMOTSFixedSig params)))
    (encProd encByteString (encLMOTSFixedSig params))
    (fun p => A.forge p.1 p.2.1 p.2.2)

/-- One-time EUF-CMA experiment for LM-OTS at `(I, q)`. -/
@[expose] noncomputable def lmotsOneTimeEufCmaGame (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    (A : LMOTSOneTimeForger params State) : Game :=
  ProbComp.eval do
    let sk ← sampleFixedBytesVec params.chains params.n
    let C₁ ← sampleFixedBytes params.n
    let pk := lmotsGenPKFixed spec params hspec ident q sk
    let (m₁, st) ← A.chooseMsg pk
    let σ₁ := lmotsSignFixed spec params hspec ident q sk C₁ m₁
    let (mStar, σStar) ← A.forge pk st σ₁
    return decide (mStar ≠ m₁) &&
      lmotsVerify spec params hspec ident q pk.toList mStar σStar.toByteSig

/-- Challenge input for the LM-OTS chain-step inversion game: `(chainIdx, stepIdx, target)`. -/
structure LMOTSInversionChallenge (params : LMOTSParams) where
  /-- Target chain index `i`. -/
  chainIdx : Fin params.chains
  /-- Target step index `k` (`target` sits at height `k + 1`). -/
  stepIdx : Fin (params.base - 1)
  /-- Target node `lmotsChain(sk₀, 0, k + 1)`. -/
  target : FixedBytes params.n
  deriving DecidableEq

/-- Framed encoding of `LMOTSInversionChallenge`. -/
enc_structure encLMOTSInversionChallenge (params : LMOTSParams) :
    LMOTSInversionChallenge params where
  chainIdx : (encFinEnum (Fin params.chains)),
  stepIdx : (encFinEnum (Fin (params.base - 1))),
  target : (encFixedBytes params.n)

private theorem finite_lmotsInversionChallenge (params : LMOTSParams) :
    Finite (LMOTSInversionChallenge params) :=
  Finite.of_injective
    (fun ch : LMOTSInversionChallenge params => (ch.chainIdx, ch.stepIdx, ch.target))
    fun a b h => by cases a; cases b; simp_all

/-- LM-OTS single-step chain inversion game at `(I, q)`. -/
@[expose] noncomputable def lmotsChainInversionGame (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (B : LMOTSInversionChallenge params → ProbComp (FixedBytes params.n)) : Game :=
  letI : Nonempty (Fin params.chains) := ⟨⟨0, params.chains_pos⟩⟩
  letI : Nonempty (Fin (params.base - 1)) := ⟨⟨0, params.base_sub_one_pos⟩⟩
  ProbComp.eval do
    let i ← ProbComp.uniform (Fin params.chains)
    let k ← ProbComp.uniform (Fin (params.base - 1))
    let sk₀ ← sampleFixedBytes params.n
    let target := lmotsChainFixed spec params hspec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
      sk₀ 0 (k.val + 1) (params.chain_bound (by omega))
    let u ← B ⟨i, k, target⟩
    return decide (lmotsChainStep spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
      ⟨k.val, params.chain_bound (by omega)⟩ u.toList = target.toList)

/-- Candidate hash collision pair `(first, second)` for `LMOTSHashSpec.h`. -/
structure LMOTSHashCollision where
  /-- First hash input `x₁`. -/
  first : List Byte
  /-- Second hash input `x₂`. -/
  second : List Byte
  deriving DecidableEq

/-- Framed encoding of `LMOTSHashCollision`. -/
enc_structure encLMOTSHashCollision : LMOTSHashCollision where
  first : encByteString, second : encByteString

/-- Multi-target hash collision game for LM-OTS given `(sk, C₁)`: find `x₁ ≠ x₂` with
`spec.h x₁ = spec.h x₂`. -/
@[expose] noncomputable def lmotsTCRGame (spec : LMOTSHashSpec) (params : LMOTSParams)
    (B : (Fin params.chains → FixedBytes params.n) × FixedBytes params.n →
      ProbComp LMOTSHashCollision) : Game :=
  ProbComp.eval do
    let sk ← sampleFixedBytesVec params.chains params.n
    let C₁ ← sampleFixedBytes params.n
    let col ← B (sk, C₁)
    return decide (col.first ≠ col.second ∧ spec.h col.first = spec.h col.second)

/-- Find the first step `t ∈ [start, start + steps)` where two LM-OTS chain values differ yet hash
to the same next node. -/
@[expose] def findLMOTSChainCollision (spec : LMOTSHashSpec) (ident : List Byte)
    (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16)) (x y : List Byte) (start steps : ℕ)
    (h : start + steps < 2 ^ 8) : Option (ℕ × List Byte × List Byte) :=
  match steps with
  | 0 => none
  | s + 1 =>
      let j : Byte := ⟨start, by omega⟩
      let xNext := lmotsChainStep spec ident q i j x
      let yNext := lmotsChainStep spec ident q i j y
      if y ≠ x ∧ yNext = xNext then
        some (start, x, y)
      else
        findLMOTSChainCollision spec ident q i xNext yNext (start + 1) s (by omega)

private theorem lmotsChain_shift_one (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) (x : List Byte) (start s : ℕ) (h : start + (s + 1) < 2 ^ 8) :
    lmotsChain spec ident q i (lmotsChainStep spec ident q i ⟨start, by omega⟩ x) (start + 1) s
        (by omega) =
      lmotsChain spec ident q i x start (s + 1) h := by
  have h1 := lmotsChain_add spec ident q i x start 1 s (by omega)
  simpa only [lmotsChain_succ, lmotsChain_zero, Nat.add_zero, Nat.add_comm 1 s] using h1

private theorem findLMOTSChainCollision_spec (spec : LMOTSHashSpec) (ident : List Byte)
    (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16)) (x y : List Byte) (start steps : ℕ)
    (h : start + steps < 2 ^ 8) (hne : y ≠ x)
    (heq : lmotsChain spec ident q i y start steps h = lmotsChain spec ident q i x start steps h) :
    ∃ t xt yt, ∃ _ : start ≤ t, ∃ _ : t < start + steps,
      findLMOTSChainCollision spec ident q i x y start steps h = some (t, xt, yt) ∧
      yt ≠ xt ∧
      lmotsChainStep spec ident q i ⟨t, by omega⟩ yt =
        lmotsChainStep spec ident q i ⟨t, by omega⟩ xt := by
  induction steps generalizing start x y with
  | zero => exact absurd heq hne
  | succ s ih =>
    simp only [findLMOTSChainCollision]
    by_cases hnow : y ≠ x ∧
        lmotsChainStep spec ident q i ⟨start, by omega⟩ y =
          lmotsChainStep spec ident q i ⟨start, by omega⟩ x
    · exact ⟨start, x, y, le_refl _, by omega, by simp [hnow], hnow.1, hnow.2⟩
    · have hneNext : lmotsChainStep spec ident q i ⟨start, by omega⟩ y ≠
          lmotsChainStep spec ident q i ⟨start, by omega⟩ x := fun hsame => hnow ⟨hne, hsame⟩
      have heqNext :
          lmotsChain spec ident q i (lmotsChainStep spec ident q i ⟨start, by omega⟩ y)
            (start + 1) s (by omega) =
          lmotsChain spec ident q i (lmotsChainStep spec ident q i ⟨start, by omega⟩ x)
            (start + 1) s (by omega) := by
        rw [lmotsChain_shift_one spec ident q i y start s h,
          lmotsChain_shift_one spec ident q i x start s h]
        exact heq
      obtain ⟨t, xt, yt, hlo, hhi, hfc, hdiff, hstep⟩ :=
        ih _ _ (start + 1) (by omega) hneNext heqNext
      exact ⟨t, xt, yt, by omega, by omega, by simp [hnow, hfc], hdiff, hstep⟩

/-- Canonical (first) LM-OTS chain index `i` where `dStar i < d₁ i`. -/
@[expose] def firstLMOTSBackwardsIndex (params : LMOTSParams)
    (d₁ dStar : Fin params.chains → Fin params.base) : Option (Fin params.chains) :=
  (List.finRange params.chains).find? fun i => decide ((dStar i).val < (d₁ i).val)

private theorem firstLMOTSBackwardsIndex_isSome (params : LMOTSParams) {Q₁ QStar : List Byte}
    (h₁ : Q₁.length = params.n) (hStar : QStar.length = params.n) (hne : QStar ≠ Q₁) :
    ∃ i : Fin params.chains,
      firstLMOTSBackwardsIndex params (lmotsMsgWithChecksum params Q₁ h₁)
        (lmotsMsgWithChecksum params QStar hStar) = some i ∧
      (lmotsMsgWithChecksum params QStar hStar i).val <
        (lmotsMsgWithChecksum params Q₁ h₁ i).val := by
  obtain ⟨i₀, hi₀⟩ := lmots_msgWithChecksum_exists_gt params h₁ hStar hne.symm
  cases hf : firstLMOTSBackwardsIndex params (lmotsMsgWithChecksum params Q₁ h₁)
      (lmotsMsgWithChecksum params QStar hStar) with
  | none =>
    have hnone := List.find?_eq_none.mp hf i₀ (List.mem_finRange i₀)
    simp only [decide_eq_true_eq] at hnone
    exact absurd hi₀ hnone
  | some i =>
    have hi := List.find?_some hf
    simp only [decide_eq_true_eq] at hi
    exact ⟨i, rfl, hi⟩

/-- Explicit LM-OTS chain-step inversion reduction `B_inv(A)`. -/
@[expose] noncomputable def lmotsChainInverter (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    (A : LMOTSOneTimeForger params State) :
    LMOTSInversionChallenge params → ProbComp (FixedBytes params.n) := fun ch => do
  let otherSK ← sampleFixedBytesVec params.chains params.n
  let C₁ ← sampleFixedBytes params.n
  let ends : Fin params.chains → List Byte :=
    Function.update (lmotsChainEnds spec params ident q (toByteListVec otherSK)) ch.chainIdx
      (lmotsChain spec ident q ⟨ch.chainIdx.val, lt_trans ch.chainIdx.isLt params.p_lt⟩
        ch.target.toList (ch.stepIdx.val + 1) (params.base - 1 - (ch.stepIdx.val + 1))
        (params.chain_bound (by omega)))
  let pk : FixedBytes params.n :=
    FixedBytes.ofListExact (lmotsPublicKeyHash spec params ident q ends)
      ((spec.h_length _).trans hspec)
  let (m₁, st) ← A.chooseMsg pk
  let Q₁ := lmotsMessageHash spec ident q C₁.toList m₁
  let hQ₁ : Q₁.length = params.n := (spec.h_length _).trans hspec
  let d₁ := lmotsMsgWithChecksum params Q₁ hQ₁
  if (d₁ ch.chainIdx).val = ch.stepIdx.val + 1 then
    let σ₁ : LMOTSFixedSig params :=
      ⟨C₁, Function.update (lmotsSignFixed spec params hspec ident q otherSK C₁ m₁).y
        ch.chainIdx ch.target⟩
    let (mStar, σStar) ← A.forge pk st σ₁
    let QStar := lmotsMessageHash spec ident q σStar.c.toList mStar
    let hQStar : QStar.length = params.n := (spec.h_length _).trans hspec
    let dStar := (lmotsMsgWithChecksum params QStar hQStar ch.chainIdx).val
    if hlt : dStar ≤ ch.stepIdx.val then
      return lmotsChainFixed spec params hspec ident q
        ⟨ch.chainIdx.val, lt_trans ch.chainIdx.isLt params.p_lt⟩
        (σStar.y ch.chainIdx) dStar (ch.stepIdx.val - dStar) (params.chain_bound (by omega))
    else return zeroFixedBytes params.n
  else return zeroFixedBytes params.n

/-- Deterministic LM-OTS hash collision extractor from `(sk, C₁, m₁, m*, σ*)`: handles
message-hash collision, `D_PBLC` public-key compression collision, and chain-step divergence. -/
@[expose] def lmotsExtractTCR (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sk : Fin params.chains → FixedBytes params.n) (C₁ : FixedBytes params.n)
    (m₁ mStar : List Byte) (σStar : LMOTSFixedSig params) : LMOTSHashCollision :=
  let Q₁ := lmotsMessageHash spec ident q C₁.toList m₁
  let QStar := lmotsMessageHash spec ident q σStar.c.toList mStar
  if QStar = Q₁ then
    ⟨ident ++ u32Bytes q ++ lmotsDMesg ++ σStar.c.toList ++ mStar,
     ident ++ u32Bytes q ++ lmotsDMesg ++ C₁.toList ++ m₁⟩
  else
    let endsHonest := lmotsChainEnds spec params ident q (toByteListVec sk)
    let endsForged := lmotsReconstructEnds spec params hspec ident q σStar.toByteSig mStar
    if endsForged ≠ endsHonest then
      ⟨ident ++ u32Bytes q ++ lmotsDPblc ++ (List.ofFn endsForged).flatten,
       ident ++ u32Bytes q ++ lmotsDPblc ++ (List.ofFn endsHonest).flatten⟩
    else
      let hQ₁ : Q₁.length = params.n := (spec.h_length _).trans hspec
      let hQStar : QStar.length = params.n := (spec.h_length _).trans hspec
      let d₁ := lmotsMsgWithChecksum params Q₁ hQ₁
      let dStar := lmotsMsgWithChecksum params QStar hQStar
      match firstLMOTSBackwardsIndex params d₁ dStar with
      | none => ⟨[], []⟩
      | some i =>
        let i16 : Fin (2 ^ 16) := ⟨i.val, lt_trans i.isLt params.p_lt⟩
        let xAt := (lmotsSignFixed spec params hspec ident q sk C₁ m₁).y i |>.toList
        let yAt := lmotsChain spec ident q i16 (σStar.y i).toList (dStar i).val
          ((d₁ i).val - (dStar i).val)
          (params.chain_bound (by have := (d₁ i).isLt; have := (dStar i).isLt; omega))
        match findLMOTSChainCollision spec ident q i16 xAt yAt (d₁ i).val
            (params.base - 1 - (d₁ i).val)
            (params.chain_bound (by have := (d₁ i).isLt; omega)) with
        | some (t, xt, yt) =>
            if ht : t < 2 ^ 8 then
              ⟨lmotsChainInput ident q i16 ⟨t, ht⟩ yt, lmotsChainInput ident q i16 ⟨t, ht⟩ xt⟩
            else ⟨[], []⟩
        | none => ⟨[], []⟩

/-- Explicit LM-OTS hash collision reduction `B_tcr(A)`. -/
@[expose] def lmotsTCRFinder (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    (A : LMOTSOneTimeForger params State) :
    (Fin params.chains → FixedBytes params.n) × FixedBytes params.n →
      ProbComp LMOTSHashCollision := fun ⟨sk, C₁⟩ => do
  let pk := lmotsGenPKFixed spec params hspec ident q sk
  let (m₁, st) ← A.chooseMsg pk
  let σ₁ := lmotsSignFixed spec params hspec ident q sk C₁ m₁
  let (mStar, σStar) ← A.forge pk st σ₁
  return lmotsExtractTCR spec params hspec ident q sk C₁ m₁ mStar σStar

/-- Deterministic extraction succeeds whenever an LM-OTS forgery triggers message-hash collision,
public-key compression collision, or chain-step divergence. -/
theorem lmotsExtractTCR_wins_of_collision_case (spec : LMOTSHashSpec)
    (params : LMOTSParams) (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sk : Fin params.chains → FixedBytes params.n) (C₁ : FixedBytes params.n)
    (m₁ mStar : List Byte) (σStar : LMOTSFixedSig params) (hne : mStar ≠ m₁)
    (hver : lmotsVerify spec params hspec ident q
      (lmotsGenPKFixed spec params hspec ident q sk).toList mStar σStar.toByteSig = true)
    (hcase :
      let Q₁ := lmotsMessageHash spec ident q C₁.toList m₁
      let QStar := lmotsMessageHash spec ident q σStar.c.toList mStar
      QStar = Q₁ ∨
        lmotsReconstructEnds spec params hspec ident q σStar.toByteSig mStar ≠
          lmotsChainEnds spec params ident q (toByteListVec sk) ∨
        ∃ i₀, firstLMOTSBackwardsIndex params
          (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec))
          (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec)) = some i₀ ∧
          lmotsChain spec ident q ⟨i₀.val, lt_trans i₀.isLt params.p_lt⟩ (σStar.y i₀).toList
            (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec) i₀).val
            ((lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i₀).val -
              (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec) i₀).val)
            (params.chain_bound (by
              have := (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i₀).isLt
              have := (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec) i₀).isLt
              omega)) ≠
            ((lmotsSignFixed spec params hspec ident q sk C₁ m₁).y i₀).toList) :
    let col := lmotsExtractTCR spec params hspec ident q sk C₁ m₁ mStar σStar
    col.first ≠ col.second ∧ spec.h col.first = spec.h col.second := by
  have hpkEq : lmotsPublicKeyHash spec params ident q
      (lmotsReconstructEnds spec params hspec ident q σStar.toByteSig mStar) =
      lmotsGenPK spec params ident q (toByteListVec sk) := by
    have hv := of_decide_eq_true (by simpa only [lmotsVerify, lmotsPKFromSig] using hver)
    have hto : (lmotsGenPKFixed spec params hspec ident q sk).toList =
        lmotsGenPK spec params ident q (toByteListVec sk) := FixedBytes.toList_ofListExact _ _
    exact hv.2.2.trans hto
  by_cases hQ : lmotsMessageHash spec ident q σStar.c.toList mStar =
      lmotsMessageHash spec ident q C₁.toList m₁
  · simp only [lmotsExtractTCR, hQ, ↓reduceIte]
    refine ⟨fun h => hne (List.append_inj h ?_).2, hQ⟩
    simp only [List.length_append, FixedBytes.length_toList]
  · by_cases hEnds : lmotsReconstructEnds spec params hspec ident q σStar.toByteSig mStar ≠
        lmotsChainEnds spec params ident q (toByteListVec sk)
    · have hcol : lmotsExtractTCR spec params hspec ident q sk C₁ m₁ mStar σStar =
          ⟨ident ++ u32Bytes q ++ lmotsDPblc ++
              (List.ofFn (lmotsReconstructEnds spec params hspec ident q σStar.toByteSig
                mStar)).flatten,
           ident ++ u32Bytes q ++ lmotsDPblc ++
              (List.ofFn (lmotsChainEnds spec params ident q (toByteListVec sk))).flatten⟩ := by
        simp only [lmotsExtractTCR, hQ, ↓reduceIte, ne_eq, hEnds, not_false_eq_true]
      rw [show (let col := lmotsExtractTCR spec params hspec ident q sk C₁ m₁ mStar σStar;
          col.first ≠ col.second ∧ spec.h col.first = spec.h col.second) ↔ _ from Iff.rfl]
      simp only [hcol]
      refine ⟨fun h => hEnds (flatten_ofFn_injective (n := spec.n)
        (fun i => lmotsChain_length spec ident q _ (by
          simp only [LMOTSFixedSig.toByteSig, toByteListVec,
            FixedBytes.length_toList, hspec]) _ _ _)
        (fun i => lmotsChain_length spec ident q _ (by
          simp only [toByteListVec, FixedBytes.length_toList, hspec]) _ _ _)
        (List.append_cancel_left h)), hpkEq⟩
    · simp only [lmotsExtractTCR, hQ, hEnds, ↓reduceIte]
      push Not at hEnds
      rcases hcase with h1 | h2 | ⟨i₀, hfind, hdiv⟩
      · exact absurd h1 hQ
      · exact absurd hEnds h2
      · have hQ₁len : (lmotsMessageHash spec ident q C₁.toList m₁).length = params.n :=
          (lmotsMessageHash_length ..).trans hspec
        have hQSlen : (lmotsMessageHash spec ident q σStar.c.toList mStar).length = params.n :=
          (lmotsMessageHash_length ..).trans hspec
        obtain ⟨i₁, hfind₁, hlt₁⟩ := firstLMOTSBackwardsIndex_isSome params hQ₁len hQSlen hQ
        have hiEq : i₁ = i₀ := Option.some.inj (hfind₁.symm.trans hfind)
        subst hiEq
        have hd₁_lt := (lmotsMsgWithChecksum params
          (lmotsMessageHash spec ident q C₁.toList m₁) hQ₁len i₁).isLt
        have hdS_lt := (lmotsMsgWithChecksum params
          (lmotsMessageHash spec ident q σStar.c.toList mStar) hQSlen i₁).isLt
        let i16 : Fin (2 ^ 16) := ⟨i₁.val, lt_trans i₁.isLt params.chains_lt⟩
        let d₁ := (lmotsMsgWithChecksum params
          (lmotsMessageHash spec ident q C₁.toList m₁) hQ₁len i₁).val
        let dStar := (lmotsMsgWithChecksum params
          (lmotsMessageHash spec ident q σStar.c.toList mStar) hQSlen i₁).val
        let xAt := ((lmotsSignFixed spec params hspec ident q sk C₁ m₁).y i₁).toList
        let yAt := lmotsChain spec ident q i16 (σStar.y i₁).toList dStar (d₁ - dStar)
          (params.chain_bound (by omega))
        have hsameEnd :
            lmotsChain spec ident q i16 yAt d₁ (params.base - 1 - d₁)
              (params.chain_bound (by omega)) =
            lmotsChain spec ident q i16 xAt d₁ (params.base - 1 - d₁)
              (params.chain_bound (by omega)) := by
          have hleft := lmotsChain_add spec ident q i16 (σStar.y i₁).toList dStar (d₁ - dStar)
            (params.base - 1 - d₁) (params.chain_bound (by omega))
          have hright := lmotsChain_add spec ident q i16 (sk i₁).toList 0 d₁ (params.base - 1 - d₁)
            (params.chain_bound (by omega))
          have h1 : dStar + (d₁ - dStar) = d₁ := by omega
          have h2 : (d₁ - dStar) + (params.base - 1 - d₁) = params.base - 1 - dStar := by omega
          have h3 : d₁ + (params.base - 1 - d₁) = params.base - 1 := by omega
          simp only [h1, h2] at hleft
          simp only [Nat.zero_add, h3] at hright
          have hxEq : xAt = lmotsChain spec ident q i16 (sk i₁).toList 0 d₁
              (params.chain_bound (by omega)) := toList_lmotsChainFixed spec params hspec ..
          calc lmotsChain spec ident q i16 yAt d₁ (params.base - 1 - d₁) _
              = lmotsReconstructEnds spec params hspec ident q σStar.toByteSig mStar i₁ := hleft
            _ = lmotsChainEnds spec params ident q (toByteListVec sk) i₁ := congrFun hEnds i₁
            _ = lmotsChain spec ident q i16 xAt d₁ (params.base - 1 - d₁) _ := by
                rw [hxEq]; exact hright.symm
        obtain ⟨t, xt, yt, hlo, hhi, hfc, hdiff, hstep⟩ :=
          findLMOTSChainCollision_spec spec ident q i16 xAt yAt d₁ (params.base - 1 - d₁) _
            hdiv hsameEnd
        have ht8 : t < 2 ^ 8 := by have := params.base_le_256; omega
        have hcol : lmotsExtractTCR spec params hspec ident q sk C₁ m₁ mStar σStar =
            ⟨lmotsChainInput ident q i16 ⟨t, ht8⟩ yt, lmotsChainInput ident q i16 ⟨t, ht8⟩ xt⟩ := by
          dsimp only [lmotsExtractTCR]
          simp only [hQ, hEnds, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [hfind]
          dsimp only
          change (match findLMOTSChainCollision spec ident q i16 xAt yAt d₁
              (params.base - 1 - d₁) _ with
            | some (t, xt, yt) =>
                if ht : t < 2 ^ 8 then
                  LMOTSHashCollision.mk (lmotsChainInput ident q i16 ⟨t, ht⟩ yt)
                    (lmotsChainInput ident q i16 ⟨t, ht⟩ xt)
                else ⟨[], []⟩
            | none => ⟨[], []⟩) = _
          rw [hfc]
          simp only [ht8, ↓reduceDIte]
        have hcol' : (match firstLMOTSBackwardsIndex params
              (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q C₁.toList m₁) hQ₁len)
              (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q σStar.c.toList mStar)
                hQSlen) with
            | none => (⟨[], []⟩ : LMOTSHashCollision)
            | some i =>
              let i16' : Fin (2 ^ 16) := ⟨i.val, lt_trans i.isLt params.p_lt⟩
              let xAt' := ((lmotsSignFixed spec params hspec ident q sk C₁ m₁).y i).toList
              let yAt' := lmotsChain spec ident q i16' (σStar.y i).toList
                (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q σStar.c.toList mStar)
                  hQSlen i).val
                ((lmotsMsgWithChecksum params (lmotsMessageHash spec ident q C₁.toList m₁) hQ₁len
                  i).val -
                  (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q σStar.c.toList mStar)
                    hQSlen i).val)
                (params.chain_bound (by
                  have := (lmotsMsgWithChecksum params
                    (lmotsMessageHash spec ident q C₁.toList m₁) hQ₁len i).isLt
                  have := (lmotsMsgWithChecksum params
                    (lmotsMessageHash spec ident q σStar.c.toList mStar) hQSlen i).isLt
                  omega))
              match findLMOTSChainCollision spec ident q i16' xAt' yAt'
                  (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q C₁.toList m₁) hQ₁len
                    i).val
                  (params.base - 1 - (lmotsMsgWithChecksum params
                    (lmotsMessageHash spec ident q C₁.toList m₁) hQ₁len i).val)
                  (params.chain_bound (by
                    have := (lmotsMsgWithChecksum params
                      (lmotsMessageHash spec ident q C₁.toList m₁) hQ₁len i).isLt
                    omega)) with
              | some (t, xt, yt) =>
                  if ht : t < 2 ^ 8 then
                    ⟨lmotsChainInput ident q i16' ⟨t, ht⟩ yt,
                     lmotsChainInput ident q i16' ⟨t, ht⟩ xt⟩
                  else ⟨[], []⟩
              | none => ⟨[], []⟩) =
            ⟨lmotsChainInput ident q i16 ⟨t, ht8⟩ yt, lmotsChainInput ident q i16 ⟨t, ht8⟩ xt⟩ := by
          simpa only [lmotsExtractTCR, hQ, hEnds, ne_eq, not_true_eq_false, ↓reduceIte] using hcol
        rw [hcol']
        exact ⟨fun h => hdiff (List.append_cancel_left h), hstep⟩

private def lmotsInvHit (spec : LMOTSHashSpec) (params : LMOTSParams) (hspec : spec.n = params.n)
    (ident : List Byte) (q : Fin (2 ^ 32)) (sk : Fin params.chains → FixedBytes params.n)
    (i : Fin params.chains) (k : Fin (params.base - 1)) (mStar : List Byte)
    (σStar : LMOTSFixedSig params) : Bool :=
  let QStar := lmotsMessageHash spec ident q σStar.c.toList mStar
  let hQStar : QStar.length = params.n := (spec.h_length _).trans hspec
  let dStar := (lmotsMsgWithChecksum params QStar hQStar i).val
  let i16 : Fin (2 ^ 16) := ⟨i.val, lt_trans i.isLt params.p_lt⟩
  let target := lmotsChain spec ident q i16 (sk i).toList 0 (k.val + 1)
    (params.chain_bound (by omega))
  if hlt : dStar ≤ k.val then
    decide (lmotsChainStep spec ident q i16 ⟨k.val, params.chain_bound (by omega)⟩
      (lmotsChain spec ident q i16 (σStar.y i).toList dStar (k.val - dStar)
        (params.chain_bound (by omega))) = target)
  else
    decide (lmotsChainStep spec ident q i16 ⟨k.val, params.chain_bound (by omega)⟩
      (zeroFixedBytes params.n).toList = target)

private theorem eval_lmotsChainInversionGame_lmotsChainInverter (spec : LMOTSHashSpec)
    (params : LMOTSParams) (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    {State : Type} (A : LMOTSOneTimeForger params State) :
    letI : Nonempty (Fin params.chains) := ⟨⟨0, params.chains_pos⟩⟩
    letI : Nonempty (Fin (params.base - 1)) := ⟨⟨0, params.base_sub_one_pos⟩⟩
    lmotsChainInversionGame spec params hspec ident q
      (lmotsChainInverter spec params hspec ident q A) =
    ProbComp.eval (do
      let sk ← sampleFixedBytesVec params.chains params.n
      let C₁ ← sampleFixedBytes params.n
      let pk := lmotsGenPKFixed spec params hspec ident q sk
      let (m₁, st) ← A.chooseMsg pk
      let i ← ProbComp.uniform (Fin params.chains)
      let k ← ProbComp.uniform (Fin (params.base - 1))
      let Q₁ := lmotsMessageHash spec ident q C₁.toList m₁
      let hQ₁ : Q₁.length = params.n := (spec.h_length _).trans hspec
      if (lmotsMsgWithChecksum params Q₁ hQ₁ i).val = k.val + 1 then
        let σ₁ := lmotsSignFixed spec params hspec ident q sk C₁ m₁
        let (mStar, σStar) ← A.forge pk st σ₁
        return lmotsInvHit spec params hspec ident q sk i k mStar σStar
      else
        return decide (lmotsChainStep spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
          ⟨k.val, params.chain_bound (by omega)⟩ (zeroFixedBytes params.n).toList =
          lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i).toList 0 (k.val + 1)
            (params.chain_bound (by omega)))) := by
  let : Nonempty (Fin params.chains) := ⟨⟨0, params.chains_pos⟩⟩
  let : Nonempty (Fin (params.base - 1)) := ⟨⟨0, params.base_sub_one_pos⟩⟩
  simp only [lmotsChainInversionGame, lmotsChainInverter, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform]
  have hstep :
      (PMF.uniformOfFintype (Fin params.chains)).bind (fun i =>
        (PMF.uniformOfFintype (Fin (params.base - 1))).bind fun k =>
          (ProbComp.eval (sampleFixedBytes params.n)).bind fun sk₀ =>
            ((ProbComp.eval (sampleFixedBytesVec params.chains params.n)).bind fun otherSK =>
              (ProbComp.eval (sampleFixedBytes params.n)).bind fun C₁ =>
                let ends : Fin params.chains → List Byte :=
                  Function.update (lmotsChainEnds spec params ident q (toByteListVec otherSK)) i
                    (lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
                      (lmotsChainFixed spec params hspec ident q
                        ⟨i.val, lt_trans i.isLt params.p_lt⟩
                        sk₀ 0 (k.val + 1) (params.chain_bound (by omega))).toList
                      (k.val + 1) (params.base - 1 - (k.val + 1))
                      (params.chain_bound (by omega)))
                let pk : FixedBytes params.n :=
                  FixedBytes.ofListExact (lmotsPublicKeyHash spec params ident q ends)
                    ((spec.h_length _).trans hspec)
                (ProbComp.eval (A.chooseMsg pk)).bind fun p =>
                  (if (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q C₁.toList p.1)
                      ((spec.h_length _).trans hspec) i).val = k.val + 1 then
                    do
                      let σ₁ : LMOTSFixedSig params :=
                        ⟨C₁, Function.update
                          (lmotsSignFixed spec params hspec ident q otherSK C₁ p.1).y i
                          (lmotsChainFixed spec params hspec ident q
                            ⟨i.val, lt_trans i.isLt params.p_lt⟩ sk₀ 0 (k.val + 1)
                            (params.chain_bound (by omega)))⟩
                      let qOut ← A.forge pk p.2 σ₁
                      let QStar := lmotsMessageHash spec ident q qOut.2.c.toList qOut.1
                      let dStar := (lmotsMsgWithChecksum params QStar
                        ((spec.h_length _).trans hspec) i).val
                      if hlt : dStar ≤ k.val then
                        return lmotsChainFixed spec params hspec ident q
                          ⟨i.val, lt_trans i.isLt params.p_lt⟩ (qOut.2.y i) dStar (k.val - dStar)
                          (params.chain_bound (by omega))
                      else return zeroFixedBytes params.n
                  else return zeroFixedBytes params.n).eval).bind fun u =>
              PMF.pure (decide (lmotsChainStep spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
                ⟨k.val, params.chain_bound (by omega)⟩ u.toList =
                (lmotsChainFixed spec params hspec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
                  sk₀ 0 (k.val + 1) (params.chain_bound (by omega))).toList))) =
      (PMF.uniformOfFintype (Fin params.chains)).bind (fun i =>
        (PMF.uniformOfFintype (Fin (params.base - 1))).bind fun k =>
          (ProbComp.eval (sampleFixedBytesVec params.chains params.n)).bind fun sk =>
            (ProbComp.eval (sampleFixedBytes params.n)).bind fun C₁ =>
              (ProbComp.eval (A.chooseMsg (lmotsGenPKFixed spec params hspec ident q sk))).bind
                fun p =>
                  (if (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q C₁.toList p.1)
                      ((spec.h_length _).trans hspec) i).val = k.val + 1 then
                    do
                      let σ₁ := lmotsSignFixed spec params hspec ident q sk C₁ p.1
                      let qOut ← A.forge (lmotsGenPKFixed spec params hspec ident q sk) p.2 σ₁
                      return lmotsInvHit spec params hspec ident q sk i k qOut.1 qOut.2
                  else
                    return decide (lmotsChainStep spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
                      ⟨k.val, params.chain_bound (by omega)⟩ (zeroFixedBytes params.n).toList =
                      lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i).toList 0
                        (k.val + 1) (params.chain_bound (by omega)))).eval) := by
    refine PMF.bind_congr_on_support _ _ _ fun i _ =>
      PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    conv_rhs => rw [← eval_sampleFixedBytesVec_update params.chains params.n i]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun sk₀ _ =>
      PMF.bind_congr_on_support _ _ _ fun otherSK _ => ?_
    set sk := Function.update otherSK i sk₀
    have hends : Function.update (lmotsChainEnds spec params ident q (toByteListVec otherSK)) i
        (lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
          (lmotsChainFixed spec params hspec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
            sk₀ 0 (k.val + 1) (params.chain_bound (by omega))).toList
          (k.val + 1) (params.base - 1 - (k.val + 1)) (params.chain_bound (by omega))) =
        lmotsChainEnds spec params ident q (toByteListVec sk) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, lmotsChainEnds, toByteListVec, sk, toList_lmotsChainFixed]
        have hsum : (k.val + 1) + (params.base - 1 - (k.val + 1)) = params.base - 1 := by omega
        simpa only [Nat.zero_add, hsum] using
          lmotsChain_add spec ident q ⟨j.val, lt_trans j.isLt params.p_lt⟩ sk₀.toList 0 (k.val + 1)
            (params.base - 1 - (k.val + 1)) (params.chain_bound (by omega))
      · simp only [Function.update_of_ne hj, lmotsChainEnds, toByteListVec, sk]
    rw [hends]
    refine PMF.bind_congr_on_support _ _ _ fun C₁ _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨m₁, st⟩ _ => ?_
    by_cases hhit : (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q C₁.toList m₁)
        ((spec.h_length _).trans hspec) i).val = k.val + 1
    · simp only [hhit, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
      have hsig : (⟨C₁, Function.update
          (lmotsSignFixed spec params hspec ident q otherSK C₁ m₁).y i
          (lmotsChainFixed spec params hspec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
            sk₀ 0 (k.val + 1) (params.chain_bound (by omega)))⟩ : LMOTSFixedSig params) =
          lmotsSignFixed spec params hspec ident q sk C₁ m₁ := by
        refine LMOTSFixedSig.ext rfl (funext fun j => ?_)
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, lmotsSignFixed, sk]
          refine fixedBytes_toList_injective ?_
          simp only [toList_lmotsChainFixed, hhit]
        · simp only [Function.update_of_ne hj, lmotsSignFixed, sk]
      rw [hsig]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨mStar, σStar⟩ _ => ?_
      by_cases hlt : (lmotsMsgWithChecksum params
          (lmotsMessageHash spec ident q σStar.c.toList mStar)
          ((spec.h_length _).trans hspec) i).val ≤ k.val <;>
        simp only [hlt, ↓reduceDIte, lmotsInvHit, ProbComp.eval_pure, PMF.pure_bind,
          toList_lmotsChainFixed, sk, Function.update_self]
    · simp only [hhit, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, toList_lmotsChainFixed, sk,
        Function.update_self]
  refine hstep.trans ?_
  calc _ = (PMF.uniformOfFintype (Fin params.chains)).bind (fun i =>
            (ProbComp.eval (sampleFixedBytesVec params.chains params.n)).bind fun sk =>
              (PMF.uniformOfFintype (Fin (params.base - 1))).bind fun k => _) :=
        PMF.bind_congr_on_support _ _ _ fun i _ => PMF.bind_comm _ _ _
    _ = (ProbComp.eval (sampleFixedBytesVec params.chains params.n)).bind (fun sk =>
          (PMF.uniformOfFintype (Fin params.chains)).bind fun i =>
            (PMF.uniformOfFintype (Fin (params.base - 1))).bind fun k => _) :=
        PMF.bind_comm _ _ _
    _ = (ProbComp.eval (sampleFixedBytesVec params.chains params.n)).bind (fun sk =>
          (PMF.uniformOfFintype (Fin params.chains)).bind fun i =>
            (ProbComp.eval (sampleFixedBytes params.n)).bind fun C₁ =>
              (ProbComp.eval (A.chooseMsg (lmotsGenPKFixed spec params hspec ident q sk))).bind
                fun p => (PMF.uniformOfFintype (Fin (params.base - 1))).bind fun k => _) := by
        refine PMF.bind_congr_on_support _ _ _ fun sk _ =>
          PMF.bind_congr_on_support _ _ _ fun i _ => ?_
        calc _ = (ProbComp.eval (sampleFixedBytes params.n)).bind (fun C₁ =>
                  (PMF.uniformOfFintype (Fin (params.base - 1))).bind fun k =>
                    (ProbComp.eval
                      (A.chooseMsg (lmotsGenPKFixed spec params hspec ident q sk))).bind
                      fun p => _) := PMF.bind_comm _ _ _
          _ = _ := PMF.bind_congr_on_support _ _ _ fun C₁ _ => PMF.bind_comm _ _ _
    _ = (ProbComp.eval (sampleFixedBytesVec params.chains params.n)).bind (fun sk =>
          (ProbComp.eval (sampleFixedBytes params.n)).bind fun C₁ =>
            (PMF.uniformOfFintype (Fin params.chains)).bind fun i =>
              (ProbComp.eval (A.chooseMsg (lmotsGenPKFixed spec params hspec ident q sk))).bind
                fun p => (PMF.uniformOfFintype (Fin (params.base - 1))).bind fun k => _) :=
        PMF.bind_congr_on_support _ _ _ fun sk _ => PMF.bind_comm _ _ _
    _ = _ := PMF.bind_congr_on_support _ _ _ fun sk _ =>
        PMF.bind_congr_on_support _ _ _ fun C₁ _ => PMF.bind_comm _ _ _

/-- **Concrete LM-OTS one-time EUF-CMA reduction**: for every two-stage one-time forger `A`,
forging probability is bounded by `p * (2^w - 1)` times the chain-step inversion probability of
`lmotsChainInverter A` plus the hash collision probability of `lmotsTCRFinder A`. -/
theorem lmots_oneTime_eufCma_bound (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    (A : LMOTSOneTimeForger params State) :
    Game.succProbability (lmotsOneTimeEufCmaGame spec params hspec ident q A) ≤
      ((params.chains * (params.base - 1) : ℕ) : ℝ≥0) *
        Game.succProbability (lmotsChainInversionGame spec params hspec ident q
          (lmotsChainInverter spec params hspec ident q A)) +
      Game.succProbability (lmotsTCRGame spec params
        (lmotsTCRFinder spec params hspec ident q A)) := by
  let : Nonempty (Fin params.chains) := ⟨⟨0, params.chains_pos⟩⟩
  let : Nonempty (Fin (params.base - 1)) := ⟨⟨0, params.base_sub_one_pos⟩⟩
  rw [Game.succProbability_le_iff_apply_true_le, ENNReal.coe_add, ENNReal.coe_mul,
    Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    eval_lmotsChainInversionGame_lmotsChainInverter]
  simp only [lmotsOneTimeEufCmaGame, lmotsTCRGame, lmotsTCRFinder,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  rw [ENNReal.coe_natCast, Nat.cast_mul, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun sk => ?_
  rw [← mul_assoc, mul_comm _ (ProbComp.eval (sampleFixedBytesVec params.chains params.n) sk),
    mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun C₁ => ?_
  rw [← mul_assoc, mul_comm _ (ProbComp.eval (sampleFixedBytes params.n) C₁), mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  set pk := lmotsGenPKFixed spec params hspec ident q sk
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun ⟨m₁, st⟩ => ?_
  rw [← mul_assoc, mul_comm _ (ProbComp.eval (A.chooseMsg pk) (m₁, st)), mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  set Q₁ := lmotsMessageHash spec ident q C₁.toList m₁
  set σ₁ := lmotsSignFixed spec params hspec ident q sk C₁ m₁
  have hinv_ge := tsum_double_fin_guard_le (k := params.chains) (m := params.base - 1)
    (ProbComp.eval (A.forge pk st σ₁))
    (fun i k => (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i).val = k.val + 1)
    (fun i k r => lmotsInvHit spec params hspec ident q sk i k r.1 r.2)
    (fun i k => decide (lmotsChainStep spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
      ⟨k.val, params.chain_bound (by omega)⟩ (zeroFixedBytes params.n).toList =
      lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i).toList 0 (k.val + 1)
        (params.chain_bound (by omega))))
  simp_rw [apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure]
  refine le_trans ?_ (add_le_add hinv_ge le_rfl)
  rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun ⟨mStar, σStar⟩ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hwin : mStar ≠ m₁ ∧
      lmotsVerify spec params hspec ident q pk.toList mStar σStar.toByteSig = true
  · have hneD : decide (mStar ≠ m₁) = true := decide_eq_true hwin.1
    simp only [hneD, hwin.2, Bool.and_self, PMF.pure_apply_self]
    set QStar := lmotsMessageHash spec ident q σStar.c.toList mStar
    by_cases hQ : QStar = Q₁
    · have htcr := lmotsExtractTCR_wins_of_collision_case spec params hspec ident q sk C₁ m₁ mStar
        σStar hwin.1 hwin.2 (Or.inl hQ)
      have hd : decide (let col := lmotsExtractTCR spec params hspec ident q sk C₁ m₁ mStar σStar
          col.first ≠ col.second ∧ spec.h col.first = spec.h col.second) = true :=
        decide_eq_true htcr
      simp only [hd, PMF.pure_apply_self, le_add_self]
    · by_cases hEnds : lmotsReconstructEnds spec params hspec ident q σStar.toByteSig mStar ≠
          lmotsChainEnds spec params ident q (toByteListVec sk)
      · have htcr := lmotsExtractTCR_wins_of_collision_case spec params hspec ident q sk C₁ m₁ mStar
          σStar hwin.1 hwin.2 (Or.inr (Or.inl hEnds))
        have hd : decide (let col := lmotsExtractTCR spec params hspec ident q sk C₁ m₁ mStar σStar
            col.first ≠ col.second ∧ spec.h col.first = spec.h col.second) = true :=
          decide_eq_true htcr
        simp only [hd, PMF.pure_apply_self, le_add_self]
      · have hQ₁len : Q₁.length = params.n := (lmotsMessageHash_length ..).trans hspec
        have hQSlen : QStar.length = params.n := (lmotsMessageHash_length ..).trans hspec
        obtain ⟨i₀, hfind, hlt₀⟩ := firstLMOTSBackwardsIndex_isSome params hQ₁len hQSlen hQ
        have hd₁_lt := (lmotsMsgWithChecksum params Q₁ hQ₁len i₀).isLt
        have hdS_lt := (lmotsMsgWithChecksum params QStar hQSlen i₀).isLt
        let i16 : Fin (2 ^ 16) := ⟨i₀.val, lt_trans i₀.isLt params.chains_lt⟩
        by_cases heq : lmotsChain spec ident q i16 (σStar.y i₀).toList
            (lmotsMsgWithChecksum params QStar hQSlen i₀).val
            ((lmotsMsgWithChecksum params Q₁ hQ₁len i₀).val -
              (lmotsMsgWithChecksum params QStar hQSlen i₀).val)
            (params.chain_bound (by omega)) = (σ₁.y i₀).toList
        · let k₀ : Fin (params.base - 1) :=
            ⟨(lmotsMsgWithChecksum params Q₁ hQ₁len i₀).val - 1, by omega⟩
          have hk₀ : (lmotsMsgWithChecksum params Q₁ hQ₁len i₀).val = k₀.val + 1 := by
            dsimp only [k₀]; omega
          have hle₀ : (lmotsMsgWithChecksum params QStar hQSlen i₀).val ≤ k₀.val := by
            dsimp only [k₀]; omega
          have hdiff : (lmotsMsgWithChecksum params Q₁ hQ₁len i₀).val -
              (lmotsMsgWithChecksum params QStar hQSlen i₀).val =
              (k₀.val - (lmotsMsgWithChecksum params QStar hQSlen i₀).val) + 1 := by
            dsimp only [k₀]; omega
          have hpos : (lmotsMsgWithChecksum params QStar hQSlen i₀).val +
              (k₀.val - (lmotsMsgWithChecksum params QStar hQSlen i₀).val) = k₀.val := by
            dsimp only [k₀]; omega
          have hcs := lmotsChain_succ spec ident q i16 (σStar.y i₀).toList
            (lmotsMsgWithChecksum params QStar hQSlen i₀).val
            (k₀.val - (lmotsMsgWithChecksum params QStar hQSlen i₀).val)
            (params.chain_bound (by omega))
          simp only [hpos] at hcs
          have hhit : lmotsInvHit spec params hspec ident q sk i₀ k₀ mStar σStar = true := by
            dsimp only [QStar, i16] at hle₀ hcs heq
            simp only [lmotsInvHit, hle₀, ↓reduceDIte, decide_eq_true_eq]
            rw [← hcs]
            simp only [σ₁, lmotsSignFixed, toList_lmotsChainFixed] at heq
            have hdiff' : (lmotsMsgWithChecksum params Q₁ hQ₁len i₀).val -
                (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q σStar.c.toList mStar)
                  hQSlen i₀).val =
                (k₀.val - (lmotsMsgWithChecksum params
                  (lmotsMessageHash spec ident q σStar.c.toList mStar) hQSlen i₀).val) + 1 := hdiff
            have hstep : lmotsChain spec ident q ⟨i₀.val, lt_trans i₀.isLt params.p_lt⟩
                (σStar.y i₀).toList
                (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q σStar.c.toList mStar)
                  hQSlen i₀).val
                ((k₀.val - (lmotsMsgWithChecksum params
                  (lmotsMessageHash spec ident q σStar.c.toList mStar) hQSlen i₀).val) + 1)
                (params.chain_bound (by omega)) =
                lmotsChain spec ident q ⟨i₀.val, lt_trans i₀.isLt params.p_lt⟩
                (σStar.y i₀).toList
                (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q σStar.c.toList mStar)
                  hQSlen i₀).val
                ((lmotsMsgWithChecksum params Q₁ hQ₁len i₀).val -
                  (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q σStar.c.toList mStar)
                    hQSlen i₀).val)
                (params.chain_bound (by omega)) := by
              congr 1
              exact hdiff'.symm
            have hrhs : lmotsChain spec ident q ⟨i₀.val, lt_trans i₀.isLt params.p_lt⟩
                (sk i₀).toList 0 (lmotsMsgWithChecksum params Q₁ hQ₁len i₀).val
                (params.chain_bound (by omega)) =
                lmotsChain spec ident q ⟨i₀.val, lt_trans i₀.isLt params.p_lt⟩
                (sk i₀).toList 0 (k₀.val + 1) (params.chain_bound (by omega)) := by
              congr 1
            exact hstep.trans (heq.trans hrhs)
          have h1 : (1 : ℝ≥0∞) ≤ ∑ i : Fin params.chains, ∑ k : Fin (params.base - 1),
              if (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i).val =
                  k.val + 1 then
                (PMF.pure (lmotsInvHit spec params hspec ident q sk i k mStar σStar)) true
              else 0 := by
            calc (1 : ℝ≥0∞) = (if (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec)
                  i₀).val = k₀.val + 1 then
                  (PMF.pure (lmotsInvHit spec params hspec ident q sk i₀ k₀ mStar σStar)) true
                else 0) := by simp only [hk₀, hhit, ↓reduceIte, PMF.pure_apply_self]
              _ ≤ ∑ k : Fin (params.base - 1),
                  if (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i₀).val =
                      k.val + 1 then
                    (PMF.pure (lmotsInvHit spec params hspec ident q sk i₀ k mStar σStar)) true
                  else 0 := Finset.single_le_sum
                    (f := fun k : Fin (params.base - 1) =>
                      if (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i₀).val =
                          k.val + 1 then
                        (PMF.pure (lmotsInvHit spec params hspec ident q sk i₀ k mStar σStar)) true
                      else 0)
                    (fun _ _ => zero_le) (Finset.mem_univ k₀)
              _ ≤ _ := Finset.single_le_sum
                  (f := fun i : Fin params.chains => ∑ k : Fin (params.base - 1),
                    if (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i).val =
                        k.val + 1 then
                      (PMF.pure (lmotsInvHit spec params hspec ident q sk i k mStar σStar)) true
                    else 0)
                  (fun _ _ => zero_le) (Finset.mem_univ i₀)
          exact h1.trans le_self_add
        · have htcr := lmotsExtractTCR_wins_of_collision_case spec params hspec ident q sk C₁ m₁
            mStar σStar hwin.1 hwin.2 (Or.inr (Or.inr ⟨i₀, hfind, heq⟩))
          have hd : decide (let col :=
                lmotsExtractTCR spec params hspec ident q sk C₁ m₁ mStar σStar
              col.first ≠ col.second ∧ spec.h col.first = spec.h col.second) = true :=
            decide_eq_true htcr
          simp only [hd, PMF.pure_apply_self, le_add_self]
  · have hfalse : (decide (mStar ≠ m₁) &&
        lmotsVerify spec params hspec ident q pk.toList mStar σStar.toByteSig) = false := by
      cases hv : lmotsVerify spec params hspec ident q pk.toList mStar σStar.toByteSig
      · simp
      · have hne' : ¬ mStar ≠ m₁ := fun h => hwin ⟨h, hv⟩
        simp [hne']
    simp only [hfalse, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

/-- Fixed-size `FixedBytes` message digest computation `Q = lmotsMessageHash` is polytime when
`spec.h` is polytime. -/
theorem computableInPolyTime_lmotsMessageHashFixed (spec : LMOTSHashSpec)
    (params : LMOTSParams) (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (hH : ComputableInPolyTime spec.h encByteString encByteString) :
    ComputableInPolyTime
      (fun p : FixedBytes params.n × List Byte =>
        FixedBytes.ofListExact (lmotsMessageHash spec ident q p.1.toList p.2)
          ((lmotsMessageHash_length ..).trans hspec))
      (encProd (encFixedBytes params.n) encByteString) (encFixedBytes params.n) := by
  have htoList := computableInPolyTime_fixedBytes_toList params.n
  have hhash : ComputableInPolyTime
      (fun p : FixedBytes params.n × List Byte => lmotsMessageHash spec ident q p.1.toList p.2)
      (encProd (encFixedBytes params.n) encByteString) encByteString := by
    unfold lmotsMessageHash
    have h1 := htoList.comp (ComputableInPolyTime.fst (encFixedBytes params.n) encByteString)
    exact hH.comp (by realize_ppt)
  refine ComputableInPolyTime.finFn fun i => ?_
  have hget : ComputableInPolyTime
      (fun p : FixedBytes params.n × List Byte =>
        (lmotsMessageHash spec ident q p.1.toList p.2).getD i.val 0)
      (encProd (encFixedBytes params.n) encByteString) (encFinEnum Byte) := by realize_ppt
  exact hget.of_enc_eq fun p => congrArg (encFinEnum Byte) (by
    have hlen : (lmotsMessageHash spec ident q p.1.toList p.2).length = params.n :=
      (lmotsMessageHash_length ..).trans hspec
    have h2 : (FixedBytes.ofListExact (lmotsMessageHash spec ident q p.1.toList p.2)
        hlen).toList.getD i.val 0 =
      FixedBytes.ofListExact (lmotsMessageHash spec ident q p.1.toList p.2) hlen i := by
      rw [List.getD_eq_getElem _ _ (by rw [FixedBytes.length_toList]; exact i.isLt)]
      simp [FixedBytes.toList]
    rw [← h2, FixedBytes.toList_ofListExact])

private theorem computableInPolyTime_lmotsMsgCol (ident : List Byte) (q : Fin (2 ^ 32)) :
    ComputableInPolyTime
      (fun t : (List Byte × List Byte) × (List Byte × List Byte) =>
        LMOTSHashCollision.mk
          (ident ++ u32Bytes q ++ lmotsDMesg ++ t.1.1 ++ t.1.2)
          (ident ++ u32Bytes q ++ lmotsDMesg ++ t.2.1 ++ t.2.2))
      (encProd (encProd encByteString encByteString) (encProd encByteString encByteString))
      encLMOTSHashCollision := by
  realize_ppt

/-- `lmotsSignFixed` is polynomial-time computable in `(sk, C, msg)` when `spec.h` is polytime. -/
theorem computableInPolyTime_lmotsSignFixed (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (hH : ComputableInPolyTime spec.h encByteString encByteString) :
    ComputableInPolyTime
      (fun p : ((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) × List Byte =>
        lmotsSignFixed spec params hspec ident q p.1.1 p.1.2 p.2)
      (encProd (encProd (encFixedBytesVec params.chains params.n) (encFixedBytes params.n))
        encByteString) (encLMOTSFixedSig params) := by
  have hQ := computableInPolyTime_lmotsMessageHashFixed spec params hspec ident q hH
  let encSK := encFixedBytesVec params.chains params.n
  let encB := encFixedBytes params.n
  let encK := encProd encSK encB
  have hfin : ComputableInPolyTime
      (fun r : ((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) ×
          FixedBytes params.n =>
        (⟨r.1.2, fun i =>
          let a := (lmotsMsgWithChecksum params r.2.toList (FixedBytes.length_toList r.2) i).val
          lmotsChainFixed spec params hspec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
            (r.1.1 i) 0 a
            (params.chain_bound (by
              have := (lmotsMsgWithChecksum params r.2.toList
                (FixedBytes.length_toList r.2) i).isLt; omega))⟩ : LMOTSFixedSig params))
      (encProd encK encB) (encLMOTSFixedSig params) :=
    ComputableInPolyTime.of_finite _
  have hK := ComputableInPolyTime.fst encK encByteString
  have hC := (ComputableInPolyTime.snd encSK encB).comp hK
  have hM := ComputableInPolyTime.snd encK encByteString
  have hQIn := hQ.comp (hC.prod hM)
  exact (hfin.comp (hK.prod hQIn)).of_enc_eq fun p => congrArg (encLMOTSFixedSig params) (by
    simp only [Function.comp_def, lmotsSignFixed]
    refine LMOTSFixedSig.ext rfl (funext fun i => ?_)
    have hdig := congrArg (fun f => (f i).val) (lmotsMsgWithChecksum_ofListExact params
      (lmotsMessageHash spec ident q p.1.2.toList p.2)
      ((lmotsMessageHash_length ..).trans hspec) (FixedBytes.length_toList _))
    exact lmotsChainFixed_congr_args spec params hspec ident q _ (p.1.1 i) rfl hdig.symm _ _)

/-- **Fixed-parameter strict-PPT efficiency certificate for `lmotsChainInverter`**: requires
`spec.h` polytime on arbitrary `List Byte` messages and `A.IsPPT`. -/
theorem isPPTOn_lmotsChainInverter (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    {encState : State ↪ List Bool}
    (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {A : LMOTSOneTimeForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encLMOTSInversionChallenge params) (encFixedBytes params.n)
      (lmotsChainInverter spec params hspec ident q A) := by
  have : Finite (LMOTSInversionChallenge params) := finite_lmotsInversionChallenge params
  have : Finite (LMOTSFixedSig params) := finite_lmotsFixedSig params
  let encCh := encLMOTSInversionChallenge params
  let encSK := encFixedBytesVec params.chains params.n
  let encB := encFixedBytes params.n
  let encS1 := encProd (encProd encCh encSK) encB
  let encS2 := encProd encS1 (encProd encByteString encState)
  let encS3 := encProd encS2 (encProd encByteString (encLMOTSFixedSig params))
  have hA1 := hA.chooseMsg
  have hA2 := hA.forge
  have hQ := computableInPolyTime_lmotsMessageHashFixed spec params hspec ident q hH
  have hSign := computableInPolyTime_lmotsSignFixed spec params hspec ident q hH
  have hmkPK : ComputableInPolyTime
      (fun p : (LMOTSInversionChallenge params × (Fin params.chains → FixedBytes params.n)) ×
          FixedBytes params.n =>
        let ch := p.1.1
        let ends := Function.update (lmotsChainEnds spec params ident q (toByteListVec p.1.2))
          ch.chainIdx
          (lmotsChain spec ident q ⟨ch.chainIdx.val, lt_trans ch.chainIdx.isLt params.p_lt⟩
            ch.target.toList (ch.stepIdx.val + 1) (params.base - 1 - (ch.stepIdx.val + 1))
            (params.chain_bound (by omega)))
        FixedBytes.ofListExact (lmotsPublicKeyHash spec params ident q ends)
          ((spec.h_length _).trans hspec))
      encS1 encB := ComputableInPolyTime.of_finite _
  have hS2toS1 := ComputableInPolyTime.fst encS1 (encProd encByteString encState)
  have hS2toChSK := (ComputableInPolyTime.fst (encProd encCh encSK) encB).comp hS2toS1
  have hS2toCh := (ComputableInPolyTime.fst encCh encSK).comp hS2toChSK
  have hS2toSK := (ComputableInPolyTime.snd encCh encSK).comp hS2toChSK
  have hS2toC1 := (ComputableInPolyTime.snd (encProd encCh encSK) encB).comp hS2toS1
  have hS2toM1 := (ComputableInPolyTime.fst encByteString encState).comp
    (ComputableInPolyTime.snd encS1 (encProd encByteString encState))
  have hS2toSt := (ComputableInPolyTime.snd encByteString encState).comp
    (ComputableInPolyTime.snd encS1 (encProd encByteString encState))
  have hQ1 := hQ.comp (hS2toC1.prod hS2toM1)
  have hcond : ComputableInPolyTime
      (fun p : ((LMOTSInversionChallenge params × (Fin params.chains → FixedBytes params.n)) ×
          FixedBytes params.n) × (List Byte × State) =>
        decide ((lmotsMsgWithChecksum params (lmotsMessageHash spec ident q p.1.2.toList p.2.1)
          ((spec.h_length _).trans hspec) p.1.1.1.chainIdx).val = p.1.1.1.stepIdx.val + 1))
      encS2 encBool := by
    have hchk : ComputableInPolyTime
        (fun r : LMOTSInversionChallenge params × FixedBytes params.n =>
          decide ((lmotsMsgWithChecksum params r.2.toList (FixedBytes.length_toList r.2)
            r.1.chainIdx).val = r.1.stepIdx.val + 1))
        (encProd encCh encB) encBool := ComputableInPolyTime.of_finite _
    exact (hchk.comp (hS2toCh.prod hQ1)).of_enc_eq fun p => congrArg encBool (by
      simp only [Function.comp_def, lmotsMsgWithChecksum_ofListExact])
  have hstage2In : ComputableInPolyTime
      (fun p : ((LMOTSInversionChallenge params × (Fin params.chains → FixedBytes params.n)) ×
          FixedBytes params.n) × (List Byte × State) =>
        let ch := p.1.1.1
        let pk := FixedBytes.ofListExact
          (lmotsPublicKeyHash spec params ident q
            (Function.update (lmotsChainEnds spec params ident q (toByteListVec p.1.1.2))
              ch.chainIdx
              (lmotsChain spec ident q ⟨ch.chainIdx.val, lt_trans ch.chainIdx.isLt params.p_lt⟩
                ch.target.toList (ch.stepIdx.val + 1) (params.base - 1 - (ch.stepIdx.val + 1))
                (params.chain_bound (by omega)))))
          ((spec.h_length _).trans hspec)
        let σ₁ : LMOTSFixedSig params :=
          ⟨p.1.2, Function.update (lmotsSignFixed spec params hspec ident q p.1.1.2 p.1.2 p.2.1).y
            ch.chainIdx ch.target⟩
        (pk, p.2.2, σ₁))
      encS2 (encProd encB (encProd encState (encLMOTSFixedSig params))) := by
    have hupd : ComputableInPolyTime
        (fun r : LMOTSInversionChallenge params × LMOTSFixedSig params =>
          (⟨r.2.c, Function.update r.2.y r.1.chainIdx r.1.target⟩ : LMOTSFixedSig params))
        (encProd encCh (encLMOTSFixedSig params)) (encLMOTSFixedSig params) :=
      ComputableInPolyTime.of_finite _
    have hsig0 := hSign.comp ((hS2toSK.prod hS2toC1).prod hS2toM1)
    have hsigP := (hupd.comp (hS2toCh.prod hsig0)).of_enc_eq fun p =>
      congrArg (encLMOTSFixedSig params) (by
        simp only [Function.comp_def]
        exact LMOTSFixedSig.ext rfl rfl)
    exact (hmkPK.comp hS2toS1).prod (hS2toSt.prod hsigP)
  have hpost : ComputableInPolyTime
      (fun r : (((LMOTSInversionChallenge params × (Fin params.chains → FixedBytes params.n)) ×
          FixedBytes params.n) × (List Byte × State)) ×
          (List Byte × LMOTSFixedSig params) =>
        let ch := r.1.1.1.1
        let QStar := lmotsMessageHash spec ident q r.2.2.c.toList r.2.1
        let dStar := (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec)
          ch.chainIdx).val
        if hlt : dStar ≤ ch.stepIdx.val then
          lmotsChainFixed spec params hspec ident q
            ⟨ch.chainIdx.val, lt_trans ch.chainIdx.isLt params.p_lt⟩
            (r.2.2.y ch.chainIdx) dStar (ch.stepIdx.val - dStar) (params.chain_bound (by omega))
        else zeroFixedBytes params.n)
      encS3 encB := by
    have hRtoS2 := ComputableInPolyTime.fst encS2 (encProd encByteString (encLMOTSFixedSig params))
    have hRtoOut := ComputableInPolyTime.snd encS2 (encProd encByteString (encLMOTSFixedSig params))
    have hRtoMStar :=
      (ComputableInPolyTime.fst encByteString (encLMOTSFixedSig params)).comp hRtoOut
    have hRtoSig := (ComputableInPolyTime.snd encByteString (encLMOTSFixedSig params)).comp hRtoOut
    have hSigC : ComputableInPolyTime (fun s : LMOTSFixedSig params => s.c)
        (encLMOTSFixedSig params) encB := ComputableInPolyTime.of_finite _
    have hQStar := hQ.comp ((hSigC.comp hRtoSig).prod hRtoMStar)
    have hfin : ComputableInPolyTime
        (fun t : LMOTSInversionChallenge params × LMOTSFixedSig params × FixedBytes params.n =>
          let dStar := (lmotsMsgWithChecksum params t.2.2.toList
            (FixedBytes.length_toList t.2.2) t.1.chainIdx).val
          if hlt : dStar ≤ t.1.stepIdx.val then
            lmotsChainFixed spec params hspec ident q
              ⟨t.1.chainIdx.val, lt_trans t.1.chainIdx.isLt params.p_lt⟩
              (t.2.1.y t.1.chainIdx) dStar (t.1.stepIdx.val - dStar)
              (params.chain_bound (by omega))
          else zeroFixedBytes params.n)
        (encProd encCh (encProd (encLMOTSFixedSig params) encB)) encB :=
      ComputableInPolyTime.of_finite _
    exact (hfin.comp ((hS2toCh.comp hRtoS2).prod (hRtoSig.prod hQStar))).of_enc_eq fun r =>
      congrArg encB (by
        simp only [Function.comp_def]
        have hdig := congrArg (fun f => (f r.1.1.1.1.chainIdx).val)
          (lmotsMsgWithChecksum_ofListExact params
            (lmotsMessageHash spec ident q r.2.2.c.toList r.2.1)
            ((lmotsMessageHash_length ..).trans hspec) (FixedBytes.length_toList _))
        by_cases hlt :
            (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q r.2.2.c.toList r.2.1)
              ((spec.h_length _).trans hspec) r.1.1.1.1.chainIdx).val ≤ r.1.1.1.1.stepIdx.val
        · have hlt' : (lmotsMsgWithChecksum params
              (FixedBytes.ofListExact (lmotsMessageHash spec ident q r.2.2.c.toList r.2.1)
                ((lmotsMessageHash_length ..).trans hspec)).toList
              (FixedBytes.length_toList _) r.1.1.1.1.chainIdx).val ≤ r.1.1.1.1.stepIdx.val := by
            rwa [hdig]
          simp only [hlt, hlt', ↓reduceDIte]
          exact lmotsChainFixed_congr_args spec params hspec ident q _
            (r.2.2.y r.1.1.1.1.chainIdx) hdig.symm (by omega) _ _
        · have hlt' : ¬ (lmotsMsgWithChecksum params
              (FixedBytes.ofListExact (lmotsMessageHash spec ident q r.2.2.c.toList r.2.1)
                ((lmotsMessageHash_length ..).trans hspec)).toList
              (FixedBytes.length_toList _) r.1.1.1.1.chainIdx).val ≤ r.1.1.1.1.stepIdx.val := by
            rwa [hdig]
          simp only [hlt, hlt', ↓reduceDIte])
  have hrun := (isPPTOn_sampleFixedBytesVec encCh params.chains params.n).keep_input.bind
    ((isPPTOn_sampleFixedBytes (encProd encCh encSK) params.n).keep_input.bind
      ((hA1.preprocess hmkPK).keep_input.bind
        (IsPPTOn.cond hcond
          ((hA2.preprocess hstage2In).map_with (f := fun s out =>
            let ch := s.1.1.1
            let QStar := lmotsMessageHash spec ident q out.2.c.toList out.1
            let dStar := (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec)
              ch.chainIdx).val
            if hlt : dStar ≤ ch.stepIdx.val then
              lmotsChainFixed spec params hspec ident q
                ⟨ch.chainIdx.val, lt_trans ch.chainIdx.isLt params.p_lt⟩
                (out.2.y ch.chainIdx) dStar (ch.stepIdx.val - dStar) (params.chain_bound (by omega))
            else zeroFixedBytes params.n) hpost)
          (ComputableInPolyTime.const (encIn := encS2) (zeroFixedBytes params.n)).isPPTOn)))
  refine hrun.congr fun ch => ?_
  simp only [lmotsChainInverter, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun otherSK _ =>
    PMF.bind_congr_on_support _ _ _ fun C₁ _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨m₁, st⟩ _ => ?_
  by_cases hhit : (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q C₁.toList m₁)
      ((spec.h_length _).trans hspec) ch.chainIdx).val = ch.stepIdx.val + 1
  · simp only [hhit, decide_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map, PMF.map,
      Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun qOut _ => ?_
    split_ifs <;> rfl
  · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- **Fixed-parameter strict-PPT efficiency certificate for `lmotsTCRFinder`**. -/
theorem isPPTOn_lmotsTCRFinder (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    {encState : State ↪ List Bool}
    (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {A : LMOTSOneTimeForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encProd (encFixedBytesVec params.chains params.n) (encFixedBytes params.n))
      encLMOTSHashCollision (lmotsTCRFinder spec params hspec ident q A) := by
  have : Finite (LMOTSFixedSig params) := finite_lmotsFixedSig params
  let encSK := encFixedBytesVec params.chains params.n
  let encB := encFixedBytes params.n
  let encK := encProd encSK encB
  let encS1 := encProd encK (encProd encByteString encState)
  let encS2 := encProd encS1 (encProd encByteString (encLMOTSFixedSig params))
  have hA1 := hA.chooseMsg
  have hA2 := hA.forge
  have hQ := computableInPolyTime_lmotsMessageHashFixed spec params hspec ident q hH
  have hSign := computableInPolyTime_lmotsSignFixed spec params hspec ident q hH
  have hpk : ComputableInPolyTime
      (fun p : (Fin params.chains → FixedBytes params.n) × FixedBytes params.n =>
        lmotsGenPKFixed spec params hspec ident q p.1)
      encK encB := ComputableInPolyTime.of_finite _
  have hS1toK := ComputableInPolyTime.fst encK (encProd encByteString encState)
  have hS1toM1 := (ComputableInPolyTime.fst encByteString encState).comp
    (ComputableInPolyTime.snd encK (encProd encByteString encState))
  have hS1toSt := (ComputableInPolyTime.snd encByteString encState).comp
    (ComputableInPolyTime.snd encK (encProd encByteString encState))
  have hstage2In : ComputableInPolyTime
      (fun p : ((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) ×
          (List Byte × State) =>
        (lmotsGenPKFixed spec params hspec ident q p.1.1, p.2.2,
          lmotsSignFixed spec params hspec ident q p.1.1 p.1.2 p.2.1))
      encS1 (encProd encB (encProd encState (encLMOTSFixedSig params))) :=
    (hpk.comp hS1toK).prod (hS1toSt.prod (hSign.comp (hS1toK.prod hS1toM1)))
  have hpost : ComputableInPolyTime
      (fun r : (((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) ×
          (List Byte × State)) × (List Byte × LMOTSFixedSig params) =>
        lmotsExtractTCR spec params hspec ident q r.1.1.1 r.1.1.2 r.1.2.1 r.2.1 r.2.2)
      encS2 encLMOTSHashCollision := by
    have hRtoS1 := ComputableInPolyTime.fst encS1 (encProd encByteString (encLMOTSFixedSig params))
    have hRtoOut := ComputableInPolyTime.snd encS1 (encProd encByteString (encLMOTSFixedSig params))
    have hRtoK := hS1toK.comp hRtoS1
    have hRtoC1 := (ComputableInPolyTime.snd encSK encB).comp hRtoK
    have hRtoM1 := hS1toM1.comp hRtoS1
    have hRtoMStar :=
      (ComputableInPolyTime.fst encByteString (encLMOTSFixedSig params)).comp hRtoOut
    have hRtoSig := (ComputableInPolyTime.snd encByteString (encLMOTSFixedSig params)).comp hRtoOut
    have hSigC : ComputableInPolyTime (fun s : LMOTSFixedSig params => s.c)
        (encLMOTSFixedSig params) encB := ComputableInPolyTime.of_finite _
    have hQ1r := hQ.comp (hRtoC1.prod hRtoM1)
    have hQStar := hQ.comp ((hSigC.comp hRtoSig).prod hRtoMStar)
    have hqEq : ComputableInPolyTime
        (fun r : (((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) ×
            (List Byte × State)) × (List Byte × LMOTSFixedSig params) =>
          decide (lmotsMessageHash spec ident q r.2.2.c.toList r.2.1 =
            lmotsMessageHash spec ident q r.1.1.2.toList r.1.2.1)) encS2 encBool := by
      have hfin : ComputableInPolyTime
          (fun p : FixedBytes params.n × FixedBytes params.n => decide (p.1.toList = p.2.toList))
          (encProd encB encB) encBool := ComputableInPolyTime.of_finite _
      exact (hfin.comp (hQStar.prod hQ1r)).of_enc_eq fun r => congrArg encBool (by
        simp only [Function.comp_def]
        rw [FixedBytes.toList_ofListExact, FixedBytes.toList_ofListExact])
    have hbr1 : ComputableInPolyTime
        (fun r : (((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) ×
            (List Byte × State)) × (List Byte × LMOTSFixedSig params) =>
          LMOTSHashCollision.mk
            (ident ++ u32Bytes q ++ lmotsDMesg ++ r.2.2.c.toList ++ r.2.1)
            (ident ++ u32Bytes q ++ lmotsDMesg ++ r.1.1.2.toList ++ r.1.2.1))
        encS2 encLMOTSHashCollision := by
      have htoList := computableInPolyTime_fixedBytes_toList params.n
      have hc1 := htoList.comp (hSigC.comp hRtoSig)
      have hc2 := htoList.comp hRtoC1
      exact (computableInPolyTime_lmotsMsgCol ident q).comp
        ((hc1.prod hRtoMStar).prod (hc2.prod hRtoM1))
    have hbr2 : ComputableInPolyTime
        (fun t : ((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) ×
            LMOTSFixedSig params × FixedBytes params.n × FixedBytes params.n =>
          let endsHonest := lmotsChainEnds spec params ident q (toByteListVec t.1.1)
          let endsForged : Fin params.chains → List Byte := fun i =>
            let a := (lmotsMsgWithChecksum params t.2.2.2.toList
              (FixedBytes.length_toList t.2.2.2) i).val
            lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (t.2.1.y i).toList
              a (params.base - 1 - a)
              (params.chain_bound (by
                have := (lmotsMsgWithChecksum params t.2.2.2.toList
                  (FixedBytes.length_toList t.2.2.2) i).isLt; omega))
          if endsForged ≠ endsHonest then
            LMOTSHashCollision.mk
              (ident ++ u32Bytes q ++ lmotsDPblc ++ (List.ofFn endsForged).flatten)
              (ident ++ u32Bytes q ++ lmotsDPblc ++ (List.ofFn endsHonest).flatten)
          else
            let d₁ := lmotsMsgWithChecksum params t.2.2.1.toList (FixedBytes.length_toList t.2.2.1)
            let dStar := lmotsMsgWithChecksum params t.2.2.2.toList
              (FixedBytes.length_toList t.2.2.2)
            match firstLMOTSBackwardsIndex params d₁ dStar with
            | none => ⟨[], []⟩
            | some i =>
              let i16 : Fin (2 ^ 16) := ⟨i.val, lt_trans i.isLt params.p_lt⟩
              let xAt := lmotsChain spec ident q i16 (t.1.1 i).toList 0 (d₁ i).val
                (params.chain_bound (by have := (d₁ i).isLt; omega))
              let yAt := lmotsChain spec ident q i16 (t.2.1.y i).toList (dStar i).val
                ((d₁ i).val - (dStar i).val)
                (params.chain_bound (by have := (d₁ i).isLt; have := (dStar i).isLt; omega))
              match findLMOTSChainCollision spec ident q i16 xAt yAt (d₁ i).val
                  (params.base - 1 - (d₁ i).val)
                  (params.chain_bound (by have := (d₁ i).isLt; omega)) with
              | some (step, xt, yt) =>
                  if ht : step < 2 ^ 8 then
                    ⟨lmotsChainInput ident q i16 ⟨step, ht⟩ yt,
                     lmotsChainInput ident q i16 ⟨step, ht⟩ xt⟩
                  else ⟨[], []⟩
              | none => ⟨[], []⟩)
        (encProd encK (encProd (encLMOTSFixedSig params) (encProd encB encB)))
        encLMOTSHashCollision := ComputableInPolyTime.of_finite _
    exact (ComputableInPolyTime.ite hqEq hbr1
        (hbr2.comp (hRtoK.prod (hRtoSig.prod (hQ1r.prod hQStar))))).of_enc_eq fun r =>
      congrArg encLMOTSHashCollision (by
        simp only [Function.comp_def]
        by_cases hQ : lmotsMessageHash spec ident q r.2.2.c.toList r.2.1 =
            lmotsMessageHash spec ident q r.1.1.2.toList r.1.2.1
        · simp only [lmotsExtractTCR, hQ, decide_true, ↓reduceIte]
        · simp only [lmotsExtractTCR, hQ, decide_false, Bool.false_eq_true, ↓reduceIte,
            lmotsReconstructEnds, LMOTSFixedSig.toByteSig, toByteListVec, lmotsSignFixed,
            toList_lmotsChainFixed, lmotsMsgWithChecksum_ofListExact])
  have hrun := (hA1.preprocess hpk).keep_input.bind
    ((hA2.preprocess hstage2In).map_with (f := fun s out =>
      lmotsExtractTCR spec params hspec ident q s.1.1 s.1.2 s.2.1 out.1 out.2) hpost)
  refine hrun.congr fun p => ?_
  rcases p with ⟨sk, C₁⟩
  simp only [lmotsTCRFinder, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨m₁, st⟩ _ => ?_
  rw [PMF.map]
  simp only [ProbComp.eval_pure, Function.comp_def]

end Cslib.Crypto.Protocols.HashSig
