/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HPKE.AuthSecurity
public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
public import CslibFrontier.Crypto.Protocols.HPKE.Spec
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# RFC 9180 HPKE Security Suite: DHKEM Instantiation and Negative Attack Witnesses

This module re-exports `Spec`, `BaseSecurity` (`hpkeBase_indCca2_adv_le`), and `AuthSecurity`
(`hpkeAuth_indCca2_adv_le`, `hpkeAuth_senderAuth_adv_le`), and connects the RFC 9180 byte-level
protocol specification to the word-level security reductions:

1. **RFC 9180 `DHKEMParams` and `HPKESuiteParams` word-level instantiation:** bridges byte-level
   `DHKEMParams` and `HPKESuiteParams` from `Spec.lean` to word-level `KEM`, `AuthKEM`,
   key-schedule, and AEAD components via `bytesToBitsBE`/`bitsToBytesBE`, proving exact Base and
   Auth correctness (`dhkemToWordKEM_correct`, `dhkemToWordAuthKEM_correct`), decapsulation and
   key-schedule length bounds, and the prime-order encapsulation-guessing bound `γ = (q - 1)⁻¹`
   (`dhkemToWordKEM_encGuess_le`, `dhkemToWordAuthKEM_encGuess_le`).
2. **Checked negative attack witnesses:**
   - `hpke_nonceReuse_attack_advantage_one`: resetting `seq = 0` on a stream/CTR AEAD lets an
     adversary recover the challenge plaintext and win with exact `Experiment.advantage = 1`.
   - `hpke_missingModeBinding_collision` and `hpke_missingInfoBinding_collision`: omitting `mode`
     or `info_hash` from `key_schedule_context` yields identical derived keys across distinct
     modes or contexts, contrasted against RFC 9180's `keyScheduleContext_injective`.
3. **Concrete finite non-vacuity witnesses (`private example`s):** `ZMod 7` instantiations
   discharging every hypothesis of `hpkeBase_indCca2_adv_le` (in the non-trivial regime
   `2 * q₁ * γ = 1/3 < 1`), `hpkeAuth_indCca2_adv_le`, `hpkeAuth_senderAuth_adv_le`, the negative
   attack witnesses, and `isOraclePPTOn_hpkeBaseKemRed` on a concrete 1-query adversary.

## Main definitions

* `Cslib.Crypto.Protocols.HPKE.byteToBitsBE`, `Cslib.Crypto.Protocols.HPKE.bitsToByteBE`,
  `Cslib.Crypto.Protocols.HPKE.bytesToBitsBE`, `Cslib.Crypto.Protocols.HPKE.bitsToBytesBE`:
  big-endian byte/bit-string conversions.
* `Cslib.Crypto.Protocols.HPKE.DHKEMParams.toWordKEM`,
  `Cslib.Crypto.Protocols.HPKE.DHKEMParams.toWordAuthKEM`,
  `Cslib.Crypto.Protocols.HPKE.HPKESuiteParams.toWordKeySchedule`,
  `Cslib.Crypto.Protocols.HPKE.HPKESuiteParams.toWordAEAD`: RFC 9180 byte-to-word bridges.
* `Cslib.Crypto.Protocols.HPKE.xorStreamAead`, `Cslib.Crypto.Protocols.HPKE.hpkeNonceReuseExp`,
  `Cslib.Crypto.Protocols.HPKE.keyScheduleNoMode`,
  `Cslib.Crypto.Protocols.HPKE.keyScheduleNoInfo`: negative attack witness constructions.

## Main results

* `Cslib.Crypto.Protocols.HPKE.bitsToBytesBE_bytesToBitsBE`,
  `Cslib.Crypto.Protocols.HPKE.bytesToBitsBE_injective`,
  `Cslib.Crypto.Protocols.HPKE.bytesToBitsBE_length`: exact byte/bit bijection properties.
* `Cslib.Crypto.Protocols.HPKE.dhkemToWordKEM_correct`,
  `Cslib.Crypto.Protocols.HPKE.dhkemToWordAuthKEM_correct`,
  `Cslib.Crypto.Protocols.HPKE.dhkemToWordKEM_decaps_length_le`,
  `Cslib.Crypto.Protocols.HPKE.dhkemToWordAuthKEM_decaps_length_le`,
  `Cslib.Crypto.Protocols.HPKE.dhkemToWordKEM_encGuess_le`,
  `Cslib.Crypto.Protocols.HPKE.dhkemToWordAuthKEM_encGuess_le`,
  `Cslib.Crypto.Protocols.HPKE.toWordKeySchedule_length_le`: RFC 9180 instantiation lemmas.
* `Cslib.Crypto.Protocols.HPKE.hpke_nonceReuse_attack_advantage_one`,
  `Cslib.Crypto.Protocols.HPKE.hpke_missingModeBinding_collision`,
  `Cslib.Crypto.Protocols.HPKE.hpke_missingInfoBinding_collision`: checked negative attack
  witnesses.

## References

* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IETF RFC 9180,
  February 2022, Sections 4–6 and 9.1.
* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, and D. Riepel, *Analysing the HPKE
  Standard*, EUROCRYPT 2021, Sections 3–6.
-/

public section

namespace Cslib.Crypto.Protocols.HPKE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PAKE.PQPAKE
open scoped NNReal

/-! ### 1. RFC 9180 `DHKEMParams` and `HPKESuiteParams` word-level instantiation -/

/-- Big-endian 8-bit expansion of a single byte. -/
@[expose] def byteToBitsBE (b : Byte) : List Bool :=
  [(b.val / 128) % 2 == 1, (b.val / 64) % 2 == 1, (b.val / 32) % 2 == 1,
   (b.val / 16) % 2 == 1, (b.val / 8) % 2 == 1, (b.val / 4) % 2 == 1,
   (b.val / 2) % 2 == 1, b.val % 2 == 1]

/-- Reassemble a byte from up to 8 big-endian bits. -/
@[expose] def bitsToByteBE (bits : List Bool) : Byte :=
  ⟨(bits.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) 0) % 256,
    Nat.mod_lt _ (by decide)⟩

private theorem boolBit_eq_mod (k : ℕ) : (if (k % 2 == 1) = true then 1 else 0) = k % 2 := by
  by_cases h : k % 2 = 1
  · simp [h]
  · have h0 : k % 2 = 0 := by omega
    simp [h0]

private theorem bitsToByteBE_byteToBitsBE (b : Byte) : bitsToByteBE (byteToBitsBE b) = b := by
  apply Fin.ext
  have hb : b.val < 256 := b.isLt
  simp only [bitsToByteBE, byteToBitsBE, List.foldl_cons, List.foldl_nil, boolBit_eq_mod]
  have h1 : b.val / 128 = b.val / 64 / 2 := by rw [Nat.div_div_eq_div_mul]
  have h2 : b.val / 64 = b.val / 32 / 2 := by rw [Nat.div_div_eq_div_mul]
  have h3 : b.val / 32 = b.val / 16 / 2 := by rw [Nat.div_div_eq_div_mul]
  have h4 : b.val / 16 = b.val / 8 / 2 := by rw [Nat.div_div_eq_div_mul]
  have h5 : b.val / 8 = b.val / 4 / 2 := by rw [Nat.div_div_eq_div_mul]
  have h6 : b.val / 4 = b.val / 2 / 2 := by rw [Nat.div_div_eq_div_mul]
  have hsum :
      2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 0 + b.val / 128 % 2) + b.val / 64 % 2) +
        b.val / 32 % 2) + b.val / 16 % 2) + b.val / 8 % 2) + b.val / 4 % 2) +
        b.val / 2 % 2) + b.val % 2 = b.val := by
    have hm1 := Nat.div_add_mod b.val 2
    have hm2 := Nat.div_add_mod (b.val / 2) 2
    have hm3 := Nat.div_add_mod (b.val / 4) 2
    have hm4 := Nat.div_add_mod (b.val / 8) 2
    have hm5 := Nat.div_add_mod (b.val / 16) 2
    have hm6 := Nat.div_add_mod (b.val / 32) 2
    have hm7 := Nat.div_add_mod (b.val / 64) 2
    have hm8 : b.val / 128 % 2 = b.val / 128 := Nat.mod_eq_of_lt (by omega)
    omega
  rw [hsum, Nat.mod_eq_of_lt hb]

/-- Encode a byte string as its big-endian bit string (`8 * bs.length` bits). -/
@[expose] def bytesToBitsBE (bs : List Byte) : List Bool :=
  bs.flatMap byteToBitsBE

/-- Decode a big-endian bit string back into bytes, 8 bits at a time. -/
@[expose] def bitsToBytesBE : List Bool → List Byte
  | b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: b₅ :: b₆ :: b₇ :: rest =>
      bitsToByteBE [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇] :: bitsToBytesBE rest
  | _ => []

/-- `bitsToBytesBE` left-inverts `bytesToBitsBE`. -/
@[simp] theorem bitsToBytesBE_bytesToBitsBE (bs : List Byte) :
    bitsToBytesBE (bytesToBitsBE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    have hbyte := bitsToByteBE_byteToBitsBE b
    change bitsToBytesBE (byteToBitsBE b ++ bytesToBitsBE tl) = b :: tl
    simp only [byteToBitsBE, List.cons_append, List.nil_append, bitsToBytesBE] at hbyte ⊢
    rw [hbyte, ih]

/-- `bytesToBitsBE` is injective. -/
theorem bytesToBitsBE_injective : Function.Injective bytesToBitsBE :=
  Function.LeftInverse.injective bitsToBytesBE_bytesToBitsBE

/-- `bytesToBitsBE` produces exactly `8 * bs.length` bits. -/
@[simp] theorem bytesToBitsBE_length (bs : List Byte) :
    (bytesToBitsBE bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    change (byteToBitsBE b ++ bytesToBitsBE tl).length = 8 * (tl.length + 1)
    simp only [List.length_append, byteToBitsBE, List.length_cons, List.length_nil, ih]
    omega

/-- Fixed-width LSB-first binary bit encoding of a natural number. -/
private def natToBits (w n : ℕ) : List Bool :=
  (List.range w).map fun i => (n / 2 ^ i) % 2 == 1

/-- LSB-first binary decoding of a bit list to a natural number. -/
private def bitsToNat (bs : List Bool) : ℕ :=
  bs.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0

private theorem bitsToNat_natToBits : ∀ {w n : ℕ}, n < 2 ^ w → bitsToNat (natToBits w n) = n
  | 0, n, h => by
    simp only [pow_zero] at h
    simp only [natToBits, List.range_zero, List.map_nil, bitsToNat, List.foldr_nil]
    omega
  | w + 1, n, h => by
    have hdiv : n / 2 < 2 ^ w := by
      rw [pow_succ'] at h
      omega
    have ih := bitsToNat_natToBits hdiv
    have hshift : natToBits (w + 1) n = (n % 2 == 1) :: natToBits w (n / 2) := by
      simp only [natToBits, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero,
        Nat.div_one, Function.comp_def, pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift, bitsToNat, List.foldr_cons]
    change 2 * bitsToNat (natToBits w (n / 2)) + (if (n % 2 == 1) = true then 1 else 0) = n
    rw [ih, boolBit_eq_mod]
    omega

/-- Binary bit-string encoding of a prime-order scalar `sk : (ZMod q)ˣ`. -/
private noncomputable def encScalarZMod (q : ℕ) [Fact q.Prime] (sk : (ZMod q)ˣ) : List Bool :=
  natToBits (Nat.clog 2 (q + 1)) sk.val.val

/-- Decode a binary bit string back to a prime-order scalar `(ZMod q)ˣ`. -/
private noncomputable def decScalarZMod (q : ℕ) [Fact q.Prime] (bits : List Bool) :
    Option (ZMod q)ˣ :=
  let x : ZMod q := (bitsToNat bits : ZMod q)
  if h : x ≠ 0 then some (Units.mk0 x h) else none

private theorem decScalarZMod_encScalarZMod (q : ℕ) [Fact q.Prime] (sk : (ZMod q)ˣ) :
    decScalarZMod q (encScalarZMod q sk) = some sk := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hq.ne'⟩
  have hlt : sk.val.val < 2 ^ Nat.clog 2 (q + 1) := by
    have h1 : sk.val.val < q := ZMod.val_lt sk.val
    have h2 : q + 1 ≤ 2 ^ Nat.clog 2 (q + 1) := Nat.le_pow_clog (by decide) (q + 1)
    omega
  have hval : bitsToNat (encScalarZMod q sk) = sk.val.val := bitsToNat_natToBits hlt
  have hne : (sk.val : ZMod q) ≠ 0 := sk.ne_zero
  dsimp only [decScalarZMod]
  rw [hval, ZMod.natCast_zmod_val, dite_eq_left hne]
  exact congrArg some (Units.ext rfl)

/-- Lift RFC 9180 `DHKEMParams` (Base mode) to a word-level `KEM`. -/
noncomputable def DHKEMParams.toWordKEM {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) : KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := do
    let sk ← ProbComp.uniform (ZMod q)ˣ
    return (bytesToBitsBE (p.pkOfSk sk), encScalarZMod q sk)
  encaps pkBits := do
    let skE ← ProbComp.uniform (ZMod q)ˣ
    match p.encap (bitsToBytesBE pkBits) skE with
    | some out => return (bytesToBitsBE out.enc, bytesToBitsBE out.sharedSecret)
    | none => return ([], [])
  decaps skBits encBits :=
    (decScalarZMod q skBits).bind fun skR =>
      (p.decap (bitsToBytesBE encBits) skR).map bytesToBitsBE

/-- Lift RFC 9180 `DHKEMParams` (Auth mode) to a word-level `AuthKEM`. -/
noncomputable def DHKEMParams.toWordAuthKEM {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) : AuthKEM where
  keyGen := do
    let sk ← ProbComp.uniform (ZMod q)ˣ
    return (bytesToBitsBE (p.pkOfSk sk), encScalarZMod q sk)
  authEncap pkRBits skSBits := do
    let skE ← ProbComp.uniform (ZMod q)ˣ
    match decScalarZMod q skSBits with
    | none => return ([], [])
    | some skS =>
      match p.authEncap (bitsToBytesBE pkRBits) skS skE with
      | some out => return (bytesToBitsBE out.enc, bytesToBitsBE out.sharedSecret)
      | none => return ([], [])
  authDecap encBits skRBits pkSBits :=
    (decScalarZMod q skRBits).bind fun skR =>
      (p.authDecap (bitsToBytesBE encBits) skR (bitsToBytesBE pkSBits)).map bytesToBitsBE

/-- Exact Base-mode correctness of `DHKEMParams.toWordKEM`, proved directly from
`dhkem_decap_encap` in `Spec.lean`. -/
theorem dhkemToWordKEM_correct {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) : p.toWordKEM.Correct := by
  intro keys hkeys out hout
  simp only [DHKEMParams.toWordKEM, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hout
  obtain ⟨skR, _, rfl⟩ := hkeys
  obtain ⟨skE, _, houtEq⟩ := hout
  obtain ⟨eOut, henc, hdec⟩ := dhkem_decap_encap p hg skR skE
  simp only [bitsToBytesBE_bytesToBitsBE, henc, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at houtEq
  subst houtEq
  simp only [DHKEMParams.toWordKEM, decScalarZMod_encScalarZMod, Option.bind_some,
    bitsToBytesBE_bytesToBitsBE, hdec, Option.map_some]

/-- Exact Auth-mode correctness of `DHKEMParams.toWordAuthKEM`, proved directly from
`dhkem_authDecap_authEncap` in `Spec.lean`. -/
theorem dhkemToWordAuthKEM_correct {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) : p.toWordAuthKEM.Correct := by
  intro kr hkr ks hks out hout
  simp only [DHKEMParams.toWordAuthKEM, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkr hks hout
  obtain ⟨skR, _, rfl⟩ := hkr
  obtain ⟨skS, _, rfl⟩ := hks
  obtain ⟨skE, _, houtEq⟩ := hout
  obtain ⟨eOut, henc, hdec⟩ := dhkem_authDecap_authEncap p hg skR skS skE
  simp only [decScalarZMod_encScalarZMod, bitsToBytesBE_bytesToBitsBE, henc, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at houtEq
  subst houtEq
  simp only [DHKEMParams.toWordAuthKEM, decScalarZMod_encScalarZMod, Option.bind_some,
    bitsToBytesBE_bytesToBitsBE, hdec, Option.map_some]

/-- Decapsulation shared-secret bit-length bound for `DHKEMParams.toWordKEM`. -/
theorem dhkemToWordKEM_decaps_length_le {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (sk c ss : List Bool) (h : p.toWordKEM.decaps sk c = some ss) :
    ss.length ≤ 8 * p.nSecret := by
  simp only [DHKEMParams.toWordKEM, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨skR, _, bs, hdec, rfl⟩ := h
  simp only [DHKEMParams.decap, Option.map_eq_some_iff] at hdec
  obtain ⟨_, _, hres⟩ := hdec
  rw [← hres, bytesToBitsBE_length, DHKEMParams.extractAndExpand_length]

/-- Decapsulation shared-secret bit-length bound for `DHKEMParams.toWordAuthKEM`. -/
theorem dhkemToWordAuthKEM_decaps_length_le {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (enc skR pkS ss : List Bool)
    (h : p.toWordAuthKEM.authDecap enc skR pkS = some ss) :
    ss.length ≤ 8 * p.nSecret := by
  simp only [DHKEMParams.toWordAuthKEM, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨sk, _, bs, hdec, rfl⟩ := h
  simp only [DHKEMParams.authDecap, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at hdec
  obtain ⟨_, _, _, _, hres⟩ := hdec
  rw [← hres, bytesToBitsBE_length, DHKEMParams.extractAndExpand_length]

private theorem pkOfSk_injective {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) :
    Function.Injective p.pkOfSk := by
  intro u v h
  have hser := congrArg p.decode h
  simp only [DHKEMParams.pkOfSk, p.decode_encode, Option.some.injEq] at hser
  exact Units.ext (smul_left_injective (ZMod q) hg hser)

private theorem uniform_injective_eq_le {α β : Type} [Fintype α] [Nonempty α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (target : β) :
    Pr[(fun a => decide (f a = target)) <$> ProbComp.uniform α] ≤
      ((Fintype.card α : ℝ))⁻¹ := by
  simp only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply, PMF.uniformOfFintype_apply]
  by_cases hex : ∃ a₀ : α, f a₀ = target
  · obtain ⟨a₀, ha₀⟩ := hex
    have htsum :
        (∑' a : α, if true = decide (f a = target) then (Fintype.card α : ENNReal)⁻¹ else 0) =
          (Fintype.card α : ENNReal)⁻¹ := by
      rw [tsum_eq_single a₀]
      · simp [ha₀]
      · intro a hne
        have : f a ≠ target := fun h => hne (hf (h.trans ha₀.symm))
        simp [this]
    rw [htsum, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · have hzero :
        (∑' a : α, if true = decide (f a = target) then (Fintype.card α : ENNReal)⁻¹ else 0) =
          0 := by
      rw [tsum_eq_zero_iff]
      intro a
      have : f a ≠ target := fun h => hex ⟨a, h⟩
      simp [this]
    rw [hzero, ENNReal.toReal_zero]
    positivity

private theorem card_units_zmod_prime (q : ℕ) [Fact q.Prime] :
    (Fintype.card (ZMod q)ˣ : ℝ) = (q - 1 : ℝ) := by
  have hprime : q.Prime := Fact.out
  have h1 : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hprime]
  rw [h1, Nat.cast_sub hprime.one_le, Nat.cast_one]

/-- **Prime-order encapsulation-guessing bound for Base-mode `DHKEMParams.toWordKEM`**: when
`p.g ≠ 0` in a `ZMod q`-module with prime `q`, any fixed candidate encapsulation `c` matches a
fresh encapsulation with probability at most `(q - 1)⁻¹`. -/
theorem dhkemToWordKEM_encGuess_le {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) :
    ∀ keys ∈ (ProbComp.eval p.toWordKEM.keyGen).support, ∀ c,
      Pr[(fun out => decide (out.1 = c)) <$> p.toWordKEM.encaps keys.1] ≤ ((q - 1 : ℝ))⁻¹ := by
  intro keys hkeys c
  simp only [DHKEMParams.toWordKEM, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨skR, _, rfl⟩ := hkeys
  have heq :
      ProbComp.eval ((fun out => decide (out.1 = c)) <$>
          p.toWordKEM.encaps (bytesToBitsBE (p.pkOfSk skR))) =
        ProbComp.eval ((fun skE : (ZMod q)ˣ => decide (bytesToBitsBE (p.pkOfSk skE) = c)) <$>
          ProbComp.uniform (ZMod q)ˣ) := by
    simp only [DHKEMParams.toWordKEM, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun skE => ?_)
    obtain ⟨out, henc, _⟩ := dhkem_decap_encap p hg skR skE
    have hencOut : out.enc = p.pkOfSk skE := by
      simp only [DHKEMParams.encap, Option.map_eq_some_iff] at henc
      obtain ⟨_, _, hmk⟩ := henc
      exact congrArg DHKEMEncapOutput.enc hmk.symm
    simp only [bitsToBytesBE_bytesToBitsBE, henc, hencOut, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hinj : Function.Injective (fun skE : (ZMod q)ˣ => bytesToBitsBE (p.pkOfSk skE)) :=
    bytesToBitsBE_injective.comp (pkOfSk_injective p hg)
  change ((ProbComp.eval _) true).toReal ≤ _
  rw [heq]
  have hle := uniform_injective_eq_le hinj c
  rwa [card_units_zmod_prime q] at hle

/-- **Prime-order encapsulation-guessing bound for Auth-mode `DHKEMParams.toWordAuthKEM`**: any
fixed candidate encapsulation `c` matches a fresh authenticated encapsulation with probability at
most `(q - 1)⁻¹`. -/
theorem dhkemToWordAuthKEM_encGuess_le {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) :
    ∀ kr ∈ (ProbComp.eval p.toWordAuthKEM.keyGen).support,
      ∀ ks ∈ (ProbComp.eval p.toWordAuthKEM.keyGen).support, ∀ c,
        Pr[(fun out => decide (out.1 = c)) <$> p.toWordAuthKEM.authEncap kr.1 ks.2] ≤
          ((q - 1 : ℝ))⁻¹ := by
  intro kr hkr ks hks c
  simp only [DHKEMParams.toWordAuthKEM, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkr hks
  obtain ⟨skR, _, rfl⟩ := hkr
  obtain ⟨skS, _, rfl⟩ := hks
  have heq :
      ProbComp.eval ((fun out => decide (out.1 = c)) <$>
          p.toWordAuthKEM.authEncap (bytesToBitsBE (p.pkOfSk skR)) (encScalarZMod q skS)) =
        ProbComp.eval ((fun skE : (ZMod q)ˣ => decide (bytesToBitsBE (p.pkOfSk skE) = c)) <$>
          ProbComp.uniform (ZMod q)ˣ) := by
    simp only [DHKEMParams.toWordAuthKEM, decScalarZMod_encScalarZMod, ProbComp.eval_map,
      ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun skE => ?_)
    obtain ⟨out, henc, _⟩ := dhkem_authDecap_authEncap p hg skR skS skE
    have hencOut : out.enc = p.pkOfSk skE := by
      simp only [DHKEMParams.authEncap, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at henc
      obtain ⟨_, _, _, _, hmk⟩ := henc
      exact congrArg DHKEMEncapOutput.enc hmk.symm
    simp only [bitsToBytesBE_bytesToBitsBE, henc, hencOut, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hinj : Function.Injective (fun skE : (ZMod q)ˣ => bytesToBitsBE (p.pkOfSk skE)) :=
    bytesToBitsBE_injective.comp (pkOfSk_injective p hg)
  change ((ProbComp.eval _) true).toReal ≤ _
  rw [heq]
  have hle := uniform_injective_eq_le hinj c
  rwa [card_units_zmod_prime q] at hle

/-- Word-level key-schedule function induced by `HPKESuiteParams.keySchedule` (with empty PSK for
Base or Auth mode), returning `(bytesToBitsBE key, bytesToBitsBE baseNonce)`. -/
@[expose] def HPKESuiteParams.toWordKeySchedule (suite : HPKESuiteParams) (mode : HPKEMode)
    (ssBits infoBits : List Bool) : List Bool × List Bool :=
  match keySchedule suite mode (bitsToBytesBE ssBits) (bitsToBytesBE infoBits) [] [] with
  | some out => (bytesToBitsBE out.key, bytesToBitsBE out.baseNonce)
  | none => ([], [])

/-- Encoded `(key, baseNonce)` bit-length cap for `HPKESuiteParams.toWordKeySchedule`, proved
directly from `keySchedule_lengths` in `Spec.lean`. -/
theorem toWordKeySchedule_length_le (suite : HPKESuiteParams) (mode : HPKEMode)
    (ssBits infoBits : List Bool) :
    (encProd encBits encBits (suite.toWordKeySchedule mode ssBits infoBits)).length ≤
      16 * suite.nK + 1 + 8 * suite.nN := by
  unfold HPKESuiteParams.toWordKeySchedule
  cases hks : keySchedule suite mode (bitsToBytesBE ssBits) (bitsToBytesBE infoBits) [] [] with
  | none =>
    enc_len
  | some out =>
    obtain ⟨hk, hn, _⟩ := keySchedule_lengths hks
    have h1 : (bytesToBitsBE out.key).length = 8 * suite.nK := by simp [hk]
    have h2 : (bytesToBitsBE out.baseNonce).length = 8 * suite.nN := by simp [hn]
    enc_len [h1, h2]

/-- Lift `HPKESuiteParams.aead` from byte strings to bit strings via
`bytesToBitsBE`/`bitsToBytesBE`. -/
@[expose] def HPKESuiteParams.toWordAEAD (suite : HPKESuiteParams) :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k pt aad n :=
    bytesToBitsBE (suite.aead.encrypt (bitsToBytesBE k) (bitsToBytesBE pt)
      (bitsToBytesBE aad) (bitsToBytesBE n))
  decrypt k ct aad n :=
    (suite.aead.decrypt (bitsToBytesBE k) (bitsToBytesBE ct)
      (bitsToBytesBE aad) (bitsToBytesBE n)).map bytesToBitsBE

/-! ### 2. Checked negative attack witnesses -/

/-- Byte-level XOR-stream / CTR-mode AEAD (encrypting `pt` by XORing with `padFn key nonce`,
ignoring AAD integrity). Reusing the same `(key, nonce)` exposes `pt₁ ⊕ pt₂`. -/
@[expose] def xorStreamAead (padFn : List Byte → List Byte → List Byte) :
    NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  encrypt k pt _ n := xorBytes pt (padFn k n)
  decrypt k ct _ n := some (xorBytes ct (padFn k n))

private theorem xorBytes_xorBytes_cancel {a b c : List Byte}
    (hab : a.length = b.length) (hac : a.length ≤ c.length) :
    xorBytes (xorBytes (xorBytes a c) (xorBytes b c)) a = b := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hab
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases c with
      | nil => simp at hac
      | cons z zs =>
        simp only [List.length_cons] at hab hac
        have hrest := ih (Nat.succ.inj hab) (Nat.le_of_succ_le_succ hac)
        simp only [xorBytes_cons, List.cons.injEq]
        refine ⟨?_, hrest⟩
        rw [xorByte_comm y z, ← xorByte_assoc (xorByte x z) z y, xorByte_cancel_right,
          xorByte_comm x y, xorByte_cancel_right]

/-- Two-message HPKE nonce-reuse experiment: a faulty sender resets `seq = 0` between sealing a
known message `mFixed` and sealing the challenge message `if bit then m₁ else m₀`, invoking
`computeNonce nN baseNonce 0` twice under the same derived `(key, baseNonce)`. -/
@[expose] noncomputable def hpkeNonceReuseExp (nN : ℕ)
    (padFn : List Byte → List Byte → List Byte)
    (sampleKN : ProbComp (List Byte × List Byte))
    (mFixed m₀ m₁ aad : List Byte) (bit : Bool) : Experiment := do
  let kn ← sampleKN
  let nonce₁ := (computeNonce nN kn.2 0).getD []
  let nonce₂ := (computeNonce nN kn.2 0).getD []
  let ct₁ := (xorStreamAead padFn).encrypt kn.1 mFixed aad nonce₁
  let ct₂ := (xorStreamAead padFn).encrypt kn.1 (if bit then m₁ else m₀) aad nonce₂
  let recovered := xorBytes (xorBytes ct₁ ct₂) mFixed
  return decide (recovered = m₁)

/-- **Negative attack witness 1 (nonce-reuse / sequence-reset confidentiality break)**: resetting
`seq = 0` on a stream/CTR AEAD lets an adversary recover the exact challenge plaintext from
`ct₁ ⊕ ct₂ ⊕ mFixed` and win `IND-CPA`/`IND-CCA` with **exact `Experiment.advantage = 1`**. -/
theorem hpke_nonceReuse_attack_advantage_one {nN : ℕ}
    (padFn : List Byte → List Byte → List Byte)
    (sampleKN : ProbComp (List Byte × List Byte))
    {mFixed m₀ m₁ aad : List Byte}
    (hLen₀ : mFixed.length = m₀.length) (hLen₁ : mFixed.length = m₁.length)
    (hne : m₀ ≠ m₁)
    (hSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      kn.2.length = nN ∧ mFixed.length ≤ (padFn kn.1 kn.2).length) :
    Experiment.advantage (hpkeNonceReuseExp nN padFn sampleKN mFixed m₀ m₁ aad false)
      (hpkeNonceReuseExp nN padFn sampleKN mFixed m₀ m₁ aad true) = 1 := by
  have hFalse : ProbComp.eval (hpkeNonceReuseExp nN padFn sampleKN mFixed m₀ m₁ aad false) =
      PMF.pure false := by
    simp only [hpkeNonceReuseExp, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure]
    have hcongr :
        (ProbComp.eval sampleKN).bind (fun kn =>
          PMF.pure (decide (xorBytes (xorBytes
            ((xorStreamAead padFn).encrypt kn.1 mFixed aad ((computeNonce nN kn.2 0).getD []))
            ((xorStreamAead padFn).encrypt kn.1 m₀ aad ((computeNonce nN kn.2 0).getD [])))
            mFixed = m₁))) =
        (ProbComp.eval sampleKN).bind (fun _ => PMF.pure false) := by
      refine PMF.bind_congr_on_support _ _ _ fun kn hkn => ?_
      obtain ⟨hnLen, hpadLen⟩ := hSupp kn hkn
      rw [computeNonce_zero hnLen]
      simp only [Option.getD_some, xorStreamAead, xorBytes_xorBytes_cancel hLen₀ hpadLen,
        decide_eq_false_iff_not.mpr hne]
    rw [hcongr, PMF.bind_const]
  have hTrue : ProbComp.eval (hpkeNonceReuseExp nN padFn sampleKN mFixed m₀ m₁ aad true) =
      PMF.pure true := by
    simp only [hpkeNonceReuseExp, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    have hcongr :
        (ProbComp.eval sampleKN).bind (fun kn =>
          PMF.pure (decide (xorBytes (xorBytes
            ((xorStreamAead padFn).encrypt kn.1 mFixed aad ((computeNonce nN kn.2 0).getD []))
            ((xorStreamAead padFn).encrypt kn.1 m₁ aad ((computeNonce nN kn.2 0).getD [])))
            mFixed = m₁))) =
        (ProbComp.eval sampleKN).bind (fun _ => PMF.pure true) := by
      refine PMF.bind_congr_on_support _ _ _ fun kn hkn => ?_
      obtain ⟨hnLen, hpadLen⟩ := hSupp kn hkn
      rw [computeNonce_zero hnLen]
      simp only [Option.getD_some, xorStreamAead, xorBytes_xorBytes_cancel hLen₁ hpadLen,
        decide_true]
    rw [hcongr, PMF.bind_const]
  rw [← NNReal.coe_inj, Experiment.coe_advantage]
  change |((ProbComp.eval _) true).toReal - ((ProbComp.eval _) true).toReal| = (1 : ℝ)
  rw [hFalse, hTrue]
  simp

/-- Broken `KeySchedule` omitting `mode.toByte` from `key_schedule_context`. -/
@[expose] def keyScheduleNoMode (suite : HPKESuiteParams) (_mode : HPKEMode)
    (sharedSecret info psk pskId : List Byte) : Option KeyScheduleOutput := do
  let sid := suite.suiteId
  let pskIdHash := labeledExtract suite.kdf sid [] HPKELabel.pskIdHash.toBytes pskId
  let infoHash := labeledExtract suite.kdf sid [] HPKELabel.infoHash.toBytes info
  let ctx := pskIdHash ++ infoHash
  let secret := labeledExtract suite.kdf sid sharedSecret HPKELabel.secret.toBytes psk
  let key ← labeledExpand suite.kdf sid secret HPKELabel.key.toBytes ctx suite.nK
  let baseNonce ← labeledExpand suite.kdf sid secret HPKELabel.baseNonce.toBytes ctx suite.nN
  let exporterSecret ←
    labeledExpand suite.kdf sid secret HPKELabel.exp.toBytes ctx suite.kdf.nH
  return ⟨key, baseNonce, exporterSecret⟩

/-- Broken `KeySchedule` omitting `info_hash` from `key_schedule_context`. -/
@[expose] def keyScheduleNoInfo (suite : HPKESuiteParams) (mode : HPKEMode)
    (sharedSecret _info psk pskId : List Byte) : Option KeyScheduleOutput := do
  let sid := suite.suiteId
  let pskIdHash := labeledExtract suite.kdf sid [] HPKELabel.pskIdHash.toBytes pskId
  let ctx := mode.toByte :: pskIdHash
  let secret := labeledExtract suite.kdf sid sharedSecret HPKELabel.secret.toBytes psk
  let key ← labeledExpand suite.kdf sid secret HPKELabel.key.toBytes ctx suite.nK
  let baseNonce ← labeledExpand suite.kdf sid secret HPKELabel.baseNonce.toBytes ctx suite.nN
  let exporterSecret ←
    labeledExpand suite.kdf sid secret HPKELabel.exp.toBytes ctx suite.kdf.nH
  return ⟨key, baseNonce, exporterSecret⟩

/-- **Negative attack witness 2 (missing `mode` binding cross-mode collision)**: dropping
`mode.toByte` from `key_schedule_context` yields identical `(key, baseNonce, exporterSecret)`
across `.modeBase` and `.modeAuth`, whereas RFC 9180's `keyScheduleContext` strictly separates
them (`keyScheduleContext_injective`). -/
theorem hpke_missingModeBinding_collision (suite : HPKESuiteParams)
    (sharedSecret info psk pskId : List Byte) :
    keyScheduleNoMode suite .modeBase sharedSecret info psk pskId =
        keyScheduleNoMode suite .modeAuth sharedSecret info psk pskId ∧
      keyScheduleContext suite .modeBase info pskId ≠
        keyScheduleContext suite .modeAuth info pskId := by
  refine ⟨rfl, fun h => ?_⟩
  have hmode := (keyScheduleContext_injective suite h).1
  cases hmode

/-- **Negative attack witness 3 (missing `info` binding cross-context collision)**: omitting
`info_hash` from `key_schedule_context` derives identical keys for any two distinct contexts
`info₁ ≠ info₂` (even when `labeledExtract` separates their hashes). -/
theorem hpke_missingInfoBinding_collision (suite : HPKESuiteParams) (mode : HPKEMode)
    (sharedSecret psk pskId info₁ info₂ : List Byte)
    (hSep : labeledExtract suite.kdf suite.suiteId [] HPKELabel.infoHash.toBytes info₁ ≠
      labeledExtract suite.kdf suite.suiteId [] HPKELabel.infoHash.toBytes info₂) :
    keyScheduleNoInfo suite mode sharedSecret info₁ psk pskId =
        keyScheduleNoInfo suite mode sharedSecret info₂ psk pskId ∧
      keyScheduleContext suite mode info₁ pskId ≠
        keyScheduleContext suite mode info₂ pskId := by
  refine ⟨rfl, fun h => hSep (keyScheduleContext_injective suite h).2.2⟩

/-! ### 3. Concrete finite non-vacuity witnesses (`ZMod 7` and strict oracle-PPT adversary) -/

private def toyKDF : HPKEKDF where
  nH := 2
  extract salt ikm :=
    let s := salt.foldl (fun a b => (a + b.val) % 256) 0
    let k := ikm.foldl (fun a b => (a + 3 * b.val) % 256) 1
    [⟨s % 256, Nat.mod_lt _ (by decide)⟩, ⟨k % 256, Nat.mod_lt _ (by decide)⟩]
  extract_length _ _ := rfl
  expand prk info L :=
    (List.range L).map fun i =>
      ⟨(prk.length + info.length + i) % 256, Nat.mod_lt _ (by decide)⟩
  expand_length _ _ _ := by simp

private def toyDHKEM : DHKEMParams 7 (ZMod 7) where
  kemId := 1
  kemId_lt := by decide
  kdf := toyKDF
  nSecret := 2
  nSecret_lt := by decide
  g := 1
  encode x := [⟨x.val, lt_trans (ZMod.val_lt x) (by decide)⟩]
  decode
    | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
    | _ => none
  decode_encode x := by
    have hx : x.val < 7 := ZMod.val_lt x
    simp [hx]
  encodeShared x := [⟨x.val, lt_trans (ZMod.val_lt x) (by decide)⟩]

private def toyPadFn (k n : List Byte) : List Byte :=
  [k.headD 0, n.headD 0]

private def toySuite : HPKESuiteParams where
  kemId := 1
  kemId_lt := by decide
  kdfId := 1
  kdfId_lt := by decide
  aeadId := 1
  aeadId_lt := by decide
  kdf := toyKDF
  nH_lt := by decide
  nK := 2
  nK_lt := by decide
  nN := 2
  nN_lt := by decide
  aead := xorStreamAead toyPadFn

section ToyWitness

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-vacuity witness for `hpkeBase_indCca2_adv_le`, `dhkemToWordKEM_encGuess_le`, and
`toWordKeySchedule_length_le` over `ZMod 7` in the non-trivial regime `2 * q₁ * γ = 1/3 < 1`. -/
private example :
    let E := toyDHKEM.toWordKEM
    let ks := toySuite.toWordKeySchedule .modeBase
    let aead := toySuite.toWordAEAD
    let sampleSS : ProbComp (List Bool) := pure (List.replicate 16 false)
    let sampleKN : ProbComp (List Bool × List Bool) :=
      pure (List.replicate 16 false, List.replicate 16 false)
    let A : HPKEBaseCCAAdv :=
      { choose := fun pk => do
          let _ ← ProbOracleComp.query ((), encHPKEBaseQuery ⟨pk, [], [], []⟩)
          return ⟨[false], [true], [], [], []⟩
        guess := fun _ _ _ => pure false }
    (2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) < 1) ∧
      Experiment.advantage (hpkeBaseIndCca2Exp E ks aead (fun _ _ => true) A false)
          (hpkeBaseIndCca2Exp E ks aead (fun _ _ => true) A true) ≤
        2 * Experiment.advantage
            (kemIndCcaExp E sampleSS (hpkeBaseKemRed ks aead (fun _ _ => true) 16 A) false)
            (kemIndCcaExp E sampleSS (hpkeBaseKemRed ks aead (fun _ _ => true) 16 A) true) +
          2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) +
          2 * Experiment.advantage
            (kdfPrfExp ks sampleSS sampleKN
              (hpkeBaseKdfRed E ks aead (fun _ _ => true) 49 A) false)
            (kdfPrfExp ks sampleSS sampleKN
              (hpkeBaseKdfRed E ks aead (fun _ _ => true) 49 A) true) +
          Experiment.advantage
            (aeadIndCcaExp aead sampleKN (fun _ _ => true)
              (hpkeBaseAeadRed E ks sampleKN aead 16 A) false)
            (aeadIndCcaExp aead sampleKN (fun _ _ => true)
              (hpkeBaseAeadRed E ks sampleKN aead 16 A) true) := by
  refine ⟨by norm_num, ?_⟩
  have hEnc : ∀ keys ∈ (ProbComp.eval toyDHKEM.toWordKEM.keyGen).support, ∀ c,
      Pr[(fun out => decide (out.1 = c)) <$> toyDHKEM.toWordKEM.encaps keys.1] ≤
        (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by
    intro keys hkeys c
    have h := dhkemToWordKEM_encGuess_le toyDHKEM (by decide) keys hkeys c
    simpa [show ((7 : ℝ) - 1)⁻¹ = (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) by norm_num] using h
  simpa only [Nat.cast_one] using
    hpkeBase_indCca2_adv_le toyDHKEM.toWordKEM (dhkemToWordKEM_correct toyDHKEM (by decide))
    (pure (List.replicate 16 false)) (pure (List.replicate 16 false, List.replicate 16 false))
    (toySuite.toWordKeySchedule .modeBase) toySuite.toWordAEAD (fun _ _ => true)
    ⟨fun pk => do
        let _ ← ProbOracleComp.query ((), encHPKEBaseQuery ⟨pk, [], [], []⟩)
        return ⟨[false], [true], [], [], []⟩,
      fun _ _ _ => pure false⟩
    (q₁ := 1) (ssLen := 16) (knCap := 49) (pad := 16) (γ := (6 : ℝ≥0)⁻¹)
    (fun pk => ProbOracleComp.IsQueryBounded.query_bind_pure _ _)
    hEnc
    (fun sk c ss h => by
      simpa [toyDHKEM] using dhkemToWordKEM_decaps_length_le toyDHKEM sk c ss h)
    (fun ss info => by
      simpa [toySuite] using toWordKeySchedule_length_le toySuite .modeBase ss info)
    (fun kn hkn => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkn
      subst hkn
      decide)
    (fun k ct aad n m hm => by
      simp only [HPKESuiteParams.toWordAEAD, toySuite, xorStreamAead, Option.map_some,
        Option.some.injEq] at hm
      subst hm
      simp only [bytesToBitsBE_length, xorBytes, List.length_zipWith, toyPadFn, List.length_cons,
        List.length_nil]
      omega)

/-- Non-vacuity witness for `hpkeAuth_indCca2_adv_le` and `dhkemToWordAuthKEM_encGuess_le` on
`toyDHKEM.toWordAuthKEM` over `ZMod 7` in the non-trivial regime `2 * q₁ * γ = 1/3 < 1`. -/
private example :
    let K := toyDHKEM.toWordAuthKEM
    let ks := toySuite.toWordKeySchedule .modeAuth
    let aead := toySuite.toWordAEAD
    let sampleSS : ProbComp (List Bool) := pure (List.replicate 16 false)
    let sampleKN : ProbComp (List Bool × List Bool) :=
      pure (List.replicate 16 false, List.replicate 16 false)
    let A : HPKEAuthCCAAdv :=
      { choose := fun pub => do
          let _ ← ProbOracleComp.query ((), encHPKEAuthQuery ⟨pub.pkS, pub.pkR, [], [], []⟩)
          return ⟨[false], [true], [], [], []⟩
        guess := fun _ _ _ => pure false }
    (2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) < 1) ∧
      Experiment.advantage (hpkeAuthIndCca2Exp K ks aead (fun _ _ => true) A false)
          (hpkeAuthIndCca2Exp K ks aead (fun _ _ => true) A true) ≤
        2 * Experiment.advantage
            (authKemInsiderCcaExp K sampleSS
              (hpkeAuthKemRed ks aead (fun _ _ => true) 16 16 A) false)
            (authKemInsiderCcaExp K sampleSS
              (hpkeAuthKemRed ks aead (fun _ _ => true) 16 16 A) true) +
          2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) +
          2 * Experiment.advantage
            (kdfPrfExp ks sampleSS sampleKN
              (hpkeBaseKdfRed K.toEffectiveKEM ks aead (fun _ _ => true) 49
                (hpkeAuthToBaseAdv 16 A)) false)
            (kdfPrfExp ks sampleSS sampleKN
              (hpkeBaseKdfRed K.toEffectiveKEM ks aead (fun _ _ => true) 49
                (hpkeAuthToBaseAdv 16 A)) true) +
          Experiment.advantage
            (aeadIndCcaExp aead sampleKN (fun _ _ => true)
              (hpkeBaseAeadRed K.toEffectiveKEM ks sampleKN aead 16
                (hpkeAuthToBaseAdv 16 A)) false)
            (aeadIndCcaExp aead sampleKN (fun _ _ => true)
              (hpkeBaseAeadRed K.toEffectiveKEM ks sampleKN aead 16
                (hpkeAuthToBaseAdv 16 A)) true) := by
  refine ⟨by norm_num, ?_⟩
  have hEnc : ∀ kr ∈ (ProbComp.eval toyDHKEM.toWordAuthKEM.keyGen).support,
      ∀ ksKey ∈ (ProbComp.eval toyDHKEM.toWordAuthKEM.keyGen).support, ∀ c,
      Pr[(fun out => decide (out.1 = c)) <$> toyDHKEM.toWordAuthKEM.authEncap kr.1 ksKey.2] ≤
        (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by
    intro kr hkr ksKey hks c
    have h := dhkemToWordAuthKEM_encGuess_le toyDHKEM (by decide) kr hkr ksKey hks c
    simpa [show ((7 : ℝ) - 1)⁻¹ = (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) by norm_num] using h
  simpa only [Nat.cast_one] using
    hpkeAuth_indCca2_adv_le toyDHKEM.toWordAuthKEM (dhkemToWordAuthKEM_correct toyDHKEM (by decide))
      (pure (List.replicate 16 false)) (pure (List.replicate 16 false, List.replicate 16 false))
      (toySuite.toWordKeySchedule .modeAuth) toySuite.toWordAEAD (fun _ _ => true)
      ⟨fun pub => do
          let _ ← ProbOracleComp.query ((), encHPKEAuthQuery ⟨pub.pkS, pub.pkR, [], [], []⟩)
          return ⟨[false], [true], [], [], []⟩,
        fun _ _ _ => pure false⟩
      (q₁ := 1) (ssLen := 16) (knCap := 49) (pad := 16) (γ := (6 : ℝ≥0)⁻¹)
      (fun pub => ProbOracleComp.IsQueryBounded.query_bind_pure _ _)
      hEnc
      (fun enc skR pkS ss h => by
        simpa [toyDHKEM] using dhkemToWordAuthKEM_decaps_length_le toyDHKEM enc skR pkS ss h)
      (fun ss info => by
        simpa [toySuite] using toWordKeySchedule_length_le toySuite .modeAuth ss info)
      (fun kn hkn => by
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkn
        subst hkn
        decide)
      (fun k ct aad n m hm => by
        simp only [HPKESuiteParams.toWordAEAD, toySuite, xorStreamAead, Option.map_some,
          Option.some.injEq] at hm
        subst hm
        simp only [bytesToBitsBE_length, xorBytes, List.length_zipWith, toyPadFn, List.length_cons,
          List.length_nil]
        omega)

/-- Non-vacuity witness for `hpkeAuth_senderAuth_adv_le` on
`toyDHKEM.toWordAuthKEM` over `ZMod 7`. -/
private example :
    let K := toyDHKEM.toWordAuthKEM
    let ks := toySuite.toWordKeySchedule .modeAuth
    let aead := toySuite.toWordAEAD
    let sampleSS : ProbComp (List Bool) := pure (List.replicate 16 false)
    let sampleKN : ProbComp (List Bool × List Bool) :=
      pure (List.replicate 16 false, List.replicate 16 false)
    let A : HPKEAuthSenderAdv :=
      { choose := fun _ _ => pure ⟨[false], [], [], []⟩
        forge := fun _ enc ct => pure ⟨enc, [], [], ct⟩ }
    K.Correct ∧
      Experiment.succProbability (hpkeAuthSenderAuthExp K ks aead A) ≤
        Experiment.advantage
            (authKemOutsiderAuthExp K sampleSS (hpkeAuthSenderKemRed ks aead 16 A) false)
            (authKemOutsiderAuthExp K sampleSS (hpkeAuthSenderKemRed ks aead 16 A) true) +
          Experiment.advantage
            (kdfPrfExp ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead 49 A) false)
            (kdfPrfExp ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead 49 A) true) +
          Experiment.advantage
            (kdfPrfExp ks sampleSS sampleKN
              (hpkeAuthSenderKdfRedFresh K ks sampleSS aead 49 A) false)
            (kdfPrfExp ks sampleSS sampleKN
              (hpkeAuthSenderKdfRedFresh K ks sampleSS aead 49 A) true) +
          Experiment.succProbability
            (aeadIntCtxtExp aead sampleKN (hpkeAuthSenderAeadRedSame K A)) +
          Experiment.succProbability (aeadFreshIntCtxtExp aead sampleKN
            (hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A)) +
          Experiment.succProbability (aeadFreshIntCtxtExp aead sampleKN
            (hpkeAuthSenderAeadRedFreshEnc K ks sampleSS aead A)) := by
  refine ⟨dhkemToWordAuthKEM_correct toyDHKEM (by decide), ?_⟩
  refine hpkeAuth_senderAuth_adv_le toyDHKEM.toWordAuthKEM
    (pure (List.replicate 16 false)) (pure (List.replicate 16 false, List.replicate 16 false))
    (toySuite.toWordKeySchedule .modeAuth) toySuite.toWordAEAD _ (ssLen := 16) (knCap := 49)
    (fun enc sk pk ss h => by
      simpa [toyDHKEM] using dhkemToWordAuthKEM_decaps_length_le toyDHKEM enc sk pk ss h)
    (fun ss hss => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hss
      subst hss
      decide)
    (fun ss info => by
      simpa [toySuite] using toWordKeySchedule_length_le toySuite .modeAuth ss info)
    (fun kn hkn => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkn
      subst hkn
      decide)

end ToyWitness

/-- Non-vacuity witness for `hpke_nonceReuse_attack_advantage_one` and
`hpke_missingModeBinding_collision` on `toySuite`. -/
private example :
    Experiment.advantage
        (hpkeNonceReuseExp 2 toyPadFn (pure ([1, 2], [3, 4])) [5, 6] [7, 8] [9, 10] [] false)
        (hpkeNonceReuseExp 2 toyPadFn (pure ([1, 2], [3, 4])) [5, 6] [7, 8] [9, 10] [] true) = 1 ∧
      keyScheduleContext toySuite .modeBase [1] [] ≠
        keyScheduleContext toySuite .modeAuth [1] [] :=
  ⟨hpke_nonceReuse_attack_advantage_one toyPadFn (pure ([1, 2], [3, 4]))
      rfl rfl (by decide) (fun kn hkn => by
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkn
        subst hkn
        exact ⟨rfl, by decide⟩),
    (hpke_missingModeBinding_collision toySuite [1] [1] [] []).2⟩

/-- Non-vacuity witness for `isOraclePPTOn_hpkeBaseKemRed` on a concrete 1-query strict
oracle-PPT adversary. -/
private example :
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss info => (ss, info)
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun _ pt _ _ => pt
        decrypt := fun _ ct _ _ => some ct }
    let A : HPKEBaseCCAAdv :=
      { choose := fun pk => do
          let _ ← List.take 8 <$> ProbOracleComp.query ((), encHPKEBaseQuery ⟨pk, [], [], []⟩)
          return ⟨[false], [true], [], [], []⟩
        guess := fun _ _ _ => pure false }
    IsOraclePPTOn encKEMChallengeBits encBool (hpkeBaseKemRed ks aead (fun _ _ => true) 8 A) := by
  refine isOraclePPTOn_hpkeBaseKemRed (fun ss info => (ss, info))
    ⟨fun _ pt _ _ => pt, fun _ ct _ _ => some ct⟩ (fun _ _ => true) 8 _
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by dsimp only; realize_ppt) (by dsimp only; realize_ppt)

end Cslib.Crypto.Protocols.HPKE
