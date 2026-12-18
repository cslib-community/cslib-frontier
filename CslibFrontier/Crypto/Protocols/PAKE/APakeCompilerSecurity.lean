/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.OQUAKESecurity
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# PAKE-to-aPAKE (`PC` Password Confirmation) Compiler Security

Original concrete finite-type and random-oracle-model (ROM) formalization of the
symmetric-PAKE-to-aPAKE Password Confirmation (`PC`) compiler, following
`draft-vos-cfrg-pqpake.md` (commit `b07674277361`), §7.1 (`apake-transform`, `pwconf`), §10.5
(`verifier-compromise`), and §A.3 (`params-oquakeplus`). No correspondence to a numbered theorem
of uninspected background papers is claimed.

* **`PC` exchange (§7.1.1–§7.1.2):** `SeededKEM` models deterministic
  `KEM.DeriveKeyPair(DeriveKEMSeed(seed, kem_blind))` on `Cslib.Crypto.KEM`, with
  `pcEncryptPayload`/`pcDecryptPayload` masking `(ct, kem_blind)` via XOR (`+`) and
  `pcChallenge`, `pcRespond`, `pcVerify` satisfying exact completeness (`pc_honest_complete`).
* **Exact OTP masking (`pc_encC_uniform_of_uniform_otp`):** Under a uniform OTP mask from
  `KDF(SK, "OTP")`, `enc_c = (ct || kem_blind) ⊕ r` is identically uniform independently of
  `(ct, kem_blind)` (§7.1.2).
* **Pre-compromise security (ideal uniform `SK ← U(BitString bSk)`):** In a domain-separated lazy
  ROM (`tagOtp`, `tagPc`, `bCt + bBlind ≤ w`, `bKc + bKc + bKey ≤ w`), session-key
  indistinguishability holds with advantage `≤ qMax / 2 ^ bSk` (`apake_preCompromise_keyInd_le`),
  and forging `client_confirm` or `server_confirm` succeeds with probability
  `≤ qMax / 2 ^ bSk + 1 / 2 ^ bKc` (`apake_preCompromise_auth_le`; `(qMax + 1) / 2 ^ bKc` when
  `bKc ≤ bSk`).
* **Post-compromise security (stolen server verifier `(v, pk, kem_blind)` and known `SK`, §7.1 &
  §10.5):** Even with the full verifier leaked and `SK` completely known, session-key secrecy
  reduces to confirmation KEM `IND-CPA` (`apake_postCompromise_keyInd_le`:
  `Adv ≤ indCpaAdvantage + qMax / |K|`) and client impersonation (`server_confirm` forgery)
  succeeds with probability `≤ indCpaAdvantage + qMax / |K| + 1 / 2 ^ bKc`
  (`apake_postCompromise_clientAuth_le`), both with uniform strict-PPT certificates. Multi-session
  UC/QROM extraction is outside scope.

## References

* `draft-vos-cfrg-pqpake.md` (commit `b07674277361`), §7.1, §10.5, §A.3.
* Background literature: `TEMPO` (locator not verified), `LLH24` (locator not verified), `Gu24`
  (locator not verified), `ABJ25` (locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.APakeCompiler

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PAKE.OQUAKE
open scoped ENNReal NNReal

/-! ### Section 1: Seeded Confirmation KEM and `PC` Exchange (§7.1) -/

/-- Deterministically seeded KEM (§7.1.1–§7.1.2) supporting
`KEM.DeriveKeyPair(DeriveKEMSeed(seed, kem_blind))`. -/
structure SeededKEM (Seed Blind PK SK CT K : Type) where
  /-- Derive a KEM seed from client `seed` and `kem_blind` (`DeriveKEMSeed`). -/
  deriveKemSeed : Seed → Blind → Seed
  /-- Deterministic key pair derivation (`KEM.DeriveKeyPair`). -/
  deriveKeyPair : Seed → PK × SK
  /-- Probabilistic encapsulation under `pk`. -/
  encaps : PK → ProbComp (CT × K)
  /-- Deterministic decapsulation under `sk`. -/
  decaps : SK → CT → Option K

namespace SeededKEM

/-- View a `SeededKEM` at fixed `kemBlind` and `sampleSeed` as a `Cslib.Crypto.KEM` (§7.1.1). -/
def toKEMForBlind {Seed Blind PK SK CT K : Type} (S : SeededKEM Seed Blind PK SK CT K)
    (sampleSeed : ProbComp Seed) (kemBlind : Blind) : KEM PK SK CT K where
  keyGen := (fun seed => S.deriveKeyPair (S.deriveKemSeed seed kemBlind)) <$> sampleSeed
  encaps := S.encaps
  decaps := S.decaps

/-- Decapsulation correctness of `SeededKEM` for a fixed `seed` and `kemBlind`. -/
def CorrectFor {Seed Blind PK SK CT K : Type} (S : SeededKEM Seed Blind PK SK CT K)
    (seed : Seed) (kemBlind : Blind) : Prop :=
  let keys := S.deriveKeyPair (S.deriveKemSeed seed kemBlind)
  ∀ ct k, (ct, k) ∈ (ProbComp.eval (S.encaps keys.1)).support → S.decaps keys.2 ct = some k

end SeededKEM

/-- Registered server verifier `(v, pk, kem_blind)` (§7.1.1). -/
structure Verifier (V PK : Type) (bBlind : ℕ) where
  /-- Symmetric PAKE verifier `v`. -/
  v : V
  /-- Client's confirmation KEM public key `pk`. -/
  pk : PK
  /-- Blinding value `kem_blind`. -/
  kemBlind : BitString bBlind

/-- Password confirmation challenge `(enc_c, client_confirm)` sent by server (`PC.Challenge`). -/
structure PCChallenge (bCt bBlind bKc : ℕ) where
  /-- OTP-encrypted `(ct || kem_blind)`. -/
  encC : BitString (bCt + bBlind)
  /-- Server-to-client confirmation tag `client_confirm`. -/
  clientConfirm : BitString bKc
  deriving DecidableEq

/-- Opaque server state `(server_confirm, server_key)` held between `PC.Challenge` and
`PC.Verify` (§7.1.2). -/
structure PCServerState (bKc bKey : ℕ) where
  /-- Expected client confirmation tag `server_confirm`. -/
  serverConfirm : BitString bKc
  /-- Candidate session key `server_key` (released only after `PC.Verify` succeeds). -/
  serverKey : BitString bKey
  deriving DecidableEq

/-- Client output `(client_key, server_confirm)` of `PC.Respond` (§7.1.2). -/
structure PCClientOutput (bKc bKey : ℕ) where
  /-- Client output session key `client_key`. -/
  clientKey : BitString bKey
  /-- Client confirmation response `server_confirm`. -/
  serverConfirm : BitString bKc
  deriving DecidableEq

/-- Encrypt `(ct, kem_blind)` with OTP mask `otpPad`: `enc_c = (ct || kem_blind) ⊕ otpPad`. -/
def pcEncryptPayload {bCt bBlind : ℕ} (ct : BitString bCt) (kemBlind : BitString bBlind)
    (otpPad : BitString (bCt + bBlind)) : BitString (bCt + bBlind) :=
  Fin.append ct kemBlind + otpPad

/-- Decrypt `enc_c` with OTP mask `otpPad`, splitting back into `(ct, kem_blind)`. -/
def pcDecryptPayload {bCt bBlind : ℕ} (encC otpPad : BitString (bCt + bBlind)) :
    BitString bCt × BitString bBlind :=
  let plain := encC + otpPad
  (BitString.fstBits plain, BitString.sndBits plain)

/-- Exact round-trip correctness of `pcEncryptPayload` and `pcDecryptPayload`. -/
@[simp, scoped grind =] theorem pcDecryptPayload_pcEncryptPayload {bCt bBlind : ℕ}
    (ct : BitString bCt) (kemBlind : BitString bBlind) (otpPad : BitString (bCt + bBlind)) :
    pcDecryptPayload (pcEncryptPayload ct kemBlind otpPad) otpPad = (ct, kemBlind) := by
  simp only [pcDecryptPayload, pcEncryptPayload, BitString.add_cancel_right,
    BitString.fstBits_append, BitString.sndBits_append]

/-- `PC.Challenge` (§7.1.2) evaluated with explicit OTP pad `otpPad` and confirmation KDF. -/
def pcChallenge {Seed PK SK K : Type} {bCt bBlind bKc bKey : ℕ}
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (pk : PK) (kemBlind : BitString bBlind) (otpPad : BitString (bCt + bBlind))
    (kdfPc : BitString (bCt + bBlind) → K → BitString bKc × BitString bKc × BitString bKey) :
    ProbComp (PCServerState bKc bKey × PCChallenge bCt bBlind bKc) := do
  let enc ← S.encaps pk
  let encC := pcEncryptPayload enc.1 kemBlind otpPad
  let (clientConfirm, serverConfirm, serverKey) := kdfPc encC enc.2
  return (⟨serverConfirm, serverKey⟩, ⟨encC, clientConfirm⟩)

/-- `PC.Respond` (§7.1.2): decrypts `(ct, kem_blind)`, re-derives `sk`, decapsulates `ct`, checks
`client_confirm`, and returns `some (client_key, server_confirm)` or `none` on abort. -/
def pcRespond {Seed PK SK K : Type} {bCt bBlind bKc bKey : ℕ}
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (seed : Seed) (otpPad : BitString (bCt + bBlind))
    (kdfPc : BitString (bCt + bBlind) → K → BitString bKc × BitString bKc × BitString bKey)
    (ch : PCChallenge bCt bBlind bKc) : Option (PCClientOutput bKc bKey) :=
  let (ct, kemBlind) := pcDecryptPayload ch.encC otpPad
  let keys := S.deriveKeyPair (S.deriveKemSeed seed kemBlind)
  match S.decaps keys.2 ct with
  | none => none
  | some k =>
    let (clientConfirm, serverConfirm, clientKey) := kdfPc ch.encC k
    if clientConfirm = ch.clientConfirm then some ⟨clientKey, serverConfirm⟩ else none

/-- `PC.Verify` (§7.1.2): checks `state.serverConfirm = serverConfirmTarget` before releasing
`state.serverKey`. -/
def pcVerify {bKc bKey : ℕ} (st : PCServerState bKc bKey) (serverConfirmTarget : BitString bKc) :
    Option (BitString bKey) :=
  if st.serverConfirm = serverConfirmTarget then some st.serverKey else none

/-- Exact honest completeness of `PC.Challenge` → `PC.Respond` → `PC.Verify`: under KEM correctness,
both parties accept and output the identical session key. -/
theorem pc_honest_complete {Seed PK SK K : Type} {bCt bBlind bKc bKey : ℕ}
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (seed : Seed) (kemBlind : BitString bBlind) (hcorr : S.CorrectFor seed kemBlind)
    (otpPad : BitString (bCt + bBlind))
    (kdfPc : BitString (bCt + bBlind) → K → BitString bKc × BitString bKc × BitString bKey)
    (st : PCServerState bKc bKey) (ch : PCChallenge bCt bBlind bKc)
    (hmem : (st, ch) ∈ (ProbComp.eval
      (pcChallenge S (S.deriveKeyPair (S.deriveKemSeed seed kemBlind)).1 kemBlind otpPad
        kdfPc)).support) :
    ∃ out : PCClientOutput bKc bKey,
      pcRespond S seed otpPad kdfPc ch = some out ∧
      pcVerify st out.serverConfirm = some out.clientKey := by
  simp only [pcChallenge, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  obtain ⟨⟨ct, k⟩, hsupp, hpair⟩ := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have hdec := hcorr ct k hsupp
  rcases hkdf : kdfPc (pcEncryptPayload ct kemBlind otpPad) k with ⟨cc, sc, key⟩
  refine ⟨⟨key, sc⟩, ?_, ?_⟩
  · simp only [pcRespond, pcDecryptPayload_pcEncryptPayload, hdec, hkdf, ↓reduceIte]
  · simp only [pcVerify, ↓reduceIte]

/-! ### Section 2: Exact OTP Masking of `(ct, kem_blind)` (§7.1.2) -/

/-- **Exact OTP masking (§7.1.2):** when `otpPad` is uniform on `BitString (bCt + bBlind)`,
`enc_c = (ct || kem_blind) ⊕ otpPad` is identically uniform, hiding both `ct` and `kem_blind`. -/
theorem pc_encC_uniform_of_uniform_otp {bCt bBlind : ℕ}
    (ct : BitString bCt) (kemBlind : BitString bBlind) :
    (PMF.uniformOfFintype (BitString (bCt + bBlind))).map (pcEncryptPayload ct kemBlind) =
      PMF.uniformOfFintype (BitString (bCt + bBlind)) :=
  PMF.uniformOfFintype_map_add_left (Fin.append ct kemBlind)

/-- Distinct `(ct, kem_blind)` pairs induce identical `enc_c` distributions under a uniform OTP
mask (preventing offline KEM-key-derivation timing attacks, §7.1.2). -/
theorem pc_encC_indep_of_payload {bCt bBlind : ℕ}
    (ct₀ ct₁ : BitString bCt) (blind₀ blind₁ : BitString bBlind) :
    (PMF.uniformOfFintype (BitString (bCt + bBlind))).map (pcEncryptPayload ct₀ blind₀) =
      (PMF.uniformOfFintype (BitString (bCt + bBlind))).map (pcEncryptPayload ct₁ blind₁) := by
  rw [pc_encC_uniform_of_uniform_otp, pc_encC_uniform_of_uniform_otp]

/-! ### Section 3: Domain-Separated ROM and Pre-Compromise `PC` Security (§7.1) -/

/-- Domain-separation tag for `KDF(SK, "OTP")` (§7.1.2). -/
def tagOtp : List Bool := [false]
/-- Domain-separation tag for `KDF(SK, "PC" || th || enc_c || k)` (§7.1.2). -/
def tagPc : List Bool := [true]

/-- Input tuple `(SK, th, enc_c, k)` for the `PC` confirmation/key KDF query (§7.1.2). -/
structure PCQuery (bSk bCt bBlind : ℕ) (Th K : Type) where
  /-- Symmetric PAKE key `SK`. -/
  sk : BitString bSk
  /-- Symmetric PAKE transcript hash `th`. -/
  th : Th
  /-- Encrypted challenge payload `enc_c`. -/
  encC : BitString (bCt + bBlind)
  /-- KEM shared secret `k`. -/
  k : K

/-- Passive transcript + session-key view `(enc_c, client_confirm, server_confirm, session_key)`. -/
structure PCView (bCt bBlind bKc bKey : ℕ) where
  /-- OTP-encrypted `(ct || kem_blind)`. -/
  encC : BitString (bCt + bBlind)
  /-- Server-to-client confirmation tag `client_confirm`. -/
  clientConfirm : BitString bKc
  /-- Client-to-server confirmation tag `server_confirm`. -/
  serverConfirm : BitString bKc
  /-- Output session key. -/
  sessionKey : BitString bKey

/-- Post-compromise passive view including the stolen verifier `(v, pk, kem_blind)`. -/
structure PCPostCompView (bCt bBlind bKc bKey : ℕ) (V PK : Type) where
  /-- Stolen server verifier `(v, pk, kem_blind)`. -/
  verifier : Verifier V PK bBlind
  /-- Password confirmation transcript and session key. -/
  view : PCView bCt bBlind bKc bKey

/-- Post-compromise forgery view: stolen verifier `(v, pk, kem_blind)` plus challenge
`(enc_c, client_confirm)`. -/
structure PCForgeView (bCt bBlind bKc : ℕ) (V PK : Type) where
  /-- Stolen server verifier `(v, pk, kem_blind)`. -/
  verifier : Verifier V PK bBlind
  /-- Server challenge `(enc_c, client_confirm)`. -/
  challenge : PCChallenge bCt bBlind bKc

section Encodings
variable {bSk bCt bBlind bKc bKey : ℕ} {V PK Th K : Type}

/-- Framed tuple encoding of `Verifier`. -/
enc_structure encVerifier (encV : V ↪ List Bool) (encPK : PK ↪ List Bool) :
    Verifier V PK bBlind where
  v : encV, pk : encPK, kemBlind : (encBitString bBlind)

/-- Framed tuple encoding of `PCChallenge`. -/
enc_structure encPCChallenge : PCChallenge bCt bBlind bKc where
  encC : (encBitString (bCt + bBlind)), clientConfirm : (encBitString bKc)

/-- Framed tuple encoding of `PCQuery`. -/
enc_structure encPCQuery (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) :
    PCQuery bSk bCt bBlind Th K where
  sk : (encBitString bSk), th : encTh, encC : (encBitString (bCt + bBlind)), k : encK

/-- Framed tuple encoding of `PCView`. -/
enc_structure encPCView : PCView bCt bBlind bKc bKey where
  encC : (encBitString (bCt + bBlind)), clientConfirm : (encBitString bKc),
  serverConfirm : (encBitString bKc), sessionKey : (encBitString bKey)

/-- Framed tuple encoding of `PCPostCompView`. -/
enc_structure encPCPostCompView (encV : V ↪ List Bool) (encPK : PK ↪ List Bool) :
    PCPostCompView bCt bBlind bKc bKey V PK where
  verifier : (encVerifier (bBlind := bBlind) encV encPK),
  view : (encPCView (bCt := bCt) (bBlind := bBlind) (bKc := bKc) (bKey := bKey))

/-- Framed tuple encoding of `PCForgeView`. -/
enc_structure encPCForgeView (encV : V ↪ List Bool) (encPK : PK ↪ List Bool) :
    PCForgeView bCt bBlind bKc V PK where
  verifier : (encVerifier (bBlind := bBlind) encV encPK),
  challenge : (encPCChallenge (bCt := bCt) (bBlind := bBlind) (bKc := bKc))

end Encodings

/-- Domain-tagged OTP KDF query word `tagOtp || SK`. -/
def pcOtpKey {bSk : ℕ} (sk : BitString bSk) : List Bool :=
  tagOtp ++ encBitString bSk sk

/-- Domain-tagged `PC` KDF query word `tagPc || (SK, th, enc_c, k)`. -/
def pcConfirmKey {bSk bCt bBlind : ℕ} {Th K : Type} (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (sk : BitString bSk) (th : Th) (encC : BitString (bCt + bBlind)) (k : K) : List Bool :=
  tagPc ++ encPCQuery encTh encK ⟨sk, th, encC, k⟩

/-- Polynomial-time concatenation `Fin.append` on `BitString`. -/
@[fun_prop] theorem computable_bitString_append {α : Type} {enc : α ↪ List Bool} {m n : ℕ}
    {f : α → BitString m} {g : α → BitString n}
    (hf : ComputableInPolyTime f enc (encBitString m))
    (hg : ComputableInPolyTime g enc (encBitString n)) :
    ComputableInPolyTime (fun a => Fin.append (f a) (g a)) enc (encBitString (m + n)) := by
  have hf' : ComputableInPolyTime (fun a => List.ofFn (f a)) enc encBits :=
    hf.of_enc_eq fun a => by simp only [encBitString_apply, encBits_apply]
  have hg' : ComputableInPolyTime (fun a => List.ofFn (g a)) enc encBits :=
    hg.of_enc_eq fun a => by simp only [encBitString_apply, encBits_apply]
  refine (ComputableInPolyTime.bitsAppend hf' hg').of_enc_eq fun a => ?_
  simp only [encBitString_apply, encBits_apply]
  apply List.ext_getElem (by simp only [List.length_ofFn, List.length_append])
  intro i hi _
  simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn, Fin.append]
  split_ifs with hlt <;> simp [Fin.addCases, hlt]

/-- Polynomial-time OTP payload encryption `pcEncryptPayload`. -/
@[fun_prop] theorem computable_pcEncryptPayload {α : Type} {enc : α ↪ List Bool} {bCt bBlind : ℕ}
    {fct : α → BitString bCt} {fb : α → BitString bBlind} {fpad : α → BitString (bCt + bBlind)}
    (hct : ComputableInPolyTime fct enc (encBitString bCt))
    (hb : ComputableInPolyTime fb enc (encBitString bBlind))
    (hpad : ComputableInPolyTime fpad enc (encBitString (bCt + bBlind))) :
    ComputableInPolyTime (fun a => pcEncryptPayload (fct a) (fb a) (fpad a)) enc
      (encBitString (bCt + bBlind)) := by
  unfold pcEncryptPayload
  fun_prop

/-- Projecting a uniform `w`-bit list to three disjoint slices `(0..a)`, `(a..a+b)`, `(a+b..a+b+c)`
(when `a + b + c ≤ w`) yields independent uniform `BitString a × BitString b × BitString c`. -/
theorem map_split3Bits_uniformList {a b c w : ℕ} (habcw : a + b + c ≤ w) :
    (BitString.uniformList w).map (fun raw =>
        (BitString.ofList a raw, BitString.ofList b (raw.drop a),
          BitString.ofList c (raw.drop (a + b)))) =
      (PMF.uniformOfFintype (BitString a)).bind fun x =>
        (PMF.uniformOfFintype (BitString b)).bind fun y =>
          (PMF.uniformOfFintype (BitString c)).map fun z => (x, y, z) := by
  have hcomp : (fun raw : List Bool =>
      (BitString.ofList a raw, BitString.ofList b (raw.drop a),
        BitString.ofList c (raw.drop (a + b)))) =
      (fun p : BitString (a + b) × BitString c =>
        (BitString.fstBits p.1, BitString.sndBits p.1, p.2)) ∘
      (fun raw => (BitString.ofList (a + b) raw, BitString.ofList c (raw.drop (a + b)))) := by
    funext raw
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    · simp [BitString.ofList, BitString.fstBits]
    · simp [BitString.ofList, BitString.sndBits, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hcomp, ← PMF.map_comp, map_splitBits_uniformList habcw]
  have heq : (PMF.uniformOfFintype (BitString (a + b))).map (Fin.appendEquiv a b).symm =
      (PMF.uniformOfFintype (BitString a)).bind fun x =>
        (PMF.uniformOfFintype (BitString b)).map (x, ·) := by
    rw [PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_prod]
  have hfst : (PMF.uniformOfFintype (BitString (a + b))) =
      ((PMF.uniformOfFintype (BitString a)).bind fun x =>
        (PMF.uniformOfFintype (BitString b)).map (x, ·)).map (Fin.appendEquiv a b) := by
    rw [← heq, PMF.map_comp, show (Fin.appendEquiv a b ∘ (Fin.appendEquiv a b).symm) = id from
      funext (Fin.appendEquiv a b).apply_symm_apply, PMF.map_id]
  rw [hfst]
  simp only [pmf_norm, Function.comp_def, BitString.fstBits, BitString.sndBits,
    Equiv.symm_apply_apply]

section PreCompromise
variable {bSk bCt bBlind bKc bKey w : ℕ} {Seed PK SK Th K : Type}

/-- Real pre-compromise `PC` execution over an ideal uniform symmetric PAKE key `SK ← U(BitString
bSk)` (§7.1.2). -/
noncomputable def pcPreCompRealGame (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (pk : PK) (kemBlind : BitString bBlind)
    (th : Th) (A : PCView bCt bBlind bKc bKey → FunctionOracleComp Unit Bool) : Experiment := do
  let sk ← sampleBits bSk
  let enc ← S.encaps pk
  let rawOtp ← BitString.sampleList w
  let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
  let rawPc ← BitString.sampleList w
  let initCache : List (List Bool × List Bool) :=
    [(pcConfirmKey encTh encK sk th encC enc.2, rawPc), (pcOtpKey sk, rawOtp)]
  let out ← ((A ⟨encC, BitString.ofList bKc rawPc, BitString.ofList bKc (rawPc.drop bKc),
    BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩).runState (roHandler w)).run initCache
  return out.1

/-- Ideal pre-compromise `PC` game: uniform `(enc_c, client_confirm, server_confirm, session_key)`
and fresh lazy RO. -/
noncomputable def pcPreCompIdealGame
    (A : PCView bCt bBlind bKc bKey → FunctionOracleComp Unit Bool) : Experiment := do
  let encC ← sampleBits (bCt + bBlind)
  let cc ← sampleBits bKc
  let sc ← sampleBits bKc
  let key ← sampleBits bKey
  let out ← ((A ⟨encC, cc, sc, key⟩).runState (roHandler w)).run []
  return out.1

/-- Rewriting `pcPreCompIdealGame` in terms of uniform `(rawOtp, rawPc)` via OTP hiding and
3-way bit-string splitting. -/
theorem eval_pcPreCompIdealGame (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (pk : PK) (kemBlind : BitString bBlind) (hbOtp : bCt + bBlind ≤ w) (hbPc : bKc + bKc + bKey ≤ w)
    (A : PCView bCt bBlind bKc bKey → FunctionOracleComp Unit Bool) :
    ProbComp.eval (pcPreCompIdealGame (w := w) A) =
      (ProbComp.eval (S.encaps pk)).bind fun enc =>
      (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
      let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
      (ProbOracleComp.runWith (roDistHandler w)
        (A ⟨encC, BitString.ofList bKc rawPc, BitString.ofList bKc (rawPc.drop bKc),
          BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩) []).map Prod.fst := by
  simp only [pcPreCompIdealGame, ProbOracleComp.eval_runState, eval_roHandler, eval_sampleBits,
    pmf_norm]
  have hinner (enc : BitString bCt × K) :
      ((BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
        (ProbOracleComp.runWith (roDistHandler w)
          (A ⟨pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp),
            BitString.ofList bKc rawPc, BitString.ofList bKc (rawPc.drop bKc),
            BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩) []).map Prod.fst) =
      ((PMF.uniformOfFintype (BitString (bCt + bBlind))).bind fun encC =>
        (PMF.uniformOfFintype (BitString bKc)).bind fun cc =>
        (PMF.uniformOfFintype (BitString bKc)).bind fun sc =>
        (PMF.uniformOfFintype (BitString bKey)).bind fun key =>
        (ProbOracleComp.runWith (roDistHandler w) (A ⟨encC, cc, sc, key⟩) []).map Prod.fst) := by
    have h1 : (BitString.uniformList w).map
        (fun rawOtp => pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)) =
        PMF.uniformOfFintype (BitString (bCt + bBlind)) := by
      rw [show (fun rawOtp => pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind)
          rawOtp)) = pcEncryptPayload enc.1 kemBlind ∘ BitString.ofList (bCt + bBlind) from rfl,
        ← PMF.map_comp, map_ofList_uniformList hbOtp, pc_encC_uniform_of_uniform_otp]
    rw [← h1, PMF.bind_map]
    refine congrArg _ (funext fun rawOtp => ?_)
    have h2 := congrArg (fun μ => μ.bind fun p : BitString bKc × BitString bKc × BitString bKey =>
      match p with
      | (cc, sc, key) =>
        (ProbOracleComp.runWith (roDistHandler w)
          (A ⟨pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp),
            cc, sc, key⟩) []).map Prod.fst) (map_split3Bits_uniformList hbPc)
    simpa only [pmf_norm, Function.comp_def] using h2
  simp_rw [hinner, PMF.bind_const, PMF.map, Function.comp_def]

/-- **Pre-compromise session-key & transcript indistinguishability (§7.1.2):** given an ideal
uniform symmetric-PAKE key `SK ← U(BitString bSk)`, any `qMax`-query ROM adversary distinguishes
real `PC` execution from independent uniform transcript and session key with advantage
`≤ qMax / 2 ^ bSk`. -/
theorem apake_preCompromise_keyInd_le
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (pk : PK) (kemBlind : BitString bBlind)
    (th : Th) (hbOtp : bCt + bBlind ≤ w) (hbPc : bKc + bKc + bKey ≤ w)
    (A : PCView bCt bBlind bKc bKey → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (pcPreCompRealGame (bSk := bSk) (w := w) S encTh encK pk kemBlind th A)
        (pcPreCompIdealGame (w := w) A) ≤
      (qMax : ℝ≥0) / (2 ^ bSk : ℝ≥0) := by
  have hreal : ProbComp.eval (pcPreCompRealGame (bSk := bSk) (w := w) S encTh encK pk kemBlind th
      A) =
      (ProbComp.eval (S.encaps pk)).bind fun enc =>
      (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
      (PMF.uniformOfFintype (BitString bSk)).bind fun sk =>
      let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
      (ProbOracleComp.runWith (roDistHandler w)
        (A ⟨encC, BitString.ofList bKc rawPc, BitString.ofList bKc (rawPc.drop bKc),
          BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩)
        [(pcConfirmKey encTh encK sk th encC enc.2, rawPc), (pcOtpKey sk, rawOtp)]).map Prod.fst :=
    by
    simp only [pcPreCompRealGame, ProbOracleComp.eval_runState, eval_roHandler, eval_sampleBits,
      BitString.eval_sampleList, pmf_norm]
    pmf_swap
  rw [Experiment.advantage, hreal, eval_pcPreCompIdealGame S pk kemBlind hbOtp hbPc A,
    ← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
  peel_binds enc rawOtp rawPc
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    closeTo_drop_two_cache_entries (α := BitString bSk) w
      (fun sk => pcConfirmKey encTh encK sk th
        (pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)) enc.2)
      (pcOtpKey (bSk := bSk))
      (fun _ _ he => congrArg PCQuery.sk
        ((encPCQuery encTh encK).injective (List.append_cancel_left he)))
      (fun _ _ he => (encBitString bSk).injective (List.append_cancel_left he))
      (fun _ _ he => by
        have ht := congrArg (List.take 1) he
        simp [pcConfirmKey, pcOtpKey, tagPc, tagOtp] at ht)
      rawPc rawOtp _ (hQ _)

/-- Pre-compromise mutual-authentication forgery game (§7.1.2): against uniform secret `SK`, a
`qMax`-query adversary `F` outputs `(enc_c, k, tag)` and wins if `tag` matches `client_confirm`
(`isServerConfirm = false`) or `server_confirm` (`isServerConfirm = true`). -/
noncomputable def pcPreCompForgeGame (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (th : Th)
    (isServerConfirm : Bool)
    (F : FunctionOracleComp Unit (BitString (bCt + bBlind) × K × BitString bKc)) : Game :=
  (PMF.uniformOfFintype (BitString bSk)).bind fun sk =>
  (ProbOracleComp.runWith (roDistHandler w) F []).bind fun ((encC, k, tag), cache) =>
  (roDistHandler w ((), pcConfirmKey encTh encK sk th encC k) cache).map fun (raw, _) =>
    decide (tag = BitString.ofList bKc (raw.drop (if isServerConfirm then bKc else 0)))

/-- **Pre-compromise mutual authentication bound (§7.1.2):** without knowing uniform `SK`, forging
either `client_confirm` or `server_confirm` succeeds with probability
`≤ qMax / 2 ^ bSk + 1 / 2 ^ bKc`. -/
theorem apake_preCompromise_auth_le (encTh : Th ↪ List Bool) (encK : K ↪ List Bool) (th : Th)
    (isServerConfirm : Bool) (hbKc : bKc + bKc ≤ w)
    (F : FunctionOracleComp Unit (BitString (bCt + bBlind) × K × BitString bKc))
    {qMax : ℕ} (hQ : F.IsQueryBounded qMax) :
    Game.succProbability (pcPreCompForgeGame (bSk := bSk) (w := w) encTh encK th isServerConfirm
        F) ≤
      (qMax : ℝ≥0) / (2 ^ bSk : ℝ≥0) + (2 ^ bKc : ℝ≥0)⁻¹ := by
  have hoff : (if isServerConfirm then bKc else 0) + bKc ≤ w := by
    cases isServerConfirm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  let ext (y : BitString (bCt + bBlind) × K × BitString bKc) :
      Option (BitString bKc × (BitString bSk → List Bool)) :=
    match y with
    | (encC, k, tag) => some (tag, fun sk => pcConfirmKey encTh encK sk th encC k)
  refine ro_forge_prob_le_of_injective hoff F hQ ext ?_
  intro y h tgt hxt
  rcases y with ⟨encC, k, tag⟩
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hxt)
  exact fun _ _ he => congrArg PCQuery.sk
    ((encPCQuery encTh encK).injective (List.append_cancel_left he))

/-- Specialization when `bKc ≤ bSk`: forging either confirmation tag succeeds with probability at
most `(qMax + 1) / 2 ^ bKc`. -/
theorem apake_preCompromise_auth_le_of_le (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (th : Th) (isServerConfirm : Bool) (hbKc : bKc + bKc ≤ w) (hKle : bKc ≤ bSk)
    (F : FunctionOracleComp Unit (BitString (bCt + bBlind) × K × BitString bKc))
    {qMax : ℕ} (hQ : F.IsQueryBounded qMax) :
    Game.succProbability (pcPreCompForgeGame (bSk := bSk) (w := w) encTh encK th isServerConfirm
        F) ≤
      ((qMax + 1 : ℕ) : ℝ≥0) / (2 ^ bKc : ℝ≥0) := by
  have h := apake_preCompromise_auth_le (bSk := bSk) (w := w) encTh encK th isServerConfirm hbKc
    F hQ
  have hpow : (2 ^ bKc : ℝ≥0) ≤ (2 ^ bSk : ℝ≥0) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hKle
  have hdiv : (qMax : ℝ≥0) / (2 ^ bSk : ℝ≥0) ≤ (qMax : ℝ≥0) / (2 ^ bKc : ℝ≥0) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos two_pos _) hpow
  calc _ ≤ (qMax : ℝ≥0) / (2 ^ bSk : ℝ≥0) + (2 ^ bKc : ℝ≥0)⁻¹ := h
    _ ≤ (qMax : ℝ≥0) / (2 ^ bKc : ℝ≥0) + 1 / (2 ^ bKc : ℝ≥0) := by
        rw [one_div]
        gcongr
    _ = ((qMax + 1 : ℕ) : ℝ≥0) / (2 ^ bKc : ℝ≥0) := by rw [Nat.cast_add, Nat.cast_one, add_div]

end PreCompromise

/-! ### Section 4: Post-Compromise (Stolen Verifier) Security Reductions (§7.1, §10.5) -/

section PostCompromise
variable {bSk bCt bBlind bKc bKey w : ℕ} {Seed V PK SK Th K : Type}

/-- Explicit KEM `IND-CPA` reduction for post-compromise session-key indistinguishability. -/
noncomputable def apakeKemDistinguisher (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    (A : PCPostCompView bCt bBlind bKc bKey V PK → FunctionOracleComp Unit Bool)
    (ch : KEM.Challenge PK (BitString bCt) K) : Experiment := do
  let rawOtp ← BitString.sampleList w
  let rawPc ← BitString.sampleList w
  let encC := pcEncryptPayload ch.ct kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
  let initCache : List (List Bool × List Bool) :=
    [(pcConfirmKey encTh encK sk th encC ch.key, rawPc), (pcOtpKey sk, rawOtp)]
  let out ← ((A ⟨⟨v, ch.pk, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc,
    BitString.ofList bKc (rawPc.drop bKc),
    BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩⟩).runState (roHandler w)).run initCache
  return out.1

/-- Real post-compromise passive `PC` game (§7.1, §10.5): adversary receives stolen verifier
`(v, pk, kem_blind)`, knows `SK` and `th`, and observes the `PC` transcript and session key. -/
noncomputable def pcPostCompRealGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    (A : PCPostCompView bCt bBlind bKc bKey V PK → FunctionOracleComp Unit Bool) : Experiment := do
  let keys ← (S.toKEMForBlind sampleSeed kemBlind).keyGen
  let enc ← S.encaps keys.1
  apakeKemDistinguisher (w := w) encTh encK v kemBlind sk th A ⟨keys.1, enc.1, enc.2⟩

/-- Ideal post-compromise passive `PC` game: real `pk` and `enc_c` (with consistent `H("OTP", SK)`
in the RO cache), but independent uniform `(client_confirm, server_confirm, session_key)`. -/
noncomputable def pcPostCompIdealGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk)
    (A : PCPostCompView bCt bBlind bKc bKey V PK → FunctionOracleComp Unit Bool) : Experiment := do
  let keys ← (S.toKEMForBlind sampleSeed kemBlind).keyGen
  let enc ← S.encaps keys.1
  let rawOtp ← BitString.sampleList w
  let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
  let cc ← sampleBits bKc
  let sc ← sampleBits bKc
  let key ← sampleBits bKey
  let out ← ((A ⟨⟨v, keys.1, kemBlind⟩, ⟨encC, cc, sc, key⟩⟩).runState (roHandler w)).run
    [(pcOtpKey sk, rawOtp)]
  return out.1

/-- Uniform strict-PPT certificate for `apakeKemDistinguisher`. -/
theorem isPPTOn_apakeKemDistinguisher (encV : V ↪ List Bool) (encPK : PK ↪ List Bool)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    {A : PCPostCompView bCt bBlind bKc bKey V PK → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encPCPostCompView encV encPK) encBool A) :
    IsPPTOn (encKemChallenge encPK (encBitString bCt) encK) encBool
      (apakeKemDistinguisher (w := w) encTh encK v kemBlind sk th A) := by
  have hrun : IsPPTOn
      (encProd (encPCPostCompView encV encPK) (encMemoCache encBits encBits)) encBool
      (fun p => Prod.fst <$> ((A p.1).runState (roHandler w)).run p.2) :=
    (isPPTOn_runState_roHandler w hA (by fun_prop) (by fun_prop)).map (by fun_prop)
  have hprep : IsPPTOn (encKemChallenge encPK (encBitString bCt) encK)
      (encProd (encPCPostCompView encV encPK) (encMemoCache encBits encBits)) (fun ch => do
        let rawOtp ← BitString.sampleList w; let rawPc ← BitString.sampleList w
        let encC := pcEncryptPayload ch.ct kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        return (⟨⟨v, ch.pk, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc,
          BitString.ofList bKc (rawPc.drop bKc), BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩⟩,
          [(pcConfirmKey encTh encK sk th encC ch.key, rawPc), (pcOtpKey sk, rawOtp)])) := by
    realize_ppt [pcConfirmKey, pcOtpKey, tagPc, tagOtp]
  exact (hprep.bind hrun).congr fun ch => by
    simp only [apakeKemDistinguisher, pmf_norm, PMF.map, Function.comp_def]

/-- Dropping `pcConfirmKey` from the post-compromise RO cache over `k ← U(K)` shifts any
`qMax`-query program's visible output by at most `qMax / |K|`. -/
theorem closeTo_drop_pcConfirmKey [Fintype K] [Nonempty K] {α : Type}
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (sk : BitString bSk) (th : Th) (encC : BitString (bCt + bBlind)) (rawPc rawOtp : List Bool)
    (prog : FunctionOracleComp Unit α) {qMax : ℕ} (hQ : prog.IsQueryBounded qMax) :
    CloseTo
      ((PMF.uniformOfFintype K).bind fun k =>
        (ProbOracleComp.runWith (roDistHandler w) prog
          [(pcConfirmKey encTh encK sk th encC k, rawPc), (pcOtpKey sk, rawOtp)]).map Prod.fst)
      ((ProbOracleComp.runWith (roDistHandler w) prog [(pcOtpKey sk, rawOtp)]).map Prod.fst)
      ((qMax : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹) :=
  closeTo_drop_cache_entry w _ (fun _ _ h => congrArg PCQuery.k
    ((encPCQuery encTh encK).injective (List.append_cancel_left h))) _ _ _ hQ

/-- **Post-compromise session-key indistinguishability (§7.1, §10.5):** even with stolen server
verifier `(v, pk, kem_blind)` and known `SK`, session-key secrecy reduces to the confirmation KEM's
`IND-CPA` advantage plus `qMax / |K|`. -/
theorem apake_postCompromise_keyInd_le [Fintype K] [Nonempty K]
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    {sampleKey : ProbComp K} (hsampleKey : ProbComp.eval sampleKey = PMF.uniformOfFintype K)
    (hbPc : bKc + bKc + bKey ≤ w)
    (A : PCPostCompView bCt bBlind bKc bKey V PK → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ view, (A view).IsQueryBounded qMax) :
    Experiment.advantage
        (pcPostCompRealGame (w := w) S sampleSeed encTh encK v kemBlind sk th A)
        (pcPostCompIdealGame (w := w) S sampleSeed v kemBlind sk A) ≤
      indCpaAdvantage (S.toKEMForBlind sampleSeed kemBlind) sampleKey
        (apakeKemDistinguisher (w := w) encTh encK v kemBlind sk th A) +
      (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) := by
  let E := S.toKEMForBlind sampleSeed kemBlind
  let D := apakeKemDistinguisher (w := w) encTh encK v kemBlind sk th A
  have hhop : Game.advantage (ProbComp.eval (E.cpaExperiment sampleKey D true))
      (ProbComp.eval (pcPostCompIdealGame (w := w) S sampleSeed v kemBlind sk A)) ≤
      (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) := by
    have hlhs : ProbComp.eval (E.cpaExperiment sampleKey D true) =
        (ProbComp.eval E.keyGen).bind fun keys => (ProbComp.eval (S.encaps keys.1)).bind fun enc =>
        (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
        (PMF.uniformOfFintype K).bind fun k =>
        let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        (ProbOracleComp.runWith (roDistHandler w)
          (A ⟨⟨v, keys.1, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc,
            BitString.ofList bKc (rawPc.drop bKc),
            BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩⟩)
          [(pcConfirmKey encTh encK sk th encC k, rawPc), (pcOtpKey sk, rawOtp)]).map Prod.fst :=
      by
      simp only [KEM.cpaExperiment, D, E, SeededKEM.toKEMForBlind, apakeKemDistinguisher,
        ↓reduceIte, hsampleKey, ProbOracleComp.eval_runState, eval_roHandler,
        BitString.eval_sampleList, pmf_norm]
      pmf_swap
    have hrhs : ProbComp.eval (pcPostCompIdealGame (w := w) S sampleSeed v kemBlind sk A) =
        (ProbComp.eval E.keyGen).bind fun keys => (ProbComp.eval (S.encaps keys.1)).bind fun enc =>
        (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
        let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        (ProbOracleComp.runWith (roDistHandler w)
          (A ⟨⟨v, keys.1, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc,
            BitString.ofList bKc (rawPc.drop bKc),
            BitString.ofList bKey (rawPc.drop (bKc + bKc))⟩⟩)
          [(pcOtpKey sk, rawOtp)]).map Prod.fst := by
      simp only [pcPostCompIdealGame, E, ProbOracleComp.eval_runState, eval_roHandler,
        eval_sampleBits, BitString.eval_sampleList, pmf_norm]
      refine congrArg _ (funext fun keys => congrArg _ (funext fun enc =>
        congrArg _ (funext fun rawOtp => ?_)))
      have hsp := congrArg (fun μ => μ.bind fun
        (p : BitString bKc × BitString bKc × BitString bKey) =>
        match p with
        | (cc, sc, key) =>
          (ProbOracleComp.runWith (roDistHandler w)
            (A ⟨⟨v, keys.1, kemBlind⟩,
              ⟨pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp),
                cc, sc, key⟩⟩) [(pcOtpKey sk, rawOtp)]).map Prod.fst)
        (map_split3Bits_uniformList hbPc)
      simpa only [pmf_norm, PMF.map, PMF.pure_bind, Function.comp_def] using hsp.symm
    rw [hlhs, hrhs, ← Game.closeTo_iff_advantage_le, coe_nat_div_eq_mul_inv Fintype.card_ne_zero]
    peel_binds keys enc rawOtp rawPc
    exact closeTo_drop_pcConfirmKey encTh encK sk th _ rawPc rawOtp _ (hQ _)
  have hreal : ProbComp.eval (pcPostCompRealGame (w := w) S sampleSeed encTh encK v kemBlind sk th
      A) = ProbComp.eval (E.cpaExperiment sampleKey D false) := by
    simp only [KEM.cpaExperiment, pcPostCompRealGame, E, D, SeededKEM.toKEMForBlind,
      Bool.false_eq_true, ↓reduceIte, pmf_norm]
  simp only [Experiment.advantage, indCpaAdvantage, hreal]
  game_trans [ProbComp.eval (E.cpaExperiment sampleKey D true)] using [le_rfl, hhop]

/-- Explicit KEM `IND-CPA` reduction for post-compromise client impersonation (`server_confirm`
forgery). -/
noncomputable def apakeKemForgeDistinguisher (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    (F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc))
    (ch : KEM.Challenge PK (BitString bCt) K) : Experiment := do
  let rawOtp ← BitString.sampleList w
  let rawPc ← BitString.sampleList w
  let encC := pcEncryptPayload ch.ct kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
  let initCache : List (List Bool × List Bool) :=
    [(pcConfirmKey encTh encK sk th encC ch.key, rawPc), (pcOtpKey sk, rawOtp)]
  let out ← ((F ⟨⟨v, ch.pk, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc⟩⟩).runState
    (roHandler w)).run initCache
  return decide (out.1 = BitString.ofList bKc (rawPc.drop bKc))

/-- Post-compromise client-impersonation experiment (§7.1, §10.5 `verifier-compromise`): adversary
holds the full server verifier `(v, pk, kem_blind)` and knows `SK`, receives `(enc_c,
client_confirm)`, queries `H`, and attempts to forge `server_confirm`. -/
noncomputable def pcPostCompForgeGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    (F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc)) :
    Experiment := do
  let keys ← (S.toKEMForBlind sampleSeed kemBlind).keyGen
  let enc ← S.encaps keys.1
  apakeKemForgeDistinguisher (w := w) encTh encK v kemBlind sk th F ⟨keys.1, enc.1, enc.2⟩

/-- Intermediate post-compromise forgery game after dropping `pcConfirmKey` from the RO cache. -/
noncomputable def pcPostCompForgeDropGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk)
    (F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc)) : Game :=
  (ProbComp.eval (S.toKEMForBlind sampleSeed kemBlind).keyGen).bind fun keys =>
  (ProbComp.eval (S.encaps keys.1)).bind fun enc =>
  (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
  let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
  ((ProbOracleComp.runWith (roDistHandler w)
    (F ⟨⟨v, keys.1, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc⟩⟩)
    [(pcOtpKey sk, rawOtp)]).map Prod.fst).map fun sc' =>
    decide (sc' = BitString.ofList bKc (rawPc.drop bKc))

/-- Once `pcConfirmKey` is dropped from the cache, `server_confirm` is independent and uniform, so
`pcPostCompForgeDropGame` succeeds with exact probability `(2 ^ bKc)⁻¹`. -/
theorem succProbability_pcPostCompForgeDropGame
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk)
    (hbKc : bKc + bKc ≤ w)
    (F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc)) :
    Game.succProbability (pcPostCompForgeDropGame (w := w) S sampleSeed v kemBlind sk F) =
      (2 ^ bKc : ℝ≥0)⁻¹ := by
  have hg : pcPostCompForgeDropGame (w := w) S sampleSeed v kemBlind sk F =
      ((ProbComp.eval (S.toKEMForBlind sampleSeed kemBlind).keyGen).bind fun keys =>
        (ProbComp.eval (S.encaps keys.1)).bind fun enc =>
        (BitString.uniformList w).bind fun rawOtp =>
        (PMF.uniformOfFintype (BitString bKc)).map fun cc =>
          ((⟨⟨v, keys.1, kemBlind⟩,
            ⟨pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp), cc⟩⟩ :
            PCForgeView bCt bBlind bKc V PK), [(pcOtpKey sk, rawOtp)])).bind fun st =>
      (PMF.uniformOfFintype (BitString bKc)).bind fun sc =>
        ((ProbOracleComp.runWith (roDistHandler w) (F st.1) st.2).map Prod.fst).map
          fun sc' => decide (sc' = sc) := by
    dsimp only [pcPostCompForgeDropGame]
    simp only [pmf_norm]
    refine congrArg _ (funext fun keys => congrArg _ (funext fun enc =>
      congrArg _ (funext fun rawOtp => ?_)))
    have hsp := congrArg (fun μ => μ.bind fun p : BitString bKc × BitString bKc =>
      ((ProbOracleComp.runWith (roDistHandler w)
        (F ⟨⟨v, keys.1, kemBlind⟩,
          ⟨pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp), p.1⟩⟩)
        [(pcOtpKey sk, rawOtp)]).map Prod.fst).map fun sc' => decide (sc' = p.2))
      (map_splitBits_uniformList hbKc)
    simpa only [pmf_norm, Function.comp_def] using hsp
  rw [hg, Game.succProbability_bind_uniformOfFintype_decide_eq, BitString.card, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Internal state bundle for certifying `apakeKemForgeDistinguisher` without nested pairs. -/
private structure PCForgeRunInput (bCt bBlind bKc : ℕ) (V PK : Type) where
  view : PCForgeView bCt bBlind bKc V PK
  cache : List (List Bool × List Bool)
  expectedConfirm : BitString bKc

private enc_structure encPCForgeRunInput (encV : V ↪ List Bool) (encPK : PK ↪ List Bool) :
    PCForgeRunInput bCt bBlind bKc V PK where
  view : (encPCForgeView (bCt := bCt) (bBlind := bBlind) (bKc := bKc) encV encPK),
  cache : (encMemoCache encBits encBits),
  expectedConfirm : (encBitString bKc)

/-- Uniform strict-PPT certificate for `apakeKemForgeDistinguisher`. -/
theorem isPPTOn_apakeKemForgeDistinguisher (encV : V ↪ List Bool) (encPK : PK ↪ List Bool)
    (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    {F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc)}
    (hF : IsOraclePPTOn (encPCForgeView encV encPK) (encBitString bKc) F) :
    IsPPTOn (encKemChallenge encPK (encBitString bCt) encK) encBool
      (apakeKemForgeDistinguisher (w := w) encTh encK v kemBlind sk th F) := by
  have hrun : IsPPTOn (encPCForgeRunInput encV encPK) encBool
      (fun inp => (fun out => decide (out.1 = inp.expectedConfirm)) <$>
        ((F inp.view).runState (roHandler w)).run inp.cache) :=
    (isPPTOn_runState_roHandler w hF
      (prepare := PCForgeRunInput.view) (initial := PCForgeRunInput.cache)
      (by fun_prop) (by fun_prop)).map_with
      (ComputableInPolyTime.decide_eq' (encB := encBitString bKc) (by polytime) (by polytime))
  have hprep : IsPPTOn (encKemChallenge encPK (encBitString bCt) encK)
      (encPCForgeRunInput encV encPK) (fun ch => do
        let rawOtp ← BitString.sampleList w; let rawPc ← BitString.sampleList w
        let encC := pcEncryptPayload ch.ct kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        return ⟨⟨⟨v, ch.pk, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc⟩⟩,
          [(pcConfirmKey encTh encK sk th encC ch.key, rawPc), (pcOtpKey sk, rawOtp)],
          BitString.ofList bKc (rawPc.drop bKc)⟩) := by
    realize_ppt [pcConfirmKey, pcOtpKey, tagPc, tagOtp]
  exact (hprep.bind hrun).congr fun ch => by
    simp only [apakeKemForgeDistinguisher, pmf_norm, PMF.map, Function.comp_def]

/-- **Post-compromise client-impersonation resistance (§7.1, §10.5):** even after complete
server-verifier compromise (`(v, pk, kem_blind)` leaked and `SK` known to the adversary), forging
`server_confirm` succeeds with probability at most
`indCpaAdvantage + qMax / |K| + 1 / 2 ^ bKc`. -/
theorem apake_postCompromise_clientAuth_le [Fintype K] [Nonempty K]
    (S : SeededKEM Seed (BitString bBlind) PK SK (BitString bCt) K)
    (sampleSeed : ProbComp Seed) (encTh : Th ↪ List Bool) (encK : K ↪ List Bool)
    (v : V) (kemBlind : BitString bBlind) (sk : BitString bSk) (th : Th)
    {sampleKey : ProbComp K} (hsampleKey : ProbComp.eval sampleKey = PMF.uniformOfFintype K)
    (hbKc : bKc + bKc ≤ w)
    (F : PCForgeView bCt bBlind bKc V PK → FunctionOracleComp Unit (BitString bKc))
    {qMax : ℕ} (hQ : ∀ view, (F view).IsQueryBounded qMax) :
    Game.succProbability
        (ProbComp.eval (pcPostCompForgeGame (w := w) S sampleSeed encTh encK v kemBlind sk th F)) ≤
      indCpaAdvantage (S.toKEMForBlind sampleSeed kemBlind) sampleKey
        (apakeKemForgeDistinguisher (w := w) encTh encK v kemBlind sk th F) +
      (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) + (2 ^ bKc : ℝ≥0)⁻¹ := by
  let E := S.toKEMForBlind sampleSeed kemBlind
  let D := apakeKemForgeDistinguisher (w := w) encTh encK v kemBlind sk th F
  let gIndT := ProbComp.eval (E.cpaExperiment sampleKey D true)
  let gDrop := pcPostCompForgeDropGame (w := w) S sampleSeed v kemBlind sk F
  have hhop : Game.advantage gIndT gDrop ≤ (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) := by
    have hlhs : gIndT =
        (ProbComp.eval E.keyGen).bind fun keys => (ProbComp.eval (S.encaps keys.1)).bind fun enc =>
        (BitString.uniformList w).bind fun rawOtp => (BitString.uniformList w).bind fun rawPc =>
        let encC := pcEncryptPayload enc.1 kemBlind (BitString.ofList (bCt + bBlind) rawOtp)
        ((PMF.uniformOfFintype K).bind fun k =>
          (ProbOracleComp.runWith (roDistHandler w)
            (F ⟨⟨v, keys.1, kemBlind⟩, ⟨encC, BitString.ofList bKc rawPc⟩⟩)
            [(pcConfirmKey encTh encK sk th encC k, rawPc), (pcOtpKey sk, rawOtp)]).map
            Prod.fst).map fun sc' => decide (sc' = BitString.ofList bKc (rawPc.drop bKc)) := by
      simp only [gIndT, KEM.cpaExperiment, D, E, SeededKEM.toKEMForBlind,
        apakeKemForgeDistinguisher, ↓reduceIte, hsampleKey, ProbOracleComp.eval_runState,
        eval_roHandler, BitString.eval_sampleList, pmf_norm]
      pmf_swap
    rw [hlhs, ← Game.closeTo_iff_advantage_le, coe_nat_div_eq_mul_inv Fintype.card_ne_zero]
    dsimp only [gDrop, pcPostCompForgeDropGame]
    peel_binds keys enc rawOtp rawPc
    exact (closeTo_drop_pcConfirmKey encTh encK sk th _ rawPc rawOtp _ (hQ _)).map _
  have hle (g₁ g₂ : Game) : Game.succProbability g₁ ≤
      Game.succProbability g₂ + Game.advantage g₁ g₂ := by
    rw [Game.advantage, NNReal.nnDist_eq]
    exact tsub_le_iff_left.mp (le_max_left _ _)
  have hguess := succProbability_pcPostCompForgeDropGame (w := w) S sampleSeed v kemBlind sk hbKc F
  rw [show ProbComp.eval (pcPostCompForgeGame (w := w) S sampleSeed encTh encK v kemBlind sk th F) =
    ProbComp.eval (E.cpaExperiment sampleKey D false) by
    simp only [KEM.cpaExperiment, pcPostCompForgeGame, E, D, SeededKEM.toKEMForBlind,
      Bool.false_eq_true, ↓reduceIte, pmf_norm]]
  calc Game.succProbability (ProbComp.eval (E.cpaExperiment sampleKey D false))
      ≤ Game.succProbability gIndT + indCpaAdvantage E sampleKey D := hle _ _
    _ ≤ (Game.succProbability gDrop + Game.advantage gIndT gDrop) +
          indCpaAdvantage E sampleKey D := by
        gcongr
        exact hle _ _
    _ ≤ ((2 ^ bKc : ℝ≥0)⁻¹ + (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0)) +
          indCpaAdvantage E sampleKey D := by
        rw [hguess]
        gcongr
    _ = indCpaAdvantage E sampleKey D + (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) +
          (2 ^ bKc : ℝ≥0)⁻¹ := by ring

end PostCompromise

/-! ### Section 5: Concrete Non-Vacuity Witnesses (Pre- and Post-Compromise) -/

section Witnesses

private noncomputable def toySeededKEM :
    SeededKEM (BitString 8) (BitString 8) (BitString 8) (BitString 8) (BitString 8) (BitString 8)
    where
  deriveKemSeed seed blind := seed + blind
  deriveKeyPair s := (s, s)
  encaps _ := do let ct ← sampleBits 8; let k ← sampleBits 8; return (ct, k)
  decaps _ ct := some ct

private example :
    let z8 : BitString 8 := fun _ => false
    let A : PCView 8 8 8 8 → FunctionOracleComp Unit Bool := fun _ => pure false
    let F : FunctionOracleComp Unit (BitString 16 × BitString 8 × BitString 8) :=
      pure (fun _ => false, z8, z8)
    Experiment.advantage
        (pcPreCompRealGame (bSk := 8) (w := 24) toySeededKEM (encBitString 8) (encBitString 8)
          z8 z8 z8 A)
        (pcPreCompIdealGame (w := 24) A) ≤ (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) ∧
    Game.succProbability
        (pcPreCompForgeGame (bSk := 8) (bCt := 8) (bBlind := 8) (bKc := 8) (w := 24)
          (encBitString 8) (encBitString 8) z8 true F) ≤
      ((1 + 1 : ℕ) : ℝ≥0) / (2 ^ 8 : ℝ≥0) ∧
    ((1 + 1 : ℕ) : ℝ≥0) / (2 ^ 8 : ℝ≥0) < 1 := by
  intro z8 A F
  have h1 := apake_preCompromise_keyInd_le (bSk := 8) (w := 24) toySeededKEM (encBitString 8)
    (encBitString 8) z8 z8 z8 (by decide) (by decide) A (fun _ => .pure false 1)
  have h2 := apake_preCompromise_auth_le_of_le (bSk := 8) (bCt := 8) (bBlind := 8) (bKc := 8)
    (w := 24) (encBitString 8) (encBitString 8) z8 true (by decide) (by decide) F (.pure _ 1)
  exact ⟨by simpa only [Nat.cast_one] using h1, h2, by norm_num⟩

private example :
    let z8 : BitString 8 := fun _ => false
    let A : PCPostCompView 8 8 8 8 (BitString 8) (BitString 8) → FunctionOracleComp Unit Bool :=
      fun _ => pure false
    let F : PCForgeView 8 8 8 (BitString 8) (BitString 8) → FunctionOracleComp Unit (BitString 8) :=
      fun _ => pure z8
    Experiment.advantage
        (pcPostCompRealGame (w := 24) toySeededKEM (sampleBits 8) (encBitString 8) (encBitString 8)
          z8 z8 z8 z8 A)
        (pcPostCompIdealGame (w := 24) toySeededKEM (sampleBits 8) z8 z8 z8 A) ≤
      (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) ∧
    Game.succProbability (ProbComp.eval
        (pcPostCompForgeGame (w := 24) toySeededKEM (sampleBits 8) (encBitString 8) (encBitString 8)
          z8 z8 z8 z8 F)) ≤
      (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (2 ^ 8 : ℝ≥0)⁻¹ ∧
    (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (2 ^ 8 : ℝ≥0)⁻¹ < 1 := by
  intro z8 A F
  have h1 := apake_postCompromise_keyInd_le (w := 24) toySeededKEM (sampleBits 8) (encBitString 8)
    (encBitString 8) z8 z8 z8 z8 (eval_sampleBits 8) (by decide) A (fun _ => .pure false 1)
  have h2 := apake_postCompromise_clientAuth_le (w := 24) toySeededKEM (sampleBits 8)
    (encBitString 8) (encBitString 8) z8 z8 z8 z8 (eval_sampleBits 8) (by decide) F
    (fun _ => .pure z8 1)
  have hind1 : indCpaAdvantage (toySeededKEM.toKEMForBlind (sampleBits 8) z8) (sampleBits 8)
      (apakeKemDistinguisher (w := 24) (encBitString 8) (encBitString 8) z8 z8 z8 z8 A) = 0 := by
    simp only [indCpaAdvantage, Experiment.advantage, KEM.cpaExperiment, SeededKEM.toKEMForBlind,
      toySeededKEM, Bool.false_eq_true, ↓reduceIte, eval_sampleBits, pmf_norm, PMF.bind_const,
      Game.advantage_self]
  have hind2 : indCpaAdvantage (toySeededKEM.toKEMForBlind (sampleBits 8) z8) (sampleBits 8)
      (apakeKemForgeDistinguisher (w := 24) (encBitString 8) (encBitString 8) z8 z8 z8 z8 F) =
      0 := by
    simp only [indCpaAdvantage, Experiment.advantage, KEM.cpaExperiment, SeededKEM.toKEMForBlind,
      toySeededKEM, Bool.false_eq_true, ↓reduceIte, eval_sampleBits, pmf_norm, PMF.bind_const,
      Game.advantage_self]
  rw [hind1, zero_add, BitString.card] at h1
  rw [hind2, zero_add, BitString.card] at h2
  exact ⟨by simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h1,
    by simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h2, by norm_num⟩

private example (ct blind : BitString 8) (pad : BitString 16) :
    pcDecryptPayload (pcEncryptPayload ct blind pad) pad = (ct, blind) := by
  simp only [pcDecryptPayload_pcEncryptPayload]

end Witnesses

end Cslib.Crypto.Protocols.PAKE.APakeCompiler
