/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Salted Random-Oracle Verifiable Encryption of Discrete Logarithms: Scheme and Sigma Protocol

This module defines a salted random-oracle Verifiable Encryption of Discrete Logarithms (VEDL)
scheme over an additive `ZMod q`-module `(G, g)`, combining `kappa`-slot 2-share salted
hashed-ElGamal encryption with a joint salted Schnorr and cut-and-choose consistency proof binding
the public discrete-logarithm statement `stmt = w * g` to the ciphertext under trustee public key
`pkT = skT * g`, public salt `a`, and associated label `lbl`:

* **Encryption**: split `w = leftShare i + rightShare i` for each slot `i : Fin kappa`, commit to
  `shareImg i = leftShare i * g` and a Schnorr commitment `schnorrCom = schnorrRand * g`, encrypt
  both shares with domain-separated salted random-oracle masks
  `H (a, .enc pkT (r * g) (r * pkT) lbl i b)`, derive the joint challenge
  `(cS, ch) = H (a, .proof pkT lbl stmt com)` in `ZMod q x BitString kappa`, and attach the Schnorr
  response `schnorrRand + cS * w` together with the challenged branch openings
  `(openShare, openRand)`.
* **Decryption**: using `skT`, decrypt each slot `i` via `skT * eph` and return the first decrypted
  witness `w'` satisfying `w' * g = stmt` (exact recovery on honest ciphertexts whenever
  `0 < kappa`).
* **Sigma protocol**: packages the underlying three-move protocol as a
  `Cslib.Crypto.Protocols.SigmaProtocol`, proving completeness, special soundness (for prime `q`),
  and trustee-decryption extraction from two transcripts with distinct cut-and-choose challenges.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.BranchCiphertext`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncCiphertext`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncCommit`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncResp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncProof`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncCoins`: scheme records.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncTag`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncDomain`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncRange`: domain-separated salted RO types.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncEncrypt`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncVerify`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncDecryptSlot`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncDecrypt`: scheme algorithms.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncSigma`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncExtract`: Sigma protocol and witness extractor.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.queryFin`: indexed oracle query combinator.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncDecryptSlot_encrypt`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncDecrypt_encrypt`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncDecrypt_sound`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncVerify_encrypt`: exact correctness.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncSigma_complete`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncSigma_specialSoundness`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncSigma_extract_eq_decrypt`: Sigma properties.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.run_queryFin`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_queryFin`: indexed query lemmas.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEnc

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols

/-! ### Core Structures and Finite-Type Instances -/

/-- Single-branch salted hashed-ElGamal ciphertext `(eph, body)`. -/
public structure BranchCiphertext (G : Type) (q : ℕ) where
  /-- Ephemeral public key `r * g`. -/
  eph : G
  /-- Masked witness share `share + H_enc(a, pkT, eph, dh, lbl, slot, branch)`. -/
  body : ZMod q
  deriving DecidableEq

/-- Verifiable encryption ciphertext carrying `kappa` two-share encrypted slots. -/
public structure VEncCiphertext (G : Type) (q κ : ℕ) where
  /-- Left-branch (`false`) ciphertexts across all `kappa` slots. -/
  left : Fin κ → BranchCiphertext G q
  /-- Right-branch (`true`) ciphertexts across all `kappa` slots. -/
  right : Fin κ → BranchCiphertext G q

/-- Commitment component of the verifiable encryption consistency proof: Schnorr commitment,
per-slot left-share images, and encrypted share pairs. -/
public structure VEncCommit (G : Type) (q κ : ℕ) where
  /-- Schnorr commitment `k * g`. -/
  schnorrCom : G
  /-- Left-share discrete-logarithm images `w0 i * g` for each slot. -/
  shareImg : Fin κ → G
  /-- Two-share ciphertext bound to the proof. -/
  ct : VEncCiphertext G q κ

/-- Response component of the consistency proof: Schnorr response and challenged branch openings. -/
public structure VEncResp (q κ : ℕ) where
  /-- Schnorr response `k + c * w`. -/
  schnorrResp : ZMod q
  /-- Opened witness share `w_b i` on challenged branch `b = ch i`. -/
  openShare : Fin κ → ZMod q
  /-- Opened ephemeral scalar `r_b i` on challenged branch `b = ch i`. -/
  openRand : Fin κ → ZMod q

/-- Full non-interactive verifiable encryption consistency proof attached to `VEncCiphertext`. -/
public structure VEncProof (G : Type) (q κ : ℕ) where
  /-- Schnorr commitment `k * g`. -/
  schnorrCom : G
  /-- Left-share discrete-logarithm images `w0 i * g` for each slot. -/
  shareImg : Fin κ → G
  /-- Schnorr response and per-slot branch openings. -/
  resp : VEncResp q κ

/-- Honest encryptor randomness for `kappa` two-share slots plus the Schnorr blinding scalar. -/
public structure VEncCoins (q κ : ℕ) where
  /-- Schnorr blinding scalar `k`. -/
  schnorrRand : ZMod q
  /-- Left witness share `w0 i` for each slot. -/
  leftShare : Fin κ → ZMod q
  /-- Left ephemeral scalar `r0 i` for each slot. -/
  leftRand : Fin κ → ZMod q
  /-- Right ephemeral scalar `r1 i` for each slot. -/
  rightRand : Fin κ → ZMod q

/-- Domain-separated query tag for the salted verifiable encryption random oracle:
`enc` derives encryption masks under `(pkT, eph, dh, lbl, slot, branch)`, and `proof` derives
the joint Fiat-Shamir challenge `(cS, ch)` binding `(pkT, lbl, stmt, com)`. -/
public inductive VEncTag (G Lbl : Type) (q κ : ℕ) where
  /-- Encryption mask tag for `(pkT, eph, dh, lbl, slot, branch)`. -/
  | enc (pkT eph dh : G) (lbl : Lbl) (slot : Fin κ) (branch : Bool)
  /-- Fiat-Shamir challenge tag binding `(pkT, lbl, stmt, com)`. -/
  | proof (pkT : G) (lbl : Lbl) (stmt : G) (com : VEncCommit G q κ)

/-- Extract the trustee public key `pkT` carried by every `VEncTag` query. -/
@[expose] public def VEncTag.pkOf {G Lbl : Type} {q κ : ℕ} : VEncTag G Lbl q κ → G
  | .enc pkT _ _ _ _ _ => pkT
  | .proof pkT _ _ _ => pkT

/-- Full salted random-oracle domain `Salt x VEncTag G Lbl q kappa`. -/
public abbrev VEncDomain (Salt G Lbl : Type) (q κ : ℕ) : Type :=
  Salt × VEncTag G Lbl q κ

/-- Joint random-oracle output `(mask, chal)` in `ZMod q x BitString kappa`. -/
public abbrev VEncRange (q κ : ℕ) : Type :=
  ZMod q × BitString κ

public instance {G : Type} {q : ℕ} [Fintype G] [NeZero q] : Fintype (BranchCiphertext G q) :=
  Fintype.ofEquiv (G × ZMod q)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun b => (b.eph, b.body)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public instance {G : Type} {q κ : ℕ} [DecidableEq G] : DecidableEq (VEncCiphertext G q κ) :=
  Equiv.decidableEq
    { toFun := fun c => (c.left, c.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public instance {G : Type} {q κ : ℕ} [Fintype G] [NeZero q] : Fintype (VEncCiphertext G q κ) :=
  Fintype.ofEquiv ((Fin κ → BranchCiphertext G q) × (Fin κ → BranchCiphertext G q))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun c => (c.left, c.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public instance {G : Type} {q κ : ℕ} [DecidableEq G] : DecidableEq (VEncCommit G q κ) :=
  Equiv.decidableEq
    { toFun := fun c => (c.schnorrCom, c.shareImg, c.ct)
      invFun := fun | (sCom, sImg, ct) => ⟨sCom, sImg, ct⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public instance {G : Type} {q κ : ℕ} [Fintype G] [NeZero q] : Fintype (VEncCommit G q κ) :=
  Fintype.ofEquiv (G × (Fin κ → G) × VEncCiphertext G q κ)
    { toFun := fun | (sCom, sImg, ct) => ⟨sCom, sImg, ct⟩
      invFun := fun c => (c.schnorrCom, c.shareImg, c.ct)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public instance {q κ : ℕ} [NeZero q] : Fintype (VEncCoins q κ) :=
  Fintype.ofEquiv (ZMod q × (Fin κ → ZMod q) × (Fin κ → ZMod q) × (Fin κ → ZMod q))
    { toFun := fun | (k, w0, r0, r1) => ⟨k, w0, r0, r1⟩
      invFun := fun c => (c.schnorrRand, c.leftShare, c.leftRand, c.rightRand)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public instance {q κ : ℕ} : Nonempty (VEncCoins q κ) :=
  ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩⟩

public instance {G Lbl : Type} {q κ : ℕ} [DecidableEq G] [DecidableEq Lbl] :
    DecidableEq (VEncTag G Lbl q κ)
  | .enc pk1 eph1 dh1 lbl1 i1 b1, .enc pk2 eph2 dh2 lbl2 i2 b2 =>
    decidable_of_iff (pk1 = pk2 ∧ eph1 = eph2 ∧ dh1 = dh2 ∧ lbl1 = lbl2 ∧ i1 = i2 ∧ b1 = b2)
      (by simp)
  | .proof pk1 lbl1 stmt1 com1, .proof pk2 lbl2 stmt2 com2 =>
    decidable_of_iff (pk1 = pk2 ∧ lbl1 = lbl2 ∧ stmt1 = stmt2 ∧ com1 = com2) (by simp)
  | .enc _ _ _ _ _ _, .proof _ _ _ _ => isFalse fun h => nomatch h
  | .proof _ _ _ _, .enc _ _ _ _ _ _ => isFalse fun h => nomatch h

public instance {G Lbl : Type} {q κ : ℕ} [Fintype G] [Fintype Lbl] [NeZero q] :
    Fintype (VEncTag G Lbl q κ) :=
  Fintype.ofEquiv
    ((G × G × G × Lbl × Fin κ × Bool) ⊕ (G × Lbl × G × VEncCommit G q κ))
    { toFun := fun
        | .inl (pkT, eph, dh, lbl, slot, br) => .enc pkT eph dh lbl slot br
        | .inr (pkT, lbl, stmt, com) => .proof pkT lbl stmt com
      invFun := fun
        | .enc pkT eph dh lbl slot br => .inl (pkT, eph, dh, lbl, slot, br)
        | .proof pkT lbl stmt com => .inr (pkT, lbl, stmt, com)
      left_inv := fun
        | .inl (_, _, _, _, _, _) => rfl
        | .inr (_, _, _, _) => rfl
      right_inv := fun
        | .enc _ _ _ _ _ _ => rfl
        | .proof _ _ _ _ => rfl }

/-! ### Scheme Algorithms and Exact Correctness -/

section Scheme

variable {Salt G Lbl : Type} {q κ : ℕ} [AddCommGroup G] [Module (ZMod q) G]

/-- Form the `kappa`-slot ciphertext from witness `w` and coins `coins`. -/
@[expose] public def saltedVEncCiphertext (g : G) (H : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (a : Salt) (pkT : G) (lbl : Lbl) (w : ZMod q) (coins : VEncCoins q κ) :
    VEncCiphertext G q κ where
  left i :=
    let eph := coins.leftRand i • g
    let mask := (H (a, .enc pkT eph (coins.leftRand i • pkT) lbl i false)).1
    ⟨eph, coins.leftShare i + mask⟩
  right i :=
    let eph := coins.rightRand i • g
    let mask := (H (a, .enc pkT eph (coins.rightRand i • pkT) lbl i true)).1
    ⟨eph, (w - coins.leftShare i) + mask⟩

/-- Form the commitment `(schnorrCom, shareImg, ct)` from witness `w` and coins `coins`. -/
@[expose] public def saltedVEncCommit (g : G) (H : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (a : Salt) (pkT : G) (lbl : Lbl) (w : ZMod q) (coins : VEncCoins q κ) :
    VEncCommit G q κ where
  schnorrCom := coins.schnorrRand • g
  shareImg i := coins.leftShare i • g
  ct := saltedVEncCiphertext g H a pkT lbl w coins

/-- Form the Sigma-protocol response for challenge `chal` from witness `w` and coins `coins`. -/
@[expose] public def saltedVEncRespond (w : ZMod q) (coins : VEncCoins q κ)
    (chal : VEncRange q κ) : VEncResp q κ where
  schnorrResp := coins.schnorrRand + chal.1 * w
  openShare i := if chal.2 i then w - coins.leftShare i else coins.leftShare i
  openRand i := if chal.2 i then coins.rightRand i else coins.leftRand i

/-- Deterministic salted verifiable encryption of witness `w` under `(a, pkT, lbl)` with explicit
coins `coins`, returning `(ct, proof)`. -/
@[expose] public def saltedVEncEncrypt (g : G) (H : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (a : Salt) (pkT : G) (lbl : Lbl) (w : ZMod q) (coins : VEncCoins q κ) :
    VEncCiphertext G q κ × VEncProof G q κ :=
  let com := saltedVEncCommit g H a pkT lbl w coins
  let chal := H (a, .proof pkT lbl (w • g) com)
  (com.ct, ⟨com.schnorrCom, com.shareImg, saltedVEncRespond w coins chal⟩)

/-- Verify a commitment-challenge-response conversation against statement `stmt` under `H`. -/
@[expose] public def saltedVEncVerifyWith [DecidableEq G] (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (pkT : G) (lbl : Lbl) (stmt : G)
    (com : VEncCommit G q κ) (chal : VEncRange q κ) (resp : VEncResp q κ) : Bool :=
  decide (resp.schnorrResp • g = com.schnorrCom + chal.1 • stmt) &&
    (List.finRange κ).all fun i =>
      let b := chal.2 i
      let target := if b then stmt - com.shareImg i else com.shareImg i
      let ct := com.ct
      let br := if b then ct.right i else ct.left i
      let mask := (H (a, .enc pkT br.eph (resp.openRand i • pkT) lbl i b)).1
      decide (resp.openShare i • g = target ∧
        resp.openRand i • g = br.eph ∧
        br.body = resp.openShare i + mask)

/-- Public verification of a verifiable ciphertext `(ct, proof)` against discrete-log statement
`stmt` using only `(a, pkT, lbl)` and the salted random oracle `H` (no trustee secret key). -/
@[expose] public def saltedVEncVerify [DecidableEq G] (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (pkT : G) (lbl : Lbl) (stmt : G)
    (ct : VEncCiphertext G q κ) (prf : VEncProof G q κ) : Bool :=
  let com : VEncCommit G q κ := ⟨prf.schnorrCom, prf.shareImg, ct⟩
  saltedVEncVerifyWith g H a pkT lbl stmt com (H (a, .proof pkT lbl stmt com)) prf.resp

/-- Decrypt slot `i : Fin kappa` using trustee secret key `skT`. -/
@[expose] public def saltedVEncDecryptSlot (g : G) (H : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (a : Salt) (skT : ZMod q) (lbl : Lbl) (ct : VEncCiphertext G q κ) (i : Fin κ) : ZMod q :=
  let pkT := skT • g
  let m0 := (H (a, .enc pkT (ct.left i).eph (skT • (ct.left i).eph) lbl i false)).1
  let m1 := (H (a, .enc pkT (ct.right i).eph (skT • (ct.right i).eph) lbl i true)).1
  ((ct.left i).body - m0) + ((ct.right i).body - m1)

/-- Checked trustee decryption: returns the first slot witness `w'` satisfying `w' * g = stmt`, or
`none` if no slot decrypts to a valid discrete logarithm of `stmt`. -/
@[expose] public def saltedVEncDecrypt [DecidableEq G] (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (skT : ZMod q) (lbl : Lbl)
    (stmt : G) (ct : VEncCiphertext G q κ) : Option (ZMod q) :=
  (List.finRange κ).findSome? fun i =>
    let w' := saltedVEncDecryptSlot g H a skT lbl ct i
    if w' • g = stmt then some w' else none

/-- **Exact slot decryption correctness**: every slot of an honest ciphertext decrypts to `w`. -/
@[simp] public theorem saltedVEncDecryptSlot_encrypt (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (skT : ZMod q) (lbl : Lbl)
    (w : ZMod q) (coins : VEncCoins q κ) (i : Fin κ) :
    saltedVEncDecryptSlot g H a skT lbl (saltedVEncEncrypt g H a (skT • g) lbl w coins).1 i = w :=
  by
  have hdh0 : skT • (coins.leftRand i • g) = coins.leftRand i • (skT • g) := by
    rw [← mul_smul, mul_comm, mul_smul]
  have hdh1 : skT • (coins.rightRand i • g) = coins.rightRand i • (skT • g) := by
    rw [← mul_smul, mul_comm, mul_smul]
  simp only [saltedVEncDecryptSlot, saltedVEncEncrypt, saltedVEncCommit, saltedVEncCiphertext,
    hdh0, hdh1, add_sub_cancel_right, add_sub_cancel]

/-- **Exact checked decryption correctness**: whenever `0 < kappa`, checked trustee decryption of an
honest ciphertext recovers `some w`. -/
@[simp] public theorem saltedVEncDecrypt_encrypt [DecidableEq G] (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (skT : ZMod q) (lbl : Lbl)
    (w : ZMod q) (coins : VEncCoins q κ) (hκ : 0 < κ) :
    saltedVEncDecrypt g H a skT lbl (w • g)
      (saltedVEncEncrypt g H a (skT • g) lbl w coins).1 = some w := by
  cases κ with
  | zero => omega
  | succ k =>
    unfold saltedVEncDecrypt
    rw [List.finRange_succ, List.findSome?_cons]
    have h0 := saltedVEncDecryptSlot_encrypt g H a skT lbl w coins 0
    simp only [h0, ↓reduceIte]

/-- **Checked decryption validity**: any witness returned by `saltedVEncDecrypt` is a discrete
logarithm of `stmt`, even for malicious ciphertexts. -/
public theorem saltedVEncDecrypt_sound [DecidableEq G] (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (skT : ZMod q) (lbl : Lbl)
    (stmt : G) (ct : VEncCiphertext G q κ) {w' : ZMod q}
    (h : saltedVEncDecrypt g H a skT lbl stmt ct = some w') : w' • g = stmt := by
  unfold saltedVEncDecrypt at h
  obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hi
  split_ifs at hi with hEq
  cases hi
  exact hEq

/-- Honest commitments and responses verify under `saltedVEncVerifyWith` for every challenge. -/
public theorem saltedVEncVerifyWith_commit_respond [DecidableEq G] (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (pkT : G) (lbl : Lbl)
    (w : ZMod q) (coins : VEncCoins q κ) (chal : VEncRange q κ) :
    saltedVEncVerifyWith g H a pkT lbl (w • g)
      (saltedVEncCommit g H a pkT lbl w coins) chal (saltedVEncRespond w coins chal) = true := by
  dsimp only [saltedVEncVerifyWith, saltedVEncCommit, saltedVEncCiphertext, saltedVEncRespond]
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by rw [add_smul, mul_smul], fun i _ => ?_⟩
  rw [decide_eq_true_eq]
  cases chal.2 i with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, and_self]
  | true => simp only [↓reduceIte, sub_smul, and_self]

/-- **Exact verification correctness**: every honest verifiable ciphertext verifies for `w * g`. -/
@[simp] public theorem saltedVEncVerify_encrypt [DecidableEq G] (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (pkT : G) (lbl : Lbl)
    (w : ZMod q) (coins : VEncCoins q κ) :
    let res := saltedVEncEncrypt g H a pkT lbl w coins
    saltedVEncVerify g H a pkT lbl (w • g) res.1 res.2 = true :=
  saltedVEncVerifyWith_commit_respond g H a pkT lbl w coins
    (H (a, .proof pkT lbl (w • g) (saltedVEncCommit g H a pkT lbl w coins)))

end Scheme

/-- Witness extractor for `saltedVEncSigma`: if two accepting challenges differ in the Schnorr
component, divides response differences; otherwise adds the opened left and right shares at the
first slot where the cut-and-choose bits differ. -/
@[expose] public def saltedVEncExtract {G : Type} {q κ : ℕ} (_ : G) (_ : VEncCommit G q κ)
    (c : VEncRange q κ) (z : VEncResp q κ) (c' : VEncRange q κ) (z' : VEncResp q κ) : ZMod q :=
  if c.1 ≠ c'.1 then (c.1 - c'.1)⁻¹ * (z.schnorrResp - z'.schnorrResp)
  else match (List.finRange κ).find? fun i => c.2 i != c'.2 i with
    | some i => z.openShare i + z'.openShare i
    | none => 0

/-! ### Underlying Sigma Protocol, Completeness, and Special Soundness -/

section Sigma

variable {Salt G Lbl : Type} {q κ : ℕ} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- The three-move Sigma protocol underlying salted verifiable encryption (for fixed `(a, pkT, lbl)`
and oracle `H`): commitment `(schnorrCom, shareImg, ct)`, challenge `(cS, ch)`, response
`(schnorrResp, openShare, openRand)`. -/
@[expose] public noncomputable def saltedVEncSigma [NeZero q] (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (pkT : G) (lbl : Lbl) :
    SigmaProtocol (ZMod q) G (VEncCommit G q κ) (VEncRange q κ) (VEncResp q κ) where
  State := VEncCoins q κ
  commit w _ := (PMF.uniformOfFintype (VEncCoins q κ)).map fun coins =>
    (saltedVEncCommit g H a pkT lbl w coins, coins)
  respond w _ coins chal := saltedVEncRespond w coins chal
  verify := saltedVEncVerifyWith g H a pkT lbl

/-- **Sigma completeness**: honest transcripts of `saltedVEncSigma` always accept `w * g = stmt`. -/
public theorem saltedVEncSigma_complete [NeZero q] (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (pkT : G) (lbl : Lbl) :
    (saltedVEncSigma g H a pkT lbl).Complete fun w stmt => w • g = stmt := by
  intro w stmt hw chal tz htz
  simp only [SigmaProtocol.transcript, saltedVEncSigma, PMF.map_comp,
    PMF.mem_support_map_iff] at htz
  obtain ⟨coins, -, rfl⟩ := htz
  subst hw
  exact saltedVEncVerifyWith_commit_respond g H a pkT lbl w coins chal

/-- From two accepting transcripts sharing commitment `com` with `chal.2 i != chal'.2 i`, the sum
of opened shares at slot `i` equals `saltedVEncDecryptSlot` and is a discrete logarithm of `stmt`.
-/
public theorem saltedVEncVerifyWith_slot_extract (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (skT : ZMod q) (lbl : Lbl)
    {stmt : G} {com : VEncCommit G q κ} {c c' : VEncRange q κ} {z z' : VEncResp q κ}
    (hz : saltedVEncVerifyWith g H a (skT • g) lbl stmt com c z = true)
    (hz' : saltedVEncVerifyWith g H a (skT • g) lbl stmt com c' z' = true)
    {i : Fin κ} (hi : c.2 i ≠ c'.2 i) :
    saltedVEncDecryptSlot g H a skT lbl com.ct i = z.openShare i + z'.openShare i ∧
      (z.openShare i + z'.openShare i) • g = stmt := by
  obtain ⟨h1g, h1r, h1b⟩ := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hz).2 i
    (List.mem_finRange i))
  obtain ⟨h2g, h2r, h2b⟩ := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hz').2 i
    (List.mem_finRange i))
  let ct := com.ct
  let brL := ct.left i
  let brR := ct.right i
  have hdh (r : ZMod q) (eph : G) (hr : r • g = eph) : r • (skT • g) = skT • eph := by
    rw [← hr, ← mul_smul, mul_comm, mul_smul]
  cases hb1 : c.2 i with
  | false =>
    cases hb2 : c'.2 i with
    | false => exact absurd (hb1.trans hb2.symm) hi
    | true =>
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1g h1r h1b h2g h2r h2b
      have hd0 : brL.body - (H (a, .enc (skT • g) brL.eph
          (skT • brL.eph) lbl i false)).1 = z.openShare i := by
        rw [← hdh _ _ h1r, h1b, add_sub_cancel_right]
      have hd1 : brR.body - (H (a, .enc (skT • g) brR.eph
          (skT • brR.eph) lbl i true)).1 = z'.openShare i := by
        rw [← hdh _ _ h2r, h2b, add_sub_cancel_right]
      refine ⟨by
        dsimp only [saltedVEncDecryptSlot]
        exact congrArg₂ (· + ·) hd0 hd1, ?_⟩
      rw [add_smul, h1g, h2g, add_sub_cancel]
  | true =>
    cases hb2 : c'.2 i with
    | true => exact absurd (hb1.trans hb2.symm) hi
    | false =>
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1g h1r h1b h2g h2r h2b
      have hd0 : brL.body - (H (a, .enc (skT • g) brL.eph
          (skT • brL.eph) lbl i false)).1 = z'.openShare i := by
        rw [← hdh _ _ h2r, h2b, add_sub_cancel_right]
      have hd1 : brR.body - (H (a, .enc (skT • g) brR.eph
          (skT • brR.eph) lbl i true)).1 = z.openShare i := by
        rw [← hdh _ _ h1r, h1b, add_sub_cancel_right]
      refine ⟨by
        dsimp only [saltedVEncDecryptSlot]
        rw [add_comm]
        exact congrArg₂ (· + ·) hd1 hd0, ?_⟩
      rw [add_smul, h1g, h2g, sub_add_cancel]

/-- **Sigma special soundness** (for prime `q`): `saltedVEncExtract` recovers a valid discrete
logarithm of `stmt` from any two accepting transcripts with a common commitment and distinct
challenges. -/
public theorem saltedVEncSigma_specialSoundness [Fact q.Prime] (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (pkT : G) (lbl : Lbl) :
    (saltedVEncSigma g H a pkT lbl).SpecialSoundness (fun w stmt => w • g = stmt)
      saltedVEncExtract := by
  intro stmt com c z c' z' hne hz hz'
  unfold saltedVEncExtract
  by_cases hc1 : c.1 ≠ c'.1
  · rw [ite_eq_left hc1]
    have hs1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hz).1
    have hs2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hz').1
    have hsub : (z.schnorrResp - z'.schnorrResp) • g = (c.1 - c'.1) • stmt := by
      rw [sub_smul, hs1, hs2, add_sub_add_left_eq_sub, ← sub_smul]
    rw [mul_smul, hsub, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc1), one_smul]
  · rw [ite_eq_right hc1]
    have hc2 : c.2 ≠ c'.2 := fun h => hne (Prod.ext (not_not.mp hc1) h)
    have hex : ∃ i ∈ List.finRange κ, (c.2 i != c'.2 i) = true := by
      by_contra h
      push Not at h
      apply hc2
      funext i
      have hi := h i (List.mem_finRange i)
      simpa using hi
    obtain ⟨i, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    rw [hfind]
    have hi : c.2 i ≠ c'.2 i := by
      have hp := List.find?_some hfind
      simpa using hp
    have h1 := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hz).2 i
      (List.mem_finRange i))
    have h2 := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hz').2 i
      (List.mem_finRange i))
    cases hb1 : c.2 i with
    | false =>
      cases hb2 : c'.2 i with
      | false => exact absurd (hb1.trans hb2.symm) hi
      | true =>
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        rw [add_smul, h1.1, h2.1, add_sub_cancel]
    | true =>
      cases hb2 : c'.2 i with
      | true => exact absurd (hb1.trans hb2.symm) hi
      | false =>
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        rw [add_smul, h1.1, h2.1, sub_add_cancel]

/-- Whenever two accepting conversations under `pkT = skT * g` differ in their cut-and-choose
challenge `c.2 != c'.2`, trustee decryption `saltedVEncDecrypt` is guaranteed to succeed. -/
public theorem saltedVEncSigma_extract_eq_decrypt (g : G)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (skT : ZMod q) (lbl : Lbl)
    {stmt : G} {com : VEncCommit G q κ} {c c' : VEncRange q κ} {z z' : VEncResp q κ}
    (hz : saltedVEncVerifyWith g H a (skT • g) lbl stmt com c z = true)
    (hz' : saltedVEncVerifyWith g H a (skT • g) lbl stmt com c' z' = true)
    (hc2 : c.2 ≠ c'.2) :
    (saltedVEncDecrypt g H a skT lbl stmt com.ct).isSome = true := by
  have hex : ∃ i : Fin κ, c.2 i ≠ c'.2 i := by
    by_contra h
    push Not at h
    exact hc2 (funext h)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨hdec, hdl⟩ := saltedVEncVerifyWith_slot_extract g H a skT lbl hz hz' hi
  rw [saltedVEncDecrypt, Option.isSome_iff_exists]
  have hmem : ∃ j ∈ List.finRange κ,
      ((let w' := saltedVEncDecryptSlot g H a skT lbl com.ct j
        if w' • g = stmt then some w' else none) : Option (ZMod q)).isSome :=
    ⟨i, List.mem_finRange i, by simp [hdec, hdl]⟩
  exact Option.isSome_iff_exists.mp (List.findSome?_isSome_iff.mpr hmem)

end Sigma

/-! ### Indexed Oracle Query Helper -/

/-- Query a `Fin n`-indexed family of oracle points in order. -/
@[expose] public def queryFin {D R : Type} :
    ∀ (n : ℕ), (Fin n → D) → ProbOracleComp (fun _ : D => R) (Fin n → R)
  | 0, _ => pure Fin.elim0
  | n + 1, qs => do
    let r ← ProbOracleComp.query (qs 0)
    let rest ← queryFin n (fun i => qs i.succ)
    pure (Fin.cons r rest)

/-- Running `queryFin n qs` against a deterministic oracle `H` returns `fun i => H (qs i)`. -/
public theorem run_queryFin {D R : Type} (H : D → R) :
    ∀ (n : ℕ) (qs : Fin n → D),
      (queryFin n qs).run (fun d => pure (H d)) = pure (fun i => H (qs i))
  | 0, _ => by
    simp only [queryFin, run_pure]
    congr 1
    funext i
    exact i.elim0
  | n + 1, qs => by
    simp only [queryFin, run_bind, run_query, pure_bind, run_queryFin H n, run_pure]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- `queryFin n qs` makes at most `n` oracle queries. -/
public theorem isQueryBounded_queryFin {D R : Type} :
    ∀ (n : ℕ) (qs : Fin n → D), (queryFin (R := R) n qs).IsQueryBounded n
  | 0, _ => .pure _ 0
  | n + 1, qs => by
    unfold queryFin
    refine ((IsQueryBounded.query (qs 0)).bind fun _ =>
      (isQueryBounded_queryFin n _).bind fun _ => .pure _ 0).mono ?_
    omega

end Cslib.Crypto.AIROM.SaltedVerifiableEnc
