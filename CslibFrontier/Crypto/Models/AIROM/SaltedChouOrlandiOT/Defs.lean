/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.Oracle.Trace
public import Mathlib.Data.ZMod.Basic

/-!
# Salted Random-Oracle Chou-Orlandi 1-out-of-2 Oblivious Transfer: Definitions

Salted random-oracle 1-out-of-2 Oblivious Transfer in the style of Chou-Orlandi ("Simplest OT")
over a `ZMod q`-module `G` with base `g : G`, public salt `s : Salt`, and salted random oracle
`H : Salt x SaltedCoOtTag G -> BitString mLen`:

1. Sender picks `a <- $t ZMod q`, sends `A = a smul g`.
2. Receiver with choice bit `c : Bool` picks `b <- $t ZMod q`, sends
   `B = b smul g + (if c then A else 0)`.
3. Sender derives `k0 = H (s, <A, B, a smul B>)`, `k1 = H (s, <A, B, a smul (B - A)>)`, and sends
   `(m0 + k0, m1 + k1)` (bitwise XOR on `BitString mLen`).
4. Receiver computes `kc = H (s, <A, B, b smul A>)` and decrypts `mc = ct_c + kc`.

This module establishes exact correctness (`saltedCoOtDecrypt_encrypt`), the key-difference
identity `a smul B - a smul (B - a smul g) = (a * a) smul g`, the simultaneous both-key recovery
and real-vs-ideal unselected-message hiding experiments, and the Square-DH target experiment.
Information-theoretic receiver privacy against malicious senders lives in
`CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.ReceiverPrivacy`.

## Scope

The construction is inspired by [ChouOrlandi2015]; the primary paper PDF was not consulted at
source (bibliographic metadata only), so the definitions and results in this directory are
library-original `AI-ROM` / `BF-ROM` formalizations rather than cited-paper locator claims.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Domain Tags, Ciphertexts, and Protocol Algorithms -/

/-- Domain-separated OT hash tag `(A, B, dhElem)` binding sender message `A`, receiver message `B`,
and Diffie-Hellman element `dhElem`. -/
@[ext] public structure SaltedCoOtTag (G : Type) where
  /-- Sender first message `A = a smul g`. -/
  senderMsg : G
  /-- Receiver message `B`. -/
  recvMsg : G
  /-- Diffie-Hellman element (`a smul B`, `a smul (B - A)`, or `b smul A`). -/
  dhElem : G
  deriving DecidableEq

/-- Equivalence between `SaltedCoOtTag G` and `G x G x G`. -/
@[expose] public def SaltedCoOtTag.equivProd (G : Type) : SaltedCoOtTag G ≃ G × G × G where
  toFun t := (t.senderMsg, t.recvMsg, t.dhElem)
  invFun := fun (senderMsg, recvMsg, dhElem) => ⟨senderMsg, recvMsg, dhElem⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun (_, _, _) => rfl

/-- `Fintype` instance for `SaltedCoOtTag G` induced by `SaltedCoOtTag.equivProd`. -/
public instance {G : Type} [Fintype G] : Fintype (SaltedCoOtTag G) :=
  Fintype.ofEquiv (G × G × G) (SaltedCoOtTag.equivProd G).symm

/-- Domain of the salted Chou-Orlandi OT random oracle `H (s, tag)`. -/
public abbrev SaltedCoOtDomain (Salt G : Type) : Type := Salt × SaltedCoOtTag G

/-- Pair of encrypted OT messages `(ct0, ct1)` of length `mLen`. -/
@[ext] public structure SaltedCoOtCiphertext (mLen : ℕ) where
  /-- Ciphertext encrypting `m0`. -/
  ct0 : BitString mLen
  /-- Ciphertext encrypting `m1`. -/
  ct1 : BitString mLen
  deriving DecidableEq

/-- Sender first message `A = a smul g`. -/
@[expose] public def saltedCoOtSenderMsg {G : Type} {q : ℕ} [SMul (ZMod q) G]
    (g : G) (a : ZMod q) : G :=
  a • g

/-- Receiver message `B = b smul g + (if c then A else 0)` for choice bit `c` and secret `b`. -/
@[expose] public def saltedCoOtReceiverMsg {G : Type} {q : ℕ} [AddZeroClass G] [SMul (ZMod q) G]
    (g A : G) (c : Bool) (b : ZMod q) : G :=
  b • g + if c then A else 0

/-- Random-oracle query input for sender branch `0`: `(s, <A, B, a smul B>)`. -/
@[expose] public def saltedCoOtKey0Input {Salt G : Type} {q : ℕ} [SMul (ZMod q) G]
    (s : Salt) (a : ZMod q) (A B : G) : SaltedCoOtDomain Salt G :=
  (s, ⟨A, B, a • B⟩)

/-- Random-oracle query input for sender branch `1`: `(s, <A, B, a smul (B - A)>)`. -/
@[expose] public def saltedCoOtKey1Input {Salt G : Type} {q : ℕ} [Sub G] [SMul (ZMod q) G]
    (s : Salt) (a : ZMod q) (A B : G) : SaltedCoOtDomain Salt G :=
  (s, ⟨A, B, a • (B - A)⟩)

/-- Random-oracle query input for the receiver's chosen branch: `(s, <A, B, b smul A>)`. -/
@[expose] public def saltedCoOtRecvKeyInput {Salt G : Type} {q : ℕ} [SMul (ZMod q) G]
    (s : Salt) (b : ZMod q) (A B : G) : SaltedCoOtDomain Salt G :=
  (s, ⟨A, B, b • A⟩)

/-- Sender encryption of `(m0, m1)` using random oracle `H`. -/
@[expose] public def saltedCoOtEncrypt {Salt G : Type} {q mLen : ℕ} [Sub G] [SMul (ZMod q) G]
    (s : Salt) (a : ZMod q) (A B : G)
    (H : SaltedCoOtDomain Salt G → BitString mLen) (m0 m1 : BitString mLen) :
    SaltedCoOtCiphertext mLen :=
  ⟨m0 + H (saltedCoOtKey0Input s a A B), m1 + H (saltedCoOtKey1Input s a A B)⟩

/-- Receiver decryption of ciphertext pair `ct` for choice bit `c` and secret `b`. -/
@[expose] public def saltedCoOtDecrypt {Salt G : Type} {q mLen : ℕ} [SMul (ZMod q) G]
    (s : Salt) (b : ZMod q) (A B : G) (c : Bool)
    (H : SaltedCoOtDomain Salt G → BitString mLen) (ct : SaltedCoOtCiphertext mLen) :
    BitString mLen :=
  (if c then ct.ct1 else ct.ct0) + H (saltedCoOtRecvKeyInput s b A B)

/-! ### Algebraic Identities and Exact Correctness -/

/-- **Key-Difference Identity.** For every `a : ZMod q` and arbitrary (possibly malicious) `B : G`,
the difference of the two sender Diffie-Hellman elements equals `(a * a) smul g`, independently of
`B`. -/
public theorem saltedCoOt_dhElem_sub {G : Type} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (g B : G) (a : ZMod q) :
    a • B - a • (B - a • g) = (a * a) • g := by
  rw [smul_sub, sub_sub_cancel, mul_smul]

/-- The two sender RO inputs for `A = a smul g` are distinct iff `(a * a) smul g != 0`. -/
public theorem saltedCoOtKey0Input_ne_key1Input {Salt G : Type} {q : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (s : Salt) (g B : G) (a : ZMod q) :
    saltedCoOtKey0Input s a (a • g) B ≠ saltedCoOtKey1Input s a (a • g) B ↔
      (a * a) • g ≠ 0 := by
  simp only [saltedCoOtKey0Input, saltedCoOtKey1Input, ne_eq, Prod.mk.injEq, true_and,
    SaltedCoOtTag.mk.injEq]
  rw [← sub_eq_zero, saltedCoOt_dhElem_sub]

/-- **Exact Correctness.** Honest Chou-Orlandi OT decryption recovers `m_c` for both `c = false`
and `c = true`, for any `ZMod q`-module `G`, salt `s`, scalars `a, b`, and random oracle `H`. -/
@[simp] public theorem saltedCoOtDecrypt_encrypt {Salt G : Type} {q mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (s : Salt) (g : G) (a b : ZMod q) (c : Bool)
    (H : SaltedCoOtDomain Salt G → BitString mLen) (m0 m1 : BitString mLen) :
    let A := saltedCoOtSenderMsg g a
    let B := saltedCoOtReceiverMsg g A c b
    saltedCoOtDecrypt s b A B c H (saltedCoOtEncrypt s a A B H m0 m1) =
      if c then m1 else m0 := by
  dsimp only [saltedCoOtDecrypt, saltedCoOtEncrypt, saltedCoOtSenderMsg, saltedCoOtReceiverMsg,
    saltedCoOtKey0Input, saltedCoOtKey1Input, saltedCoOtRecvKeyInput]
  cases c with
  | false =>
    have hdh : a • (b • g + 0) = b • (a • g) := by
      rw [add_zero, ← mul_smul, ← mul_smul, mul_comm]
    simp only [Bool.false_eq_true, ↓reduceIte, hdh, BitString.add_cancel_right]
  | true =>
    have hdh : a • (b • g + a • g - a • g) = b • (a • g) := by
      rw [add_sub_cancel_right, ← mul_smul, ← mul_smul, mul_comm]
    simp only [↓reduceIte, hdh, BitString.add_cancel_right]

/-- Number of scalars `a : ZMod q` for which `(a * a) smul g = 0` (the two sender keys coincide). -/
@[expose] public def sqZeroCount (q : ℕ) [NeZero q] {G : Type} [Zero G] [SMul (ZMod q) G]
    [DecidableEq G] (g : G) : ℕ :=
  (Finset.univ.filter fun a : ZMod q => (a * a) • g = 0).card

/-- Over a prime-order module `G` with injective `k |-> k smul g`, only `a = 0` satisfies
`(a * a) smul g = 0`, so `sqZeroCount q g = 1`. -/
public theorem sqZeroCount_eq_one_of_prime {G : Type} {q : ℕ} [Fact q.Prime]
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) :
    sqZeroCount q g = 1 := by
  have hfilt : (Finset.univ.filter fun a : ZMod q => (a * a) • g = 0) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have ha0 : a * a = 0 := hg <| by
        dsimp only
        rw [h, zero_smul]
      have hdvd : q ∣ a.val * a.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ha0]
      have hq : q ∣ a.val := ((Nat.Prime.dvd_mul (Fact.out : q.Prime)).mp hdvd).elim id id
      exact (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt hq a.val_lt)
    · intro ha
      subst ha
      simp
  rw [sqZeroCount, hfilt, Finset.card_singleton]

/-! ### Sender Security Game 1: Simultaneous Both-Key Recovery -/

section SenderGames

variable {Salt G State : Type} {q mLen S T : ℕ}

/-- Output of a corrupt receiver attempting to recover both OT keys simultaneously. -/
public structure SaltedCoOtBothKeysOut (G : Type) (mLen : ℕ) where
  /-- Receiver message `B`. -/
  recvMsg : G
  /-- Candidate key for branch `0`. -/
  key0 : BitString mLen
  /-- Candidate key for branch `1`. -/
  key1 : BitString mLen

/-- Online corrupt-receiver algorithm for simultaneous both-key recovery. -/
public abbrev SaltedCoOtBothKeysOnline (Salt G : Type) (mLen : ℕ) : Type :=
  Salt × G → ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen)
    (SaltedCoOtBothKeysOut G mLen)

/-- `(S, T)`-`AI-ROM` corrupt-receiver type for simultaneous both-key recovery. -/
public abbrev SaltedCoOtBothKeysAdversary (Salt G : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedCoOtDomain Salt G) (BitString mLen) S
    (Salt × G) (SaltedCoOtBothKeysOut G mLen)

/-- Fixed-challenge simultaneous both-key recovery body for salt `s` and sender secret `a`. -/
@[expose] public def saltedCoOtBothKeysLoop [Sub G] [SMul (ZMod q) G]
    (g : G) (s : Salt) (a : ZMod q) (B : SaltedCoOtBothKeysOnline Salt G mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool := do
  let A := saltedCoOtSenderMsg g a
  let out ← B (s, A)
  let k0 ← ProbOracleComp.query (saltedCoOtKey0Input s a A out.recvMsg)
  let k1 ← ProbOracleComp.query (saltedCoOtKey1Input s a A out.recvMsg)
  return decide (out.key0 = k0 ∧ out.key1 = k1)

/-- Simultaneous both-key recovery experiment. -/
@[expose] public noncomputable def saltedCoOtBothKeysExp (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [Sub G] [SMul (ZMod q) G]
    (g : G) (B : SaltedCoOtBothKeysOnline Salt G mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool := do
  let s ← ProbOracleComp.sample ($ᵗ Salt)
  let a ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedCoOtBothKeysLoop g s a B

/-- `AI-ROM` simultaneous both-key recovery game. -/
@[expose] public noncomputable def saltedCoOtBothKeysGame (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Sub G] [SMul (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (A : SaltedCoOtBothKeysAdversary Salt G mLen S) : Game :=
  airomGame (saltedCoOtBothKeysExp q g) A

/-- `saltedCoOtBothKeysExp` makes at most `T + 2` random-oracle queries. -/
public theorem isQueryBounded_saltedCoOtBothKeysExp [NeZero q]
    [Fintype Salt] [Nonempty Salt] [Sub G] [SMul (ZMod q) G] (g : G)
    {B : SaltedCoOtBothKeysOnline Salt G mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCoOtBothKeysExp q g B).IsQueryBounded (T + 2) := by
  unfold saltedCoOtBothKeysExp saltedCoOtBothKeysLoop
  refine ((IsQueryBounded.sample _).bind (m := T + 2) fun s =>
    ((IsQueryBounded.sample _).bind (m := T + 2) fun a =>
      ((hB (s, saltedCoOtSenderMsg g a)).bind (m := 2) fun out =>
        ((IsQueryBounded.query _).bind (m := 1) fun _ =>
          ((IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
        ).mono (by omega)).mono (by omega)
    ).mono (by omega)).mono (by omega)

/-! ### Sender Security Game 2: Real-vs-Ideal Unselected-Message Hiding -/

/-- Stage-1 output of a two-stage corrupt receiver. -/
public structure SaltedCoOtStage1Out (G State : Type) where
  /-- Receiver message `B` sent to the sender. -/
  recvMsg : G
  /-- Private state forwarded to stage 2. -/
  state : State

/-- Stage-2 input to a two-stage corrupt receiver. -/
public structure SaltedCoOtStage2In (Salt G State : Type) (mLen : ℕ) where
  /-- Public salt `s`. -/
  salt : Salt
  /-- Sender message `A = a smul g`. -/
  senderMsg : G
  /-- Stage-1 private state. -/
  state : State
  /-- Sender ciphertext pair `(ct0, ct1)`. -/
  ct : SaltedCoOtCiphertext mLen

/-- Two-stage online corrupt receiver for salted Chou-Orlandi OT. -/
public abbrev SaltedCoOtOnline (Salt G State : Type) (mLen : ℕ) : Type :=
  (Salt × G) ⊕ SaltedCoOtStage2In Salt G State mLen →
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen)
      (SaltedCoOtStage1Out G State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` two-stage corrupt-receiver type for salted Chou-Orlandi OT. -/
public abbrev SaltedCoOtAdversary (Salt G State : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedCoOtDomain Salt G) (BitString mLen) S
    ((Salt × G) ⊕ SaltedCoOtStage2In Salt G State mLen)
    (SaltedCoOtStage1Out G State ⊕ Bool)

/-- Newest-first query-tracing handler over `SaltedCoOtDomain Salt G`. -/
@[expose] public def coOtTrace :
    SaltedCoOtDomain Salt G →
      StateT (List (SaltedCoOtDomain Salt G))
        (ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen))
        (BitString mLen) :=
  OracleComp.traceHandler
    (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
    (fun x _ => [x])

/-- `coOtTrace` makes at most one outer random-oracle query per call. -/
public theorem isQueryBounded_coOtTrace
    (x : SaltedCoOtDomain Salt G) (log : List (SaltedCoOtDomain Salt G)) :
    (coOtTrace (mLen := mLen) x log).IsQueryBounded 1 := by
  simp only [coOtTrace, OracleComp.traceHandler_apply, map_eq_pure_bind]
  exact ((IsQueryBounded.query x).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

/-- Fixed-challenge real execution of salted Chou-Orlandi OT for messages `(m0, m1)`. -/
@[expose] public def saltedCoOtRealLoop [Sub G] [SMul (ZMod q) G]
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool := do
  let A := saltedCoOtSenderMsg g a
  match ← B (Sum.inl (s, A)) with
  | Sum.inr guess => return guess
  | Sum.inl out1 =>
    let k0 ← ProbOracleComp.query (saltedCoOtKey0Input s a A out1.recvMsg)
    let k1 ← ProbOracleComp.query (saltedCoOtKey1Input s a A out1.recvMsg)
    match ← B (Sum.inr ⟨s, A, out1.state, ⟨m0 + k0, m1 + k1⟩⟩) with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- Real-world salted Chou-Orlandi OT experiment for sender inputs `(m0, m1)`. -/
@[expose] public noncomputable def saltedCoOtRealExp (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [Sub G] [SMul (ZMod q) G]
    (g : G) (m0 m1 : BitString mLen) (B : SaltedCoOtOnline Salt G State mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool := do
  let s ← ProbOracleComp.sample ($ᵗ Salt)
  let a ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedCoOtRealLoop g m0 m1 s a B

/-- `AI-ROM` real-world salted Chou-Orlandi OT game. -/
@[expose] public noncomputable def saltedCoOtRealGame (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Sub G] [SMul (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen) (A : SaltedCoOtAdversary Salt G State mLen S) : Game :=
  airomGame (saltedCoOtRealExp q g m0 m1) A

/-- Stateful stage-2 handler for the ideal-OT simulator when neither `q0` nor `q1` was queried in
stage 1: latches the first queried branch and consistently returns its programmed pad. -/
@[expose] public def coOtSimStage2Handler [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (pad0 pad1 : BitString mLen) :
    SaltedCoOtDomain Salt G →
      StateT (Option Bool)
        (ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen))
        (BitString mLen) :=
  fun x extracted =>
    match extracted with
    | some false =>
      if x = q0 then pure (pad0, some false)
      else ProbOracleComp.query x >>= fun r => pure (r, some false)
    | some true =>
      if x = q1 then pure (pad1, some true)
      else ProbOracleComp.query x >>= fun r => pure (r, some true)
    | none =>
      if x = q0 then pure (pad0, some false)
      else if x = q1 then pure (pad1, some true)
      else ProbOracleComp.query x >>= fun r => pure (r, none)

/-- Stage-2 bad-query predicate for the neither-queried branch: triggers when `q1` is queried after
`q0` was already extracted, or `q0` is queried after `q1` was already extracted. -/
@[expose] public def coOtStage2Bad [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (extracted : Option Bool)
    (x : SaltedCoOtDomain Salt G) : Bool :=
  match extracted with
  | some false => decide (x = q1)
  | some true => decide (x = q0)
  | none => false

/-- `coOtSimStage2Handler` makes at most one outer random-oracle query per call. -/
public theorem isQueryBounded_coOtSimStage2Handler [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (pad0 pad1 : BitString mLen)
    (x : SaltedCoOtDomain Salt G) (extracted : Option Bool) :
    (coOtSimStage2Handler q0 q1 pad0 pad1 x extracted).IsQueryBounded 1 := by
  have hq (st : Option Bool) :
      ((ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen) x) >>=
        fun r => pure (r, st)).IsQueryBounded 1 :=
    ((IsQueryBounded.query x).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  unfold coOtSimStage2Handler
  cases extracted with
  | none =>
    dsimp only
    split_ifs
    · exact .pure _ 1
    · exact .pure _ 1
    · exact hq none
  | some c =>
    cases c with
    | false =>
      dsimp only
      split_ifs
      · exact .pure _ 1
      · exact hq (some false)
    | true =>
      dsimp only
      split_ifs
      · exact .pure _ 1
      · exact hq (some true)

/-- Fixed-challenge ideal-OT simulator execution for `(m0, m1)` (accessing at most one of
`m0, m1` on every execution path). -/
@[expose] public noncomputable def saltedCoOtSimLoop [DecidableEq Salt] [Sub G] [SMul (ZMod q) G]
    [DecidableEq G] (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool := do
  let A := saltedCoOtSenderMsg g a
  let (r1, log1) ← (ProbOracleComp.simulateState coOtTrace (B (Sum.inl (s, A)))).run []
  match r1 with
  | Sum.inr guess => return guess
  | Sum.inl out1 =>
    let q0 := saltedCoOtKey0Input s a A out1.recvMsg
    let q1 := saltedCoOtKey1Input s a A out1.recvMsg
    if q0 ∈ log1 then
      let k0 ← ProbOracleComp.query q0
      let ct1 ← ProbOracleComp.sample ($ᵗ BitString mLen)
      match ← B (Sum.inr ⟨s, A, out1.state, ⟨m0 + k0, ct1⟩⟩) with
      | Sum.inr guess => return guess
      | Sum.inl _ => return false
    else if q1 ∈ log1 then
      let ct0 ← ProbOracleComp.sample ($ᵗ BitString mLen)
      let k1 ← ProbOracleComp.query q1
      match ← B (Sum.inr ⟨s, A, out1.state, ⟨ct0, m1 + k1⟩⟩) with
      | Sum.inr guess => return guess
      | Sum.inl _ => return false
    else
      let ct0 ← ProbOracleComp.sample ($ᵗ BitString mLen)
      let ct1 ← ProbOracleComp.sample ($ᵗ BitString mLen)
      let (r2, _) ← (ProbOracleComp.simulateState
        (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
        (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, ct1⟩⟩))).run none
      match r2 with
      | Sum.inr guess => return guess
      | Sum.inl _ => return false

/-- Ideal-world salted Chou-Orlandi OT experiment for sender inputs `(m0, m1)`. -/
@[expose] public noncomputable def saltedCoOtSimExp (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Sub G] [SMul (ZMod q) G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen) (B : SaltedCoOtOnline Salt G State mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool := do
  let s ← ProbOracleComp.sample ($ᵗ Salt)
  let a ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedCoOtSimLoop g m0 m1 s a B

/-- `AI-ROM` ideal-world salted Chou-Orlandi OT game. -/
@[expose] public noncomputable def saltedCoOtSimGame (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Sub G] [SMul (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen) (A : SaltedCoOtAdversary Salt G State mLen S) : Game :=
  airomGame (saltedCoOtSimExp q g m0 m1) A

/-- `saltedCoOtRealExp` makes at most `2 * T + 2` random-oracle queries. -/
public theorem isQueryBounded_saltedCoOtRealExp [NeZero q]
    [Fintype Salt] [Nonempty Salt] [Sub G] [SMul (ZMod q) G]
    (g : G) (m0 m1 : BitString mLen)
    {B : SaltedCoOtOnline Salt G State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCoOtRealExp q g m0 m1 B).IsQueryBounded (2 * T + 2) := by
  unfold saltedCoOtRealExp saltedCoOtRealLoop
  refine ((IsQueryBounded.sample _).bind (m := 2 * T + 2) fun s =>
    ((IsQueryBounded.sample _).bind (m := 2 * T + 2) fun a =>
      ((hB (Sum.inl (s, saltedCoOtSenderMsg g a))).bind (m := T + 2) fun r1 => ?_).mono (by omega)
    ).mono (by omega)).mono (by omega)
  cases r1 with
  | inr guess => exact .pure guess (T + 2)
  | inl out1 =>
    refine ((IsQueryBounded.query _).bind (m := T + 1) fun _ =>
      ((IsQueryBounded.query _).bind (m := T) fun _ =>
        ((hB _).bind (m := 0) fun r2 =>
          match r2 with
          | Sum.inr guess => .pure guess 0
          | Sum.inl _ => .pure false 0).mono (by omega)
      ).mono (by omega)).mono (by omega)

/-- `saltedCoOtSimExp` makes at most `2 * T + 1` random-oracle queries. -/
public theorem isQueryBounded_saltedCoOtSimExp [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Sub G] [SMul (ZMod q) G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen)
    {B : SaltedCoOtOnline Salt G State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCoOtSimExp q g m0 m1 B).IsQueryBounded (2 * T + 1) := by
  unfold saltedCoOtSimExp saltedCoOtSimLoop
  refine ((IsQueryBounded.sample _).bind (m := 2 * T + 1) fun s =>
    ((IsQueryBounded.sample _).bind (m := 2 * T + 1) fun a => ?_).mono (by omega)).mono (by omega)
  have h1 := (simulateState_isQueryBounded coOtTrace isQueryBounded_coOtTrace
    (hB (Sum.inl (s, saltedCoOtSenderMsg g a))) []).mono (m := T) (by omega)
  refine (h1.bind (m := T + 1) fun (r1, log1) => ?_).mono (by omega)
  cases r1 with
  | inr guess => exact .pure guess (T + 1)
  | inl out1 =>
    dsimp only
    let q0 := saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg
    let q1 := saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg
    have htail (ct : SaltedCoOtCiphertext mLen) :
        ((B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ct⟩)) >>= fun r2 =>
          match r2 with
          | Sum.inr guess => pure guess
          | Sum.inl _ => pure false).IsQueryBounded T :=
      ((hB _).bind (m := 0) fun r2 =>
        match r2 with
        | Sum.inr guess => .pure guess 0
        | Sum.inl _ => .pure false 0).mono (by omega)
    split_ifs
    · exact ((IsQueryBounded.query _).bind (m := T) fun _ =>
        ((IsQueryBounded.sample _).bind (m := T) fun _ => htail _).mono (by omega)).mono (by omega)
    · exact ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
        ((IsQueryBounded.query _).bind (m := T) fun _ => htail _).mono (by omega)).mono (by omega)
    · refine ((IsQueryBounded.sample _).bind (m := T + 1) fun ct0 =>
        ((IsQueryBounded.sample _).bind (m := T + 1) fun ct1 => ?_).mono (by omega)
      ).mono (by omega)
      have h2 := (simulateState_isQueryBounded
        (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
        (isQueryBounded_coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
        (hB (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ⟨ct0, ct1⟩⟩)) none).mono
        (m := T + 1) (by omega)
      refine (h2.bind (m := 0) fun (r2, _) =>
        match r2 with
        | Sum.inr guess => .pure guess 0
        | Sum.inl _ => .pure false 0).mono (by omega)

/-! ### Square Diffie-Hellman Target Experiment -/

/-- Square Diffie-Hellman (`SqDH`) experiment over a `ZMod q`-module `G` with base `g : G`: wins
iff `B (s, a smul g)` outputs `(a * a) smul g`. -/
@[expose] public noncomputable def saltedCoOtSqDHExperiment (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [SMul (ZMod q) G] [DecidableEq G] (g : G)
    (B : Salt × G → ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) G) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool := do
  let s ← ProbOracleComp.sample ($ᵗ Salt)
  let a ← ProbOracleComp.sample ($ᵗ ZMod q)
  let out ← B (s, a • g)
  return decide (out = (a * a) • g)

/-- `saltedCoOtSqDHExperiment` preserves the query budget of `B`. -/
public theorem isQueryBounded_saltedCoOtSqDHExperiment [NeZero q]
    [Fintype Salt] [Nonempty Salt] [SMul (ZMod q) G] [DecidableEq G] (g : G)
    {B : Salt × G → ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) G}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCoOtSqDHExperiment q g B).IsQueryBounded T := by
  unfold saltedCoOtSqDHExperiment
  refine ((IsQueryBounded.sample _).bind (m := T) fun s =>
    ((IsQueryBounded.sample _).bind (m := T) fun a =>
      ((hB (s, a • g)).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
    ).mono (by omega)).mono (by omega)

end SenderGames

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
