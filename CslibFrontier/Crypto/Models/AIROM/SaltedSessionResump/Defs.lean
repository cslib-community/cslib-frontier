/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted Random-Oracle TLS 1.3-Style Session Resumption Ticket Encryption: Definitions

This module defines a salted random-oracle TLS 1.3-style PSK / session resumption ticket encryption
protocol over a single domain-separated salted random oracle
`H : Salt x ResumpInput K N RNonce n -> BitString n`:

* `H (a, .ticketPad k_s r)`: one-time pad for sealing a resumption master secret `rms` under the
  server's ticket-encryption key `k_s` and ticket nonce `r`.
* `H (a, .ticketTag k_s r c)`: authentication tag over `(r, c)`.
* `H (a, .tagRes rms n_c n_s)`: fresh resumption session key derived from `rms` and client/server
  resumption nonces `(n_c, n_s)`.

It provides pure ticket sealing/opening and resumption key derivation, exact correctness and
tidiness lemmas, bounded-query oracle implementations, and adaptive `BF-ROM` / `AI-ROM`
cross-session resumption key `IND$` experiments (`resumpRealExp`, `resumpIdealExp`,
`resumpRealGame`, `resumpIdealGame`). Ticket integrity and secrecy experiments live in
`CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketDefs`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSessionResump.ResumpInput`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ResumpDomain`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.SessionTicket`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ResumpOutcome`.
* `Cslib.Crypto.AIROM.SaltedSessionResump.sealTicket`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.openTicket`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.deriveResumpKey`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.serverResume`.
* `Cslib.Crypto.AIROM.SaltedSessionResump.sealTicketM`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.openTicketM`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.deriveResumpKeyM`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.serverResumeM`.
* `Cslib.Crypto.AIROM.SaltedSessionResump.resumpRealGame`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.resumpIdealGame`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSessionResump.openTicket_sealTicket`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.serverResume_sealTicket`: exact ticket-decryption and
  resumption key-derivation correctness.
* `Cslib.Crypto.AIROM.SaltedSessionResump.sealTicket_eq_of_openTicket_eq_some`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.sealTicket_injective`: ticket tidiness and injectivity.
* `Cslib.Crypto.AIROM.SaltedSessionResump.resump_advantage_eq_zero_of_queries_zero`: exact zero
  distinguishing advantage at `q = 0`.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Oracle Domain, Tickets, and Pure Protocol Operations -/

/-- Domain-separated per-salt input to the salted session-resumption random oracle. -/
public inductive ResumpInput (K N RNonce : Type) (n : ℕ) : Type
  /-- One-time mask pad input for server ticket key `k_s` and ticket nonce `r`. -/
  | ticketPad (k_s : K) (r : N)
  /-- Authentication tag input for server ticket key `k_s`, ticket nonce `r`, and body `c`. -/
  | ticketTag (k_s : K) (r : N) (c : BitString n)
  /-- Resumption session-key derivation input `tagRes (rms, n_c, n_s)`. -/
  | tagRes (rms : BitString n) (n_c n_s : RNonce)
  deriving DecidableEq

/-- Equivalence between `ResumpInput` and a standard nested sum-product type. -/
@[expose] public def ResumpInput.equivSum (K N RNonce : Type) (n : ℕ) :
    ResumpInput K N RNonce n ≃
      (K × (N ⊕ (N × BitString n))) ⊕ (BitString n × RNonce × RNonce) where
  toFun
    | .ticketPad k_s r => .inl (k_s, .inl r)
    | .ticketTag k_s r c => .inl (k_s, .inr (r, c))
    | .tagRes rms n_c n_s => .inr (rms, n_c, n_s)
  invFun
    | .inl (k_s, .inl r) => .ticketPad k_s r
    | .inl (k_s, .inr (r, c)) => .ticketTag k_s r c
    | .inr (rms, n_c, n_s) => .tagRes rms n_c n_s
  left_inv
    | .ticketPad _ _ => rfl
    | .ticketTag _ _ _ => rfl
    | .tagRes _ _ _ => rfl
  right_inv
    | .inl (_, .inl _) => rfl
    | .inl (_, .inr (_, _)) => rfl
    | .inr (_, _, _) => rfl

public instance {K N RNonce : Type} {n : ℕ} [Fintype K] [Fintype N] [Fintype RNonce] :
    Fintype (ResumpInput K N RNonce n) :=
  Fintype.ofEquiv _ (ResumpInput.equivSum K N RNonce n).symm

public instance {K N RNonce : Type} {n : ℕ} [Nonempty RNonce] :
    Nonempty (ResumpInput K N RNonce n) :=
  ⟨.tagRes 0 (Classical.arbitrary RNonce) (Classical.arbitrary RNonce)⟩

/-- Full domain of the salted session-resumption random oracle. -/
public abbrev ResumpDomain (Salt K N RNonce : Type) (n : ℕ) : Type :=
  Salt × ResumpInput K N RNonce n

/-- Stateless encrypted session ticket sealing a resumption master secret `rms`. -/
public structure SessionTicket (N : Type) (n : ℕ) where
  /-- Per-ticket nonce sampled during sealing. -/
  nonce : N
  /-- Masked resumption master secret `rms + H (a, .ticketPad k_s nonce)`. -/
  body : BitString n
  /-- Authentication tag `H (a, .ticketTag k_s nonce body)`. -/
  tag : BitString n
  deriving DecidableEq

/-- Equivalence between `SessionTicket N n` and `N x BitString n x BitString n`. -/
@[expose] public def SessionTicket.equivProd (N : Type) (n : ℕ) :
    SessionTicket N n ≃ N × BitString n × BitString n where
  toFun tk := (tk.nonce, tk.body, tk.tag)
  invFun | (nonce, body, tag) => ⟨nonce, body, tag⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance {N : Type} {n : ℕ} [Fintype N] : Fintype (SessionTicket N n) :=
  Fintype.ofEquiv _ (SessionTicket.equivProd N n).symm

public instance {N : Type} {n : ℕ} [Nonempty N] : Nonempty (SessionTicket N n) :=
  ⟨⟨Classical.arbitrary N, 0, 0⟩⟩

/-- Look up the stored resumption master secret for `tk` in `table` (newest entry first). -/
@[expose] public def lookupTicket {N : Type} {n : ℕ} [DecidableEq N]
    (table : List (SessionTicket N n × BitString n)) (tk : SessionTicket N n) :
    Option (BitString n) :=
  (table.find? fun p => decide (p.1 = tk)).map Prod.snd

/-- Server seals resumption master secret `rms` into a stateless ticket under salt `a`, key `k_s`,
and ticket nonce `r`. -/
@[expose] public def sealTicket {Salt K N RNonce : Type} {n : ℕ} (a : Salt) (k_s : K)
    (H : ResumpDomain Salt K N RNonce n → BitString n) (r : N) (rms : BitString n) :
    SessionTicket N n :=
  let c := rms + H (a, .ticketPad k_s r)
  ⟨r, c, H (a, .ticketTag k_s r c)⟩

/-- Server decrypts and authenticates a stateless ticket `tk` under salt `a` and key `k_s`. -/
@[expose] public def openTicket {Salt K N RNonce : Type} {n : ℕ} (a : Salt) (k_s : K)
    (H : ResumpDomain Salt K N RNonce n → BitString n) (tk : SessionTicket N n) :
    Option (BitString n) :=
  if tk.tag = H (a, .ticketTag k_s tk.nonce tk.body) then
    some (tk.body + H (a, .ticketPad k_s tk.nonce))
  else none

/-- Client/server resumption key derivation `H (a, .tagRes rms n_c n_s)`. -/
@[expose] public def deriveResumpKey {Salt K N RNonce : Type} {n : ℕ} (a : Salt)
    (H : ResumpDomain Salt K N RNonce n → BitString n) (rms : BitString n) (n_c n_s : RNonce) :
    BitString n :=
  H (a, .tagRes rms n_c n_s)

/-- Stateless server resumption: open `tk` under `k_s` and derive `H (a, .tagRes rms n_c n_s)`. -/
@[expose] public def serverResume {Salt K N RNonce : Type} {n : ℕ} (a : Salt) (k_s : K)
    (H : ResumpDomain Salt K N RNonce n → BitString n) (tk : SessionTicket N n)
    (n_c n_s : RNonce) : Option (BitString n) :=
  (openTicket a k_s H tk).map fun rms => deriveResumpKey a H rms n_c n_s

/-- **Ticket-decryption correctness.** Opening an honestly sealed ticket always recovers `rms`. -/
@[simp] public theorem openTicket_sealTicket {Salt K N RNonce : Type} {n : ℕ} (a : Salt) (k_s : K)
    (H : ResumpDomain Salt K N RNonce n → BitString n) (r : N) (rms : BitString n) :
    openTicket a k_s H (sealTicket a k_s H r rms) = some rms := by
  simp [openTicket, sealTicket, BitString.add_cancel_right]

/-- **Resumption key-derivation correctness.** Server resumption on an honestly sealed ticket
agrees with the client's `deriveResumpKey`. -/
@[simp] public theorem serverResume_sealTicket {Salt K N RNonce : Type} {n : ℕ} (a : Salt)
    (k_s : K) (H : ResumpDomain Salt K N RNonce n → BitString n) (r : N) (rms : BitString n)
    (n_c n_s : RNonce) :
    serverResume a k_s H (sealTicket a k_s H r rms) n_c n_s =
      some (deriveResumpKey a H rms n_c n_s) := by
  simp [serverResume, openTicket_sealTicket]

/-- **Ticket tidiness.** Re-sealing an opened secret at `tk.nonce` reproduces `tk`. -/
public theorem sealTicket_eq_of_openTicket_eq_some {Salt K N RNonce : Type} {n : ℕ}
    (a : Salt) (k_s : K) (H : ResumpDomain Salt K N RNonce n → BitString n)
    (tk : SessionTicket N n) (rms : BitString n)
    (h : openTicket a k_s H tk = some rms) :
    sealTicket a k_s H tk.nonce rms = tk := by
  dsimp only [openTicket] at h
  split_ifs at h with htag
  cases h
  cases tk with
  | mk nonce body tag =>
    simp only [sealTicket]
    dsimp only at htag ⊢
    rw [htag, BitString.add_cancel_right]

/-- Ticket sealing is injective in `rms` for any fixed nonce `r`. -/
public theorem sealTicket_injective {Salt K N RNonce : Type} {n : ℕ} (a : Salt) (k_s : K)
    (H : ResumpDomain Salt K N RNonce n → BitString n) (r : N) :
    Function.Injective (sealTicket a k_s H r) := fun _ _ h => by
  have h' := congrArg (openTicket a k_s H) h
  simpa using h'

/-! ### Bounded-Query Oracle Programs -/

/-- Randomized 2-query oracle program sealing `rms` into a stateless session ticket. -/
@[expose] public noncomputable def sealTicketM {Salt K N RNonce : Type} {n : ℕ}
    [Fintype N] [Nonempty N] (a : Salt) (k_s : K) (rms : BitString n) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
      (SessionTicket N n) := do
  let r ← ProbOracleComp.sample ($ᵗ N)
  let pad ← ProbOracleComp.query (a, .ticketPad k_s r)
  let c := rms + pad
  let t ← ProbOracleComp.query (a, .ticketTag k_s r c)
  return ⟨r, c, t⟩

/-- Oracle program decrypting and authenticating a stateless session ticket `tk`. -/
@[expose] public noncomputable def openTicketM {Salt K N RNonce : Type} {n : ℕ}
    (a : Salt) (k_s : K) (tk : SessionTicket N n) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
      (Option (BitString n)) := do
  let t' ← ProbOracleComp.query (a, .ticketTag k_s tk.nonce tk.body)
  if t' = tk.tag then
    let pad ← ProbOracleComp.query (a, .ticketPad k_s tk.nonce)
    return some (tk.body + pad)
  else return none

/-- Single-query oracle program deriving the resumption session key. -/
@[expose] public noncomputable def deriveResumpKeyM {Salt K N RNonce : Type} {n : ℕ}
    (a : Salt) (rms : BitString n) (n_c n_s : RNonce) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) (BitString n) :=
  ProbOracleComp.query (a, .tagRes rms n_c n_s)

/-- Stateless server resumption oracle program (`<= 3` oracle queries). -/
@[expose] public noncomputable def serverResumeM {Salt K N RNonce : Type} {n : ℕ}
    (a : Salt) (k_s : K) (tk : SessionTicket N n) (n_c n_s : RNonce) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
      (Option (BitString n)) := do
  match ← openTicketM a k_s tk with
  | none => return none
  | some rms =>
    let sk ← deriveResumpKeyM a rms n_c n_s
    return some sk

/-- `sealTicketM` makes at most `2` oracle queries. -/
public theorem isQueryBounded_sealTicketM {Salt K N RNonce : Type} {n : ℕ}
    [Fintype N] [Nonempty N] (a : Salt) (k_s : K) (rms : BitString n) :
    (sealTicketM (N := N) (RNonce := RNonce) a k_s rms).IsQueryBounded 2 := by
  unfold sealTicketM
  refine ((IsQueryBounded.sample ($ᵗ N)).bind (m := 2) fun r => ?_).mono (by omega)
  exact ((IsQueryBounded.query (spec := fun _ : ResumpDomain Salt K N RNonce n => BitString n)
    (a, .ticketPad k_s r)).bind (m := 1) fun _ =>
      (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `openTicketM` makes at most `2` oracle queries. -/
public theorem isQueryBounded_openTicketM {Salt K N RNonce : Type} {n : ℕ}
    (a : Salt) (k_s : K) (tk : SessionTicket N n) :
    (openTicketM (RNonce := RNonce) a k_s tk).IsQueryBounded 2 := by
  unfold openTicketM
  refine ((IsQueryBounded.query _).bind (m := 1) fun _ => ?_).mono (by omega)
  split_ifs
  · exact (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact (OracleComp.IsCostBounded.pure none 0).mono (by omega)

/-- `deriveResumpKeyM` makes at most `1` oracle query. -/
public theorem isQueryBounded_deriveResumpKeyM {Salt K N RNonce : Type} {n : ℕ}
    (a : Salt) (rms : BitString n) (n_c n_s : RNonce) :
    (deriveResumpKeyM (K := K) (N := N) a rms n_c n_s).IsQueryBounded 1 :=
  IsQueryBounded.query _

/-- `serverResumeM` makes at most `3` oracle queries. -/
public theorem isQueryBounded_serverResumeM {Salt K N RNonce : Type} {n : ℕ}
    (a : Salt) (k_s : K) (tk : SessionTicket N n) (n_c n_s : RNonce) :
    (serverResumeM a k_s tk n_c n_s).IsQueryBounded 3 := by
  unfold serverResumeM
  refine ((isQueryBounded_openTicketM a k_s tk).bind (m := 1) fun opt => ?_).mono (by omega)
  cases opt with
  | none => exact (OracleComp.IsCostBounded.pure none 0).mono (by omega)
  | some rms =>
    exact (isQueryBounded_deriveResumpKeyM a rms n_c n_s).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- Running `sealTicketM` against a fixed oracle `H` draws uniform `r` and seals `rms`. -/
@[simp] public theorem run_sealTicketM {Salt K N RNonce : Type} {n : ℕ}
    [Fintype N] [Nonempty N]
    (H : ResumpDomain Salt K N RNonce n → BitString n) (a : Salt) (k_s : K)
    (rms : BitString n) :
    (sealTicketM a k_s rms).run (fun x => pure (H x)) =
      ($ᵗ N) >>= fun r => pure (sealTicket a k_s H r rms) := by
  simp [sealTicketM, sealTicket, run_bind, run_sample, run_query]

/-- Running `openTicketM` against a fixed oracle `H` agrees with `openTicket`. -/
@[simp] public theorem run_openTicketM {Salt K N RNonce : Type} {n : ℕ}
    (H : ResumpDomain Salt K N RNonce n → BitString n) (a : Salt) (k_s : K)
    (tk : SessionTicket N n) :
    (openTicketM a k_s tk).run (fun x => pure (H x)) = pure (openTicket a k_s H tk) := by
  simp only [openTicketM, openTicket, run_bind, run_query, pure_bind]
  by_cases h : H (a, .ticketTag k_s tk.nonce tk.body) = tk.tag
  · simp [h]
  · simp [h, ne_comm.mp h]

/-- Running `deriveResumpKeyM` against a fixed oracle `H` agrees with `deriveResumpKey`. -/
@[simp] public theorem run_deriveResumpKeyM {Salt K N RNonce : Type} {n : ℕ}
    (H : ResumpDomain Salt K N RNonce n → BitString n) (a : Salt) (rms : BitString n)
    (n_c n_s : RNonce) :
    (deriveResumpKeyM a rms n_c n_s).run (fun x => pure (H x)) =
      pure (deriveResumpKey a H rms n_c n_s) := by
  simp [deriveResumpKeyM, deriveResumpKey]

/-- Running `serverResumeM` against a fixed oracle `H` agrees with `serverResume`. -/
@[simp] public theorem run_serverResumeM {Salt K N RNonce : Type} {n : ℕ}
    (H : ResumpDomain Salt K N RNonce n → BitString n) (a : Salt) (k_s : K)
    (tk : SessionTicket N n) (n_c n_s : RNonce) :
    (serverResumeM a k_s tk n_c n_s).run (fun x => pure (H x)) =
      pure (serverResume a k_s H tk n_c n_s) := by
  simp only [serverResumeM, serverResume, run_bind, run_openTicketM, pure_bind]
  cases openTicket a k_s H tk with
  | none => simp
  | some rms => simp

/-! ### Cross-Session Resumption Key `IND$` Experiments -/

/-- Resumption outcome returned by the server on an accepted ticket. -/
public structure ResumpOutcome (RNonce : Type) (n : ℕ) where
  /-- Server nonce sampled during session resumption. -/
  sNonce : RNonce
  /-- Derived resumption session key `H (a, .tagRes rms n_c sNonce)`. -/
  sessionKey : BitString n
  deriving DecidableEq

/-- Query issued in the cross-session resumption key `IND$` experiment. -/
public inductive ResumpQuery (N RNonce : Type) (n : ℕ) : Type
  /-- Establish a fresh initial handshake `rms` and return its stateless ticket `tk`. -/
  | issue
  /-- Submit ticket `tk` and client nonce `n_c` to the stateless resumption server. -/
  | resume (tk : SessionTicket N n) (n_c : RNonce)
  deriving DecidableEq

/-- Reply returned by the cross-session resumption challenger. -/
public inductive ResumpReply (N RNonce : Type) (n : ℕ) : Type
  /-- Ticket issued for a fresh initial handshake. -/
  | issue (tk : SessionTicket N n)
  /-- Resumption server output: `some (n_s, sk)` on valid ticket, `none` on rejection. -/
  | resume (out : Option (ResumpOutcome RNonce n))
  deriving DecidableEq

/-- Round output of an adaptive cross-session resumption adversary. -/
public inductive ResumpAction (N RNonce : Type) (n : ℕ) (State : Type) : Type
  /-- Issue a protocol query and save state `st'`. -/
  | query (q : ResumpQuery N RNonce n) (st' : State)
  /-- Terminate and output a distinguishing bit. -/
  | done (b : Bool)

/-- Online callback type for the cross-session resumption key `IND$` game. -/
public abbrev ResumpOnline (Salt K N RNonce State : Type) (n : ℕ) : Type :=
  Salt × Option (State × ResumpReply N RNonce n) →
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
      (ResumpAction N RNonce n State)

/-- `(S, T)`-`AI-ROM` adversary type for cross-session resumption key `IND$`. -/
public abbrev ResumpAdversary (Salt K N RNonce State : Type) (n S : ℕ) : Type :=
  AIROMAdversary (ResumpDomain Salt K N RNonce n) (BitString n) S
    (Salt × Option (State × ResumpReply N RNonce n)) (ResumpAction N RNonce n State)

/-- Real `r`-query cross-session resumption loop: `issue` seals a fresh uniform `rms` under
`k_s`; `resume tk n_c` runs stateless `openTicketM a k_s tk`, samples fresh `n_s`, and derives
`H (a, .tagRes rms n_c n_s)`. -/
@[expose] public noncomputable def resumpRealLoop {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype N] [Nonempty N] [Fintype RNonce] [Nonempty RNonce]
    (a : Salt) (k_s : K) (B : ResumpOnline Salt K N RNonce State n) :
    ℕ → Option (State × ResumpReply N RNonce n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool
  | 0, st => do match ← B (a, st) with | .done b => pure b | .query _ _ => pure false
  | r' + 1, st => do
    match ← B (a, st) with
    | .done b => pure b
    | .query .issue st' =>
      let rms ← ProbOracleComp.sample ($ᵗ BitString n)
      let tk ← sealTicketM a k_s rms
      resumpRealLoop a k_s B r' (some (st', .issue tk))
    | .query (.resume tk n_c) st' =>
      match ← openTicketM a k_s tk with
      | none => resumpRealLoop a k_s B r' (some (st', .resume none))
      | some rms =>
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk ← deriveResumpKeyM a rms n_c n_s
        resumpRealLoop a k_s B r' (some (st', .resume (some ⟨n_s, sk⟩)))

/-- Ideal `r`-query cross-session resumption loop: `issue` returns a uniform ticket `tk` and logs
it; `resume tk n_c` rejects unlogged tickets (`none`) and returns fresh uniform `(n_s, sk)` for
logged tickets. -/
@[expose] public noncomputable def resumpIdealLoop {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype N] [Nonempty N] [Fintype RNonce] [Nonempty RNonce]
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n) :
    ℕ → List (SessionTicket N n) → Option (State × ResumpReply N RNonce n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool
  | 0, _, st => do match ← B (a, st) with | .done b => pure b | .query _ _ => pure false
  | r' + 1, log, st => open scoped Classical in do
    match ← B (a, st) with
    | .done b => pure b
    | .query .issue st' =>
      let tk ← ProbOracleComp.sample ($ᵗ SessionTicket N n)
      resumpIdealLoop a B r' (tk :: log) (some (st', .issue tk))
    | .query (.resume tk _) st' =>
      if tk ∈ log then
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk ← ProbOracleComp.sample ($ᵗ BitString n)
        resumpIdealLoop a B r' log (some (st', .resume (some ⟨n_s, sk⟩)))
      else resumpIdealLoop a B r' log (some (st', .resume none))

/-- Real cross-session resumption key `IND$` experiment with `q` adaptive queries. -/
@[expose] public noncomputable def resumpRealExp {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] [Fintype RNonce] [Nonempty RNonce]
    (q : ℕ) (B : ResumpOnline Salt K N RNonce State n) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k_s ← ProbOracleComp.sample ($ᵗ K)
  resumpRealLoop a k_s B q none

/-- Ideal cross-session resumption key `IND$` experiment with `q` adaptive queries. -/
@[expose] public noncomputable def resumpIdealExp {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype N] [Nonempty N] [Fintype RNonce] [Nonempty RNonce]
    (q : ℕ) (B : ResumpOnline Salt K N RNonce State n) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  resumpIdealLoop a B q [] none

/-- Real `AI-ROM` cross-session resumption key `IND$` game. -/
@[expose] public noncomputable def resumpRealGame {Salt K N RNonce State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] [Fintype RNonce] [Nonempty RNonce]
    (q : ℕ) (A : ResumpAdversary Salt K N RNonce State n S) : Game :=
  open scoped Classical in airomGame (resumpRealExp q) A

/-- Ideal `AI-ROM` cross-session resumption key `IND$` game. -/
@[expose] public noncomputable def resumpIdealGame {Salt K N RNonce State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Fintype N] [Nonempty N]
    [Fintype RNonce] [Nonempty RNonce] (q : ℕ)
    (A : ResumpAdversary Salt K N RNonce State n S) : Game :=
  open scoped Classical in airomGame (resumpIdealExp q) A

/-! ### Query-Bound Helpers and `q = 0` Edge Case -/

section QueryBounds

variable {Salt K N RNonce State : Type} {n q T : ℕ}

private theorem isQueryBounded_resumpRealLoop [Fintype N] [Nonempty N]
    [Fintype RNonce] [Nonempty RNonce]
    (a : Salt) (k_s : K) {B : ResumpOnline Salt K N RNonce State n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × ResumpReply N RNonce n)),
      (resumpRealLoop a k_s B r st).IsQueryBounded ((r + 1) * (T + 3))
  | 0, st => by
    unfold resumpRealLoop
    refine ((hB (a, st)).bind (m := 3) fun resp => ?_).mono (by simp)
    cases resp with
    | done b => exact .pure b 3
    | query _ _ => exact .pure false 3
  | r' + 1, st => by
    unfold resumpRealLoop
    have heq : T + (3 + (r' + 1) * (T + 3)) = (r' + 2) * (T + 3) := by ring
    refine ((hB (a, st)).bind (m := 3 + (r' + 1) * (T + 3)) fun resp => ?_).mono heq.le
    cases resp with
    | done b => exact .pure b _
    | query qry st' => cases qry with
      | issue =>
        dsimp only
        refine ((IsQueryBounded.sample ($ᵗ BitString n)).bind (m := 3 + (r' + 1) * (T + 3))
          fun rms => ?_).mono (by omega)
        exact ((isQueryBounded_sealTicketM a k_s rms).bind fun tk =>
          isQueryBounded_resumpRealLoop a k_s hB r' (some (st', .issue tk))).mono (by omega)
      | resume tk n_c =>
        dsimp only
        refine ((isQueryBounded_openTicketM a k_s tk).bind (m := 1 + (r' + 1) * (T + 3))
          fun opt => ?_).mono (by omega)
        cases opt with
        | none => exact (isQueryBounded_resumpRealLoop a k_s hB r' _).mono (by omega)
        | some rms =>
          refine ((IsQueryBounded.sample ($ᵗ RNonce)).bind (m := 1 + (r' + 1) * (T + 3))
            fun n_s => ?_).mono (by omega)
          exact (isQueryBounded_deriveResumpKeyM a rms n_c n_s).bind fun sk =>
            isQueryBounded_resumpRealLoop a k_s hB r' _

private theorem isQueryBounded_resumpIdealLoop [Fintype N] [Nonempty N]
    [Fintype RNonce] [Nonempty RNonce]
    (a : Salt) {B : ResumpOnline Salt K N RNonce State n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SessionTicket N n)) (st : Option (State × ResumpReply N RNonce n)),
      (resumpIdealLoop a B r log st).IsQueryBounded ((r + 1) * (T + 3))
  | 0, _, st => by
    unfold resumpIdealLoop
    refine ((hB (a, st)).bind (m := 3) fun resp => ?_).mono (by simp)
    cases resp with
    | done b => exact .pure b 3
    | query _ _ => exact .pure false 3
  | r' + 1, log, st => by
    unfold resumpIdealLoop
    have heq : T + (3 + (r' + 1) * (T + 3)) = (r' + 2) * (T + 3) := by ring
    refine ((hB (a, st)).bind (m := 3 + (r' + 1) * (T + 3)) fun resp => ?_).mono heq.le
    cases resp with
    | done b => exact .pure b _
    | query qry st' => cases qry with
      | issue =>
        dsimp only
        exact ((IsQueryBounded.sample ($ᵗ SessionTicket N n)).bind
          (m := (r' + 1) * (T + 3)) fun tk =>
            isQueryBounded_resumpIdealLoop a hB r' (tk :: log)
              (some (st', .issue tk))).mono (by omega)
      | resume tk _ =>
        dsimp only
        split_ifs
        · exact (((IsQueryBounded.sample ($ᵗ RNonce)).bind (m := (r' + 1) * (T + 3))
            fun n_s => ((IsQueryBounded.sample ($ᵗ BitString n)).bind
              (m := (r' + 1) * (T + 3)) fun sk =>
                isQueryBounded_resumpIdealLoop a hB r' log
                  (some (st', .resume (some ⟨n_s, sk⟩)))).mono (by omega))).mono (by omega)
        · exact (isQueryBounded_resumpIdealLoop a hB r' log
            (some (st', .resume none))).mono (by omega)

/-- `resumpRealExp q` lifts a per-round `T`-query adversary to `(q + 1) * (T + 3)` queries. -/
public theorem isQueryBounded_resumpRealExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] [Fintype N] [Nonempty N] [Fintype RNonce] [Nonempty RNonce]
    {B : ResumpOnline Salt K N RNonce State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (resumpRealExp q B).IsQueryBounded ((q + 1) * (T + 3)) := by
  unfold resumpRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k_s =>
      isQueryBounded_resumpRealLoop a k_s hB q none

/-- `resumpIdealExp q` lifts a per-round `T`-query adversary to `(q + 1) * (T + 3)` queries. -/
public theorem isQueryBounded_resumpIdealExp [Fintype Salt] [Nonempty Salt] [Fintype N]
    [Nonempty N] [Fintype RNonce] [Nonempty RNonce]
    {B : ResumpOnline Salt K N RNonce State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (resumpIdealExp q B).IsQueryBounded ((q + 1) * (T + 3)) := by
  unfold resumpIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_resumpIdealLoop a hB q [] none

/-- With `q = 0` adaptive queries, `resumpRealExp 0` and `resumpIdealExp 0` induce identical
games against every oracle distribution `mu`. -/
public theorem resump_advantage_eq_zero_of_queries_zero
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] [Fintype RNonce] [Nonempty RNonce]
    (mu : PMF (ResumpDomain Salt K N RNonce n → BitString n))
    (B : ResumpOnline Salt K N RNonce State n) :
    Game.advantage (evalAgainstOracle mu (resumpRealExp 0 B))
      (evalAgainstOracle mu (resumpIdealExp 0 B)) = 0 := by
  have heq : evalAgainstOracle mu (resumpRealExp 0 B) =
      evalAgainstOracle mu (resumpIdealExp 0 B) := by
    refine congrArg (mu.bind ·) (funext fun H => ?_)
    simp [resumpRealExp, resumpIdealExp, resumpRealLoop, resumpIdealLoop, run_bind, run_sample,
      ProbComp.eval_bind, PMF.bind_const]
  rw [heq, Game.advantage_self]

end QueryBounds

end Cslib.Crypto.AIROM.SaltedSessionResump
