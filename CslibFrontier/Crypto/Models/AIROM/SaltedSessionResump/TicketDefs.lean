/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Defs

/-!
# Ticket Integrity and Secrecy Experiments for Salted Session Resumption

This module defines the adaptive ticket integrity (`INT-CTXT`), chosen-plaintext ticket secrecy
(`IND$-CPA`), and chosen-ciphertext ticket secrecy (`IND-CCA`) experiments and `AI-ROM` games for
the stateless session ticket scheme of `CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Defs`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSessionResump.TicketQuery`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.TicketReply`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.TicketOnline`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.TicketAdversary`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.embedTicketCpaOnline`.
* `Cslib.Crypto.AIROM.SaltedSessionResump.ticketIntCtxtExp`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ticketIntCtxtGame`.
* `Cslib.Crypto.AIROM.SaltedSessionResump.ticketCcaRealExp`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ticketCcaIdealExp`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ticketCcaRealGame`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ticketCcaIdealGame`.
* `Cslib.Crypto.AIROM.SaltedSessionResump.ticketCpaRealExp`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ticketCpaIdealExp`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ticketCpaRealGame`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ticketCpaIdealGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Ticket Secrecy and Integrity Experiments -/

/-- Adaptive query issued in the ticket `INT-CTXT` / `IND-CCA` security games. -/
public inductive TicketQuery (N : Type) (n : ℕ) (State : Type) : Type
  /-- Request sealing of `rms`, continuing with state `st`. -/
  | sealTk (rms : BitString n) (st : State)
  /-- Request opening of `tk`, continuing with state `st`. -/
  | openTk (tk : SessionTicket N n) (st : State)

/-- Reply returned by the ticket oracle: a ticket for `sealTk`, or an optional secret for
`openTk`. -/
public abbrev TicketReply (N : Type) (n : ℕ) : Type :=
  SessionTicket N n ⊕ Option (BitString n)

/-- Online ticket adversary callback type. -/
public abbrev TicketOnline (Salt K N RNonce State : Type) (n : ℕ) : Type :=
  Salt × Option (State × TicketReply N n) →
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
      (TicketQuery N n State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive ticket integrity and `IND-CCA` games. -/
public abbrev TicketAdversary (Salt K N RNonce State : Type) (n S : ℕ) : Type :=
  AIROMAdversary (ResumpDomain Salt K N RNonce n) (BitString n) S
    (Salt × Option (State × TicketReply N n)) (TicketQuery N n State ⊕ Bool)

/-- Embed a seal-only (`IND$-CPA`) ticket adversary into `TicketOnline`. -/
@[expose] public def embedTicketCpaOnline {Salt K N RNonce State : Type} {n : ℕ}
    (B : Salt × Option (State × SessionTicket N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
        ((BitString n × State) ⊕ Bool)) : TicketOnline Salt K N RNonce State n := fun c =>
  let (a, st) := c
  let st' := st.bind fun p => match p.2 with | .inl tk => some (p.1, tk) | .inr _ => none
  B (a, st') >>= fun
    | .inl (rms, st') => pure (.inl (.sealTk rms st'))
    | .inr b => pure (.inr b)

/-- Adaptive `r`-query ticket `INT-CTXT` loop. -/
@[expose] public noncomputable def ticketIntCtxtLoop {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype N] [Nonempty N] (a : Salt) (k_s : K)
    (B : TicketOnline Salt K N RNonce State n) :
    ℕ → List (SessionTicket N n) → Option (State × TicketReply N n) → Bool →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won => do
    match ← B (a, st) with
    | .inr _ => pure won
    | .inl (.sealTk rms st') =>
      let tk ← sealTicketM a k_s rms
      ticketIntCtxtLoop a k_s B r' (tk :: log) (some (st', .inl tk)) won
    | .inl (.openTk tk st') =>
      let opt ← openTicketM a k_s tk
      let forged := open scoped Classical in decide (tk ∉ log ∧ opt.isSome)
      ticketIntCtxtLoop a k_s B r' log (some (st', .inr none)) (won || forged)

/-- Ticket `INT-CTXT` experiment with `q` adaptive `sealTk`/`openTk` queries. -/
@[expose] public noncomputable def ticketIntCtxtExp {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] (q : ℕ) (B : TicketOnline Salt K N RNonce State n) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k_s ← ProbOracleComp.sample ($ᵗ K)
  ticketIntCtxtLoop a k_s B q [] none false

/-- `AI-ROM` `INT-CTXT` game for stateless session tickets. -/
@[expose] public noncomputable def ticketIntCtxtGame {Salt K N RNonce State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] [Fintype RNonce]
    (q : ℕ) (A : TicketAdversary Salt K N RNonce State n S) : Game :=
  open scoped Classical in airomGame (ticketIntCtxtExp q) A

/-- Adaptive real `IND-CCA` loop for stateless session tickets. -/
@[expose] public noncomputable def ticketCcaRealLoop {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype N] [Nonempty N] (a : Salt) (k_s : K)
    (B : TicketOnline Salt K N RNonce State n) :
    ℕ → List (SessionTicket N n) → Option (State × TicketReply N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool
  | 0, _, st => do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false
  | r' + 1, log, st => open scoped Classical in do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (.sealTk rms st') =>
      let tk ← sealTicketM a k_s rms
      ticketCcaRealLoop a k_s B r' (tk :: log) (some (st', .inl tk))
    | .inl (.openTk tk st') =>
      if tk ∈ log then ticketCcaRealLoop a k_s B r' log (some (st', .inr none))
      else
        let opt ← openTicketM a k_s tk
        ticketCcaRealLoop a k_s B r' log (some (st', .inr opt))

/-- Adaptive ideal `IND-CCA` loop for stateless session tickets: uniform tickets on `sealTk` and
`none` on `openTk`. -/
@[expose] public noncomputable def ticketCcaIdealLoop {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype N] [Nonempty N] (a : Salt) (B : TicketOnline Salt K N RNonce State n) :
    ℕ → Option (State × TicketReply N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool
  | 0, st => do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false
  | r' + 1, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (.sealTk _ st') =>
      let tk ← ProbOracleComp.sample ($ᵗ SessionTicket N n)
      ticketCcaIdealLoop a B r' (some (st', .inl tk))
    | .inl (.openTk _ st') =>
      ticketCcaIdealLoop a B r' (some (st', .inr none))

/-- Real `IND-CCA` experiment for stateless session tickets. -/
@[expose] public noncomputable def ticketCcaRealExp {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] (q : ℕ) (B : TicketOnline Salt K N RNonce State n) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k_s ← ProbOracleComp.sample ($ᵗ K)
  ticketCcaRealLoop a k_s B q [] none

/-- Ideal `IND-CCA` experiment for stateless session tickets. -/
@[expose] public noncomputable def ticketCcaIdealExp {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype N] [Nonempty N]
    (q : ℕ) (B : TicketOnline Salt K N RNonce State n) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  ticketCcaIdealLoop a B q none

/-- Real `AI-ROM` `IND-CCA` ticket secrecy game. -/
@[expose] public noncomputable def ticketCcaRealGame {Salt K N RNonce State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] [Fintype RNonce]
    (q : ℕ) (A : TicketAdversary Salt K N RNonce State n S) : Game :=
  open scoped Classical in airomGame (ticketCcaRealExp q) A

/-- Ideal `AI-ROM` `IND-CCA` ticket secrecy game. -/
@[expose] public noncomputable def ticketCcaIdealGame {Salt K N RNonce State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Fintype N] [Nonempty N] [Fintype RNonce]
    (q : ℕ) (A : TicketAdversary Salt K N RNonce State n S) : Game :=
  open scoped Classical in airomGame (ticketCcaIdealExp q) A

/-- Real `IND$-CPA` ticket secrecy experiment for a seal-only adversary. -/
@[expose] public noncomputable def ticketCpaRealExp {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N] [Nonempty N] (q : ℕ)
    (B : Salt × Option (State × SessionTicket N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool :=
  ticketCcaRealExp q (embedTicketCpaOnline B)

/-- Ideal `IND$-CPA` ticket secrecy experiment for a seal-only adversary. -/
@[expose] public noncomputable def ticketCpaIdealExp {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype N] [Nonempty N] (q : ℕ)
    (B : Salt × Option (State × SessionTicket N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool :=
  ticketCcaIdealExp q (embedTicketCpaOnline B)

/-- Real `AI-ROM` `IND$-CPA` ticket secrecy game. -/
@[expose] public noncomputable def ticketCpaRealGame {Salt K N RNonce State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] [Fintype RNonce] (q : ℕ)
    (A : AIROMAdversary (ResumpDomain Salt K N RNonce n) (BitString n) S
      (Salt × Option (State × SessionTicket N n)) ((BitString n × State) ⊕ Bool)) : Game :=
  open scoped Classical in airomGame (ticketCpaRealExp q) A

/-- Ideal `AI-ROM` `IND$-CPA` ticket secrecy game. -/
@[expose] public noncomputable def ticketCpaIdealGame {Salt K N RNonce State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Fintype N] [Nonempty N] [Fintype RNonce]
    (q : ℕ) (A : AIROMAdversary (ResumpDomain Salt K N RNonce n) (BitString n) S
      (Salt × Option (State × SessionTicket N n)) ((BitString n × State) ⊕ Bool)) : Game :=
  open scoped Classical in airomGame (ticketCpaIdealExp q) A

/-! ### Ticket Query Bounds -/

section QueryBounds

variable {Salt K N RNonce State : Type} {n q T : ℕ}

private theorem isQueryBounded_ticketIntCtxtLoop [Fintype N] [Nonempty N]
    (a : Salt) (k_s : K) {B : TicketOnline Salt K N RNonce State n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SessionTicket N n)) (st : Option (State × TicketReply N n))
      (won : Bool), (ticketIntCtxtLoop a k_s B r log st won).IsQueryBounded (r * (T + 2))
  | 0, _, _, won => by simpa [ticketIntCtxtLoop] using OracleComp.IsCostBounded.pure won 0
  | r' + 1, log, st, won => by
    unfold ticketIntCtxtLoop
    have heq : T + (2 + r' * (T + 2)) = (r' + 1) * (T + 2) := by ring
    refine ((hB (a, st)).bind (m := 2 + r' * (T + 2)) fun resp => ?_).mono heq.le
    cases resp with
    | inr _ => exact .pure won _
    | inl qry => cases qry with
      | sealTk rms st' =>
        exact (isQueryBounded_sealTicketM a k_s rms).bind fun tk =>
          isQueryBounded_ticketIntCtxtLoop a k_s hB r' (tk :: log) (some (st', .inl tk)) won
      | openTk tk st' =>
        exact (isQueryBounded_openTicketM a k_s tk).bind fun _ =>
          isQueryBounded_ticketIntCtxtLoop a k_s hB r' log (some (st', .inr none)) _

/-- `ticketIntCtxtExp q` lifts a per-round `T`-query adversary to `q * (T + 2)` queries. -/
public theorem isQueryBounded_ticketIntCtxtExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] [Fintype N] [Nonempty N] {B : TicketOnline Salt K N RNonce State n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (ticketIntCtxtExp q B).IsQueryBounded (q * (T + 2)) := by
  unfold ticketIntCtxtExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k_s =>
      isQueryBounded_ticketIntCtxtLoop a k_s hB q [] none false

private theorem isQueryBounded_ticketCcaRealLoop [Fintype N] [Nonempty N]
    (a : Salt) (k_s : K) {B : TicketOnline Salt K N RNonce State n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SessionTicket N n)) (st : Option (State × TicketReply N n)),
      (ticketCcaRealLoop a k_s B r log st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, _, st => by
    unfold ticketCcaRealLoop
    refine ((hB (a, st)).bind (m := 2) fun resp => ?_).mono (by simp)
    cases resp with
    | inl _ => exact .pure false 2
    | inr b => exact .pure b 2
  | r' + 1, log, st => by
    unfold ticketCcaRealLoop
    have heq : T + (2 + (r' + 1) * (T + 2)) = (r' + 2) * (T + 2) := by ring
    refine ((hB (a, st)).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl qry => cases qry with
      | sealTk rms st' =>
        exact (isQueryBounded_sealTicketM a k_s rms).bind fun tk =>
          isQueryBounded_ticketCcaRealLoop a k_s hB r' (tk :: log) (some (st', .inl tk))
      | openTk tk st' =>
        dsimp only
        split_ifs
        · exact (isQueryBounded_ticketCcaRealLoop a k_s hB r' log _).mono (by omega)
        · exact (isQueryBounded_openTicketM a k_s tk).bind fun opt =>
            isQueryBounded_ticketCcaRealLoop a k_s hB r' log (some (st', .inr opt))

private theorem isQueryBounded_ticketCcaIdealLoop [Fintype N] [Nonempty N]
    (a : Salt) {B : TicketOnline Salt K N RNonce State n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × TicketReply N n)),
      (ticketCcaIdealLoop a B r st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, st => by
    unfold ticketCcaIdealLoop
    refine ((hB (a, st)).bind (m := 2) fun resp => ?_).mono (by simp)
    cases resp with
    | inl _ => exact .pure false 2
    | inr b => exact .pure b 2
  | r' + 1, st => by
    unfold ticketCcaIdealLoop
    have heq : T + (2 + (r' + 1) * (T + 2)) = (r' + 2) * (T + 2) := by ring
    refine ((hB (a, st)).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl qry => cases qry with
      | sealTk _ st' =>
        exact ((IsQueryBounded.sample ($ᵗ SessionTicket N n)).bind fun tk =>
          isQueryBounded_ticketCcaIdealLoop a hB r' (some (st', .inl tk))).mono (by omega)
      | openTk _ st' =>
        exact (isQueryBounded_ticketCcaIdealLoop a hB r' (some (st', .inr none))).mono (by omega)

/-- `ticketCcaRealExp q` lifts a per-round `T`-query adversary to `(q + 1) * (T + 2)` queries. -/
public theorem isQueryBounded_ticketCcaRealExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] [Fintype N] [Nonempty N] {B : TicketOnline Salt K N RNonce State n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (ticketCcaRealExp q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  unfold ticketCcaRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k_s =>
      isQueryBounded_ticketCcaRealLoop a k_s hB q [] none

/-- `ticketCcaIdealExp q` lifts a per-round `T`-query adversary to `(q + 1) * (T + 2)` queries. -/
public theorem isQueryBounded_ticketCcaIdealExp [Fintype Salt] [Nonempty Salt] [Fintype N]
    [Nonempty N] {B : TicketOnline Salt K N RNonce State n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (ticketCcaIdealExp q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  unfold ticketCcaIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_ticketCcaIdealLoop a hB q none

/-- `embedTicketCpaOnline` preserves per-round query bounds. -/
public theorem isQueryBounded_embedTicketCpaOnline
    {B : Salt × Option (State × SessionTicket N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
        ((BitString n × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (embedTicketCpaOnline B c).IsQueryBounded T := fun _ => by
  refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
  cases resp with
  | inl p => exact OracleComp.IsCostBounded.pure (Sum.inl (TicketQuery.sealTk p.1 p.2)) 0
  | inr b => exact OracleComp.IsCostBounded.pure (Sum.inr b) 0

end QueryBounds

end Cslib.Crypto.AIROM.SaltedSessionResump
