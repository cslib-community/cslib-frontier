/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.OracleBridge
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketDefs

/-!
# Bridging Ticket Security Loops to `SaltedAE`

This module adapts `TicketOnline` and encryption-only ticket adversaries to `SaltedAEOnline` via
`aeSimHandler` and proves exact execution equivalence between `ticketIntCtxtLoop`,
`ticketCcaRealLoop`, `ticketCcaIdealLoop` and their `SaltedAE` counterparts.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp

section AEBridge

variable {Salt K N RNonce State : Type} {n : ℕ}

/-- Convert a `TicketReply` to a `SaltedAEReply`. -/
@[expose] public def ticketReplyToAE (rep : TicketReply N n) : SaltedAEReply N n :=
  match rep with
  | .inl tk => .inl (ticketToAE tk)
  | .inr opt => .inr opt

/-- Convert a `SaltedAEReply` to a `TicketReply`. -/
@[expose] public def ticketReplyOfAE (rep : SaltedAEReply N n) : TicketReply N n :=
  match rep with
  | .inl ct => .inl (ticketOfAE ct)
  | .inr opt => .inr opt

private theorem option_map_ticketReply_eq (st : Option (State × TicketReply N n)) :
    (st.map fun p => (p.1, ticketReplyToAE p.2)).map
      (fun p => (p.1, ticketReplyOfAE p.2)) = st := by
  rcases st with _ | ⟨s, rep⟩
  · rfl
  · cases rep
    · rfl
    · rfl

/-- Adapt a `TicketOnline` adversary to `SaltedAEOnline` with `H_res` fixed. -/
@[expose] public noncomputable def toAETicketOnline
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (B : TicketOnline Salt K N RNonce State n) :
    SaltedAEOnline Salt K N State n := fun (a, st) => do
  let st' := st.map fun p => (p.1, ticketReplyOfAE p.2)
  match ← ProbOracleComp.simulate (aeSimHandler H_res) (B (a, st')) with
  | .inr b => pure (.inr b)
  | .inl (.sealTk rms st'') => pure (.inl (.enc rms st''))
  | .inl (.openTk tk st'') => pure (.inl (.dec (ticketToAE tk) st''))

/-- Query bound for `toAETicketOnline`. -/
public theorem isQueryBounded_toAETicketOnline {T : ℕ}
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    {B : TicketOnline Salt K N RNonce State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (toAETicketOnline H_res B c).IsQueryBounded T := fun (a, st) => by
  unfold toAETicketOnline
  refine ((isQueryBounded_simulate_one (isQueryBounded_aeSimHandler H_res) (hB (a, _))).bind
    (m := 0) fun resp => ?_).mono (by omega)
  cases resp with
  | inr b => exact OracleComp.IsCostBounded.pure (Sum.inr b) 0
  | inl qry => cases qry with
    | sealTk rms st'' =>
      exact OracleComp.IsCostBounded.pure (Sum.inl (SaltedAEQuery.enc rms st'')) 0
    | openTk tk st'' =>
      exact OracleComp.IsCostBounded.pure (Sum.inl (SaltedAEQuery.dec (ticketToAE tk) st'')) 0

/-- Adapt a CPA ticket adversary to a `SaltedAE` CPA adversary with `H_res` fixed. -/
@[expose] public noncomputable def toAETicketCpaOnline
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (B : Salt × Option (State × SessionTicket N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    Salt × Option (State × SaltedAECiphertext N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
        ((BitString n × State) ⊕ Bool) := fun (a, st) =>
  let st' := st.map fun p => (p.1, ticketOfAE p.2)
  ProbOracleComp.simulate (aeSimHandler H_res) (B (a, st'))

/-- Query bound for `toAETicketCpaOnline`. -/
public theorem isQueryBounded_toAETicketCpaOnline {T : ℕ}
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    {B : Salt × Option (State × SessionTicket N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
        ((BitString n × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (toAETicketCpaOnline H_res B c).IsQueryBounded T := fun (a, _) =>
  isQueryBounded_simulate_one (isQueryBounded_aeSimHandler H_res) (hB (a, _))

/-- Embedding a CPA ticket adversary commutes with `toAETicketOnline`. -/
public theorem toAETicketOnline_embed_eq
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (B : Salt × Option (State × SessionTicket N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    toAETicketOnline H_res (embedTicketCpaOnline B) =
      embedSaltedAECpaOnline (toAETicketCpaOnline H_res B) := by
  funext ⟨a, st⟩
  unfold toAETicketOnline embedTicketCpaOnline embedSaltedAECpaOnline toAETicketCpaOnline
  dsimp only
  rcases st with _ | ⟨s, rep⟩
  · simp only [ProbOracleComp.simulate_bind, bind_assoc]
    refine congrArg (Bind.bind (ProbOracleComp.simulate (aeSimHandler H_res) (B (a, none))))
      (funext fun resp => ?_)
    cases resp with
    | inl p => simp
    | inr b => simp
  · cases rep with
    | inl ct =>
      simp only [ticketReplyOfAE, ticketOfAE, ProbOracleComp.simulate_bind, bind_assoc]
      refine congrArg (Bind.bind (ProbOracleComp.simulate (aeSimHandler H_res)
        (B (a, some (s, ⟨ct.nonce, ct.body, ct.tag⟩))))) (funext fun resp => ?_)
      cases resp with
      | inl p => simp
      | inr b => simp
    | inr opt =>
      simp only [ticketReplyOfAE, ProbOracleComp.simulate_bind, bind_assoc]
      refine congrArg (Bind.bind (ProbOracleComp.simulate (aeSimHandler H_res) (B (a, none))))
        (funext fun resp => ?_)
      cases resp with
      | inl p => simp
      | inr b => simp

private theorem ticketToAE_mem_map_iff (tk : SessionTicket N n)
    (log : List (SessionTicket N n)) :
    ticketToAE tk ∈ log.map ticketToAE ↔ tk ∈ log :=
  List.mem_map.trans ⟨fun ⟨t, ht, h⟩ => by
    cases t
    cases tk
    simp only [ticketToAE, SaltedAECiphertext.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ht, fun h => ⟨tk, h, rfl⟩⟩

/-- `ticketIntCtxtLoop` matches `saltedAEIntCtxtLoop` under `combineOracle` and
`toAETicketOnline`. -/
public theorem run_ticketIntCtxtLoop_eq [Fintype N] [Nonempty N]
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : TicketOnline Salt K N RNonce State n) :
    ∀ (r : ℕ) (log : List (SessionTicket N n)) (st : Option (State × TicketReply N n))
      (won : Bool),
      (ticketIntCtxtLoop a k_s B r log st won).run (fun d => pure (combineOracle H_ae H_res d)) =
        (saltedAEIntCtxtLoop a k_s (toAETicketOnline H_res B) r (log.map ticketToAE)
          (st.map fun p => (p.1, ticketReplyToAE p.2)) won).run (fun x => pure (H_ae x))
  | 0, _, _, won => by simp [ticketIntCtxtLoop, saltedAEIntCtxtLoop]
  | r' + 1, log, st, won => by
    rw [ticketIntCtxtLoop, saltedAEIntCtxtLoop, toAETicketOnline]
    simp only [run_bind, bind_assoc, option_map_ticketReply_eq, run_simulate_aeSimHandler]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr b => simp
    | inl qry => cases qry with
      | sealTk rms st' =>
        simp only [run_bind, bind_assoc, run_pure, pure_bind, run_sealTicketM, sealTicket,
          run_sample, run_query]
        refine congrArg (Bind.bind ($ᵗ N)) (funext fun r => ?_)
        have hpad : combineOracle H_ae H_res (a, .ticketPad k_s r) = H_ae (a, k_s, .inl r) := rfl
        have htag : combineOracle H_ae H_res
            (a, .ticketTag k_s r (rms + H_ae (a, k_s, .inl r))) =
            H_ae (a, k_s, .inr (r, rms + H_ae (a, k_s, .inl r))) := rfl
        rw [hpad, htag]
        exact run_ticketIntCtxtLoop_eq H_ae H_res a k_s B r' _ _ won
      | openTk tk st' =>
        simp only [run_bind, run_pure, pure_bind, run_query]
        rw [run_openTicketM]
        simp only [openTicket, pure_bind]
        have htag : combineOracle H_ae H_res (a, .ticketTag k_s tk.nonce tk.body) =
            H_ae (a, k_s, .inr (tk.nonce, tk.body)) := rfl
        rw [htag]
        by_cases h : tk.tag = H_ae (a, k_s, .inr (tk.nonce, tk.body))
        · have hdec : (won || open scoped Classical in decide (tk ∉ log ∧
              (if tk.tag = H_ae (a, k_s, .inr (tk.nonce, tk.body)) then
                some (tk.body + combineOracle H_ae H_res (a, ResumpInput.ticketPad k_s tk.nonce))
              else none).isSome = true)) =
              (won || open scoped Classical in decide (ticketToAE tk ∉ log.map ticketToAE ∧
                H_ae (a, k_s, .inr ((ticketToAE tk).nonce, (ticketToAE tk).body)) =
                  (ticketToAE tk).tag)) := by
            classical
            congr 2
            rw [ticketToAE_mem_map_iff]
            simp [ticketToAE, h]
          rw [hdec]
          exact run_ticketIntCtxtLoop_eq H_ae H_res a k_s B r' log _ _
        · have hdec : (won || open scoped Classical in decide (tk ∉ log ∧
              (if tk.tag = H_ae (a, k_s, .inr (tk.nonce, tk.body)) then
                some (tk.body + combineOracle H_ae H_res (a, ResumpInput.ticketPad k_s tk.nonce))
              else none).isSome = true)) =
              (won || open scoped Classical in decide (ticketToAE tk ∉ log.map ticketToAE ∧
                H_ae (a, k_s, .inr ((ticketToAE tk).nonce, (ticketToAE tk).body)) =
                  (ticketToAE tk).tag)) := by
            classical
            congr 2
            rw [ticketToAE_mem_map_iff]
            simp [ticketToAE, h, eq_comm]
          rw [hdec]
          exact run_ticketIntCtxtLoop_eq H_ae H_res a k_s B r' log _ _

/-- `ticketCcaRealLoop` matches `saltedAECcaRealLoop` under `combineOracle` and
`toAETicketOnline`. -/
public theorem run_ticketCcaRealLoop_eq [Fintype N] [Nonempty N]
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : TicketOnline Salt K N RNonce State n) :
    ∀ (r : ℕ) (log : List (SessionTicket N n)) (st : Option (State × TicketReply N n)),
      (ticketCcaRealLoop a k_s B r log st).run (fun d => pure (combineOracle H_ae H_res d)) =
        (saltedAECcaRealLoop a k_s (toAETicketOnline H_res B) r (log.map ticketToAE)
          (st.map fun p => (p.1, ticketReplyToAE p.2))).run (fun x => pure (H_ae x))
  | 0, _, st => by
    rw [ticketCcaRealLoop, saltedAECcaRealLoop, toAETicketOnline]
    simp only [run_bind, bind_assoc, option_map_ticketReply_eq, run_simulate_aeSimHandler]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr b => simp
    | inl qry => cases qry with
      | sealTk _ _ => simp
      | openTk _ _ => simp
  | r' + 1, log, st => by
    rw [ticketCcaRealLoop, saltedAECcaRealLoop, toAETicketOnline]
    simp only [run_bind, bind_assoc, option_map_ticketReply_eq, run_simulate_aeSimHandler]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr b => simp
    | inl qry => cases qry with
      | sealTk rms st' =>
        simp only [run_bind, bind_assoc, run_pure, pure_bind, run_sealTicketM, sealTicket,
          run_sample, run_query]
        refine congrArg (Bind.bind ($ᵗ N)) (funext fun r => ?_)
        exact run_ticketCcaRealLoop_eq H_ae H_res a k_s B r' _ _
      | openTk tk st' =>
        by_cases hm : tk ∈ log
        · have hmem : ticketToAE tk ∈ log.map ticketToAE := (ticketToAE_mem_map_iff tk log).mpr hm
          simp only [hm, hmem, ↓reduceIte, run_pure, pure_bind]
          exact run_ticketCcaRealLoop_eq H_ae H_res a k_s B r' log _
        · have hmem : ticketToAE tk ∉ log.map ticketToAE := mt (ticketToAE_mem_map_iff tk log).mp hm
          simp only [hm, hmem, ↓reduceIte, run_bind, run_pure, run_query, pure_bind]
          rw [run_openTicketM]
          simp only [openTicket, pure_bind]
          have htag : combineOracle H_ae H_res (a, .ticketTag k_s tk.nonce tk.body) =
              H_ae (a, k_s, .inr (tk.nonce, tk.body)) := rfl
          have hpad : combineOracle H_ae H_res (a, .ticketPad k_s tk.nonce) =
              H_ae (a, k_s, .inl tk.nonce) := rfl
          rw [htag, hpad]
          dsimp only [ticketToAE]
          by_cases h : H_ae (a, k_s, .inr (tk.nonce, tk.body)) = tk.tag
          · simp only [h, ↓reduceIte]
            exact run_ticketCcaRealLoop_eq H_ae H_res a k_s B r' log _
          · simp only [h, ne_comm.mp h, ↓reduceIte]
            exact run_ticketCcaRealLoop_eq H_ae H_res a k_s B r' log _

/-- `ticketCcaIdealLoop` matches `saltedAECcaIdealLoop` in output distribution. -/
public theorem eval_ticketCcaIdealLoop_eq [Fintype N] [Nonempty N]
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : TicketOnline Salt K N RNonce State n) :
    ∀ (r : ℕ) (st : Option (State × TicketReply N n)),
      ProbComp.eval ((ticketCcaIdealLoop a B r st).run
          fun d => pure (combineOracle H_ae H_res d)) =
        ProbComp.eval ((saltedAECcaIdealLoop a (toAETicketOnline H_res B) r
          (st.map fun p => (p.1, ticketReplyToAE p.2))).run fun x => pure (H_ae x))
  | 0, st => by
    rw [ticketCcaIdealLoop, saltedAECcaIdealLoop, toAETicketOnline]
    simp only [run_bind, bind_assoc, option_map_ticketReply_eq, run_simulate_aeSimHandler,
      ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => simp
    | inl qry => cases qry with
      | sealTk _ _ => simp
      | openTk _ _ => simp
  | r' + 1, st => by
    rw [ticketCcaIdealLoop, saltedAECcaIdealLoop, toAETicketOnline]
    simp only [run_bind, bind_assoc, option_map_ticketReply_eq, run_simulate_aeSimHandler,
      ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => simp
    | inl qry => cases qry with
      | sealTk _ st' =>
        simp only [run_bind, run_sample, run_pure, ProbComp.eval_bind,
          ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
        refine (congrArg (PMF.bind _) (funext fun tk =>
          eval_ticketCcaIdealLoop_eq H_ae H_res a B r' (some (st', .inl tk)))).trans ?_
        simp only [Option.map_some, ticketReplyToAE]
        have hmap : ((PMF.uniformOfFintype (SessionTicket N n)).bind fun tk =>
            ProbComp.eval ((saltedAECcaIdealLoop a (toAETicketOnline H_res B) r'
              (some (st', .inl (ticketToAE tk)))).run fun x => pure (H_ae x))) =
            ((PMF.uniformOfFintype (SessionTicket N n)).map ticketToAE).bind fun ct =>
              ProbComp.eval ((saltedAECcaIdealLoop a (toAETicketOnline H_res B) r'
                (some (st', .inl ct))).run fun x => pure (H_ae x)) := by
          rw [PMF.bind_map]
          rfl
        rw [hmap, map_ticketToAE_uniformOfFintype]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      | openTk _ st' =>
        simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind]
        exact eval_ticketCcaIdealLoop_eq H_ae H_res a B r' _

end AEBridge

end Cslib.Crypto.AIROM.SaltedSessionResump
