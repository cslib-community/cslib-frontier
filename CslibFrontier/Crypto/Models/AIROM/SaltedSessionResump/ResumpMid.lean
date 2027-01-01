/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.OracleBridge
import CslibFrontier.Crypto.Models.AIROM.SaltedAE.IndCpa

/-!
# Hop 1: Replacing Ticket Sealing/Opening with Uniform Tickets and Session Table

This module defines the intermediate `resumpMidLoop` / `resumpMidExp` experiment in which
`issue` returns a uniform random `SessionTicket` paired with `rms` in a server-side list table
and `resume` looks up `tk` in that table (rejecting unissued tickets). Using `OracleBridge` and
`bfrom_saltedAE_indCca_le`, it proves `bfrom_resump_real_to_mid_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Intermediate Session-Table Hybrid (`resumpMidExp`) -/

/-- Intermediate `r`-query resumption loop: `issue` samples a uniform ticket `tk` and records
`(tk, rms)` in `table`; `resume tk n_c` accepts iff `lookupTicket table tk = some rms`, using
the real salted `H_res` to derive the resumption session key. -/
@[expose] public noncomputable def resumpMidLoop {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype N] [Nonempty N] [DecidableEq N] [Fintype RNonce] [Nonempty RNonce]
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n) :
    ℕ → List (SessionTicket N n × BitString n) → Option (State × ResumpReply N RNonce n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool
  | 0, _, st => do match ← B (a, st) with | .done b => pure b | .query _ _ => pure false
  | r' + 1, table, st => do
    match ← B (a, st) with
    | .done b => pure b
    | .query .issue st' =>
      let rms ← ProbOracleComp.sample ($ᵗ BitString n)
      let tk ← ProbOracleComp.sample ($ᵗ SessionTicket N n)
      resumpMidLoop a B r' ((tk, rms) :: table) (some (st', .issue tk))
    | .query (.resume tk n_c) st' =>
      match lookupTicket table tk with
      | none => resumpMidLoop a B r' table (some (st', .resume none))
      | some rms =>
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk ← deriveResumpKeyM a rms n_c n_s
        resumpMidLoop a B r' table (some (st', .resume (some ⟨n_s, sk⟩)))

/-- Intermediate cross-session resumption experiment with `q` adaptive queries. -/
@[expose] public noncomputable def resumpMidExp {Salt K N RNonce State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (q : ℕ) (B : ResumpOnline Salt K N RNonce State n) :
    ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  resumpMidLoop a B q [] none

/-! ### Reduction from `resumpRealExp` vs `resumpMidExp` to Salted AE `IND-CCA` -/

section RealToMid

variable {Salt K N RNonce State : Type} {n P q T : ℕ}
  [Fintype N] [Nonempty N] [DecidableEq N]
  [Fintype RNonce] [Nonempty RNonce]

private noncomputable def evalStep0 (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n)
    (table : List (SessionTicket N n × BitString n))
    (stB : Option (State × ResumpReply N RNonce n)) : PMF Bool :=
  ProbComp.eval (do
    match ← (aeStepFrom H_res B a table stB).run fun x => pure (H_ae x) with
    | .inr b => pure b
    | .inl _ => pure false)

private noncomputable def ccaRealTail (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) :
    ℕ → List (SessionTicket N n × BitString n) →
      Option (State × ResumpReply N RNonce n) → PMF Bool
  | 0, table, stB => evalStep0 H_ae H_res a B table stB
  | r' + 1, table, stB => open scoped Classical in
    let log : List (SaltedAECiphertext N n) := table.map fun p => ticketToAE p.1
    ProbComp.eval ((do
      match ← aeStepFrom H_res B a table stB with
      | Sum.inr b => pure b
      | Sum.inl (SaltedAEQuery.enc rms st') =>
        let rNonce ← ProbOracleComp.sample ($ᵗ N)
        let pad ← ProbOracleComp.query (a, k_s, Sum.inl rNonce)
        let tag ← ProbOracleComp.query (a, k_s, Sum.inr (rNonce, rms + pad))
        saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
          (⟨rNonce, rms + pad, tag⟩ :: log) (some (st', Sum.inl ⟨rNonce, rms + pad, tag⟩))
      | Sum.inl (SaltedAEQuery.dec ct st') =>
        if ct ∈ log then
          saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r' log (some (st', Sum.inr none))
        else do
          let t' ← ProbOracleComp.query (a, k_s, Sum.inr (ct.nonce, ct.body))
          if t' = ct.tag then
            let pad ← ProbOracleComp.query (a, k_s, Sum.inl ct.nonce)
            saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r' log
              (some (st', Sum.inr (some (ct.body + pad))))
          else
            saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r' log
              (some (st', Sum.inr none))).run
      fun x => pure (H_ae x))

private theorem eval_saltedRealLoop_succ_eq
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) (r' : ℕ)
    (table : List (SessionTicket N n × BitString n))
    (stB : Option (State × ResumpReply N RNonce n))
    (st : Option (ARState State N RNonce n × SaltedAEReply N n))
    (h : toAEResumpOnline H_res B (a, st) = aeStepFrom H_res B a table stB) :
    ProbComp.eval ((saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) (r' + 1)
        (table.map fun p => ticketToAE p.1) st).run fun x => pure (H_ae x)) =
      ccaRealTail H_ae H_res a k_s B (r' + 1) table stB := by
  rw [saltedAECcaRealLoop, ccaRealTail, h]
  simp only [run_bind, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun resp => ?_)
  cases resp with
  | inr b => rfl
  | inl qry => cases qry with
    | enc _ _ => rfl
    | dec ct _ =>
      dsimp only
      classical
      by_cases hc : ct ∈ table.map fun p => ticketToAE p.1
      · simp [hc]
      · simp [hc]

private theorem eval_saltedRealLoop0_eq
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n)
    (table : List (SessionTicket N n × BitString n))
    (stB : Option (State × ResumpReply N RNonce n))
    (log : List (SaltedAECiphertext N n))
    (st : Option (ARState State N RNonce n × SaltedAEReply N n))
    (h : toAEResumpOnline H_res B (a, st) = aeStepFrom H_res B a table stB) :
    ProbComp.eval ((saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) 0 log st).run
        fun x => pure (H_ae x)) = ccaRealTail H_ae H_res a k_s B 0 table stB := by
  rw [saltedAECcaRealLoop, ccaRealTail, h, evalStep0]
  simp only [run_bind, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  cases x with
  | inl _ => simp
  | inr b => simp

private theorem ccaRealTail_resumed (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) (r' : ℕ)
    (st' : State) (table : List (SessionTicket N n × BitString n))
    (tk : SessionTicket N n) (n_c : RNonce) (opt : Option (BitString n)) :
    ProbComp.eval ((saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
        (table.map fun p => ticketToAE p.1)
        (some (.resumed st' table tk n_c, .inr opt))).run (fun x => pure (H_ae x))) =
      (match (lookupTicket table tk).or opt with
      | none => ccaRealTail H_ae H_res a k_s B r' table (some (st', .resume none))
      | some rms => (PMF.uniformOfFintype RNonce).bind fun n_s =>
        ccaRealTail H_ae H_res a k_s B r' table
          (some (st', .resume (some ⟨n_s, H_res (a, rms, n_c, n_s)⟩)))) := by
  have hstep : toAEResumpOnline H_res B (a, some (.resumed st' table tk n_c, .inr opt)) =
      (match (lookupTicket table tk).or opt with
      | none => aeStepFrom H_res B a table (some (st', .resume none))
      | some rms => do
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        aeStepFrom H_res B a table
          (some (st', .resume (some ⟨n_s, H_res (a, rms, n_c, n_s)⟩)))) := rfl
  cases hl : (lookupTicket table tk).or opt with
  | none => cases r' with
    | zero => exact eval_saltedRealLoop0_eq H_ae H_res a k_s B table _ _ _ (by rw [hstep, hl])
    | succ r'' =>
      exact eval_saltedRealLoop_succ_eq H_ae H_res a k_s B r'' table _ _ (by rw [hstep, hl])
  | some rms => cases r' with
    | zero =>
      rw [saltedAECcaRealLoop, hstep, hl]
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun _ => ?_)
      rw [ccaRealTail, evalStep0]
      simp only [ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      cases x with
      | inl _ => simp
      | inr b => simp
    | succ r'' =>
      rw [saltedAECcaRealLoop, hstep, hl]
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun _ => ?_)
      rw [ccaRealTail]
      simp only [run_bind, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      cases x with
      | inr b => rfl
      | inl qry => cases qry with
        | enc _ _ => rfl
        | dec ct _ =>
          dsimp only
          classical
          by_cases hc : ct ∈ table.map fun p => ticketToAE p.1
          · simp [hc]
          · simp [hc]

private theorem eval_resumpRealLoop_resume_none_eq
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) (r' : ℕ)
    (table : List (SessionTicket N n × BitString n))
    (htable : ∀ p ∈ table, openTicket a k_s (combineOracle H_ae H_res) p.1 = some p.2)
    (hih : ∀ table' stB',
      (∀ p ∈ table', openTicket a k_s (combineOracle H_ae H_res) p.1 = some p.2) →
      ProbComp.eval ((resumpRealLoop a k_s B r' stB').run
          fun d => pure (combineOracle H_ae H_res d)) =
        ccaRealTail H_ae H_res a k_s B r' table' stB')
    (st' : State) (tk : SessionTicket N n) (n_c : RNonce)
    (hl : lookupTicket table tk = none) :
    ProbComp.eval ((match openTicket a k_s (combineOracle H_ae H_res) tk with
        | none => resumpRealLoop a k_s B r' (some (st', .resume none))
        | some rms =>
          ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
            deriveResumpKeyM a rms n_c n_s >>= fun sk =>
              resumpRealLoop a k_s B r' (some (st', .resume (some ⟨n_s, sk⟩)))).run
        fun d => pure (combineOracle H_ae H_res d)) =
      ProbComp.eval ((if ticketToAE tk ∈ table.map fun p => ticketToAE p.1 then
        saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
          (table.map fun p => ticketToAE p.1) (some (.resumed st' table tk n_c, .inr none))
      else do
        let t' ← ProbOracleComp.query (a, k_s, .inr (tk.nonce, tk.body))
        if t' = tk.tag then
          let pad ← ProbOracleComp.query (a, k_s, .inl tk.nonce)
          saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
            (table.map fun p => ticketToAE p.1)
            (some (.resumed st' table tk n_c, .inr (some (tk.body + pad))))
        else
          saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
            (table.map fun p => ticketToAE p.1) (some (.resumed st' table tk n_c, .inr none))).run
        fun x => pure (H_ae x)) := by
  have hnot : ticketToAE tk ∉ table.map fun p => ticketToAE p.1 := by
    intro hmem
    obtain ⟨p, hp, hptk⟩ := List.mem_map.mp hmem
    have hp1 : p.1 = tk := by
      rcases p with ⟨⟨n1, b1, t1⟩, _⟩
      cases tk
      simp only [ticketToAE, SaltedAECiphertext.mk.injEq] at hptk
      rcases hptk with ⟨rfl, rfl, rfl⟩
      rfl
    exact not_mem_of_lookupTicket_eq_none hl (List.mem_map.mpr ⟨p, hp, hp1⟩)
  rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
  simp only [run_bind, run_query, openTicket, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]
  have htag : combineOracle H_ae H_res (a, .ticketTag k_s tk.nonce tk.body) =
      H_ae (a, k_s, .inr (tk.nonce, tk.body)) := rfl
  have hpad : combineOracle H_ae H_res (a, .ticketPad k_s tk.nonce) =
      H_ae (a, k_s, .inl tk.nonce) := rfl
  rw [htag, hpad]
  by_cases h : H_ae (a, k_s, .inr (tk.nonce, tk.body)) = tk.tag
  · simp only [h, ↓reduceIte, run_bind, run_query, run_sample, run_deriveResumpKeyM,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
    rw [ccaRealTail_resumed, hl]
    simp only [Option.none_or]
    refine congrArg (PMF.bind _) (funext fun n_s => ?_)
    exact hih table _ htable
  · simp only [h, ne_comm.mp h, ↓reduceIte]
    rw [ccaRealTail_resumed, hl, Option.or_none]
    exact hih table _ htable

private theorem eval_resumpRealLoop_resume_eq
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) (r' : ℕ)
    (table : List (SessionTicket N n × BitString n))
    (htable : ∀ p ∈ table, openTicket a k_s (combineOracle H_ae H_res) p.1 = some p.2)
    (hih : ∀ table' stB',
      (∀ p ∈ table', openTicket a k_s (combineOracle H_ae H_res) p.1 = some p.2) →
      ProbComp.eval ((resumpRealLoop a k_s B r' stB').run
          fun d => pure (combineOracle H_ae H_res d)) =
        ccaRealTail H_ae H_res a k_s B r' table' stB')
    (st' : State) (tk : SessionTicket N n) (n_c : RNonce) :
    ProbComp.eval ((openTicketM a k_s tk >>= fun opt => match opt with
        | none => resumpRealLoop a k_s B r' (some (st', .resume none))
        | some rms =>
          ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
            deriveResumpKeyM a rms n_c n_s >>= fun sk =>
              resumpRealLoop a k_s B r' (some (st', .resume (some ⟨n_s, sk⟩)))).run
        fun d => pure (combineOracle H_ae H_res d)) =
      ProbComp.eval ((if ticketToAE tk ∈ table.map fun p => ticketToAE p.1 then
        saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
          (table.map fun p => ticketToAE p.1) (some (.resumed st' table tk n_c, .inr none))
      else do
        let t' ← ProbOracleComp.query (a, k_s, .inr (tk.nonce, tk.body))
        if t' = tk.tag then
          let pad ← ProbOracleComp.query (a, k_s, .inl tk.nonce)
          saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
            (table.map fun p => ticketToAE p.1)
            (some (.resumed st' table tk n_c, .inr (some (tk.body + pad))))
        else
          saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
            (table.map fun p => ticketToAE p.1) (some (.resumed st' table tk n_c, .inr none))).run
        fun x => pure (H_ae x)) := by
  simp only [run_bind, ProbComp.eval_bind]
  rw [run_openTicketM]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  cases hl : lookupTicket table tk with
  | some rms =>
    have hmem : ticketToAE tk ∈ table.map fun p => ticketToAE p.1 :=
      List.mem_map.mpr ⟨(tk, rms), mem_of_lookupTicket_eq_some hl, rfl⟩
    have hopen : openTicket a k_s (combineOracle H_ae H_res) tk = some rms :=
      htable (tk, rms) (mem_of_lookupTicket_eq_some hl)
    rw [hopen, ite_eq_left_iff.mpr fun hn => absurd hmem hn, ccaRealTail_resumed, hl,
      Option.or_none]
    simp only [run_bind, run_sample, run_deriveResumpKeyM, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun n_s => ?_)
    exact hih table _ htable
  | none =>
    exact eval_resumpRealLoop_resume_none_eq H_ae H_res a k_s B r' table htable hih st' tk n_c hl

private theorem eval_resumpRealLoop_eq_ccaRealTail
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) :
    ∀ (r : ℕ) (table : List (SessionTicket N n × BitString n))
      (stB : Option (State × ResumpReply N RNonce n)),
      (∀ p ∈ table, openTicket a k_s (combineOracle H_ae H_res) p.1 = some p.2) →
      ProbComp.eval ((resumpRealLoop a k_s B r stB).run
          fun d => pure (combineOracle H_ae H_res d)) =
        ccaRealTail H_ae H_res a k_s B r table stB
  | 0, table, stB, _ => by
    unfold resumpRealLoop ccaRealTail evalStep0 aeStepFrom
    simp only [run_bind, bind_assoc, run_simulate_aeSimHandler, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | done b => simp
    | query qry st' => cases qry with
      | issue =>
        simp [run_sample, run_pure, Function.comp_def, ProbComp.eval_uniform, PMF.bind_const]
      | resume tk n_c => simp [run_pure]
  | r' + 1, table, stB, htable => by
    unfold resumpRealLoop ccaRealTail aeStepFrom
    simp only [run_bind, bind_assoc, run_simulate_aeSimHandler, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | done b => simp
    | query qry st' => cases qry with
      | issue =>
        simp only [bind_assoc, run_bind, run_sample, run_pure, pure_bind, run_sealTicketM,
          sealTicket, run_query, combineOracle, resumpDomEquiv, ProbComp.eval_bind,
          ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun rms => congrArg (PMF.bind _) (funext fun rN => ?_))
        let tk : SessionTicket N n :=
          ⟨rN, rms + H_ae (a, k_s, .inl rN),
            H_ae (a, k_s, .inr (rN, rms + H_ae (a, k_s, .inl rN)))⟩
        have hopen : openTicket a k_s (combineOracle H_ae H_res) tk = some rms := by
          simpa [tk, sealTicket, combineOracle, resumpDomEquiv] using
            openTicket_sealTicket (a := a) (k_s := k_s) (H := combineOracle H_ae H_res) rN rms
        have htable' : ∀ p ∈ (tk, rms) :: table,
            openTicket a k_s (combineOracle H_ae H_res) p.1 = some p.2 := fun p hp =>
          (List.mem_cons.mp hp).elim (fun h => h ▸ hopen) (htable p)
        have hih := eval_resumpRealLoop_eq_ccaRealTail H_ae H_res a k_s B r'
          ((tk, rms) :: table) (some (st', .issue tk)) htable'
        have hstep : toAEResumpOnline H_res B
            (a, some (.issued st' table rms, .inl (ticketToAE tk))) =
            aeStepFrom H_res B a ((tk, rms) :: table) (some (st', .issue tk)) := rfl
        cases r' with
        | zero =>
          exact hih.trans (eval_saltedRealLoop0_eq H_ae H_res a k_s B ((tk, rms) :: table)
            (some (st', .issue tk)) _ _ hstep).symm
        | succ r'' =>
          exact hih.trans (eval_saltedRealLoop_succ_eq H_ae H_res a k_s B r'' ((tk, rms) :: table)
            (some (st', .issue tk)) _ hstep).symm
      | resume tk n_c =>
        simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind]
        exact eval_resumpRealLoop_resume_eq H_ae H_res a k_s B r' table htable
          (fun tb st => eval_resumpRealLoop_eq_ccaRealTail H_ae H_res a k_s B r' tb st) st' tk n_c

private noncomputable def ccaIdealTail (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) :
    ℕ → List (SessionTicket N n × BitString n) →
      Option (State × ResumpReply N RNonce n) → PMF Bool
  | 0, table, stB => evalStep0 H_ae H_res a B table stB
  | r' + 1, table, stB =>
    ProbComp.eval ((do
      match ← aeStepFrom H_res B a table stB with
      | .inr b => pure b
      | .inl (.enc _ st') =>
        let rNonce ← ProbOracleComp.sample ($ᵗ N)
        let c ← ProbOracleComp.sample ($ᵗ BitString n)
        let t ← ProbOracleComp.sample ($ᵗ BitString n)
        saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r'
          (some (st', .inl ⟨rNonce, c, t⟩))
      | .inl (.dec _ st') =>
        saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r' (some (st', .inr none))).run
      fun x => pure (H_ae x))

private theorem eval_saltedIdealLoop0_eq
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n)
    (table : List (SessionTicket N n × BitString n))
    (stB : Option (State × ResumpReply N RNonce n))
    (st : Option (ARState State N RNonce n × SaltedAEReply N n))
    (h : toAEResumpOnline H_res B (a, st) = aeStepFrom H_res B a table stB) :
    ProbComp.eval ((saltedAECcaIdealLoop a (toAEResumpOnline H_res B) 0 st).run
        fun x => pure (H_ae x)) = ccaIdealTail H_ae H_res a B 0 table stB := by
  rw [saltedAECcaIdealLoop, ccaIdealTail, h, evalStep0]
  simp only [run_bind, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  cases x with
  | inl _ => simp
  | inr b => simp

private theorem eval_saltedIdealLoop_succ_eq
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) (r' : ℕ)
    (table : List (SessionTicket N n × BitString n))
    (stB : Option (State × ResumpReply N RNonce n))
    (st : Option (ARState State N RNonce n × SaltedAEReply N n))
    (h : toAEResumpOnline H_res B (a, st) = aeStepFrom H_res B a table stB) :
    ProbComp.eval ((saltedAECcaIdealLoop a (toAEResumpOnline H_res B) (r' + 1) st).run
        fun x => pure (H_ae x)) = ccaIdealTail H_ae H_res a B (r' + 1) table stB := by
  rw [saltedAECcaIdealLoop, ccaIdealTail, h]
  simp only [run_bind, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun resp => ?_)
  cases resp with
  | inr b => rfl
  | inl qry => cases qry with
    | enc _ _ => rfl
    | dec _ _ => rfl

private theorem ccaIdealTail_resumed (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) (r' : ℕ)
    (st' : State) (table : List (SessionTicket N n × BitString n))
    (tk : SessionTicket N n) (n_c : RNonce) :
    ProbComp.eval ((saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r'
        (some (.resumed st' table tk n_c, .inr none))).run (fun x => pure (H_ae x))) =
      match lookupTicket table tk with
      | none => ccaIdealTail H_ae H_res a B r' table (some (st', .resume none))
      | some rms =>
        (PMF.uniformOfFintype RNonce).bind fun n_s =>
          ccaIdealTail H_ae H_res a B r' table
            (some (st', .resume (some ⟨n_s, H_res (a, rms, n_c, n_s)⟩))) := by
  have hstep : toAEResumpOnline H_res B (a, some (.resumed st' table tk n_c, .inr none)) =
      (match lookupTicket table tk with
      | none => aeStepFrom H_res B a table (some (st', .resume none))
      | some rms => do
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        aeStepFrom H_res B a table
          (some (st', .resume (some ⟨n_s, H_res (a, rms, n_c, n_s)⟩)))) := by
    change (match (lookupTicket table tk).or none with | none => _ | some _ => _) = _
    rw [Option.or_none]
  cases hl : lookupTicket table tk with
  | none => cases r' with
    | zero => exact eval_saltedIdealLoop0_eq H_ae H_res a B table _ _ (by rw [hstep, hl])
    | succ r'' =>
      exact eval_saltedIdealLoop_succ_eq H_ae H_res a B r'' table _ _ (by rw [hstep, hl])
  | some rms => cases r' with
    | zero =>
      rw [saltedAECcaIdealLoop, hstep, hl]
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun _ => ?_)
      rw [ccaIdealTail, evalStep0]
      simp only [ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      cases x with
      | inl _ => simp
      | inr b => simp
    | succ r'' =>
      rw [saltedAECcaIdealLoop, hstep, hl]
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun _ => ?_)
      rw [ccaIdealTail]
      simp only [run_bind, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      cases x with
      | inr b => rfl
      | inl qry => cases qry with
        | enc _ _ => rfl
        | dec _ _ => rfl

private theorem eval_resumpMidLoop_issue_eq
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) (r' : ℕ)
    (table : List (SessionTicket N n × BitString n)) (st' : State)
    (hih : ∀ rms tk,
      ProbComp.eval ((resumpMidLoop a B r' ((tk, rms) :: table) (some (st', .issue tk))).run
          fun d => pure (combineOracle H_ae H_res d)) =
        ccaIdealTail H_ae H_res a B r' ((tk, rms) :: table) (some (st', .issue tk))) :
    (PMF.uniformOfFintype (BitString n)).bind (fun rms =>
      (PMF.uniformOfFintype (SessionTicket N n)).bind fun tk =>
        ProbComp.eval ((resumpMidLoop a B r' ((tk, rms) :: table) (some (st', .issue tk))).run
          fun d => pure (combineOracle H_ae H_res d))) =
      (PMF.uniformOfFintype (BitString n)).bind (fun rms =>
        (PMF.uniformOfFintype N).bind fun rNonce =>
          (PMF.uniformOfFintype (BitString n)).bind fun c =>
            (PMF.uniformOfFintype (BitString n)).bind fun t =>
              ProbComp.eval ((saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r'
                (some (.issued st' table rms, .inl ⟨rNonce, c, t⟩))).run
                fun x => pure (H_ae x))) := by
  refine congrArg (PMF.bind _) (funext fun rms => ?_)
  refine (congrArg (PMF.bind _) (funext (hih rms))).trans ?_
  have hct : ∀ ct : SaltedAECiphertext N n,
      ProbComp.eval ((saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r'
        (some (.issued st' table rms, .inl ct))).run fun x => pure (H_ae x)) =
        ccaIdealTail H_ae H_res a B r' ((ticketOfAE ct, rms) :: table)
          (some (st', .issue (ticketOfAE ct))) := fun ct => by
    have hstep : toAEResumpOnline H_res B (a, some (.issued st' table rms, .inl ct)) =
        aeStepFrom H_res B a ((ticketOfAE ct, rms) :: table)
          (some (st', .issue (ticketOfAE ct))) := rfl
    cases r' with
    | zero =>
      exact eval_saltedIdealLoop0_eq H_ae H_res a B ((ticketOfAE ct, rms) :: table)
        (some (st', .issue (ticketOfAE ct))) _ hstep
    | succ r'' =>
      exact eval_saltedIdealLoop_succ_eq H_ae H_res a B r''
        ((ticketOfAE ct, rms) :: table) (some (st', .issue (ticketOfAE ct))) _ hstep
  refine (congrArg (PMF.bind _) (funext fun tk => (hct (ticketToAE tk)).symm)).trans ?_
  refine (PMF.bind_map (PMF.uniformOfFintype (SessionTicket N n)) ticketToAE fun ct =>
    ProbComp.eval ((saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r'
      (some (.issued st' table rms, .inl ct))).run fun x => pure (H_ae x))).symm.trans ?_
  rw [map_ticketToAE_uniformOfFintype]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

private theorem eval_resumpMidLoop_eq_ccaIdealTail
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) :
    ∀ (r : ℕ) (table : List (SessionTicket N n × BitString n))
      (stB : Option (State × ResumpReply N RNonce n)),
      ProbComp.eval ((resumpMidLoop a B r table stB).run
          fun d => pure (combineOracle H_ae H_res d)) =
        ccaIdealTail H_ae H_res a B r table stB
  | 0, table, stB => by
    unfold resumpMidLoop ccaIdealTail evalStep0 aeStepFrom
    simp only [run_bind, bind_assoc, run_simulate_aeSimHandler, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | done b => simp
    | query qry st' => cases qry with
      | issue => simp [run_sample, run_pure, Function.comp_def, PMF.bind_const]
      | resume tk n_c => simp [run_pure]
  | r' + 1, table, stB => by
    unfold resumpMidLoop ccaIdealTail aeStepFrom
    simp only [run_bind, bind_assoc, run_simulate_aeSimHandler, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | done b => simp
    | query qry st' => cases qry with
      | issue =>
        simp only [run_bind, run_sample, run_pure, ProbComp.eval_bind,
          ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        exact eval_resumpMidLoop_issue_eq H_ae H_res a B r' table st' fun rms tk =>
          eval_resumpMidLoop_eq_ccaIdealTail H_ae H_res a B r' ((tk, rms) :: table)
            (some (st', .issue tk))
      | resume tk n_c =>
        simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind, ccaIdealTail_resumed]
        cases hl : lookupTicket table tk with
        | none => exact eval_resumpMidLoop_eq_ccaIdealTail H_ae H_res a B r' table _
        | some rms =>
          simp only [run_bind, run_sample, run_deriveResumpKeyM, pure_bind,
            ProbComp.eval_bind, ProbComp.eval_uniform]
          refine congrArg (PMF.bind _) (funext fun n_s => ?_)
          exact eval_resumpMidLoop_eq_ccaIdealTail H_ae H_res a B r' table _

/-- **Hop 1 (`BF-ROM` Real to Intermediate Session Table).** -/
public theorem bfrom_resump_real_to_mid_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [DecidableEq RNonce]
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (B : ResumpOnline Salt K N RNonce State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (resumpRealExp q) B)
      (bfromGame O (resumpMidExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ n : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  have hr : bfromGame O (resumpRealExp q) B = (splitRes O).toPMF.bind fun H_res =>
      bfromGame (splitAE O) (saltedAECcaRealExp q) (toAEResumpOnline H_res B) := by
    unfold bfromGame evalAgainstOracle
    rw [toPMF_split_eq O, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    rw [PMF.bind_comm]
    refine congrArg ((splitRes O).toPMF.bind ·) (funext fun H_res => ?_)
    refine congrArg ((splitAE O).toPMF.bind ·) (funext fun H_ae => ?_)
    unfold resumpRealExp saltedAECcaRealExp
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun k_s => ?_))
    refine (eval_resumpRealLoop_eq_ccaRealTail H_ae H_res a k_s B q [] none
      (fun _ h => nomatch h)).trans ?_
    cases q with
    | zero => exact (eval_saltedRealLoop0_eq H_ae H_res a k_s B [] none [] none rfl).symm
    | succ r' => exact (eval_saltedRealLoop_succ_eq H_ae H_res a k_s B r' [] none none rfl).symm
  have hi : bfromGame O (resumpMidExp q) B = (splitRes O).toPMF.bind fun H_res =>
      bfromGame (splitAE O) (saltedAECcaIdealExp q) (toAEResumpOnline H_res B) := by
    unfold bfromGame evalAgainstOracle
    rw [toPMF_split_eq O, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    rw [PMF.bind_comm]
    refine congrArg ((splitRes O).toPMF.bind ·) (funext fun H_res => ?_)
    refine congrArg ((splitAE O).toPMF.bind ·) (funext fun H_ae => ?_)
    unfold resumpMidExp saltedAECcaIdealExp
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    refine (eval_resumpMidLoop_eq_ccaIdealTail H_ae H_res a B q [] none).trans ?_
    cases q with
    | zero => exact (eval_saltedIdealLoop0_eq H_ae H_res a B [] none none rfl).symm
    | succ r' => exact (eval_saltedIdealLoop_succ_eq H_ae H_res a B r' [] none none rfl).symm
  rw [hr, hi]
  refine Game.advantage_bind_le (splitRes O).toPMF _ _ fun H_res => ?_
  exact bfrom_saltedAE_indCca_le (splitAE O) (toAEResumpOnline H_res B)
    (isQueryBounded_toAEResumpOnline H_res hB)

end RealToMid

end Cslib.Crypto.AIROM.SaltedSessionResump
