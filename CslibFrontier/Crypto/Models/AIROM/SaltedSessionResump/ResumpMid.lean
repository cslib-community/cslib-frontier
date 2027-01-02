/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedAE.IndCpa
import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.OracleBridge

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
    (step : ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
      (SaltedAEQuery N n (ARState State N RNonce n) ⊕ Bool)) : PMF Bool :=
  ProbComp.eval ((step >>= fun | .inr b => pure b | .inl _ => pure false).run
    fun x => pure (H_ae x))

private noncomputable def ccaRealStep (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) :
    ℕ → List (SaltedAECiphertext N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
        (SaltedAEQuery N n (ARState State N RNonce n) ⊕ Bool) → PMF Bool
  | 0, _, step => evalStep0 H_ae step
  | r' + 1, log, step => open scoped Classical in
    ProbComp.eval ((step >>= fun
      | .inr b => pure b
      | .inl (.enc rms st') =>
        let rN := ProbOracleComp.sample ($ᵗ N)
        rN >>= fun rNonce =>
          ProbOracleComp.query (a, k_s, Sum.inl rNonce) >>= fun pad =>
            ProbOracleComp.query (a, k_s, Sum.inr (rNonce, rms + pad)) >>= fun tag =>
              saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
                (⟨rNonce, rms + pad, tag⟩ :: log) (some (st', .inl ⟨rNonce, rms + pad, tag⟩))
      | .inl (.dec ct st') =>
        if ct ∈ log then
          saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r' log (some (st', .inr none))
        else
          ProbOracleComp.query (a, k_s, Sum.inr (ct.nonce, ct.body)) >>= fun t' =>
            if t' = ct.tag then
              ProbOracleComp.query (a, k_s, Sum.inl ct.nonce) >>= fun pad =>
                saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r' log
                  (some (st', .inr (some (ct.body + pad))))
            else
              saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r' log
                (some (st', .inr none))).run fun x => pure (H_ae x))

private noncomputable def ccaRealTail (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) (r : ℕ)
    (table : List (SessionTicket N n × BitString n))
    (stB : Option (State × ResumpReply N RNonce n)) : PMF Bool :=
  ccaRealStep H_ae H_res a k_s B r (table.map fun p => ticketToAE p.1)
    (aeStepFrom H_res B a table stB)

private theorem eval_saltedRealLoop_eq_step
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) (r : ℕ) (log : List (SaltedAECiphertext N n))
    (st : Option (ARState State N RNonce n × SaltedAEReply N n)) :
    ProbComp.eval ((saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r log st).run
        fun x => pure (H_ae x)) =
      ccaRealStep H_ae H_res a k_s B r log (toAEResumpOnline H_res B (a, st)) := by
  cases r with
  | zero =>
    rw [saltedAECcaRealLoop, ccaRealStep, evalStep0]
    simp only [run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun x => by cases x <;> simp)
  | succ r' =>
    rw [saltedAECcaRealLoop, ccaRealStep]
    simp only [run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => by
      cases resp with
      | inr _ => rfl
      | inl q => cases q with
        | enc _ _ => rfl
        | dec ct _ => classical dsimp only; by_cases hc : ct ∈ log <;> simp [hc])

private theorem ccaRealStep_bind {α : Type} (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) (r : ℕ) (log : List (SaltedAECiphertext N n))
    (μ : ProbComp α)
    (f : α → ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
      (SaltedAEQuery N n (ARState State N RNonce n) ⊕ Bool)) :
    ccaRealStep H_ae H_res a k_s B r log (ProbOracleComp.sample μ >>= f) =
      (ProbComp.eval μ).bind fun x => ccaRealStep H_ae H_res a k_s B r log (f x) := by
  cases r <;> simp [ccaRealStep, evalStep0, bind_assoc, run_bind, run_sample, ProbComp.eval_bind]

private theorem eval_resumpRealLoop_resume_eq
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt) (k_s : K)
    (B : ResumpOnline Salt K N RNonce State n) (r' : ℕ)
    (table : List (SessionTicket N n × BitString n))
    (htable : ∀ p ∈ table, openTicket a k_s (combineOracle H_ae H_res) p.1 = some p.2)
    (hih : ∀ stB', ProbComp.eval ((resumpRealLoop a k_s B r' stB').run
        fun d => pure (combineOracle H_ae H_res d)) =
      ccaRealTail H_ae H_res a k_s B r' table stB')
    (st' : State) (tk : SessionTicket N n) (n_c : RNonce) :
    ProbComp.eval ((openTicketM a k_s tk >>= fun
        | none => resumpRealLoop a k_s B r' (some (st', .resume none))
        | some rms => ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
            deriveResumpKeyM a rms n_c n_s >>= fun sk =>
              resumpRealLoop a k_s B r' (some (st', .resume (some ⟨n_s, sk⟩)))).run
        fun d => pure (combineOracle H_ae H_res d)) =
      ProbComp.eval ((if ticketToAE tk ∈ table.map fun p => ticketToAE p.1 then
        saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
          (table.map fun p => ticketToAE p.1) (some (.resumed st' table tk n_c, .inr none))
      else
        ProbOracleComp.query (a, k_s, .inr (tk.nonce, tk.body)) >>= fun t' =>
          if t' = tk.tag then
            ProbOracleComp.query (a, k_s, .inl tk.nonce) >>= fun pad =>
              saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
                (table.map fun p => ticketToAE p.1)
                (some (.resumed st' table tk n_c, .inr (some (tk.body + pad))))
          else
            saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
              (table.map fun p => ticketToAE p.1)
              (some (.resumed st' table tk n_c, .inr none))).run fun x => pure (H_ae x)) := by
  have hres (opt : Option (BitString n)) :
      ProbComp.eval ((saltedAECcaRealLoop a k_s (toAEResumpOnline H_res B) r'
        (table.map fun p => ticketToAE p.1)
        (some (.resumed st' table tk n_c, .inr opt))).run fun x => pure (H_ae x)) =
      match (lookupTicket table tk).or opt with
      | none => ccaRealTail H_ae H_res a k_s B r' table (some (st', .resume none))
      | some rms => (PMF.uniformOfFintype RNonce).bind fun n_s =>
        ccaRealTail H_ae H_res a k_s B r' table
          (some (st', .resume (some ⟨n_s, H_res (a, rms, n_c, n_s)⟩))) := by
    rw [eval_saltedRealLoop_eq_step]
    change ccaRealStep H_ae H_res a k_s B r' (table.map fun p => ticketToAE p.1)
      (match (lookupTicket table tk).or opt with
      | none => aeStepFrom H_res B a table (some (st', .resume none))
      | some rms => ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
        aeStepFrom H_res B a table
          (some (st', .resume (some ⟨n_s, H_res (a, rms, n_c, n_s)⟩)))) = _
    cases (lookupTicket table tk).or opt with
    | none => rfl
    | some rms => simp [ccaRealStep_bind, ccaRealTail, ProbComp.eval_uniform]
  simp only [run_bind, ProbComp.eval_bind, run_openTicketM, ProbComp.eval_pure, PMF.pure_bind]
  cases hl : lookupTicket table tk with
  | some rms =>
    have hmem : ticketToAE tk ∈ table.map fun p => ticketToAE p.1 :=
      List.mem_map.mpr ⟨(tk, rms), mem_of_lookupTicket_eq_some hl, rfl⟩
    rw [htable (tk, rms) (mem_of_lookupTicket_eq_some hl), ite_eq_left hmem, hres none, hl,
      Option.or_none]
    simp only [run_bind, run_sample, run_deriveResumpKeyM, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    exact congrArg (PMF.bind _) (funext fun _ => hih _)
  | none =>
    have hnot : ticketToAE tk ∉ table.map fun p => ticketToAE p.1 := fun hmem => by
      obtain ⟨p, hp, hptk⟩ := List.mem_map.mp hmem
      exact not_mem_of_lookupTicket_eq_none hl
        (List.mem_map.mpr ⟨p, hp, congrArg ticketOfAE hptk⟩)
    rw [ite_eq_right hnot]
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
      rw [hres _, hl, Option.none_or]
      exact congrArg (PMF.bind _) (funext fun _ => hih _)
    · simp only [h, ne_comm.mp h, ↓reduceIte]
      rw [hres none, hl, Option.or_none]
      exact hih _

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
    unfold resumpRealLoop ccaRealTail ccaRealStep evalStep0 aeStepFrom
    simp only [run_bind, bind_assoc, run_simulate_aeSimHandler, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => by
      cases resp with
      | done _ => simp
      | query qry _ => cases qry with
        | issue =>
          simp [run_sample, run_pure, Function.comp_def, ProbComp.eval_uniform, PMF.bind_const]
        | resume _ _ => simp [run_pure])
  | r' + 1, table, stB, htable => by
    unfold resumpRealLoop ccaRealTail ccaRealStep aeStepFrom
    simp only [run_bind, bind_assoc, run_simulate_aeSimHandler, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | done _ => simp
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
        exact (eval_resumpRealLoop_eq_ccaRealTail H_ae H_res a k_s B r'
          ((tk, rms) :: table) (some (st', .issue tk)) htable').trans
          (eval_saltedRealLoop_eq_step H_ae H_res a k_s B r'
            (((tk, rms) :: table).map fun p : SessionTicket N n × BitString n => ticketToAE p.1)
            (some (.issued st' table rms, .inl (ticketToAE tk)))).symm
      | resume tk n_c =>
        simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind]
        exact eval_resumpRealLoop_resume_eq H_ae H_res a k_s B r' table htable
          (fun st => eval_resumpRealLoop_eq_ccaRealTail H_ae H_res a k_s B r' table st htable)
          st' tk n_c

private noncomputable def ccaIdealStep (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) :
    ℕ → ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
      (SaltedAEQuery N n (ARState State N RNonce n) ⊕ Bool) → PMF Bool
  | 0, step => evalStep0 H_ae step
  | r' + 1, step =>
    ProbComp.eval ((step >>= fun
      | .inr b => pure b
      | .inl (.enc _ st') =>
        ProbOracleComp.sample ($ᵗ N) >>= fun rNonce =>
          ProbOracleComp.sample ($ᵗ BitString n) >>= fun c =>
            ProbOracleComp.sample ($ᵗ BitString n) >>= fun t =>
              saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r'
                (some (st', .inl ⟨rNonce, c, t⟩))
      | .inl (.dec _ st') =>
        saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r' (some (st', .inr none))).run
      fun x => pure (H_ae x))

private noncomputable def ccaIdealTail (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) (r : ℕ)
    (table : List (SessionTicket N n × BitString n))
    (stB : Option (State × ResumpReply N RNonce n)) : PMF Bool :=
  ccaIdealStep H_ae H_res a B r (aeStepFrom H_res B a table stB)

private theorem eval_saltedIdealLoop_eq_step
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) (r : ℕ)
    (st : Option (ARState State N RNonce n × SaltedAEReply N n)) :
    ProbComp.eval ((saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r st).run
        fun x => pure (H_ae x)) =
      ccaIdealStep H_ae H_res a B r (toAEResumpOnline H_res B (a, st)) := by
  cases r with
  | zero =>
    rw [saltedAECcaIdealLoop, ccaIdealStep, evalStep0]
    simp only [run_bind, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun x => by cases x <;> simp)
  | succ r' =>
    rw [saltedAECcaIdealLoop, ccaIdealStep]
    simp only [run_bind, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun resp => by
      cases resp with
      | inr _ => rfl
      | inl q => cases q <;> rfl)

private theorem ccaIdealStep_bind {α : Type} (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) (r : ℕ) (μ : ProbComp α)
    (f : α → ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
      (SaltedAEQuery N n (ARState State N RNonce n) ⊕ Bool)) :
    ccaIdealStep H_ae H_res a B r (ProbOracleComp.sample μ >>= f) =
      (ProbComp.eval μ).bind fun x => ccaIdealStep H_ae H_res a B r (f x) := by
  cases r <;> simp [ccaIdealStep, evalStep0, bind_assoc, run_bind, run_sample, ProbComp.eval_bind]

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
    unfold resumpMidLoop ccaIdealTail ccaIdealStep evalStep0 aeStepFrom
    simp only [run_bind, bind_assoc, run_simulate_aeSimHandler, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun resp => by
      cases resp with
      | done _ => simp
      | query qry _ => cases qry with
        | issue => simp [run_sample, run_pure, Function.comp_def, PMF.bind_const]
        | resume _ _ => simp [run_pure])
  | r' + 1, table, stB => by
    unfold resumpMidLoop ccaIdealTail ccaIdealStep aeStepFrom
    simp only [run_bind, bind_assoc, run_simulate_aeSimHandler, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | done _ => simp
    | query qry st' => cases qry with
      | issue =>
        simp only [run_bind, run_sample, run_pure, ProbComp.eval_bind,
          ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun rms => ?_)
        refine (congrArg (PMF.bind _) (funext fun tk =>
          (eval_resumpMidLoop_eq_ccaIdealTail H_ae H_res a B r' ((tk, rms) :: table)
            (some (st', .issue tk))).trans
            (eval_saltedIdealLoop_eq_step H_ae H_res a B r'
              (some (.issued st' table rms, .inl (ticketToAE tk)))).symm)).trans ?_
        have hmap : ((PMF.uniformOfFintype (SessionTicket N n)).bind fun tk =>
            ProbComp.eval ((saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r'
              (some (.issued st' table rms, .inl (ticketToAE tk)))).run fun x => pure (H_ae x))) =
            ((PMF.uniformOfFintype (SessionTicket N n)).map ticketToAE).bind fun ct =>
              ProbComp.eval ((saltedAECcaIdealLoop a (toAEResumpOnline H_res B) r'
                (some (.issued st' table rms, .inl ct))).run fun x => pure (H_ae x)) := by
          rw [PMF.bind_map]; rfl
        rw [hmap, map_ticketToAE_uniformOfFintype]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      | resume tk n_c =>
        simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind, eval_saltedIdealLoop_eq_step]
        change _ = ccaIdealStep H_ae H_res a B r'
          (match (lookupTicket table tk).or none with
          | none => aeStepFrom H_res B a table (some (st', .resume none))
          | some rms => ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
            aeStepFrom H_res B a table
              (some (st', .resume (some ⟨n_s, H_res (a, rms, n_c, n_s)⟩))))
        rw [Option.or_none]
        cases lookupTicket table tk with
        | none => exact eval_resumpMidLoop_eq_ccaIdealTail H_ae H_res a B r' table _
        | some rms =>
          simp only [run_bind, run_sample, run_deriveResumpKeyM, pure_bind, ccaIdealStep_bind,
            ProbComp.eval_bind, ProbComp.eval_uniform]
          exact congrArg (PMF.bind _) (funext fun _ =>
            eval_resumpMidLoop_eq_ccaIdealTail H_ae H_res a B r' table _)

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
      (fun _ h => nomatch h)).trans (eval_saltedRealLoop_eq_step H_ae H_res a k_s B q [] none).symm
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
    refine (eval_resumpMidLoop_eq_ccaIdealTail H_ae H_res a B q [] none).trans
      (eval_saltedIdealLoop_eq_step H_ae H_res a B q none).symm
  rw [hr, hi]
  refine Game.advantage_bind_le (splitRes O).toPMF _ _ fun H_res => ?_
  exact bfrom_saltedAE_indCca_le (splitAE O) (toAEResumpOnline H_res B)
    (isQueryBounded_toAEResumpOnline H_res hB)

end RealToMid

end Cslib.Crypto.AIROM.SaltedSessionResump
