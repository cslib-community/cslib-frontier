/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpMid

/-!
# Presampled Hybrid Loop for Cross-Session Resumption Key `IND$`

This module defines `lookupOpt` and `resumpPreLoop` (parameterized by an upfront vector of
resumption master secrets `rmsVec : Fin q -> BitString n` and a hybrid cutoff `j <= q`) and
establishes the boundary identities at `j = q` (`resumpPreLoop_q_eq_ideal`) and `j = 0`
(`eval_resumpPreLoop_zero_eq_mid`), together with the coordinate-independence congruence lemmas
used in the hybrid step.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Presampled

variable {Salt K N RNonce State : Type} {n : ℕ}

/-- Look up the entry for `tk` in an association list `table` (newest entry first). -/
@[expose] public def lookupOpt {α : Type} [DecidableEq N]
    (table : List (SessionTicket N n × α)) (tk : SessionTicket N n) : Option α :=
  (table.find? fun p => decide (p.1 = tk)).map Prod.snd

/-- Mapping values over `table` commutes with `lookupOpt`. -/
public theorem lookupOpt_map {α β : Type} [DecidableEq N] (f : α → β)
    (table : List (SessionTicket N n × α)) (tk : SessionTicket N n) :
    lookupOpt (table.map fun p => (p.1, f p.2)) tk = (lookupOpt table tk).map f := by
  induction table with
  | nil => rfl
  | cons p ps ih =>
    unfold lookupOpt
    simp only [List.map_cons, List.find?_cons]
    cases decide (p.1 = tk) with
    | true => rfl
    | false => exact ih

/-- Membership in `table.map Prod.fst` is equivalent to `lookupOpt table tk` being `some`. -/
public theorem mem_fst_iff_lookupOpt_isSome {α : Type} [DecidableEq N]
    (table : List (SessionTicket N n × α)) (tk : SessionTicket N n) :
    tk ∈ table.map Prod.fst ↔ (lookupOpt table tk).isSome = true := by
  induction table with
  | nil => simp [lookupOpt]
  | cons p ps ih =>
    simp only [lookupOpt, List.map_cons, List.mem_cons, List.find?_cons] at ih ⊢
    by_cases h : p.1 = tk
    · simp [h]
    · have hd : decide (p.1 = tk) = false := decide_eq_false h
      rw [hd]
      simp [ne_comm.mp h, ih]

/-- Hybrid `r`-query loop with presampled `rmsVec : Fin q -> BitString n` and cutoff `j`. Entries
issued at index `k < j` are idealized (`none`); entries issued at `k >= j` hold `rmsVec k`. -/
@[expose] public noncomputable def resumpPreLoop [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (j q : ℕ) (rmsVec : Fin q → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n) :
    ℕ → ℕ → List (SessionTicket N n × Option (BitString n)) →
      Option (State × ResumpReply N RNonce n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool
  | 0, _, _, st => do match ← B (a, st) with | .done b => pure b | .query _ _ => pure false
  | r' + 1, k, table, st => do
    match ← B (a, st) with
    | .done b => pure b
    | .query .issue st' =>
      let tk ← ProbOracleComp.sample ($ᵗ SessionTicket N n)
      let entry : Option (BitString n) :=
        if k < j then none else if hk : k < q then some (rmsVec ⟨k, hk⟩) else none
      resumpPreLoop j q rmsVec a B r' (k + 1) ((tk, entry) :: table) (some (st', .issue tk))
    | .query (.resume tk n_c) st' =>
      match lookupOpt table tk with
      | none => resumpPreLoop j q rmsVec a B r' k table (some (st', .resume none))
      | some none =>
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk ← ProbOracleComp.sample ($ᵗ BitString n)
        resumpPreLoop j q rmsVec a B r' k table (some (st', .resume (some ⟨n_s, sk⟩)))
      | some (some rms) =>
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk ← deriveResumpKeyM a rms n_c n_s
        resumpPreLoop j q rmsVec a B r' k table (some (st', .resume (some ⟨n_s, sk⟩)))

/-- Congruence of `resumpPreLoop` when two vectors agree on all indices `>= k`. -/
public theorem resumpPreLoop_congr_ge [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (j q : ℕ) (rmsVec₁ rmsVec₂ : Fin q → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n) :
    ∀ (r k : ℕ) (table : List (SessionTicket N n × Option (BitString n)))
      (st : Option (State × ResumpReply N RNonce n)),
      (∀ i : Fin q, k ≤ i.val → rmsVec₁ i = rmsVec₂ i) →
      resumpPreLoop j q rmsVec₁ a B r k table st =
        resumpPreLoop j q rmsVec₂ a B r k table st
  | 0, _, _, _, _ => rfl
  | r' + 1, k, table, st, hcongr => by
    unfold resumpPreLoop
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | done b => rfl
    | query qry st' => cases qry with
      | issue =>
        refine congrArg (ProbOracleComp.sample ($ᵗ SessionTicket N n) >>= ·) (funext fun tk => ?_)
        by_cases hj : k < j
        · simp only [hj, ↓reduceIte]
          exact resumpPreLoop_congr_ge j q rmsVec₁ rmsVec₂ a B r' (k + 1) _ _
            fun i hi => hcongr i (by omega)
        · by_cases hk : k < q
          · simp only [hj, hk, ↓reduceIte, hcongr ⟨k, hk⟩ le_rfl]
            exact resumpPreLoop_congr_ge j q rmsVec₁ rmsVec₂ a B r' (k + 1) _ _
              fun i hi => hcongr i (by omega)
          · simp only [hj, hk, ↓reduceIte]
            exact resumpPreLoop_congr_ge j q rmsVec₁ rmsVec₂ a B r' (k + 1) _ _
              fun i hi => hcongr i (by omega)
      | resume tk n_c =>
        dsimp only
        cases lookupOpt table tk with
        | none =>
          exact resumpPreLoop_congr_ge j q rmsVec₁ rmsVec₂ a B r' k table _ hcongr
        | some opt => cases opt with
          | none =>
            refine congrArg (ProbOracleComp.sample ($ᵗ RNonce) >>= ·) (funext fun _ =>
              congrArg (ProbOracleComp.sample ($ᵗ BitString n) >>= ·) (funext fun _ => ?_))
            exact resumpPreLoop_congr_ge j q rmsVec₁ rmsVec₂ a B r' k table _ hcongr
          | some rms =>
            refine congrArg (ProbOracleComp.sample ($ᵗ RNonce) >>= ·) (funext fun n_s =>
              congrArg (deriveResumpKeyM a rms n_c n_s >>= ·) (funext fun _ => ?_))
            exact resumpPreLoop_congr_ge j q rmsVec₁ rmsVec₂ a B r' k table _ hcongr

/-- At cutoff `j + 1`, `resumpPreLoop` is independent of coordinate `idx` (`idx.1 = j`). -/
public theorem resumpPreLoop_succ_j_congr [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (j q : ℕ) (rmsVec : Fin q → BitString n) (idx : Fin q) (hidx : idx.val = j)
    (rms_j : BitString n) (a : Salt) (B : ResumpOnline Salt K N RNonce State n) :
    ∀ (r k : ℕ) (table : List (SessionTicket N n × Option (BitString n)))
      (st : Option (State × ResumpReply N RNonce n)),
      resumpPreLoop (j + 1) q (Function.update rmsVec idx rms_j) a B r k table st =
        resumpPreLoop (j + 1) q rmsVec a B r k table st
  | 0, _, _, _ => rfl
  | r' + 1, k, table, st => by
    unfold resumpPreLoop
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | done b => rfl
    | query qry st' => cases qry with
      | issue =>
        refine congrArg (ProbOracleComp.sample ($ᵗ SessionTicket N n) >>= ·) (funext fun tk => ?_)
        by_cases hj : k < j + 1
        · simp only [hj, ↓reduceIte]
          exact resumpPreLoop_succ_j_congr j q rmsVec idx hidx rms_j a B r' (k + 1) _ _
        · by_cases hk : k < q
          · have hne : (⟨k, hk⟩ : Fin q) ≠ idx := by
              intro h
              have hval := congrArg Fin.val h
              dsimp only at hval
              omega
            simp only [hj, hk, ↓reduceIte, Function.update_of_ne hne]
            exact resumpPreLoop_succ_j_congr j q rmsVec idx hidx rms_j a B r' (k + 1) _ _
          · simp only [hj, hk, ↓reduceIte]
            exact resumpPreLoop_succ_j_congr j q rmsVec idx hidx rms_j a B r' (k + 1) _ _
      | resume tk n_c =>
        dsimp only
        cases lookupOpt table tk with
        | none =>
          exact resumpPreLoop_succ_j_congr j q rmsVec idx hidx rms_j a B r' k table _
        | some opt => cases opt with
          | none =>
            refine congrArg (ProbOracleComp.sample ($ᵗ RNonce) >>= ·) (funext fun _ =>
              congrArg (ProbOracleComp.sample ($ᵗ BitString n) >>= ·) (funext fun _ => ?_))
            exact resumpPreLoop_succ_j_congr j q rmsVec idx hidx rms_j a B r' k table _
          | some rms =>
            refine congrArg (ProbOracleComp.sample ($ᵗ RNonce) >>= ·) (funext fun n_s =>
              congrArg (deriveResumpKeyM a rms n_c n_s >>= ·) (funext fun _ => ?_))
            exact resumpPreLoop_succ_j_congr j q rmsVec idx hidx rms_j a B r' k table _

/-- At cutoff `j = q`, `resumpPreLoop` coincides with `resumpIdealLoop`. -/
public theorem resumpPreLoop_q_eq_ideal [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (q : ℕ) (rmsVec : Fin q → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) :
    ∀ (r k : ℕ) (table : List (SessionTicket N n × Option (BitString n)))
      (st : Option (State × ResumpReply N RNonce n)),
      (∀ p ∈ table, p.2 = none) →
      resumpPreLoop q q rmsVec a B r k table st =
        resumpIdealLoop a B r (table.map Prod.fst) st
  | 0, _, _, st, _ => rfl
  | r' + 1, k, table, st, hnone => by
    unfold resumpPreLoop resumpIdealLoop
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | done b => rfl
    | query qry st' => cases qry with
      | issue =>
        refine congrArg (ProbOracleComp.sample ($ᵗ SessionTicket N n) >>= ·) (funext fun tk => ?_)
        have hentry : (if k < q then (none : Option (BitString n))
            else if hk : k < q then some (rmsVec ⟨k, hk⟩) else none) = none := by
          split_ifs
          · rfl
          · rfl
        rw [hentry]
        have hnone' : ∀ p ∈ (tk, (none : Option (BitString n))) :: table, p.2 = none :=
          fun p hp => (List.mem_cons.mp hp).elim (fun h => by rw [h]) (hnone p)
        exact resumpPreLoop_q_eq_ideal q rmsVec a B r' (k + 1) _ _ hnone'
      | resume tk n_c =>
        dsimp only
        cases hl : lookupOpt table tk with
        | none =>
          have hnot : tk ∉ table.map Prod.fst := by
            rw [mem_fst_iff_lookupOpt_isSome, hl]
            simp
          simp only [hnot, ↓reduceIte]
          exact resumpPreLoop_q_eq_ideal q rmsVec a B r' k table _ hnone
        | some opt =>
          have hmem : tk ∈ table.map Prod.fst := by
            rw [mem_fst_iff_lookupOpt_isSome, hl]
            rfl
          have hopt : opt = none := by
            unfold lookupOpt at hl
            cases hf : table.find? fun p => decide (p.1 = tk) with
            | none => simp [hf] at hl
            | some p =>
              simp only [hf, Option.map_some, Option.some.injEq] at hl
              rw [← hl]
              exact hnone p (List.mem_of_find?_eq_some hf)
          subst hopt
          simp only [hmem, ↓reduceIte]
          refine congrArg (ProbOracleComp.sample ($ᵗ RNonce) >>= ·) (funext fun _ =>
            congrArg (ProbOracleComp.sample ($ᵗ BitString n) >>= ·) (funext fun _ => ?_))
          exact resumpPreLoop_q_eq_ideal q rmsVec a B r' k table _ hnone

/-- At cutoff `j = 0`, averaging `resumpPreLoop` over uniform `rmsVec` yields `resumpMidLoop`. -/
public theorem eval_resumpPreLoop_zero_eq_mid [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (H : ResumpDomain Salt K N RNonce n → BitString n) (q : ℕ) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) :
    ∀ (r k : ℕ), k + r ≤ q →
      ∀ (table0 : List (SessionTicket N n × BitString n))
        (st : Option (State × ResumpReply N RNonce n)),
        (PMF.uniformOfFintype (Fin q → BitString n)).bind (fun rmsVec =>
          ProbComp.eval ((resumpPreLoop 0 q rmsVec a B r k
            (table0.map fun p => (p.1, some p.2)) st).run fun d => pure (H d))) =
          ProbComp.eval ((resumpMidLoop a B r table0 st).run fun d => pure (H d))
  | 0, _, _, table0, st => by
    simp only [resumpPreLoop, resumpMidLoop]
    exact PMF.bind_const _ _
  | r' + 1, k, hkr, table0, st => by
    simp only [resumpPreLoop, resumpMidLoop, run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | done b => simp [PMF.bind_const]
    | query qry st' => cases qry with
      | issue =>
        have hk : k < q := by omega
        have hupd := Probability.PMF.uniformOfFintype_update (ι := Fin q) (γ := BitString n)
          ⟨k, hk⟩
        conv_lhs => rw [← hupd]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, run_bind, run_sample,
          ProbComp.eval_bind, ProbComp.eval_uniform]
        refine congrArg (PMF.bind _) (funext fun rms => ?_)
        rw [PMF.bind_comm (PMF.uniformOfFintype (Fin q → BitString n))
          (PMF.uniformOfFintype (SessionTicket N n))]
        refine congrArg (PMF.bind _) (funext fun tk => ?_)
        have hcongr : ∀ v : Fin q → BitString n,
            resumpPreLoop 0 q (Function.update v ⟨k, hk⟩ rms) a B r' (k + 1)
              ((tk, if k < 0 then none else if hk' : k < q then
                some ((Function.update v ⟨k, hk⟩ rms) ⟨k, hk'⟩) else none) ::
                table0.map fun p => (p.1, some p.2))
              (some (st', .issue tk)) =
              resumpPreLoop 0 q v a B r' (k + 1)
                (((tk, rms) :: table0).map fun p => (p.1, some p.2))
                (some (st', .issue tk)) := fun v => by
          have hentry : (if k < 0 then (none : Option (BitString n))
              else if hk' : k < q then
                some ((Function.update v ⟨k, hk⟩ rms) ⟨k, hk'⟩) else none) = some rms := by
            simp only [Nat.not_lt_zero, ↓reduceIte, hk, dite_true]
            rw [Function.update_self]
          rw [hentry]
          exact resumpPreLoop_congr_ge 0 q (Function.update v ⟨k, hk⟩ rms) v a B r' (k + 1) _ _
            fun i hi => Function.update_of_ne (by
              intro h
              have hv : i.val = k := congrArg Fin.val h
              omega) _ _
        simp_rw [hcongr]
        exact eval_resumpPreLoop_zero_eq_mid H q a B r' (k + 1) (by omega) ((tk, rms) :: table0)
          (some (st', .issue tk))
      | resume tk n_c =>
        dsimp only
        have hlu : lookupOpt (table0.map fun p => (p.1, some p.2)) tk =
            (lookupTicket table0 tk).map some := lookupOpt_map some table0 tk
        rw [hlu]
        cases hl : lookupTicket table0 tk with
        | none =>
          simpa [hl] using eval_resumpPreLoop_zero_eq_mid H q a B r' k (by omega) table0 _
        | some rms =>
          simp only [Option.map_some, run_bind, run_sample, run_deriveResumpKeyM, pure_bind,
            ProbComp.eval_bind, ProbComp.eval_uniform]
          rw [PMF.bind_comm]
          refine congrArg (PMF.bind _) (funext fun _ => ?_)
          exact eval_resumpPreLoop_zero_eq_mid H q a B r' k (by omega) table0 _

end Presampled

end Cslib.Crypto.AIROM.SaltedSessionResump
