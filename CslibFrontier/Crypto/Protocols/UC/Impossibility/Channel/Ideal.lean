/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Defs
import CslibFrontier.Crypto.Protocols.UC.Functionality.ChannelConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal-World Execution Laws for `fauth` and `fsmt`

This module proves exact ideal-world execution distributions at `C = empty` for every simulator `S`
(even computationally unbounded) against `fauth dom` and `fsmt dom` for the environments in
`CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Defs`.

## Main results

* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.eval_exec_fauth_forgeEnv_eq_pure_false`,
  `eval_exec_fsmt_forgeEnv_eq_pure_false`: exact `PMF.pure false` for `forgeEnv`.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.eval_exec_fauth_mitmSubstEnv_eq_pure_false`,
  `eval_exec_fsmt_mitmSubstEnv_eq_pure_false`: exact `PMF.pure false` for `mitmSubstEnv` when
  `m0 kappa != m1 kappa`.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.eval_exec_fsmt_extractSmtEnv_eq_uniform`:
  exact `(ProbComp.uniform Bool).eval` law for `extractSmtEnv` against `fsmt dom` when both
  `m0 kappa` and `m1 kappa` lie in `dom kappa`.
-/

namespace Cslib.Crypto.Protocols.UC.ChannelImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability

/-! ### Ideal-world invariants for `fauth` and `fsmt` -/

private theorem runForgeSched_queriesSatisfy {In S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (sched : List ChannelRelayDir) (s0 : S0) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      (runForgeSched (In := In) P κ sched s0) := by
  induction sched generalizing s0 with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun ⟨m?, s0'⟩ => ?_
      cases m? with
      | none => exact ih s0'
      | some _ =>
        exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial)
          fun _ => ih s0'
    | toSender =>
      refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial)
        fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s0
      · exact ih s0
      · exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
          fun s0' => ih s0'

private theorem runExtractSched_queriesSatisfy {In S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (sched : List ChannelRelayDir) (s1 : S1) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      (runExtractSched (In := In) P κ sched s1) := by
  induction sched generalizing s1 with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial)
        fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s1
      · exact ih s1
      · exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
          fun s1' => ih s1'
    | toSender =>
      refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun ⟨m?, s1'⟩ => ?_
      cases m? with
      | none => exact ih s1'
      | some _ =>
        exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial)
          fun _ => ih s1'

private theorem ideal_noParty_inv {In BackQ BackR AdvQ AdvR α : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (bdStep : BackQ → F.State → BackR × F.State)
    (hBd : ∀ q s, F.onBackdoor q s = pure (bdStep q s))
    (inv : F.State → Prop) (hBdInv : ∀ q s, inv s → inv (bdStep q s).2)
    (S : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR) (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 In (List Bool) AdvQ AdvR) α)
    (hprog : ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) prog)
    {st₀ st₁ : (execMachine F.toProtocol S κ ∅).State} (hs₀ : inv st₀.2) {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine F.toProtocol S κ ∅).runFrom prog st₀)).support) : inv st₁.2 :=
  execMachine_ideal_invariant_of_mem_support_runFrom F S κ ∅
    (Sum.elim (fun _ => False) (fun _ => True)) inv
    (fun _ _ _ h => h.elim)
    (fun _ _ _ h => (Finset.notMem_empty _ h).elim)
    (fun q s hs r hr => by
      change r ∈ ((F.onBackdoor q s).eval).support at hr
      rw [hBd q s, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
      exact hr ▸ hBdInv q s hs)
    prog hprog hs₀ hx

private theorem eval_exec_ideal_forgeEnv_eq_pure_false {In BackQ BackR S0 S1 Msg : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (inStep : Fin 2 → In → F.State → Option (List Bool) × F.State)
    (bdStep : BackQ → F.State → BackR × F.State)
    (hIn : ∀ i x s, F.onInput i x s = pure (inStep i x s))
    (hBd : ∀ q s, F.onBackdoor q s = pure (bdStep q s))
    (recv : In) (inv : F.State → Prop)
    (hInit : ∀ κ s, s ∈ ((F.init κ ∅).eval).support → inv s)
    (hBdInv : ∀ q s, inv s → inv (bdStep q s).2)
    (hRecvNone : ∀ s, inv s → (inStep 1 recv s).1 = none)
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 In (List Bool) BackQ BackR
      (RoutedNetQ 2 In (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    (exec F.toProtocol S ∅ (forgeEnv recv P preSched postSched msg) κ z).eval =
      PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  refine Probability.PMF.map_eq_pure_iff.mpr fun ⟨out, stLast⟩ hout => ?_
  have hInv₀ : inv st₀.2 := hInit κ st₀.2 (mem_support_execMachine_init hst₀).2
  dsimp only [forgeEnv] at hout
  rw [Machine.closeEval_runFrom_sample_bind] at hout
  supp_cases hout with ⟨s0, _, hout⟩
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
  supp_cases hout with ⟨⟨_, st₁⟩, hpre, hout⟩
  have hInv₁ := ideal_noParty_inv F bdStep hBd inv hBdInv S κ _
    (runForgeSched_queriesSatisfy P κ (preSched κ) s0) hInv₀ hpre
  rw [Machine.closeEval_runFrom_sample_bind] at hout
  supp_cases hout with ⟨⟨_, s0₂⟩, _, hout⟩
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
  supp_cases hout with ⟨⟨_, st₂⟩, hpost, hout⟩
  have hInv₂ := ideal_noParty_inv F bdStep hBd inv hBdInv S κ _
    (runForgeSched_queriesSatisfy P κ (postSched κ) s0₂) hInv₁ hpost
  dsimp only at hout
  rw [queryParty, Machine.runFrom_bind, Machine.runFrom_query,
    execMachine_ideal_handle_inl_of_pure F S κ ∅ (Finset.notMem_empty 1) recv st₂
      (hIn 1 recv st₂.2)] at hout
  uc_norm at hout
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hout) with ⟨hEq, _⟩
  dsimp only at hEq
  simp [hEq, hRecvNone st₂.2 hInv₂]

private theorem eval_exec_ideal_mitmSubstEnv_eq_pure_false {In BackQ BackR S0 S1 Msg : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (inStep : Fin 2 → In → F.State → Option (List Bool) × F.State)
    (bdStep : BackQ → F.State → BackR × F.State)
    (hIn : ∀ i x s, F.onInput i x s = pure (inStep i x s))
    (hBd : ∀ q s, F.onBackdoor q s = pure (bdStep q s))
    (send : List Bool → In) (recv : In) (inv : List Bool → F.State → Prop)
    (hInit : ∀ κ m s, s ∈ ((F.init κ ∅).eval).support → inv m s)
    (hBdInv : ∀ m q s, inv m s → inv m (bdStep q s).2)
    (hSendInv : ∀ m s, inv m s → inv m (inStep 0 (send m) s).2)
    (hRecvNe : ∀ m0 m1 s, m0 ≠ m1 → inv m0 s → (inStep 1 recv s).1 ≠ some m1)
    (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 In (List Bool) BackQ BackR
      (RoutedNetQ 2 In (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : m0 κ ≠ m1 κ) :
    (exec F.toProtocol S ∅ (mitmSubstEnv send recv P pre0 post0 pre1 post1 m0 m1) κ z).eval =
      PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  refine Probability.PMF.map_eq_pure_iff.mpr fun ⟨out, stLast⟩ hout => ?_
  have hI0 := hInit κ (m0 κ) st₀.2 (mem_support_execMachine_init hst₀).2
  dsimp only [mitmSubstEnv] at hout
  rw [Machine.closeEval_runFrom_sample_bind] at hout
  supp_cases hout with ⟨s1', _, hout⟩
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
  supp_cases hout with ⟨⟨s1₁, st₁⟩, hpre0, hout⟩
  have hI1 := ideal_noParty_inv F bdStep hBd (inv (m0 κ)) (hBdInv (m0 κ)) S κ _
    (runExtractSched_queriesSatisfy P κ (pre0 κ) s1') hI0 hpre0
  rw [queryParty, Machine.runFrom_bind, Machine.runFrom_query,
    execMachine_ideal_handle_inl_of_pure F S κ ∅ (Finset.notMem_empty 0) (send (m0 κ)) st₁
      (hIn 0 (send (m0 κ)) st₁.2)] at hout
  uc_norm at hout
  supp_cases hout with ⟨⟨_, st₂⟩, hpost0, hout⟩
  have hI3 := ideal_noParty_inv F bdStep hBd (inv (m0 κ)) (hBdInv (m0 κ)) S κ _
    (runExtractSched_queriesSatisfy P κ (post0 κ) s1₁) (hSendInv (m0 κ) st₁.2 hI1) hpost0
  rcases hout with ⟨_, _, s0', _, ⟨_, st₃⟩, hpre1, ⟨_, s0₂⟩, _, ⟨_, st₄⟩, hpost1,
    ⟨out1, _⟩, hr, rfl, rfl⟩
  have hI4 := ideal_noParty_inv F bdStep hBd (inv (m0 κ)) (hBdInv (m0 κ)) S κ _
    (runForgeSched_queriesSatisfy P κ (pre1 κ) s0') hI3 hpre1
  have hI5 := ideal_noParty_inv F bdStep hBd (inv (m0 κ)) (hBdInv (m0 κ)) S κ _
    (runForgeSched_queriesSatisfy P κ (post1 κ) s0₂) hI4 hpost1
  rw [execMachine_ideal_handle_inl_of_pure F S κ ∅ (Finset.notMem_empty 1) recv st₄
      (hIn 1 recv st₄.2)] at hr
  uc_norm at hr
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hr) with ⟨hr1, _⟩
  dsimp only at hr1 ⊢
  simp [hr1, hRecvNe (m0 κ) (m1 κ) st₄.2 hne hI5]

/-- Exact ideal-world distribution: against `fauth dom` at `C = empty`, every simulator `S`
(even unbounded) makes `forgeEnv` output `false` with probability `1`. -/
public theorem eval_exec_fauth_forgeEnv_eq_pure_false {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    (exec (fauth dom).toProtocol S ∅ (forgeEnv AuthInput.recv P preSched postSched msg) κ z).eval =
      PMF.pure false :=
  eval_exec_ideal_forgeEnv_eq_pure_false (fauth dom) (AuthState.input dom) AuthState.backdoor
    (fun _ _ _ => rfl) (fun _ _ => rfl) AuthInput.recv (fun s => s.slot.msg = none)
    (fun k s hs => by
      have h : s = { secParam := k } :=
        (PMF.mem_support_pure_iff _ _).mp (by simpa [fauth] using hs)
      simp [h])
    (fun q s hs => by
      cases q with
      | leak => exact hs
      | release => simp [AuthState.backdoor, AuthSlot.release_msg, hs])
    (fun s hs => by simp [AuthState.input, AuthSlot.read, hs])
    P preSched postSched msg S κ z

/-- Exact ideal-world distribution: against `fsmt dom` at `C = empty`, every simulator `S`
(even unbounded) makes `forgeEnv` output `false` with probability `1`. -/
public theorem eval_exec_fsmt_forgeEnv_eq_pure_false {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    (exec (fsmt dom).toProtocol S ∅ (forgeEnv SmtInput.recv P preSched postSched msg) κ z).eval =
      PMF.pure false :=
  eval_exec_ideal_forgeEnv_eq_pure_false (fsmt dom) (SmtState.input dom) SmtState.backdoor
    (fun _ _ _ => rfl) (fun _ _ => rfl) SmtInput.recv (fun s => s.msg = none)
    (fun k s hs => by
      have h : s = { secParam := k } :=
        (PMF.mem_support_pure_iff _ _).mp (by simpa [fsmt] using hs)
      simp [h])
    (fun q s hs => by
      cases q with
      | status => exact hs
      | arm => exact hs
      | deliver => cases hl : s.live <;> simp [SmtState.backdoor, hl, hs])
    (fun s hs => by simp [SmtState.input, hs])
    P preSched postSched msg S κ z

/-- Exact ideal-world distribution: against `fauth dom` at `C = empty`, for `m0 kappa != m1 kappa`,
every simulator `S` (even unbounded) makes `mitmSubstEnv` output `false` with probability `1`. -/
public theorem eval_exec_fauth_mitmSubstEnv_eq_pure_false {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : m0 κ ≠ m1 κ) :
    (exec (fauth dom).toProtocol S ∅
        (mitmSubstEnv AuthInput.send AuthInput.recv P pre0 post0 pre1 post1 m0 m1) κ z).eval =
      PMF.pure false :=
  eval_exec_ideal_mitmSubstEnv_eq_pure_false (fauth dom) (AuthState.input dom) AuthState.backdoor
    (fun _ _ _ => rfl) (fun _ _ => rfl) AuthInput.send AuthInput.recv
    (fun m s => s.slot.msg = none ∨ s.slot.msg = some m)
    (fun k _ s hs => Or.inl (by
      have h : s = { secParam := k } :=
        (PMF.mem_support_pure_iff _ _).mp (by simpa [fauth] using hs)
      simp [h]))
    (fun _ q s hs => by
      cases q with
      | leak => exact hs
      | release => simpa [AuthState.backdoor, AuthSlot.release_msg] using hs)
    (fun _ s hs => by
      simp only [AuthState.input, ↓reduceIte, AuthSlot.submit]
      split_ifs
      · exact Or.inr rfl
      · exact hs)
    (fun _ _ s hne hs => by
      rcases hs with h | h <;> simp [AuthState.input, AuthSlot.read, h, hne])
    P pre0 post0 pre1 post1 m0 m1 S κ z hne

/-- Exact ideal-world distribution: against `fsmt dom` at `C = empty`, for `m0 kappa != m1 kappa`,
every simulator `S` (even unbounded) makes `mitmSubstEnv` output `false` with probability `1`. -/
public theorem eval_exec_fsmt_mitmSubstEnv_eq_pure_false {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : m0 κ ≠ m1 κ) :
    (exec (fsmt dom).toProtocol S ∅
        (mitmSubstEnv SmtInput.send SmtInput.recv P pre0 post0 pre1 post1 m0 m1) κ z).eval =
      PMF.pure false :=
  eval_exec_ideal_mitmSubstEnv_eq_pure_false (fsmt dom) (SmtState.input dom) SmtState.backdoor
    (fun _ _ _ => rfl) (fun _ _ => rfl) SmtInput.send SmtInput.recv
    (fun m s => s.msg = none ∨ s.msg = some m)
    (fun k _ s hs => Or.inl (by
      have h : s = { secParam := k } :=
        (PMF.mem_support_pure_iff _ _).mp (by simpa [fsmt] using hs)
      simp [h]))
    (fun _ q s hs => by
      cases q with
      | status => exact hs
      | arm => exact hs
      | deliver =>
          dsimp only [SmtState.backdoor]
          cases s.live <;> simp [hs])
    (fun m s hs => by
      have hlive : ∀ t : SmtState,
          (if t.armed && t.msg.isSome then { t with live := true } else t).msg = t.msg :=
        fun t => by split_ifs <;> rfl
      simp only [SmtState.input, ↓reduceIte, hlive]
      by_cases h1 : (s.msg.isNone && dom s.secParam m) = true
      · simp [h1]
      · simp [h1, hs])
    (fun _ _ s hne hs => by
      rcases hs with h | h <;> simp [SmtState.input, h, hne])
    P pre0 post0 pre1 post1 m0 m1 S κ z hne

/-! ### Ideal-world message-hiding law for `fsmt` -/

private theorem simulate_mapChannelQuery_runExtractSched {S0 S1 Msg : Type}
    (onSend0 : SmtInput → SmtInput) (onRecv1 : Option (List Bool) → Option (List Bool))
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (sched : List ChannelRelayDir) (s1 : S1) :
    ProbOracleComp.simulate (mapChannelQuery onSend0 onRecv1)
        (runExtractSched (In := SmtInput) P κ sched s1) =
      runExtractSched (In := SmtInput) P κ sched s1 := by
  induction sched generalizing s1 with
  | nil => rfl
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      simp only [runExtractSched, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        mapChannelQuery]
      refine bind_congr fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s1
      · exact ih s1
      · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
        exact bind_congr fun s1' => ih s1'
    | toSender =>
      simp only [runExtractSched, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      refine bind_congr fun ⟨m?, s1'⟩ => ?_
      cases m? with
      | none => exact ih s1'
      | some _ =>
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, mapChannelQuery]
        exact bind_congr fun _ => ih s1'

private theorem eval_run_map_not {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (prog : ProbOracleComp E Bool) :
    (M.run (Bool.not <$> prog)).eval = (M.run prog).eval.map Bool.not := by
  simp only [Machine.eval_run_eq_bind_closeEval, Machine.closeEval_runFrom_map, PMF.map_bind,
    PMF.map_comp]
  rfl

/-- Exact ideal-world distribution: against `fsmt dom` at `C = empty`, when both `m0 kappa` and
`m1 kappa` lie in `dom kappa`, every simulator `S` (even unbounded) yields the uniform coin
distribution on `extractSmtEnv` (`succProbability = 1/2`). -/
public theorem eval_exec_fsmt_extractSmtEnv_eq_uniform {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) (h0 : dom κ (m0 κ) = true) (h1 : dom κ (m1 κ) = true) :
    (exec (fsmt dom).toProtocol S ∅ (extractSmtEnv P preSched postSched m0 m1) κ z).eval =
      (ProbComp.uniform Bool).eval := by
  let swap : List Bool → List Bool := fun w =>
    if w = m0 κ then m1 κ else if w = m1 κ then m0 κ else w
  let probe (m : List Bool) : Environment 2 SmtInput (List Bool)
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)) :=
    fun κ' _ => do
      let s1' ← ProbOracleComp.sample (P.init1 κ')
      let s1' ← runExtractSched P κ' (preSched κ') s1'
      let _ ← queryParty 0 (.send m)
      let s1' ← runExtractSched P κ' (postSched κ') s1'
      let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ' none s1')
      pure (decide (out1' = some (m0 κ)))
  have hdom (w : List Bool) : dom κ (swap w) = dom κ w := by
    simp only [swap]
    split_ifs <;> simp_all
  have hinv (w : List Bool) (_ : dom κ w = true) : swap (swap w) = w := by
    simp only [swap]
    split_ifs <;> simp_all
  have hif : swap (m0 κ) = m1 κ := by simp [swap]
  have hswap : mapSmtEnv swap swap (probe (m0 κ)) κ z = probe (m1 κ) κ z := by
    simp only [mapSmtEnv, probe, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      simulate_mapChannelQuery_runExtractSched, ProbOracleComp.simulate_query, mapChannelQuery,
      ↓reduceIte, ProbOracleComp.simulate_pure]
    rw [hif]
  have heq : (exec (fsmt dom).toProtocol S ∅ (probe (m1 κ)) κ z).eval =
      (exec (fsmt dom).toProtocol S ∅ (probe (m0 κ)) κ z).eval := by
    have h := exec_fsmt_mapSmtEnv_eq dom swap swap S ∅ (Finset.notMem_empty 0)
      (Finset.notMem_empty 1) (probe (m0 κ)) κ z hdom hinv
    rw [exec, hswap] at h
    exact congrArg ProbComp.eval h
  have hsplit : extractSmtEnv P preSched postSched m0 m1 κ z =
      ProbOracleComp.sample (ProbComp.uniform Bool) >>= fun b =>
        if b then probe (m0 κ) κ z else Bool.not <$> probe (m1 κ) κ z :=
    bind_congr fun
      | true => rfl
      | false => by
        simp only [probe, map_bind, map_pure, decide_not]
        rfl
  rw [exec, hsplit, Machine.eval_run_sample_bind]
  let μ := (exec (fsmt dom).toProtocol S ∅ (probe (m0 κ)) κ z).eval
  have hbranch : (fun b : Bool => (Machine.run (execMachine (fsmt dom).toProtocol S κ ∅)
      (if b then probe (m0 κ) κ z else Bool.not <$> probe (m1 κ) κ z)).eval) =
      fun b => if b then μ else μ.map Bool.not :=
    funext fun
      | true => rfl
      | false => by
        simp only [Bool.false_eq_true, ↓reduceIte, μ, eval_run_map_not]
        exact congrArg (PMF.map Bool.not) heq
  rw [hbranch]
  ext c
  have hsum : μ true + μ false = 1 := by simpa [tsum_bool] using μ.tsum_coe
  have hnot (x : Bool) : (μ.map Bool.not) x = μ (!x) := by
    rw [PMF.map_apply, tsum_eq_single (!x)]
    · simp
    · intro y hy
      cases x <;> cases y <;> simp_all
  rw [PMF.bind_apply, tsum_bool]
  cases c <;> simp only [ProbComp.eval_uniform, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, hnot, ← mul_add]
  · rw [hsum, mul_one]
  · rw [add_comm, hsum, mul_one]

end Cslib.Crypto.Protocols.UC.ChannelImpossibility
