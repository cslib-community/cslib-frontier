/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Defs
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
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

private def idealSt {In BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (S : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR)
    (κ : ℕ) (sA : (S κ ∅).State) (sP : F.State) :
    (execMachine F.toProtocol S κ ∅).State :=
  (sA, sP)

/-! ### Ideal-world invariants for `fauth` and `fsmt` -/

private theorem ideal_adv_step_inv {In BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (step : BackQ → F.State → BackR × F.State)
    (hstep : ∀ q s, F.onBackdoor q s = pure (step q s))
    (inv : F.State → Prop) (hinv : ∀ q s, inv s → inv (step q s).2)
    (S : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR)
    (κ : ℕ) (aq : AdvQ) (sA : (S κ ∅).State) (sP : F.State)
    {r : AdvR} {sA' : (S κ ∅).State} {sP' : F.State}
    (hr : (r, idealSt F S κ sA' sP') ∈ (Machine.closeEval
      (((execMachine F.toProtocol S κ ∅).handle (.inr aq)).run (idealSt F S κ sA sP))).support)
    (hs : inv sP) : inv sP' := by
  rw [execMachine_handle_inr, Machine.closeEval_map] at hr
  supp_cases hr with ⟨⟨⟨_, _⟩, sP''⟩, hz, heq⟩
  cases heq
  rw [closeEval_runFrom_liftNet] at hz
  refine ProbOracleComp.runWith_invariant
    (oracle := fun q t => Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) (F.toProtocol κ ∅)).handle (.inr q)).run t))
    (invariant := inv) (fun q t ht x t' hy => ?_) (((S κ ∅).handle aq).run sA) sP hs _ sP'' hz
  rcases q with ⟨i, _⟩ | bq
  · rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty i),
      StateT.run_pure, Machine.closeEval_pure] at hy
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).2 ▸ ht
  · rw [corruptRouter_handle_inr_inr] at hy
    let t₀ : F.State := t
    let t₀' : F.State := t'
    let x₀ : Option (List Bool) ⊕ BackR := x
    have hhy : (F.toProtocol κ ∅).handle (Sum.inr bq) = fun s => pure (step bq s) := by
      funext s
      let s' : F.State := s
      change ProbOracleComp.sample (F.onBackdoor bq s') = pure (step bq s')
      rw [hstep bq s', ProbOracleComp.sample_pure]
    rw [hhy] at hy
    dsimp only [Functor.map, StateT.map, StateT.run] at hy
    have hy' : (x₀, t₀') ∈ (Machine.closeEval (pure (Sum.inr (step bq t₀).1,
        (step bq t₀).2))).support := by
      have heq : (pure (step bq t₀) >>= fun __x =>
          pure (Sum.inr __x.1, __x.2) :
            ProbOracleComp OracleSpec.empty ((Option (List Bool) ⊕ BackR) × F.State)) =
          pure (Sum.inr (step bq t₀).1, (step bq t₀).2) :=
        pure_bind (step bq t₀) _
      exact heq ▸ hy
    rw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hy'
    exact show inv t₀' from (Prod.mk.inj hy').2 ▸ hinv bq t₀ ht

private theorem ideal_party_step {In BackQ BackR AdvQ AdvR α : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (step : Fin 2 → In → F.State → Option (List Bool) × F.State)
    (hstep : ∀ i x s, F.onInput i x s = pure (step i x s))
    (S : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR)
    (κ : ℕ) (i : Fin 2) (x : In)
    (k : Option (List Bool) → ProbOracleComp (execSpec 2 In (List Bool) AdvQ AdvR) α)
    (sA : (S κ ∅).State) (sP : F.State) :
    Machine.closeEval ((execMachine F.toProtocol S κ ∅).runFrom
        (queryParty i x >>= k) (idealSt F S κ sA sP)) =
      Machine.closeEval ((execMachine F.toProtocol S κ ∅).runFrom
        (k (step i x sP).1) (idealSt F S κ sA (step i x sP).2)) := by
  refine Machine.closeEval_runFrom_query_pure _ (Sum.inl (i, x)) (idealSt F S κ sA sP) _ _ k ?_
  rw [execMachine_handle_inl_of_notMem F.toProtocol S κ ∅ (Finset.notMem_empty i),
    Machine.closeEval_map]
  refine (congrArg (PMF.map _) (Machine.closeEval_sample _)).trans ?_
  dsimp only [IdealFunctionality.toProtocol, StateT.run, idealSt]
  rw [hstep, ProbComp.eval_pure, PMF.pure_map]

private theorem ideal_runForgeSched_inv {In BackQ BackR S0 S1 Msg : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (step : BackQ → F.State → BackR × F.State)
    (hstep : ∀ q s, F.onBackdoor q s = pure (step q s))
    (inv : F.State → Prop) (hinv : ∀ q s, inv s → inv (step q s).2)
    (P : PlainChannelProtocol S0 S1 Msg)
    (S : ExecAdversary 2 In (List Bool) BackQ BackR
      (RoutedNetQ 2 In (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (sched : List ChannelRelayDir)
    (s0 : S0) (sA : (S κ ∅).State) (sP : F.State) (hs : inv sP)
    {s0' : S0} {sA' : (S κ ∅).State} {sP' : F.State}
    (hmem : (s0', idealSt F S κ sA' sP') ∈
      (Machine.closeEval ((execMachine F.toProtocol S κ ∅).runFrom
        (runForgeSched P κ sched s0) (idealSt F S κ sA sP))).support) : inv sP' := by
  induction sched generalizing s0 sA sP with
  | nil =>
    rw [runForgeSched, Machine.runFrom_pure, Machine.closeEval_pure] at hmem
    exact (Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2).2 ▸ hs
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      rw [runForgeSched, Machine.closeEval_runFrom_sample_bind] at hmem
      supp_cases hmem with ⟨⟨m?, s0Next⟩, _, hmem⟩
      cases m? with
      | none => exact ih s0Next sA sP hs hmem
      | some _ =>
        dsimp only at hmem
        rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hmem
        supp_cases hmem with ⟨⟨_, st1⟩, hst, hmem⟩
        exact ih s0Next st1.1 st1.2 (ideal_adv_step_inv F step hstep inv hinv S κ _ sA sP hst hs)
          hmem
    | toSender =>
      rw [runForgeSched, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.closeEval_bind] at hmem
      supp_cases hmem with ⟨⟨r, st1⟩, hst, hmem⟩
      have h1 := ideal_adv_step_inv F step hstep inv hinv S κ _ sA sP hst hs
      rcases r with _ | (_ | m)
      · exact ih s0 st1.1 st1.2 h1 hmem
      · exact ih s0 st1.1 st1.2 h1 hmem
      · rw [Machine.closeEval_runFrom_sample_bind] at hmem
        supp_cases hmem with ⟨s0Next, _, hmem⟩
        exact ih s0Next st1.1 st1.2 h1 hmem

private theorem ideal_runExtractSched_inv {In BackQ BackR S0 S1 Msg : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (step : BackQ → F.State → BackR × F.State)
    (hstep : ∀ q s, F.onBackdoor q s = pure (step q s))
    (inv : F.State → Prop) (hinv : ∀ q s, inv s → inv (step q s).2)
    (P : PlainChannelProtocol S0 S1 Msg)
    (S : ExecAdversary 2 In (List Bool) BackQ BackR
      (RoutedNetQ 2 In (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (sched : List ChannelRelayDir)
    (s1 : S1) (sA : (S κ ∅).State) (sP : F.State) (hs : inv sP)
    {s1' : S1} {sA' : (S κ ∅).State} {sP' : F.State}
    (hmem : (s1', idealSt F S κ sA' sP') ∈
      (Machine.closeEval ((execMachine F.toProtocol S κ ∅).runFrom
        (runExtractSched P κ sched s1) (idealSt F S κ sA sP))).support) : inv sP' := by
  induction sched generalizing s1 sA sP with
  | nil =>
    rw [runExtractSched, Machine.runFrom_pure, Machine.closeEval_pure] at hmem
    exact (Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2).2 ▸ hs
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      rw [runExtractSched, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.closeEval_bind] at hmem
      supp_cases hmem with ⟨⟨r, st1⟩, hst, hmem⟩
      have h1 := ideal_adv_step_inv F step hstep inv hinv S κ _ sA sP hst hs
      rcases r with _ | (_ | m)
      · exact ih s1 st1.1 st1.2 h1 hmem
      · exact ih s1 st1.1 st1.2 h1 hmem
      · rw [Machine.closeEval_runFrom_sample_bind] at hmem
        supp_cases hmem with ⟨s1Next, _, hmem⟩
        exact ih s1Next st1.1 st1.2 h1 hmem
    | toSender =>
      rw [runExtractSched, Machine.closeEval_runFrom_sample_bind] at hmem
      supp_cases hmem with ⟨⟨m?, s1Next⟩, _, hmem⟩
      cases m? with
      | none => exact ih s1Next sA sP hs hmem
      | some _ =>
        dsimp only at hmem
        rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hmem
        supp_cases hmem with ⟨⟨_, st1⟩, hst, hmem⟩
        exact ih s1Next st1.1 st1.2 (ideal_adv_step_inv F step hstep inv hinv S κ _ sA sP hst hs)
          hmem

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
      PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    simp only [exec, Machine.run, Machine.link, Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_bind,
      ProbComp.eval_map] at hb
    supp_cases hb with ⟨st₀, hst₀, out, hout, rfl⟩
    have hInv₀ : inv st₀.2 := hInit κ st₀.2 (mem_support_execMachine_init hst₀).2
    change out ∈ (Machine.closeEval ((execMachine F.toProtocol S κ ∅).runFrom
      (forgeEnv recv P preSched postSched msg κ z) (idealSt F S κ st₀.1 st₀.2))).support at hout
    dsimp only [forgeEnv] at hout
    rw [Machine.closeEval_runFrom_sample_bind] at hout
    supp_cases hout with ⟨s0, _, hout⟩
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨_, st₁⟩, hpre, hout⟩
    have hInv₁ := ideal_runForgeSched_inv F bdStep hBd inv hBdInv P S κ (preSched κ)
      s0 st₀.1 st₀.2 hInv₀ hpre
    rw [Machine.closeEval_runFrom_sample_bind] at hout
    supp_cases hout with ⟨⟨_, s0₂⟩, _, hout⟩
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨_, st₂⟩, hpost, hout⟩
    have hInv₂ := ideal_runForgeSched_inv F bdStep hBd inv hBdInv P S κ (postSched κ)
      s0₂ st₁.1 st₁.2 hInv₁ hpost
    dsimp only at hout
    rw [show st₂ = idealSt F S κ st₂.1 st₂.2 from rfl,
      ideal_party_step F inStep hIn S κ 1 recv _ st₂.1 st₂.2,
      Machine.runFrom_pure, Machine.closeEval_pure] at hout
    have hEq := congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).mp hout)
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
      PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    simp only [exec, Machine.run, Machine.link, Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_bind,
      ProbComp.eval_map] at hb
    supp_cases hb with ⟨st₀, hst₀, out, hout, rfl⟩
    have hI0 := hInit κ (m0 κ) st₀.2 (mem_support_execMachine_init hst₀).2
    change out ∈ (Machine.closeEval ((execMachine F.toProtocol S κ ∅).runFrom
      (mitmSubstEnv send recv P pre0 post0 pre1 post1 m0 m1 κ z)
      (idealSt F S κ st₀.1 st₀.2))).support at hout
    dsimp only [mitmSubstEnv] at hout
    rw [Machine.closeEval_runFrom_sample_bind] at hout
    supp_cases hout with ⟨s1', _, hout⟩
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨s1₁, st₁⟩, hpre0, hout⟩
    have hI1 := ideal_runExtractSched_inv F bdStep hBd (inv (m0 κ)) (hBdInv (m0 κ)) P S κ
      (pre0 κ) s1' st₀.1 st₀.2 hI0 hpre0
    rw [show st₁ = idealSt F S κ st₁.1 st₁.2 from rfl,
      ideal_party_step F inStep hIn S κ 0 (send (m0 κ)) _ st₁.1 st₁.2,
      Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨_, st₂⟩, hpost0, hout⟩
    have hI3 := ideal_runExtractSched_inv F bdStep hBd (inv (m0 κ)) (hBdInv (m0 κ)) P S κ
      (post0 κ) s1₁ st₁.1 _ (hSendInv (m0 κ) st₁.2 hI1) hpost0
    rw [Machine.closeEval_runFrom_sample_bind] at hout
    supp_cases hout with ⟨_, _, hout⟩
    rw [Machine.closeEval_runFrom_sample_bind] at hout
    supp_cases hout with ⟨s0', _, hout⟩
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨_, st₃⟩, hpre1, hout⟩
    have hI4 := ideal_runForgeSched_inv F bdStep hBd (inv (m0 κ)) (hBdInv (m0 κ)) P S κ
      (pre1 κ) s0' st₂.1 st₂.2 hI3 hpre1
    rw [Machine.closeEval_runFrom_sample_bind] at hout
    supp_cases hout with ⟨⟨_, s0₂⟩, _, hout⟩
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨_, st₄⟩, hpost1, hout⟩
    have hI5 := ideal_runForgeSched_inv F bdStep hBd (inv (m0 κ)) (hBdInv (m0 κ)) P S κ
      (post1 κ) s0₂ st₃.1 st₃.2 hI4 hpost1
    rw [show st₄ = idealSt F S κ st₄.1 st₄.2 from rfl,
      ideal_party_step F inStep hIn S κ 1 recv _ st₄.1 st₄.2,
      Machine.runFrom_pure, Machine.closeEval_pure] at hout
    simp [congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).mp hout),
      hRecvNe (m0 κ) (m1 κ) st₄.2 hne hI5]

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

private def eraseSmtMsg (s : SmtState) : SmtState :=
  { s with msg := s.msg.map fun _ => [] }

private theorem fsmt_adv_step_erase {AdvQ AdvR : Type} (dom : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR)
    (κ : ℕ) (aq : AdvQ) (sA : (S κ ∅).State) (sP : SmtState) :
    (Machine.closeEval (((execMachine (fsmt dom).toProtocol S κ ∅).handle (.inr aq)).run
        (idealSt (fsmt dom) S κ sA sP))).map
        (fun p => (p.1, idealSt (fsmt dom) S κ p.2.1 (eraseSmtMsg p.2.2))) =
      Machine.closeEval (((execMachine (fsmt dom).toProtocol S κ ∅).handle (.inr aq)).run
        (idealSt (fsmt dom) S κ sA (eraseSmtMsg sP))) := by
  rw [execMachine_handle_inr, execMachine_handle_inr, Machine.closeEval_map,
    Machine.closeEval_map, PMF.map_comp, closeEval_runFrom_liftNet, closeEval_runFrom_liftNet]
  have hcomm : ∀ q t,
      (Machine.closeEval
        (((corruptRouter (∅ : Finset (Fin 2)) ((fsmt dom).toProtocol κ ∅)).handle
          (.inr q)).run t)).map (fun (a, s') => (a, eraseSmtMsg s')) =
      Machine.closeEval
        (((corruptRouter (∅ : Finset (Fin 2)) ((fsmt dom).toProtocol κ ∅)).handle
          (.inr q)).run (eraseSmtMsg t)) := by
    rintro (⟨i, _⟩ | bq) t
    · rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty i),
        StateT.run_pure, Machine.closeEval_pure, PMF.pure_map]
      rfl
    · rw [corruptRouter_handle_inr_inr]
      change (Machine.closeEval (pure (Sum.inr (SmtState.backdoor bq t).1,
          (SmtState.backdoor bq t).2))).map (fun p : (Option (List Bool) ⊕ SmtStatus) × SmtState =>
          (p.1, eraseSmtMsg p.2)) =
        Machine.closeEval (pure (Sum.inr (SmtState.backdoor bq (eraseSmtMsg t)).1,
          (SmtState.backdoor bq (eraseSmtMsg t)).2))
      simp only [Machine.closeEval_pure, PMF.pure_map]
      cases bq <;> cases h : t.msg <;> cases hl : t.live <;>
        simp [SmtState.backdoor, eraseSmtMsg, h, hl]
  have hrun := ProbOracleComp.runWith_map_state
    (fun q t => Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) ((fsmt dom).toProtocol κ ∅)).handle (.inr q)).run t))
    (fun q t => Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) ((fsmt dom).toProtocol κ ∅)).handle (.inr q)).run t))
    eraseSmtMsg hcomm (((S κ ∅).handle aq).run sA) sP
  have h1 := congrArg (PMF.map fun x => (x.1.1, idealSt (fsmt dom) S κ x.1.2 x.2)) hrun
  simp only [PMF.map_comp] at h1
  exact h1

private theorem fsmt_extractSched_erase {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (sched : List ChannelRelayDir) (s1 : S1) (sA : (S κ ∅).State) (sP : SmtState) :
    (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
        (runExtractSched P κ sched s1) (idealSt (fsmt dom) S κ sA sP))).map Prod.fst =
      (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
        (runExtractSched P κ sched s1) (idealSt (fsmt dom) S κ sA (eraseSmtMsg sP)))).map
        Prod.fst := by
  induction sched generalizing s1 sA sP with
  | nil => simp [runExtractSched, Machine.runFrom_pure, Machine.closeEval_pure]
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      simp only [runExtractSched, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.closeEval_bind, PMF.map_bind]
      rw [← fsmt_adv_step_erase dom S κ _ sA sP, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun ⟨r, st1⟩ => ?_)
      rcases r with _ | (_ | m)
      · exact ih s1 st1.1 st1.2
      · exact ih s1 st1.1 st1.2
      · dsimp only [Function.comp_def]
        simp only [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih s1' st1.1 st1.2)
    | toSender =>
      simp only [runExtractSched, Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none => exact ih s1' sA sP
      | some _ =>
        simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
          PMF.map_bind]
        rw [← fsmt_adv_step_erase dom S κ _ sA sP, PMF.bind_map]
        exact congrArg (PMF.bind _) (funext fun ⟨_, st1⟩ => ih s1' st1.1 st1.2)

private theorem fsmt_post_send_indep {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (post : List ChannelRelayDir) {m m1 : List Bool}
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (s1 : S1) (sA : (S κ ∅).State) (sP : SmtState)
    (hm : dom sP.secParam m = true) (h1 : dom sP.secParam m1 = true)
    (f : Option (List Bool) → Bool) :
    (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
      (do
        let _ ← queryParty 0 (.send m)
        let s1' ← runExtractSched P κ post s1
        let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ none s1')
        pure (f out1'))
      (idealSt (fsmt dom) S κ sA sP))).map Prod.fst =
    ((Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
      (runExtractSched P κ post s1)
      (idealSt (fsmt dom) S κ sA (SmtState.input dom 0 (.send m1) sP).2))).map Prod.fst).bind
      fun s1' => (P.onInput1 κ none s1').eval.bind fun out => PMF.pure (f out.1) := by
  rw [ideal_party_step (fsmt dom) (SmtState.input dom) (fun _ _ _ => rfl) S κ 0 _ _ sA sP,
    Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
  have htail (s1' : S1) (st₂ : (execMachine (fsmt dom).toProtocol S κ ∅).State) :
      (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
        (do
          let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ none s1')
          pure (f out1'))
        st₂)).map Prod.fst =
      (P.onInput1 κ none s1').eval.bind fun out => PMF.pure (f out.1) := by
    rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp_rw [htail]
  have herase : eraseSmtMsg (SmtState.input dom 0 (.send m) sP).2 =
      eraseSmtMsg (SmtState.input dom 0 (.send m1) sP).2 := by
    cases hm0 : sP.msg <;> by_cases ha : sP.armed <;>
      simp [SmtState.input, eraseSmtMsg, hm0, hm, h1, ha]
  have hsched :
      (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
        (runExtractSched P κ post s1)
        (idealSt (fsmt dom) S κ sA (SmtState.input dom 0 (.send m) sP).2))).map Prod.fst =
      (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
        (runExtractSched P κ post s1)
        (idealSt (fsmt dom) S κ sA (SmtState.input dom 0 (.send m1) sP).2))).map Prod.fst :=
    (fsmt_extractSched_erase dom P S κ post s1 sA _).trans <| by
      rw [herase]
      exact (fsmt_extractSched_erase dom P S κ post s1 sA _).symm
  symm
  rw [← hsched, PMF.bind_map]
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
  simp only [exec, Machine.run, Machine.link, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_bind, ProbComp.eval_map]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun st₀ hst₀ => ?_).trans
    (PMF.bind_const _ _)
  have hsec₀ : st₀.2.secParam = κ := by
    have hm := (mem_support_execMachine_init hst₀).2
    simp only [fsmt, IdealFunctionality.toProtocol, ProbComp.eval_pure] at hm
    simp [(PMF.mem_support_pure_iff _ _).mp hm]
  dsimp only [extractSmtEnv]
  change (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom _
    (idealSt (fsmt dom) S κ st₀.1 st₀.2))).map Prod.fst = _
  rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  conv_lhs =>
    arg 2
    ext b
    rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
    arg 2
    ext s1'
    rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
  rw [PMF.bind_comm]
  refine (congrArg (PMF.bind _) (funext fun s1' => ?_)).trans (PMF.bind_const _ _)
  rw [PMF.bind_comm]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun ⟨s1₁, st₁⟩ hmem => ?_).trans
    (PMF.bind_const _ _)
  have hsec₁ : st₁.2.secParam = κ :=
    ideal_runExtractSched_inv (fsmt dom) SmtState.backdoor (fun _ _ => rfl)
      (fun s => s.secParam = κ) (fun q s hs => by
        cases q with
        | status | arm => exact hs
        | deliver => cases hl : s.live <;> simp [SmtState.backdoor, hl, hs])
      P S κ (preSched κ) s1' st₀.1 st₀.2 hsec₀ hmem
  conv_lhs =>
    enter [2, b]
    rw [show st₁ = idealSt (fsmt dom) S κ st₁.1 st₁.2 from rfl,
      fsmt_post_send_indep dom P (postSched κ) (m := if b then m0 κ else m1 κ) S κ s1₁ st₁.1
        st₁.2 (by cases b <;> rw [hsec₁] <;> assumption) (by rw [hsec₁]; exact h1)
        (fun out1' => if b then decide (out1' = some (m0 κ)) else decide (out1' ≠ some (m0 κ)))]
  rw [PMF.bind_comm]
  refine (congrArg (PMF.bind _) (funext fun s1''' => ?_)).trans (PMF.bind_const _ _)
  rw [PMF.bind_comm]
  refine (congrArg (PMF.bind _) (funext fun out => ?_)).trans (PMF.bind_const _ _)
  by_cases ho : out.1 = some (m0 κ)
  · simp [ho]
  · ext b
    cases b <;> simp [ho, ProbComp.eval_uniform, PMF.uniformOfFintype_apply]

end Cslib.Crypto.Protocols.UC.ChannelImpossibility
