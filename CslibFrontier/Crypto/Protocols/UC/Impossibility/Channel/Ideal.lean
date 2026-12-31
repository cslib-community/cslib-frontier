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

private theorem runWith_map_state {ι α σ : Type} {spec : ι → Type}
    (oracle : (q : ι) → σ → PMF (spec q × σ)) (f : σ → σ)
    (hcomm : ∀ q s, (oracle q s).map (fun p => (p.1, f p.2)) = oracle q (f s))
    (p : ProbOracleComp spec α) (s : σ) :
    (ProbOracleComp.runWith oracle p s).map (fun x => (x.1, f x.2)) =
      ProbOracleComp.runWith oracle p (f s) := by
  induction p generalizing s with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | liftBind q cont ih =>
    rcases q with k | q
    · have h1 : (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp spec α) =
          ProbOracleComp.sample (OracleComp.query k) >>= cont := rfl
      rw [h1, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun r => ih r s)
    · have h1 : (PFunctor.FreeM.liftBind (Sum.inr q) cont : ProbOracleComp spec α) =
          ProbOracleComp.query q >>= cont := rfl
      rw [h1, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_query,
        PMF.map_bind, ← hcomm q s, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun ⟨r, s'⟩ => ih r s')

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
          (.inr q)).run t)).map (fun p => (p.1, eraseSmtMsg p.2)) =
      Machine.closeEval
        (((corruptRouter (∅ : Finset (Fin 2)) ((fsmt dom).toProtocol κ ∅)).handle
          (.inr q)).run (eraseSmtMsg t)) := by
    intro q t
    rcases q with ⟨i, _⟩ | bq
    · rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty i),
        StateT.run_pure, Machine.closeEval_pure, PMF.pure_map]
      rfl
    · rw [corruptRouter_handle_inr_inr]
      change (Machine.closeEval (pure (Sum.inr (SmtState.backdoor bq t).1,
          (SmtState.backdoor bq t).2))).map (fun p => (p.1, eraseSmtMsg p.2)) =
        Machine.closeEval (pure (Sum.inr (SmtState.backdoor bq (eraseSmtMsg t)).1,
          (SmtState.backdoor bq (eraseSmtMsg t)).2))
      simp only [Machine.closeEval_pure, PMF.pure_map]
      cases bq with
      | status => cases h : t.msg <;> simp [SmtState.backdoor, eraseSmtMsg, h]
      | arm => cases h : t.msg <;> simp [SmtState.backdoor, eraseSmtMsg, h]
      | deliver =>
        cases h : t.msg <;> cases hl : t.live <;> simp [SmtState.backdoor, eraseSmtMsg, h, hl]
  have hrun := runWith_map_state _ eraseSmtMsg hcomm (((S κ ∅).handle aq).run sA) sP
  calc
    PMF.map ((fun p => (p.1, idealSt (fsmt dom) S κ p.2.1 (eraseSmtMsg p.2.2))) ∘
        fun x => match x with | ((r, sA'), sP') => (r, sA', sP'))
      (ProbOracleComp.runWith
        (fun q t => Machine.closeEval
          (((corruptRouter ∅ ((fsmt dom).toProtocol κ ∅)).handle (.inr q)).run t))
        (((S κ ∅).handle aq).run sA) sP)
    _ = PMF.map (fun x => match x with | ((r, sA'), sP') => (r, sA', sP'))
          (PMF.map (fun x => (x.1, eraseSmtMsg x.2))
            (ProbOracleComp.runWith
              (fun q t => Machine.closeEval
                (((corruptRouter ∅ ((fsmt dom).toProtocol κ ∅)).handle (.inr q)).run t))
              (((S κ ∅).handle aq).run sA) sP)) := by
          rw [PMF.map_comp]
          rfl
    _ = PMF.map (fun x => match x with | ((r, sA'), sP') => (r, sA', sP'))
          (ProbOracleComp.runWith
            (fun q t => Machine.closeEval
              (((corruptRouter ∅ ((fsmt dom).toProtocol κ ∅)).handle (.inr q)).run t))
            (((S κ ∅).handle aq).run sA) (eraseSmtMsg sP)) :=
          congrArg (PMF.map _) hrun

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

private theorem eraseSmtMsg_input0_eq (dom : ℕ → List Bool → Bool) (s : SmtState)
    {m0 m1 : List Bool} (h0 : dom s.secParam m0 = true) (h1 : dom s.secParam m1 = true) :
    eraseSmtMsg (SmtState.input dom 0 (.send m0) s).2 =
      eraseSmtMsg (SmtState.input dom 0 (.send m1) s).2 := by
  cases hm : s.msg <;> by_cases ha : s.armed <;>
    simp [SmtState.input, eraseSmtMsg, hm, h0, h1, ha]

private theorem fsmt_extract_push_bit {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (h0 : dom κ (m0 κ) = true) (h1 : dom κ (m1 κ) = true)
    (s1' : S1) (sA₀ : (S κ ∅).State) (sP₀ : SmtState) (hsec₀ : sP₀.secParam = κ) :
    (ProbComp.uniform Bool).eval.bind (fun b =>
      (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
        (do
          let s1'' ← runExtractSched P κ (preSched κ) s1'
          let _ ← queryParty 0 (.send (if b then m0 κ else m1 κ))
          let s1''' ← runExtractSched P κ (postSched κ) s1''
          let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ none s1''')
          pure (if b then decide (out1' = some (m0 κ)) else decide (out1' ≠ some (m0 κ))))
        (idealSt (fsmt dom) S κ sA₀ sP₀))).map Prod.fst) =
    (ProbComp.uniform Bool).eval := by
  have hsec_bd : ∀ q s, (SmtState.backdoor q s).2.secParam = s.secParam := fun q s => by
    cases q with
    | status => rfl
    | arm => rfl
    | deliver =>
        dsimp only [SmtState.backdoor]
        split_ifs <;> rfl
  let runFor (b : Bool) (s1₁ : S1) (sA₁ : (S κ ∅).State) (sP₁ : SmtState) :
      PMF (Option (List Bool)) :=
    ((Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
        (runExtractSched P κ (postSched κ) s1₁)
        (idealSt (fsmt dom) S κ sA₁
          (SmtState.input dom 0 (.send (if b then m0 κ else m1 κ)) sP₁).2))).map Prod.fst).bind
      fun s1₂ => (P.onInput1 κ none s1₂).eval.bind fun out => PMF.pure out.1
  have hb_eq (b : Bool) :
      (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
        (do
          let s1'' ← runExtractSched P κ (preSched κ) s1'
          let _ ← queryParty 0 (.send (if b then m0 κ else m1 κ))
          let s1''' ← runExtractSched P κ (postSched κ) s1''
          let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ none s1''')
          pure (if b then decide (out1' = some (m0 κ)) else decide (out1' ≠ some (m0 κ))))
        (idealSt (fsmt dom) S κ sA₀ sP₀))).map Prod.fst =
      (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
        (runExtractSched P κ (preSched κ) s1') (idealSt (fsmt dom) S κ sA₀ sP₀))).bind fun p =>
        (runFor false p.1 p.2.1 p.2.2).bind fun o =>
          PMF.pure (if b then decide (o = some (m0 κ)) else decide (o ≠ some (m0 κ))) := by
    rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨s1₁, st₁⟩ hmem => ?_
    have hsec₁ : st₁.2.secParam = κ :=
      ideal_runExtractSched_inv (fsmt dom) SmtState.backdoor (fun _ _ => rfl)
        (fun s => s.secParam = κ) (fun q s hs => (hsec_bd q s).trans hs) P S κ (preSched κ)
        s1' sA₀ sP₀ hsec₀ hmem
    rw [show st₁ = idealSt (fsmt dom) S κ st₁.1 st₁.2 from rfl,
      ideal_party_step (fsmt dom) (SmtState.input dom) (fun _ _ _ => rfl) S κ 0 _ _ st₁.1 st₁.2]
    have hrf : runFor b s1₁ st₁.1 st₁.2 = runFor false s1₁ st₁.1 st₁.2 := by
      cases b
      · rfl
      · dsimp only [runFor]
        simp only [ite_true]
        refine congrArg (fun μ : PMF S1 => μ.bind fun s1₂ =>
          (P.onInput1 κ none s1₂).eval.bind fun out => PMF.pure out.1) ?_
        calc
          (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
              (runExtractSched P κ (postSched κ) s1₁)
              (idealSt (fsmt dom) S κ st₁.1 (SmtState.input dom 0 (.send (m0 κ)) st₁.2).2))).map
              Prod.fst
            = (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
                (runExtractSched P κ (postSched κ) s1₁)
                (idealSt (fsmt dom) S κ st₁.1
                  (eraseSmtMsg (SmtState.input dom 0 (.send (m0 κ)) st₁.2).2)))).map Prod.fst :=
                fsmt_extractSched_erase dom P S κ (postSched κ) s1₁ st₁.1 _
          _ = (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
                (runExtractSched P κ (postSched κ) s1₁)
                (idealSt (fsmt dom) S κ st₁.1
                  (eraseSmtMsg (SmtState.input dom 0 (.send (m1 κ)) st₁.2).2)))).map Prod.fst := by
                have h0' : dom st₁.2.secParam (m0 κ) = true := hsec₁.symm ▸ h0
                have h1' : dom st₁.2.secParam (m1 κ) = true := hsec₁.symm ▸ h1
                rw [eraseSmtMsg_input0_eq dom st₁.2 h0' h1']
          _ = (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
                (runExtractSched P κ (postSched κ) s1₁)
                (idealSt (fsmt dom) S κ st₁.1 (SmtState.input dom 0 (.send (m1 κ)) st₁.2).2))).map
                Prod.fst :=
                (fsmt_extractSched_erase dom P S κ (postSched κ) s1₁ st₁.1 _).symm
    have hstep_b :
        (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
          (do
            let s1''' ← runExtractSched P κ (postSched κ) s1₁
            let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ none s1''')
            pure (if b then decide (out1' = some (m0 κ)) else decide (out1' ≠ some (m0 κ))))
          (idealSt (fsmt dom) S κ st₁.1
            (SmtState.input dom 0 (.send (if b then m0 κ else m1 κ)) st₁.2).2))).map Prod.fst =
        (runFor b s1₁ st₁.1 st₁.2).bind fun o =>
          PMF.pure (if b then decide (o = some (m0 κ)) else decide (o ≠ some (m0 κ))) := by
      simp only [runFor, Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind, PMF.bind_map,
        PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun p => ?_)
      rw [Machine.closeEval_runFrom_sample]
      simp only [Function.comp_def, PMF.bind_map, PMF.bind_bind, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind]
    refine hstep_b.trans ?_
    rw [hrf]
    rfl
  simp_rw [hb_eq]
  rw [PMF.bind_comm]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_).trans (PMF.bind_const _ _)
  rw [PMF.bind_comm]
  refine (congrArg (PMF.bind _) (funext fun o => ?_)).trans (PMF.bind_const _ _)
  by_cases ho : o = some (m0 κ)
  · simp [ho]
  · ext b
    cases b <;> simp [ho, ProbComp.eval_uniform, PMF.uniformOfFintype_apply]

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
  simp_rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  rw [PMF.bind_comm]
  refine (congrArg (PMF.bind _) (funext fun s1' => ?_)).trans (PMF.bind_const _ _)
  exact fsmt_extract_push_bit dom P preSched postSched m0 m1 S κ h0 h1 s1' st₀.1 st₀.2 hsec₀

end Cslib.Crypto.Protocols.UC.ChannelImpossibility
