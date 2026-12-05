/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete UC Security Games and Equivocation Attack for `fbc`

This module lifts the call-bounded agreement, validity, and query-budget theorems of
`CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast.lean` into concrete `Game.SuccWithin`
experiments over arbitrary UC environments and resource predicates `Within`, and provides a
matching `3`-query equivocation refutation against a naive sender-forwarding broadcast protocol.

## Main definitions

* `Cslib.Crypto.Protocols.UC.broadcastAgreementGame`: concrete `Game` monitoring honest party
  `.poll` outputs of any broadcast protocol and returning `true` iff two delivered outputs differ.
* `Cslib.Crypto.Protocols.UC.broadcastValidityGame`: concrete `Game` monitoring honest sender
  `.broadcast` inputs and honest party `.poll` outputs (when `sender ∉ C`) and returning `true`
  iff a delivered output contradicts the sender's first broadcast or occurs before any submission.
* `Cslib.Crypto.Protocols.UC.equivocatingBroadcast`: naive sender-forwarding `IdealFunctionality`
  allowing a corrupted sender to inject distinct messages to distinct honest receivers, together
  with the explicit `3`-query distinguisher environment `equivocationEnv`.

## Main results

* `Cslib.Crypto.Protocols.UC.fbc_agreement_succWithin`: `fbc` achieves `0` agreement-failure
  probability under `Game.SuccWithin` for every adversary, corruption set, and `Within` predicate.
* `Cslib.Crypto.Protocols.UC.fbc_validity_succWithin`: when `sender ∉ C`, `fbc` achieves `0`
  validity-failure probability under `Game.SuccWithin` for every adversary and `Within` predicate.
* `Cslib.Crypto.Protocols.UC.equivocatingBroadcast_polyBounded`,
  `Cslib.Crypto.Protocols.UC.equivocationEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_broadcastAgreementGame_equivocatingBroadcast`,
  `Cslib.Crypto.Protocols.UC.not_equivocatingBroadcast_agreement_succWithin`: `3`-query
  equivocation break against `equivocatingBroadcast` over arbitrary resource predicates `Within`
  admitting `equivocationEnv`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

/-! ### Concrete agreement and validity monitors -/

/-- State of the agreement monitor wrapping an execution machine `EM`. -/
structure BroadcastAgreeState (M S : Type) : Type where
  /-- First output delivered to any honest party on `.poll`. -/
  firstOut : Option (BroadcastOutput M) := none
  /-- Flag raised if two honest `.poll` deliveries disagree. -/
  disagreed : Bool := false
  /-- Underlying state of the execution machine. -/
  inner : S

/-- Execution monitor for broadcast agreement: records the first honest `.poll` delivery and flags
any subsequent disagreeing honest `.poll` delivery. -/
@[expose] def broadcastAgreementMonitor {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (C : Finset (Fin n))
    (EM : Machine OracleSpec.empty (execSpec n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR)) :
    Machine OracleSpec.empty (execSpec n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) where
  State := BroadcastAgreeState M EM.State
  init := (fun s => { inner := s }) <$> EM.init
  handle
    | .inl (i, .poll) => fun st => do
      let res ← (EM.handle (.inl (i, .poll))).run st.inner
      if _ : i ∉ C then
        match res.1 with
        | some out =>
          match st.firstOut with
          | none =>
            return (some out, { firstOut := some out, disagreed := st.disagreed, inner := res.2 })
          | some out₀ =>
            return (some out,
              { firstOut := some out₀, disagreed := st.disagreed || decide (out ≠ out₀),
                inner := res.2 })
        | none => return (none, { st with inner := res.2 })
      else return (res.1, { st with inner := res.2 })
    | .inl (i, .broadcast m) => fun st => do
      let res ← (EM.handle (.inl (i, .broadcast m))).run st.inner
      return (res.1, { st with inner := res.2 })
    | .inr aq => fun st => do
      let res ← (EM.handle (.inr aq)).run st.inner
      return (res.1, { st with inner := res.2 })

/-- Concrete agreement-failure game for any broadcast protocol `π`, adversary `A`, corruption set
`C`, auxiliary-input schedule `z`, environment `Z`, and security parameter `κ`. Returns `true` iff
two honest `.poll` outputs disagree during execution. -/
@[expose] noncomputable def broadcastAgreementGame {n : ℕ} {M NetQ NetR AdvQ AdvR : Type}
    [DecidableEq M]
    (π : Protocol n (BroadcastInput M) (BroadcastOutput M) NetQ NetR)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M) NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    (Z : Environment n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) : Game :=
  ProbComp.eval do
    let s ← (broadcastAgreementMonitor C (execMachine π A κ C)).init
    let out ← Machine.closeProgram
      ((broadcastAgreementMonitor C (execMachine π A κ C)).runFrom (Z κ (z κ)) s)
    return out.2.disagreed

/-- State of the honest-sender validity monitor wrapping an execution machine `EM`. -/
structure BroadcastValidState (M S : Type) : Type where
  /-- First message submitted by the honest sender before any contradictory delivery. -/
  submitted : Option M := none
  /-- Flag raised if an honest `.poll` delivers `none` or a message other than `submitted`. -/
  invalid : Bool := false
  /-- Underlying state of the execution machine. -/
  inner : S

/-- Execution monitor for honest-sender validity when `sender ∉ C`: records `sender`'s first
`.broadcast m` and flags any honest `.poll` delivery before submission or distinct from
`BroadcastOutput.delivered (some m)`. -/
@[expose] def broadcastValidityMonitor {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n) (C : Finset (Fin n))
    (EM : Machine OracleSpec.empty (execSpec n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR)) :
    Machine OracleSpec.empty (execSpec n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) where
  State := BroadcastValidState M EM.State
  init := (fun s => { inner := s }) <$> EM.init
  handle
    | .inl (i, .broadcast m) => fun st => do
      let res ← (EM.handle (.inl (i, .broadcast m))).run st.inner
      if _ : i = sender ∧ i ∉ C ∧ st.submitted.isNone then
        return (res.1, { submitted := some m, invalid := st.invalid, inner := res.2 })
      else return (res.1, { st with inner := res.2 })
    | .inl (i, .poll) => fun st => do
      let res ← (EM.handle (.inl (i, .poll))).run st.inner
      if _ : i ∉ C then
        match res.1 with
        | some out =>
          let bad := match st.submitted with
            | none => true
            | some m => decide (out ≠ BroadcastOutput.delivered (some m))
          return (some out, { st with invalid := st.invalid || bad, inner := res.2 })
        | none => return (none, { st with inner := res.2 })
      else return (res.1, { st with inner := res.2 })
    | .inr aq => fun st => do
      let res ← (EM.handle (.inr aq)).run st.inner
      return (res.1, { st with inner := res.2 })

/-- Concrete validity-failure game for any broadcast protocol `π`, adversary `A`, corruption set
`C`, auxiliary-input schedule `z`, environment `Z`, and security parameter `κ`. -/
@[expose] noncomputable def broadcastValidityGame {n : ℕ} {M NetQ NetR AdvQ AdvR : Type}
    [DecidableEq M]
    (sender : Fin n) (π : Protocol n (BroadcastInput M) (BroadcastOutput M) NetQ NetR)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M) NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    (Z : Environment n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) : Game :=
  ProbComp.eval do
    let s ← (broadcastValidityMonitor sender C (execMachine π A κ C)).init
    let out ← Machine.closeProgram
      ((broadcastValidityMonitor sender C (execMachine π A κ C)).runFrom (Z κ (z κ)) s)
    return out.2.invalid

/-! ### Zero-error `SuccWithin` security of `fbc` -/

private theorem succProbability_bind_eq_zero {α : Type} (μ : PMF α) (f : α → PMF Bool)
    (h : ∀ a ∈ μ.support, f a true = 0) :
    Game.succProbability (μ.bind f) = 0 := by
  have hzero : (μ.bind f) true = 0 := by
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro a
    by_cases ha : a ∈ μ.support
    · exact mul_eq_zero_of_right _ (h a ha)
    · rw [PMF.mem_support_iff, not_not] at ha
      exact mul_eq_zero_of_left ha _
  simp [Game.succProbability, hzero]

private theorem fbc_outcome_step {n : ℕ} {M : Type} (sender : Fin n) (κ : ℕ) (C : Finset (Fin n))
    (q₀ : (Fin n × BroadcastInput M) ⊕ BroadcastBackQ n M) (s : BroadcastState n M)
    {r : protocolSpec n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) q₀ × BroadcastState n M}
    (hr : r ∈ (Machine.closeEval
      ((((fbc n sender M).toProtocol κ C).handle q₀).run s)).support) :
    ∀ v, s.outcome = some v → r.2.outcome = some v := by
  intro v hv
  rcases q₀ with ⟨i, x⟩ | bq
  · rw [Machine.mem_support_closeEval_pure.mp hr]
    cases x with
    | broadcast m =>
      dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onInput]
      split_ifs <;> exact hv
    | poll =>
      dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onInput]
      split_ifs <;> exact hv
  · rw [Machine.mem_support_closeEval_pure.mp hr]
    cases bq with
    | poll => exact hv
    | finalize =>
      dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onBackdoor]
      cases hsub : s.submitted with
      | none => exact hv
      | some m =>
        split_ifs with hif
        · rw [Option.isNone_iff_eq_none.mp hif.2] at hv; cases hv
        · exact hv
    | corruptBroadcast m =>
      dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onBackdoor]
      split_ifs with hif
      · rw [Option.isNone_iff_eq_none.mp hif.2] at hv; cases hv
      · exact hv
    | deliver i =>
      dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onBackdoor]
      split_ifs <;> exact hv

private theorem fbc_execMachine_outcome_step {n : ℕ} {M AdvQ AdvR : Type} (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × BroadcastInput M) ⊕ AdvQ)
    (s : (execMachine (fbc n sender M).toProtocol A κ C).State)
    {y : execSpec n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR q ×
      (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hy : y ∈ (Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol A κ C).handle q).run s)).support) :
    ∀ v, s.2.outcome = some v → y.2.2.outcome = some v := by
  rcases q with ⟨i, x⟩ | aq
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      cases hy; exact fun _ h => h
    · rw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map,
        PMF.mem_support_map_iff] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      exact fbc_outcome_step sender κ C (.inl (i, x)) s.2 hr
  · rw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨⟨r, sA'⟩, sF'⟩, hx, hEq⟩ := hy
    have hrel := corruptRouter_invariant_of_mem_support_runFrom C
      ((fbc n sender M).toProtocol κ C)
      (fun a b => ∀ v, a.outcome = some v → b.outcome = some v)
      (fun _ _ h => h) (fun hab hbc v hv => hbc v (hab v hv))
      (fun q₀ s' r' hr' => fbc_outcome_step sender κ C q₀ s' hr')
      (liftNet (((A κ C).handle aq).run s.1)) s.2 hx
    cases hEq
    exact hrel

private abbrev AgreeMonInv {n : ℕ} {M AdvQ AdvR : Type} (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (st : BroadcastAgreeState M (execMachine (fbc n sender M).toProtocol A κ C).State) : Prop :=
  st.disagreed = false ∧
    ∀ out, st.firstOut = some out → ∃ v, st.inner.2.outcome = some v ∧ out = .delivered v

private theorem fbc_agree_step_poll {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M] (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (st : BroadcastAgreeState M (execMachine (fbc n sender M).toProtocol A κ C).State)
    {y : Option (BroadcastOutput M) ×
      BroadcastAgreeState M (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hpre : AgreeMonInv sender A κ C st)
    (hy : y ∈ (Machine.closeEval (((broadcastAgreementMonitor C
      (execMachine (fbc n sender M).toProtocol A κ C)).handle (.inl (i, .poll))).run st)).support) :
    AgreeMonInv sender A κ C y.2 := by
  dsimp only [broadcastAgreementMonitor, StateT.run] at hy
  erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨res, hres, hy⟩ := hy
  have hstep := fbc_execMachine_outcome_step sender A κ C (.inl (i, .poll)) st.inner hres
  by_cases hi : i ∉ C
  · simp only [hi] at hy
    cases h1 : res.1 with
    | none =>
      rw [h1] at hy
      rw [Machine.mem_support_closeEval_pure.mp hy]
      exact ⟨hpre.1, fun out hout => let ⟨v, hv, ho⟩ := hpre.2 out hout; ⟨v, hstep v hv, ho⟩⟩
    | some out =>
      rw [h1] at hy; dsimp only at hy
      change res ∈ (Machine.closeEval
        (((execMachine (fbc n sender M).toProtocol A κ C).handle (.inl (i, .poll))).run
          st.inner)).support at hres
      rw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map,
        PMF.mem_support_map_iff] at hres
      obtain ⟨r, hr, hEq⟩ := hres
      rw [Machine.mem_support_closeEval_pure.mp hr] at hEq
      cases hEq
      dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onInput] at h1 hy
      by_cases hdel : i ∈ st.inner.2.delivered
      · simp only [hdel, ↓reduceIte] at h1 hy
        cases hout' : st.inner.2.outcome with
        | none => simp only [hout', Option.map_none] at h1; cases h1
        | some v =>
          simp only [hout', Option.map_some] at h1 hy
          have hout_eq : BroadcastOutput.delivered v = out := Option.some.inj h1
          subst hout_eq
          cases hfirst : st.firstOut with
          | none =>
            rw [hfirst] at hy; dsimp only at hy
            rw [Machine.mem_support_closeEval_pure.mp hy]
            exact ⟨hpre.1, fun out' ho => ⟨v, hout', (Option.some.inj ho).symm⟩⟩
          | some out₀ =>
            rw [hfirst] at hy
            rw [Machine.mem_support_closeEval_pure.mp hy]
            obtain ⟨v₀, hv₀, rfl⟩ := hpre.2 out₀ hfirst
            have heq : v = v₀ := Option.some.inj (hout'.symm.trans hv₀)
            subst heq
            exact ⟨by simp [hpre.1], fun out' ho => ⟨v, hout', (Option.some.inj ho).symm⟩⟩
      · simp only [hdel, ↓reduceIte] at h1; cases h1
  · simp only [hi] at hy
    rw [Machine.mem_support_closeEval_pure.mp hy]
    exact ⟨hpre.1, fun out hout => let ⟨v, hv, ho⟩ := hpre.2 out hout; ⟨v, hstep v hv, ho⟩⟩

private theorem fbc_agree_step {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M] (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × BroadcastInput M) ⊕ AdvQ)
    (st : BroadcastAgreeState M (execMachine (fbc n sender M).toProtocol A κ C).State)
    {y : execSpec n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR q ×
      BroadcastAgreeState M (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hpre : AgreeMonInv sender A κ C st)
    (hy : y ∈ (Machine.closeEval (((broadcastAgreementMonitor C
      (execMachine (fbc n sender M).toProtocol A κ C)).handle q).run st)).support) :
    AgreeMonInv sender A κ C y.2 := by
  cases q with
  | inl ix =>
    rcases ix with ⟨i, x⟩
    cases x with
    | broadcast m =>
      dsimp only [broadcastAgreementMonitor, StateT.run] at hy
      erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
      obtain ⟨res, hres, hy⟩ := hy
      have hstep := fbc_execMachine_outcome_step sender A κ C (.inl (i, .broadcast m)) st.inner hres
      rw [Machine.mem_support_closeEval_pure.mp hy]
      exact ⟨hpre.1, fun out hout => let ⟨v, hv, ho⟩ := hpre.2 out hout; ⟨v, hstep v hv, ho⟩⟩
    | poll => exact fbc_agree_step_poll sender A κ C i st hpre hy
  | inr aq =>
    dsimp only [broadcastAgreementMonitor, StateT.run] at hy
    erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨res, hres, hy⟩ := hy
    have hstep := fbc_execMachine_outcome_step sender A κ C (.inr aq) st.inner hres
    rw [Machine.mem_support_closeEval_pure.mp hy]
    exact ⟨hpre.1, fun out hout => let ⟨v, hv, ho⟩ := hpre.2 out hout; ⟨v, hstep v hv, ho⟩⟩

private theorem broadcastAgreementMonitor_runFrom_fbc_disagreed {n : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M] (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (prog : ProbOracleComp (execSpec n (BroadcastInput M)
      (BroadcastOutput M) AdvQ AdvR) Bool)
    (s : (execMachine (fbc n sender M).toProtocol A κ C).State)
    {x : Bool × BroadcastAgreeState M (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hx : x ∈ (Machine.closeEval ((broadcastAgreementMonitor C
      (execMachine (fbc n sender M).toProtocol A κ C)).runFrom prog { inner := s })).support) :
    x.2.disagreed = false := by
  let mon := broadcastAgreementMonitor C (execMachine (fbc n sender M).toProtocol A κ C)
  let R : mon.State → mon.State → Prop := fun a b =>
    AgreeMonInv sender A κ C a → AgreeMonInv sender A κ C b
  have hinv := Machine.mem_support_closeEval_runFrom_invariant mon (fun _ => True) R
    (fun _ h => h) (fun hab hbc h => hbc (hab h)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    { inner := s } hx (fun q s' {y} _ hy hpre => fbc_agree_step sender A κ C q s' hpre hy)
  exact (hinv ⟨rfl, fun _ h => by cases h⟩).1

/-- **Concrete `0`-error agreement security of `fbc`:** for every adversary `A`, static
corruption set `C`, auxiliary-input schedule `z`, and resource predicate `Within`, `fbc` fails
`broadcastAgreementGame` with probability `0`. -/
theorem fbc_agreement_succWithin {n : ℕ} {sender : Fin n} {M AdvQ AdvR : Type}
    [DecidableEq M]
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      Environment n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin (fun Z κ => broadcastAgreementGame (fbc n sender M).toProtocol A C z Z κ)
      Within (fun _ _ => 0) := by
  intro κ r Z _
  dsimp only [broadcastAgreementGame, broadcastAgreementMonitor]
  rw [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine le_of_eq (succProbability_bind_eq_zero _ _ fun s _ => ?_)
  erw [PMF.bind_apply, tsum_eq_zero_iff]
  intro x
  by_cases hx : x ∈ (Machine.closeEval ((broadcastAgreementMonitor C
      (execMachine (fbc n sender M).toProtocol A κ C)).runFrom (Z κ (z κ))
      { inner := s })).support
  · have hdis := broadcastAgreementMonitor_runFrom_fbc_disagreed sender A κ C (Z κ (z κ)) s hx
    simp [hdis]
  · erw [PMF.mem_support_iff, not_not] at hx
    exact mul_eq_zero_of_left hx _

/-! ### Zero-error `SuccWithin` validity security of `fbc` -/

private theorem fbc_valid_init_inv {n : ℕ} {M AdvQ AdvR : Type} {sender : Fin n}
    {A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR}
    {κ : ℕ} {C : Finset (Fin n)} (hs : sender ∉ C)
    {s : (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hs_mem : s ∈ (execMachine (fbc n sender M).toProtocol A κ C).init.eval.support) :
    s.2.senderCorrupt = false ∧ s.2.submitted = none ∧ s.2.outcome = none := by
  dsimp only [execMachine, Machine.comp, corruptRouter] at hs_mem
  dsimp only [IdealFunctionality.toProtocol, fbc] at hs_mem
  erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs_mem
  obtain ⟨sP, hsP, hsA⟩ := hs_mem
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsP
  subst hsP
  erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsA
  obtain ⟨sA, _, hsEq⟩ := hsA
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsEq
  subst hsEq
  exact ⟨decide_eq_false hs, rfl, rfl⟩

private theorem fbc_valid_backdoor_step {n : ℕ} {M : Type} {sender : Fin n}
    (κ : ℕ) (C : Finset (Fin n)) (hs : sender ∉ C)
    (q₀ : RoutedNetQ n (BroadcastInput M) (BroadcastBackQ n M))
    (s : BroadcastState n M)
    (hinv : s.senderCorrupt = false ∧
      (∀ v, s.outcome = some v → ∃ m, s.submitted = some m ∧ v = some m))
    {r : protocolSpec n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (BroadcastBackQ n M))
      (RoutedNetR (BroadcastOutput M) (BroadcastBackR n M)) (.inr q₀) × BroadcastState n M}
    (hr : r ∈ (Machine.closeEval
      (((corruptRouter C ((fbc n sender M).toProtocol κ C)).handle (.inr q₀)).run s)).support) :
    r.2.senderCorrupt = false ∧ r.2.submitted = s.submitted ∧
      (∀ v, r.2.outcome = some v → ∃ m, r.2.submitted = some m ∧ v = some m) := by
  rcases q₀ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have hne : i ≠ sender := fun heq => hs (heq ▸ hi)
      erw [closeEval_corruptRouter_inr_inl_mem _ _ hi, PMF.mem_support_map_iff] at hr
      obtain ⟨r', hr', hEq⟩ := hr
      rw [Machine.mem_support_closeEval_pure.mp hr'] at hEq
      cases hEq
      cases x with
      | broadcast m =>
        dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onInput]
        have hf : ¬ (i = sender ∧ s.submitted.isNone = true ∧ s.outcome.isNone = true) :=
          fun h => hne h.1
        simp only [hf, ↓reduceIte]
        exact ⟨hinv.1, trivial, hinv.2⟩
      | poll =>
        dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onInput]
        by_cases hdel : i ∈ s.delivered
        · simp only [hdel, ↓reduceIte]; exact ⟨hinv.1, trivial, hinv.2⟩
        · simp only [hdel, ↓reduceIte]; exact ⟨hinv.1, trivial, hinv.2⟩
    · erw [closeEval_corruptRouter_inr_inl_notMem _ _ hi, PMF.mem_support_pure_iff] at hr
      cases hr
      exact ⟨hinv.1, rfl, hinv.2⟩
  · erw [closeEval_corruptRouter_inr_inr, PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', hEq⟩ := hr
    rw [Machine.mem_support_closeEval_pure.mp hr'] at hEq
    cases hEq
    cases bq with
    | poll => exact ⟨hinv.1, rfl, hinv.2⟩
    | finalize =>
      dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onBackdoor]
      have hinv2 := hinv.2
      cases hsub : s.submitted with
      | none =>
        dsimp only
        exact ⟨hinv.1, hsub, fun v hv => by
          obtain ⟨m, hm, rfl⟩ := hinv2 v hv; exact ⟨m, hsub ▸ hm, rfl⟩⟩
      | some m =>
        dsimp only
        by_cases hif : (!s.senderCorrupt) = true ∧ s.outcome.isNone = true
        · simp only [hif, and_self, ↓reduceIte]
          exact ⟨hinv.1, trivial, fun v hv => ⟨m, rfl, (Option.some.inj hv).symm⟩⟩
        · simp only [hif, ↓reduceIte]
          exact ⟨hinv.1, hsub, fun v hv => by
            obtain ⟨m', hm', rfl⟩ := hinv2 v hv; exact ⟨m', hsub ▸ hm', rfl⟩⟩
    | corruptBroadcast m =>
      dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onBackdoor]
      have hf : ¬ (s.senderCorrupt = true ∧ s.outcome.isNone = true) :=
        fun h => Bool.false_ne_true (hinv.1.symm.trans h.1)
      simp only [hf, ↓reduceIte]
      exact ⟨hinv.1, trivial, hinv.2⟩
    | deliver i =>
      dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onBackdoor]
      split_ifs <;> exact ⟨hinv.1, rfl, hinv.2⟩

private theorem queriesSatisfy_liftNet {n : ℕ} {In Out NetQ NetR α : Type}
    (prog : ProbOracleComp (netSpec NetQ NetR) α) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun q => ∃ rq, q = Sum.inr rq))
      (liftNet (n := n) (In := In) (Out := Out) prog) := by
  induction prog using OracleComp.induction with
  | pure a =>
    dsimp only [liftNet]
    rw [Machine.liftRightProgram_pure]
    exact OracleComp.IsCostBounded.pure a _
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    dsimp only [liftNet]
    rw [Machine.liftRightProgram_bind]
    refine OracleComp.QueriesSatisfy.bind ?_ (fun a => ih a)
    rcases q with k | rq
    · dsimp only [Machine.liftRightProgram]
      rw [OracleComp.interpret_query]
      exact OracleComp.QueriesSatisfy.query (q := Sum.inl k) trivial
    · dsimp only [Machine.liftRightProgram]
      rw [OracleComp.interpret_query]
      exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr rq)) ⟨rq, rfl⟩

private theorem fbc_valid_liftNet_inv {n : ℕ} {M α : Type} {sender : Fin n}
    (κ : ℕ) (C : Finset (Fin n)) (hs : sender ∉ C)
    (prog : ProbOracleComp (netSpec (RoutedNetQ n (BroadcastInput M) (BroadcastBackQ n M))
      (RoutedNetR (BroadcastOutput M) (BroadcastBackR n M))) α)
    (s : BroadcastState n M) {x : α × BroadcastState n M}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom (liftNet prog) s)).support)
    (hinv : s.senderCorrupt = false ∧
      (∀ v, s.outcome = some v → ∃ m, s.submitted = some m ∧ v = some m)) :
    x.2.senderCorrupt = false ∧ x.2.submitted = s.submitted ∧
      (∀ v, x.2.outcome = some v → ∃ m, x.2.submitted = some m ∧ v = some m) := by
  let P := corruptRouter C ((fbc n sender M).toProtocol κ C)
  let R : P.State → P.State → Prop := fun a b =>
    (a.senderCorrupt = false ∧
      (∀ v, a.outcome = some v → ∃ m, a.submitted = some m ∧ v = some m)) →
    b.senderCorrupt = false ∧ b.submitted = a.submitted ∧
      (∀ v, b.outcome = some v → ∃ m, b.submitted = some m ∧ v = some m)
  refine Machine.mem_support_closeEval_runFrom_invariant P (fun q => ∃ rq, q = Sum.inr rq) R
    (fun a ha => ⟨ha.1, rfl, ha.2⟩) (fun hab hbc ha => ?_) (liftNet prog)
    (queriesSatisfy_liftNet prog) s hx (fun q s' {y} hq hy hpre => ?_) hinv
  · obtain ⟨hb1, hb2, hb3⟩ := hab ha
    obtain ⟨hc1, hc2, hc3⟩ := hbc ⟨hb1, hb3⟩
    exact ⟨hc1, hc2.trans hb2, hc3⟩
  · obtain ⟨rq, rfl⟩ := hq
    exact fbc_valid_backdoor_step κ C hs rq s' hpre hy

private abbrev ValidMonInv {n : ℕ} {M AdvQ AdvR : Type}
    (sender : Fin n) (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (st : BroadcastValidState M (execMachine (fbc n sender M).toProtocol A κ C).State) : Prop :=
  st.invalid = false ∧ st.inner.2.senderCorrupt = false ∧ st.inner.2.submitted = st.submitted ∧
    ∀ v, st.inner.2.outcome = some v → ∃ m, st.inner.2.submitted = some m ∧ v = some m

private theorem fbc_valid_step_inl_broadcast {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    {sender : Fin n} (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (m : M)
    (st : BroadcastValidState M (execMachine (fbc n sender M).toProtocol A κ C).State)
    {y : Option (BroadcastOutput M) ×
      BroadcastValidState M (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hpre : ValidMonInv sender A κ C st)
    (hy : y ∈ (Machine.closeEval (((broadcastValidityMonitor sender C
      (execMachine (fbc n sender M).toProtocol A κ C)).handle
        (.inl (i, .broadcast m))).run st)).support) :
    ValidMonInv sender A κ C y.2 := by
  dsimp only [broadcastValidityMonitor, StateT.run] at hy
  erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨res, hres, hy⟩ := hy
  by_cases hi : i ∈ C
  · change res ∈ (Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol A κ C).handle (.inl (i, .broadcast m))).run
        st.inner)).support at hres
    erw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure,
      Machine.mem_support_closeEval_pure] at hres
    subst hres
    simp only [hi, not_true_eq_false, and_false, false_and, ↓reduceDIte] at hy
    rw [Machine.mem_support_closeEval_pure.mp hy]; exact hpre
  · change res ∈ (Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol A κ C).handle (.inl (i, .broadcast m))).run
        st.inner)).support at hres
    erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map,
      PMF.mem_support_map_iff] at hres
    obtain ⟨r, hr, hEq⟩ := hres
    rw [Machine.mem_support_closeEval_pure.mp hr] at hEq
    cases hEq
    dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onInput] at hy ⊢
    by_cases his : i = sender ∧ st.submitted.isNone
    · have hout : st.inner.2.outcome = none := by
        cases ho : st.inner.2.outcome with
        | none => rfl
        | some v =>
          obtain ⟨m', hm', _⟩ := hpre.2.2.2 v ho
          rw [hpre.2.2.1, Option.isNone_iff_eq_none.mp his.2] at hm'; cases hm'
      have hcond : i = sender ∧ st.inner.2.submitted.isNone ∧ st.inner.2.outcome.isNone :=
        ⟨his.1, hpre.2.2.1.symm ▸ his.2, hout ▸ rfl⟩
      have hsc : sender ∉ C := his.1 ▸ hi
      simp only [hsc, not_false_eq_true, his.1, his.2, and_self, ↓reduceDIte] at hy
      rw [Machine.mem_support_closeEval_pure.mp hy]
      simp only [hcond]
      exact ⟨hpre.1, hpre.2.1, rfl, fun v hv => by rw [hout] at hv; cases hv⟩
    · have hnot : ¬ (i = sender ∧ st.inner.2.submitted.isNone ∧ st.inner.2.outcome.isNone) :=
        fun h => his ⟨h.1, hpre.2.2.1 ▸ h.2.1⟩
      have hnot2 : ¬ (i = sender ∧ i ∉ C ∧ st.submitted.isNone) :=
        fun h => his ⟨h.1, h.2.2⟩
      simp only [hnot2, ↓reduceDIte] at hy
      rw [Machine.mem_support_closeEval_pure.mp hy]
      simp only [hnot, ↓reduceIte]
      exact hpre

private theorem fbc_valid_step_inl_poll {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    {sender : Fin n} (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (st : BroadcastValidState M (execMachine (fbc n sender M).toProtocol A κ C).State)
    {y : Option (BroadcastOutput M) ×
      BroadcastValidState M (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hpre : ValidMonInv sender A κ C st)
    (hy : y ∈ (Machine.closeEval (((broadcastValidityMonitor sender C
      (execMachine (fbc n sender M).toProtocol A κ C)).handle
        (.inl (i, .poll))).run st)).support) :
    ValidMonInv sender A κ C y.2 := by
  dsimp only [broadcastValidityMonitor, StateT.run] at hy
  erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨res, hres, hy⟩ := hy
  by_cases hi : i ∈ C
  · change res ∈ (Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol A κ C).handle (.inl (i, .poll))).run
        st.inner)).support at hres
    erw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure,
      Machine.mem_support_closeEval_pure] at hres
    subst hres
    simp only [hi, not_true_eq_false, ↓reduceDIte] at hy
    rw [Machine.mem_support_closeEval_pure.mp hy]; exact hpre
  · change res ∈ (Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol A κ C).handle (.inl (i, .poll))).run
        st.inner)).support at hres
    erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map,
      PMF.mem_support_map_iff] at hres
    obtain ⟨r, hr, hEq⟩ := hres
    rw [Machine.mem_support_closeEval_pure.mp hr] at hEq
    cases hEq
    simp only [hi, not_false_eq_true, ↓reduceDIte] at hy
    dsimp only [IdealFunctionality.toProtocol, StateT.run, BroadcastState.onInput] at hy
    split_ifs at hy with hdel
    · cases hout : st.inner.2.outcome with
      | none =>
        rw [hout] at hy
        rw [Machine.mem_support_closeEval_pure.mp hy]; exact hpre
      | some v =>
        rw [hout] at hy
        obtain ⟨m, hm, rfl⟩ := hpre.2.2.2 v hout
        have hsub : st.submitted = some m := hpre.2.2.1 ▸ hm
        rw [hsub] at hy
        rw [Machine.mem_support_closeEval_pure.mp hy]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.or_false]
        cases st
        dsimp only [ValidMonInv] at hpre ⊢
        exact ⟨hpre.1, hpre.2.1, hm, hpre.2.2.2⟩
    · rw [Machine.mem_support_closeEval_pure.mp hy]; exact hpre

private theorem fbc_valid_step {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M] {sender : Fin n}
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (hs : sender ∉ C)
    (q : (Fin n × BroadcastInput M) ⊕ AdvQ)
    (st : BroadcastValidState M (execMachine (fbc n sender M).toProtocol A κ C).State)
    {y : execSpec n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR q ×
      BroadcastValidState M (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hpre : ValidMonInv sender A κ C st)
    (hy : y ∈ (Machine.closeEval (((broadcastValidityMonitor sender C
      (execMachine (fbc n sender M).toProtocol A κ C)).handle q).run st)).support) :
    ValidMonInv sender A κ C y.2 := by
  cases q with
  | inl ix =>
    rcases ix with ⟨i, x⟩
    cases x with
    | broadcast m => exact fbc_valid_step_inl_broadcast A κ C i m st hpre hy
    | poll => exact fbc_valid_step_inl_poll A κ C i st hpre hy
  | inr aq =>
    dsimp only [broadcastValidityMonitor, StateT.run] at hy
    erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨res, hres, hy⟩ := hy
    change res ∈ (Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol A κ C).handle (.inr aq)).run
        st.inner)).support at hres
    erw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hres
    obtain ⟨⟨⟨r, sA'⟩, sF'⟩, hx, hEq'⟩ := hres
    rw [Machine.mem_support_closeEval_pure.mp hy]
    cases hEq'
    obtain ⟨hc, hsub, hout⟩ := fbc_valid_liftNet_inv κ C hs _ st.inner.2 hx ⟨hpre.2.1, hpre.2.2.2⟩
    exact ⟨hpre.1, hc, hsub.trans hpre.2.2.1, hout⟩

private theorem broadcastValidityMonitor_runFrom_fbc_invalid {n : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M] (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (hs : sender ∉ C)
    (prog : ProbOracleComp (execSpec n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) Bool)
    {s : (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hs_mem : s ∈ (execMachine (fbc n sender M).toProtocol A κ C).init.eval.support)
    {x : Bool × BroadcastValidState M (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hx : x ∈ (Machine.closeEval ((broadcastValidityMonitor sender C
      (execMachine (fbc n sender M).toProtocol A κ C)).runFrom prog { inner := s })).support) :
    x.2.invalid = false := by
  let mon := broadcastValidityMonitor sender C (execMachine (fbc n sender M).toProtocol A κ C)
  let R : mon.State → mon.State → Prop := fun a b => ValidMonInv sender A κ C a →
    ValidMonInv sender A κ C b
  have hinv := Machine.mem_support_closeEval_runFrom_invariant mon (fun _ => True) R
    (fun _ h => h) (fun hab hbc h => hbc (hab h)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    { inner := s } hx (fun q s' {y} _ hy hpre => fbc_valid_step A κ C hs q s' hpre hy)
  obtain ⟨hcor, hsub, hout⟩ := fbc_valid_init_inv hs hs_mem
  have hinit : ValidMonInv sender A κ C { inner := s } :=
    ⟨rfl, hcor, hsub, fun _ hv => by rw [hout] at hv; cases hv⟩
  exact (hinv hinit).1

/-- **Concrete `0`-error honest-sender validity security of `fbc`:** when `sender ∉ C`, for every
adversary `A`, auxiliary-input schedule `z`, and resource predicate `Within`, `fbc` fails
`broadcastValidityGame` with probability `0`. -/
theorem fbc_validity_succWithin {n : ℕ} {sender : Fin n} {M AdvQ AdvR : Type} [DecidableEq M]
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (hs : sender ∉ C) (z : ℕ → List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      Environment n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (fun Z κ => broadcastValidityGame sender (fbc n sender M).toProtocol A C z Z κ)
      Within (fun _ _ => 0) := by
  intro κ r Z _
  dsimp only [broadcastValidityGame, broadcastValidityMonitor]
  rw [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine le_of_eq (succProbability_bind_eq_zero _ _ fun s hs_mem => ?_)
  erw [PMF.bind_apply, tsum_eq_zero_iff]
  intro x
  by_cases hx : x ∈ (Machine.closeEval ((broadcastValidityMonitor sender C
      (execMachine (fbc n sender M).toProtocol A κ C)).runFrom (Z κ (z κ))
      { inner := s })).support
  · have hinv := broadcastValidityMonitor_runFrom_fbc_invalid sender A κ C hs (Z κ (z κ))
      hs_mem hx
    simp [hinv]
  · erw [PMF.mem_support_iff, not_not] at hx
    exact mul_eq_zero_of_left hx _

/-! ### Naive equivocating broadcast protocol and `3`-query attack -/

/-- Backdoor query of a naive point-to-point sender-forwarding broadcast protocol allowing a
corrupted sender to assign distinct payloads to different receivers. -/
inductive EquivocateBackQ (n : ℕ) (M : Type) : Type
  | equivocate (i₁ i₂ : Fin n) (m₁ m₂ : Option M)
  deriving DecidableEq, Repr

/-- Private state of `equivocatingBroadcast`. -/
structure EquivocateState (n : ℕ) (M : Type) : Type where
  /-- Whether `sender` is statically corrupted. -/
  senderCorrupt : Bool
  /-- Per-party delivered message slots. -/
  inbox : Fin n → Option (Option M) := fun _ => none

/-- Pure party-port step of `equivocatingBroadcast`. -/
@[expose] def EquivocateState.onInput {n : ℕ} {M : Type} (i : Fin n) (x : BroadcastInput M)
    (s : EquivocateState n M) : Option (BroadcastOutput M) × EquivocateState n M :=
  match x with
  | .broadcast _ => (none, s)
  | .poll => ((s.inbox i).map BroadcastOutput.delivered, s)

/-- Pure backdoor step of `equivocatingBroadcast`. -/
@[expose] def EquivocateState.onBackdoor {n : ℕ} {M : Type} (q : EquivocateBackQ n M)
    (s : EquivocateState n M) : Unit × EquivocateState n M :=
  match q with
  | .equivocate i₁ i₂ m₁ m₂ =>
    if s.senderCorrupt then
      let inbox' := Function.update (Function.update s.inbox i₁ (some m₁)) i₂ (some m₂)
      ((), { s with inbox := inbox' })
    else ((), s)

/-- Naive sender-forwarding broadcast functionality: a corrupted sender can deliver distinct
messages `m₁ ≠ m₂` to distinct receivers `i₁ ≠ i₂` without echo/agreement. -/
@[expose] def equivocatingBroadcast (n : ℕ) (sender : Fin n) (M : Type) :
    IdealFunctionality n (BroadcastInput M) (BroadcastOutput M) (EquivocateBackQ n M) Unit where
  State := EquivocateState n M
  init _ C := pure { senderCorrupt := decide (sender ∈ C) }
  onInput i x s := pure (s.onInput i x)
  onBackdoor q s := pure (s.onBackdoor q)

/-- `equivocatingBroadcast` has polynomial call budget `0`. -/
theorem equivocatingBroadcast_polyBounded (n : ℕ) (sender : Fin n) (M : Type) :
    (equivocatingBroadcast n sender M).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Explicit `3`-query UC environment attacking `equivocatingBroadcast`: instructs the corrupted
sender to deliver `some m₁` to `i₁` and `some m₂` to `i₂`, then polls both honest receivers. -/
@[expose] def equivocationEnv {n : ℕ} {M : Type} (i₁ i₂ : Fin n) (m₁ m₂ : M) :
    Environment n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M))
      (RoutedNetR (BroadcastOutput M) Unit) := fun _ _ => do
  let _ : RoutedNetR (BroadcastOutput M) Unit ←
    queryAdv (In := BroadcastInput M) (Out := BroadcastOutput M)
      (.inr (.equivocate i₁ i₂ (some m₁) (some m₂)))
  let _ ← queryParty i₁ .poll
  let _ ← queryParty i₂ .poll
  return true

/-- `equivocationEnv` makes at most `3` oracle calls per execution. -/
theorem equivocationEnv_isQueryBounded {n : ℕ} {M : Type} (i₁ i₂ : Fin n) (m₁ m₂ : M) (κ : ℕ)
    (z : List Bool) :
    (equivocationEnv i₁ i₂ m₁ m₂ κ z).IsQueryBounded 3 := by
  dsimp only [equivocationEnv, queryAdv, queryParty]
  have h : (ProbOracleComp.query (spec := execSpec n (BroadcastInput M) (BroadcastOutput M)
        (RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M))
        (RoutedNetR (BroadcastOutput M) Unit))
        (.inr (.inr (.equivocate i₁ i₂ (some m₁) (some m₂)))) >>= fun _ =>
      ProbOracleComp.query (.inl (i₁, .poll)) >>= fun _ =>
      ProbOracleComp.query (.inl (i₂, .poll)) >>= fun _ =>
      pure true).IsQueryBounded (1 + (1 + (1 + 0))) :=
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
  exact h.mono (by decide)

private theorem closeEval_equivocate_dummy_backdoor {n : ℕ} {sender : Fin n} {M : Type}
    (κ : ℕ) (C : Finset (Fin n)) (q : EquivocateBackQ n M) (s : EquivocateState n M) :
    Machine.closeEval (((execMachine (equivocatingBroadcast n sender M).toProtocol
      (dummyAdversary n _ _) κ C).handle (.inr (.inr q))).run
        ((PUnit.unit : (liftAdversary (n := n) (In := BroadcastInput M) (Out := BroadcastOutput M)
          (dummyAdversary n (RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M))
            (RoutedNetR (BroadcastOutput M) Unit) κ C)).State), s)) =
      PMF.pure (Sum.inr (), (PUnit.unit, (s.onBackdoor q).2)) := by
  have h := Machine.closeEval_comp_handle (liftAdversary (dummyAdversary n _ _ κ C))
    (corruptRouter C ((equivocatingBroadcast n sender M).toProtocol κ C)) (.inr (.inr q))
    PUnit.unit s
  change Machine.closeEval (((execMachine (equivocatingBroadcast n sender M).toProtocol
    (dummyAdversary n _ _) κ C).handle (.inr (.inr q))).run (PUnit.unit, s)) = _ at h
  rw [h]
  have h1 : (Machine.closeEval ((corruptRouter C
      ((equivocatingBroadcast n sender M).toProtocol κ C)).runFrom
        (liftNet (queryNet (NetQ := RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M))
          (NetR := RoutedNetR (BroadcastOutput M) Unit)
          (Sum.inr q : RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M)))) s)) =
      PMF.pure (Sum.inr (), (s.onBackdoor q).2) := by
    erw [closeEval_ideal_queryNet_inr]
    dsimp only [equivocatingBroadcast, StateT.run]
    rw [ProbComp.eval_pure, PMF.pure_map]
    rfl
  have h2 : (((liftAdversary (n := n) (In := BroadcastInput M) (Out := BroadcastOutput M)
      (dummyAdversary n (RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M))
        (RoutedNetR (BroadcastOutput M) Unit) κ C)).handle
      (Sum.inr (Sum.inr q : RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M)))).run
      PUnit.unit) =
      (fun r => (r, PUnit.unit)) <$>
        liftNet (queryNet (NetQ := RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M))
          (NetR := RoutedNetR (BroadcastOutput M) Unit)
          (Sum.inr q : RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M))) := rfl
  erw [h2, Machine.runFrom_map, Machine.closeEval_map, h1, PMF.pure_map, PMF.pure_map]
  rfl

private theorem equivocate_monitor_poll_step {n : ℕ} (sender : Fin n) {M : Type} [DecidableEq M]
    {C : Finset (Fin n)} (i₁ i₂ i : Fin n) (hi : i ∉ C)
    (m₁ m₂ : M) (κ : ℕ) (firstOut : Option (BroadcastOutput M)) (disagreed : Bool)
    (u : (liftAdversary (n := n) (In := BroadcastInput M) (Out := BroadcastOutput M)
      (dummyAdversary n (RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M))
        (RoutedNetR (BroadcastOutput M) Unit) κ C)).State) :
    let s1 := (({ senderCorrupt := decide (sender ∈ C) } : EquivocateState n M).onBackdoor
      (.equivocate i₁ i₂ (some m₁) (some m₂))).2
    let EM := execMachine (equivocatingBroadcast n sender M).toProtocol (dummyAdversary n _ _) κ C
    let mon := broadcastAgreementMonitor C EM
    Machine.closeEval ((mon.handle (.inl (i, .poll))).run
      { firstOut := firstOut, disagreed := disagreed, inner := (u, s1) }) =
      PMF.pure ((s1.onInput i .poll).1,
        match (s1.onInput i .poll).1 with
        | some out =>
          match firstOut with
          | none => { firstOut := some out, disagreed := disagreed, inner := (u, s1) }
          | some out₀ =>
            { firstOut := some out₀, disagreed := disagreed || decide (out ≠ out₀),
              inner := (u, s1) }
        | none => { firstOut := firstOut, disagreed := disagreed, inner := (u, s1) }) := by
  intro s1 EM mon
  have hexec := execMachine_handle_inl_of_notMem (equivocatingBroadcast n sender M).toProtocol
    (dummyAdversary n _ _) κ C hi .poll (u, s1)
  dsimp only [StateT.run] at hexec
  dsimp only [mon, broadcastAgreementMonitor, StateT.run]
  erw [Machine.closeEval_bind, hexec, Machine.closeEval_map]
  dsimp only [equivocatingBroadcast, IdealFunctionality.toProtocol, StateT.run]
  erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
  have hsnd : (s1.onInput i .poll).2 = s1 := rfl
  simp only [hi, not_false_eq_true, ↓reduceDIte]
  cases hres : (s1.onInput i .poll).1 with
  | none => simp [hsnd, Machine.closeEval_pure]
  | some out => cases firstOut <;> simp [hsnd, Machine.closeEval_pure]

/-- Under corrupted `sender ∈ C` and distinct honest receivers `i₁ ≠ i₂`, `equivocationEnv` with
`m₁ ≠ m₂` forces disagreement in `broadcastAgreementGame` with probability `1`. -/
theorem succProbability_broadcastAgreementGame_equivocatingBroadcast {n : ℕ} {sender : Fin n}
    {M : Type} [DecidableEq M] {C : Finset (Fin n)} (hs : sender ∈ C) {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∉ C) (hi₂ : i₂ ∉ C) (hne : i₁ ≠ i₂) {m₁ m₂ : M} (hm : m₁ ≠ m₂)
    (z : ℕ → List Bool) (κ : ℕ) :
    Game.succProbability (broadcastAgreementGame (equivocatingBroadcast n sender M).toProtocol
      (dummyAdversary n _ _) C z (equivocationEnv i₁ i₂ m₁ m₂) κ) = 1 := by
  have hgame : broadcastAgreementGame (equivocatingBroadcast n sender M).toProtocol
      (dummyAdversary n _ _) C z (equivocationEnv i₁ i₂ m₁ m₂) κ = PMF.pure true := by
    let EM := execMachine (equivocatingBroadcast n sender M).toProtocol (dummyAdversary n _ _) κ C
    let mon := broadcastAgreementMonitor C EM
    let u : (liftAdversary (n := n) (In := BroadcastInput M) (Out := BroadcastOutput M)
      (dummyAdversary n (RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M))
        (RoutedNetR (BroadcastOutput M) Unit) κ C)).State := PUnit.unit
    let s0 : (corruptRouter C ((equivocatingBroadcast n sender M).toProtocol κ C)).State :=
      { senderCorrupt := decide (sender ∈ C) }
    let s1 := (s0.onBackdoor (.equivocate i₁ i₂ (some m₁) (some m₂))).2
    have hinit : mon.init.eval = PMF.pure { inner := (u, s0) } := by
      dsimp only [mon, broadcastAgreementMonitor, EM, execMachine, Machine.comp,
        dummyAdversary, liftAdversary, Machine.liftRight, Machine.id, corruptRouter,
        equivocatingBroadcast, IdealFunctionality.toProtocol]
      rw [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_pure,
        PMF.pure_map]
    have hstep1 : Machine.closeEval ((mon.handle (.inr (.inr
        (.equivocate i₁ i₂ (some m₁) (some m₂))))).run { inner := (u, s0) }) =
        PMF.pure (Sum.inr (), { inner := (u, s1) }) := by
      dsimp only [mon, broadcastAgreementMonitor, StateT.run]
      erw [Machine.closeEval_bind, closeEval_equivocate_dummy_backdoor, PMF.pure_bind,
        Machine.closeEval_pure]; rfl
    have hstep2 : Machine.closeEval ((mon.handle (.inl (i₁, .poll))).run { inner := (u, s1) }) =
        PMF.pure (some (.delivered (some m₁)),
          { firstOut := some (.delivered (some m₁)), disagreed := false, inner := (u, s1) }) := by
      simpa [s1, s0, EquivocateState.onInput, EquivocateState.onBackdoor, hs, hne] using
        equivocate_monitor_poll_step sender i₁ i₂ i₁ hi₁ m₁ m₂ κ none false u
    have hstep3 : Machine.closeEval ((mon.handle (.inl (i₂, .poll))).run
        { firstOut := some (.delivered (some m₁)), disagreed := false, inner := (u, s1) }) =
        PMF.pure (some (.delivered (some m₂)),
          { firstOut := some (.delivered (some m₁)), disagreed := true, inner := (u, s1) }) := by
      have hd : BroadcastOutput.delivered (some m₂) ≠ BroadcastOutput.delivered (some m₁) :=
        fun h => hm (Option.some.inj (BroadcastOutput.delivered.inj h)).symm
      simpa [s1, s0, EquivocateState.onInput, EquivocateState.onBackdoor, hs, hd] using
        equivocate_monitor_poll_step sender i₁ i₂ i₂ hi₂ m₁ m₂ κ
          (some (.delivered (some m₁))) false u
    dsimp only [broadcastAgreementGame]
    erw [ProbComp.eval_bind, hinit, PMF.pure_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    change (Machine.closeEval (mon.runFrom (equivocationEnv i₁ i₂ m₁ m₂ κ (z κ))
      { inner := (u, s0) })).bind (fun out => PMF.pure out.2.disagreed) = PMF.pure true
    dsimp only [equivocationEnv, queryAdv, queryParty]
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hstep1, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hstep2, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hstep3, PMF.pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
  rw [hgame]; simp [Game.succProbability]

/-- Over any resource predicate `Within` admitting `equivocationEnv`, `equivocatingBroadcast`
fails `broadcastAgreementGame` whenever `ε κ r < 1`. -/
theorem not_equivocatingBroadcast_agreement_succWithin {n : ℕ} {sender : Fin n} {M : Type}
    [DecidableEq M]
    {C : Finset (Fin n)} (hs : sender ∈ C) {i₁ i₂ : Fin n} (hi₁ : i₁ ∉ C) (hi₂ : i₂ ∉ C)
    (hne : i₁ ≠ i₂) {m₁ m₂ : M} (hm : m₁ ≠ m₂) (z : ℕ → List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource → Environment n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (EquivocateBackQ n M))
      (RoutedNetR (BroadcastOutput M) Unit) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hZ : Within κ r (equivocationEnv i₁ i₂ m₁ m₂)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (fun Z κ' => broadcastAgreementGame
      (equivocatingBroadcast n sender M).toProtocol (dummyAdversary n _ _) C z Z κ') Within ε := by
  intro hsucc
  have hle := hsucc κ r (equivocationEnv i₁ i₂ m₁ m₂) hZ
  rw [succProbability_broadcastAgreementGame_equivocatingBroadcast hs hi₁ hi₂ hne hm] at hle
  exact not_lt_of_ge hle hε

/-- Concrete `Game.WithinQueries` specialization of
`not_equivocatingBroadcast_agreement_succWithin` for any query budget `q κ ≥ 3`. -/
theorem not_equivocatingBroadcast_agreement_succWithin_withinQueries {n : ℕ} {sender : Fin n}
    {M : Type} [DecidableEq M] {C : Finset (Fin n)} (hs : sender ∈ C) {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∉ C) (hi₂ : i₂ ∉ C) (hne : i₁ ≠ i₂) {m₁ m₂ : M} (hm : m₁ ≠ m₂) (z : ℕ → List Bool)
    {q : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} {κ : ℕ} (hq : 3 ≤ q κ) (hε : ε κ (q κ) < 1) :
    ¬ Game.SuccWithin (fun Z κ' => broadcastAgreementGame
      (equivocatingBroadcast n sender M).toProtocol (dummyAdversary n _ _) C z Z κ')
      Game.WithinQueries ε :=
  not_equivocatingBroadcast_agreement_succWithin hs hi₁ hi₂ hne hm z Game.WithinQueries
    ((equivocationEnv_isQueryBounded i₁ i₂ m₁ m₂ κ []).mono hq) hε

end Cslib.Crypto.Protocols.UC
