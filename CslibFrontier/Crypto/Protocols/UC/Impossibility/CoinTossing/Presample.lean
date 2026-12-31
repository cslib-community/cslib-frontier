/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.PullAdvance
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Presampling Decomposition of `fcoin` and Plain-Model Coin-Tossing Schemes

This module provides two foundational pieces for the plain-model UC coin-tossing impossibility
theorem (`CslibFrontier/Crypto/Protocols/UC/Impossibility/CoinTossing.lean`):

1. **Exact presampling decomposition of `fcoin` (`fcoinFixed`,
   `eval_exec_fcoin_eq_bind_fcoinFixed`):**
   `fcoin` samples at most one fair Boolean bit `unifBool` (on the second party's first `toss`)
   and never resamples `coin`. Replacing that draw by a preset bit `c : Bool` gives the
   zero-call deterministic functionality `fcoinFixed c`. For every adversary `S`, static
   corruption set `C`, and environment `Z`, executing `fcoin` has the exact same output
   distribution as sampling `c <- unifBool` up front and executing `fcoinFixed c`. Moreover,
   every reachable state of `fcoinFixed c` keeps `coin in {none, some c}`
   (`mem_support_corruptRouter_fcoinFixed_coin`, `mem_support_execMachine_fcoinFixed_coin`).
2. **Plain-model three-message coin-tossing schemes (`PlainCoinTossScheme`):**
   Bilateral three-message (party `0` -> party `1` -> party `0`) plain-model protocols over
   `Execution.lean` with arbitrary local randomness and explicit aborts, their compilation
   `PlainCoinTossScheme.toProtocol`, honest agreement game `agreeGame` / `agreeProb`, and
   polynomial call-budget preservation `toProtocol_polyBounded`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fcoinQuery0`, `Cslib.Crypto.Protocols.UC.fcoinQuery1`,
  `Cslib.Crypto.Protocols.UC.fcoinFixed`: query views and deterministic fixed-coin version of
  `fcoin`.
* `Cslib.Crypto.Protocols.UC.PlainCoinTossNetQ`, `Cslib.Crypto.Protocols.UC.PlainCoinTossNetR`,
  `Cslib.Crypto.Protocols.UC.CoinParty0State`, `Cslib.Crypto.Protocols.UC.CoinParty1State`,
  `Cslib.Crypto.Protocols.UC.PlainCoinTossSim`, `Cslib.Crypto.Protocols.UC.PlainCoinTossScheme`:
  plain-model three-message coin-tossing protocols and their UC compilation.

## Main results

* `Cslib.Crypto.Protocols.UC.fcoinFixed_isBounded`: zero-call budget of `fcoinFixed c`.
* `Cslib.Crypto.Protocols.UC.mem_support_corruptRouter_fcoinFixed_coin`,
  `Cslib.Crypto.Protocols.UC.mem_support_execMachine_fcoinFixed_coin`: reachable coin invariant of
  `fcoinFixed c`.
* `Cslib.Crypto.Protocols.UC.eval_exec_fcoin_eq_bind_fcoinFixed`: exact presampling decomposition
  of `fcoin` executions.
* `Cslib.Crypto.Protocols.UC.PlainCoinTossScheme.toProtocol_polyBounded`: polynomial call budget
  of `scheme.toProtocol`.

## References

* [M. Blum, *Coin Flipping by Telephone*][Blum1983]: three-message two-party coin tossing.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal ENNReal

/-! ### Fixed-coin specialization `fcoinFixed` and exact presampling decomposition -/

/-- Party `0` query view of `CoinTossState`, matching `fcoin.onInput 0 .query`. -/
@[expose] def fcoinQuery0 (s : CoinTossState) : Option CoinTossOutput :=
  if !s.started0 then none
  else if s.aborted0 then some .abort
  else if s.deliv0 then s.coin.map .coin
  else none

/-- Party `1` query view of `CoinTossState`, matching `fcoin.onInput 1 .query`. -/
@[expose] def fcoinQuery1 (s : CoinTossState) : Option CoinTossOutput :=
  if !s.started1 then none
  else if s.aborted1 then some .abort
  else if s.deliv1 then s.coin.map .coin
  else none

/-- Deterministic fixed-coin version of `fcoin`: identical to `fcoin`, except that the second
party's first `toss` records the preset bit `c` instead of sampling `unifBool`. -/
@[expose] def fcoinFixed (c : Bool) : IdealFunctionality 2 CoinTossInput CoinTossOutput
    CoinTossBackdoor (Option CoinTossStatus) where
  State := CoinTossState
  init _ C := pure { corrupt0 := decide ((0 : Fin 2) ∈ C), corrupt1 := decide ((1 : Fin 2) ∈ C) }
  onInput i x s :=
    if i = 0 then match x with
      | .toss =>
        if s.started0 then pure (none, s)
        else if s.started1 && s.coin.isNone then
          pure (none, { s with started0 := true, coin := some c })
        else pure (none, { s with started0 := true })
      | .query => pure (fcoinQuery0 s, s)
    else match x with
      | .toss =>
        if s.started1 then pure (none, s)
        else if s.started0 && s.coin.isNone then
          pure (none, { s with started1 := true, coin := some c })
        else pure (none, { s with started1 := true })
      | .query => pure (fcoinQuery1 s, s)
  onBackdoor q s := fcoin.onBackdoor q s

/-- Every activation of `fcoinFixed c` makes zero oracle calls. -/
theorem fcoinFixed_isBounded (c : Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fcoinFixed c).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> apply Machine.isQueryBounded_sample
  · change (((fcoinFixed c).onInput i x).run s).IsQueryBounded 0
    dsimp only [fcoinFixed, StateT.run]
    cases x <;> split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
  · change (((fcoinFixed c).onBackdoor q).run s).IsQueryBounded 0
    cases q <;> exact OracleComp.IsCostBounded.pure _ 0

private def fcoinRouterState (κ : ℕ) (C : Finset (Fin 2)) (s : CoinTossState) :
    (corruptRouter C (fcoin.toProtocol κ C)).State := s

private def fcoinFixedRouterState (c : Bool) (κ : ℕ) (C : Finset (Fin 2)) (s : CoinTossState) :
    (corruptRouter C ((fcoinFixed c).toProtocol κ C)).State := s

private def fcoinProtoState (κ : ℕ) (C : Finset (Fin 2)) (s : CoinTossState) :
    (fcoin.toProtocol κ C).State := s

private def fcoinFixedProtoState (c : Bool) (κ : ℕ) (C : Finset (Fin 2)) (s : CoinTossState) :
    ((fcoinFixed c).toProtocol κ C).State := s

private def fcoinExecSt {AdvQ AdvR : Type} (S : FcoinAdversary AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (stS : (S κ C).State) (s : CoinTossState) :
    (execMachine fcoin.toProtocol S κ C).State := (stS, s)

private def fcoinFixedExecSt {AdvQ AdvR : Type} (S : FcoinAdversary AdvQ AdvR)
    (c : Bool) (κ : ℕ) (C : Finset (Fin 2)) (stS : (S κ C).State) (s : CoinTossState) :
    (execMachine (fcoinFixed c).toProtocol S κ C).State := (stS, s)

private theorem fcoinFixed_toss_preserves_coin (c : Bool) (startedSelf startedOther : Bool)
    (s s' sFlip sMark : CoinTossState) {r : Option CoinTossOutput}
    (hFlip : sFlip.coin = some c) (hMark : sMark.coin = s.coin)
    (hy : (r, s') ∈ (if startedSelf then pure (none, s)
        else if startedOther && s.coin.isNone then pure (none, sFlip)
        else pure (none, sMark) : ProbComp _).eval.support) :
    s'.coin = s.coin ∨ (s.coin = none ∧ s'.coin = some c) := by
  by_cases hA : startedSelf
  · simp only [hA, ↓reduceIte, ProbComp.eval_pure] at hy
    supp_cases hy
    exact Or.inl rfl
  · by_cases hB : startedOther && s.coin.isNone
    · simp only [hA, hB, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure] at hy
      supp_cases hy
      exact Or.inr ⟨Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hB).2, hFlip⟩
    · simp only [hA, hB, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure] at hy
      supp_cases hy
      exact Or.inl hMark

private theorem fcoinFixed_step_preserves_coin (c : Bool) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ CoinTossBackdoor) (s : CoinTossState)
    {r : protocolSpec 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) q}
    {s' : CoinTossState}
    (hy : (r, fcoinFixedProtoState c κ C s') ∈
      (Machine.closeEval
        ((((fcoinFixed c).toProtocol κ C).handle q).run (fcoinFixedProtoState c κ C s))).support) :
    s'.coin = s.coin ∨ (s.coin = none ∧ s'.coin = some c) := by
  rcases q with ⟨i, x⟩ | q
  · have hEq : Machine.closeEval
        ((((fcoinFixed c).toProtocol κ C).handle (.inl (i, x))).run
          (fcoinFixedProtoState c κ C s)) =
        (((fcoinFixed c).onInput i x).run s).eval := Machine.closeEval_sample _
    rw [hEq] at hy
    dsimp only [fcoinFixed, StateT.run, fcoinFixedProtoState] at hy
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at hy
      cases x with
      | query =>
        rw [ProbComp.eval_pure] at hy
        supp_cases hy
        exact Or.inl rfl
      | toss =>
        exact fcoinFixed_toss_preserves_coin c s.started0 s.started1 s s'
          { s with started0 := true, coin := some c } { s with started0 := true } rfl rfl hy
    · simp only [hi, ↓reduceIte] at hy
      cases x with
      | query =>
        rw [ProbComp.eval_pure] at hy
        supp_cases hy
        exact Or.inl rfl
      | toss =>
        exact fcoinFixed_toss_preserves_coin c s.started1 s.started0 s s'
          { s with started1 := true, coin := some c } { s with started1 := true } rfl rfl hy
  · have hEq : Machine.closeEval
        ((((fcoinFixed c).toProtocol κ C).handle (.inr q)).run (fcoinFixedProtoState c κ C s)) =
        ((fcoin.onBackdoor q).run s).eval := Machine.closeEval_sample _
    rw [hEq] at hy
    cases q with
    | query =>
      simp only [fcoin, StateT.run, fcoinFixedProtoState, ProbComp.eval_pure] at hy
      supp_cases hy
      exact Or.inl rfl
    | _ =>
      simp only [fcoin, StateT.run, fcoinFixedProtoState, ProbComp.eval_pure] at hy
      supp_cases hy
      split_ifs
      all_goals exact Or.inl rfl

/-- Any multi-step run against `corruptRouter C ((fcoinFixed c).toProtocol kappa C)` preserves
`coin in {none, some c}`. -/
theorem mem_support_corruptRouter_fcoinFixed_coin (c : Bool) (κ : ℕ) (C : Finset (Fin 2))
    {α : Type}
    (prog : ProbOracleComp
      (protocolSpec 2 CoinTossInput CoinTossOutput
        (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
        (RoutedNetR CoinTossOutput (Option CoinTossStatus))) α)
    (s : CoinTossState) {x : α × ((fcoinFixed c).toProtocol κ C).State}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fcoinFixed c).toProtocol κ C)).runFrom prog s)).support)
    (hs : s.coin = none ∨ s.coin = some c) :
    x.2.coin = none ∨ x.2.coin = some c := by
  let R : ((fcoinFixed c).toProtocol κ C).State → ((fcoinFixed c).toProtocol κ C).State → Prop :=
    fun s₁ s₂ => (s₁.coin = none ∨ s₁.coin = some c) → (s₂.coin = none ∨ s₂.coin = some c)
  refine corruptRouter_invariant_of_mem_support_runFrom C ((fcoinFixed c).toProtocol κ C) R
    (fun _ h => h) (fun hab hbd h => hbd (hab h)) (fun q s₁ ⟨r, s₂⟩ hy h₁ => ?_) prog s hx hs
  rcases fcoinFixed_step_preserves_coin c κ C q s₁ hy with h | ⟨_, hc⟩
  · exact h.symm ▸ h₁
  · exact Or.inr hc

/-- Any multi-step run of `execMachine (fcoinFixed c).toProtocol S kappa C` preserves
`coin in {none, some c}`. -/
theorem mem_support_execMachine_fcoinFixed_coin {AdvQ AdvR α : Type}
    (S : FcoinAdversary AdvQ AdvR) (c : Bool) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (st₀ : (execMachine (fcoinFixed c).toProtocol S κ C).State)
    {a : α} {st₁ : (execMachine (fcoinFixed c).toProtocol S κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fcoinFixed c).toProtocol S κ C).runFrom prog st₀)).support)
    (hs : st₀.2.coin = none ∨ st₀.2.coin = some c) :
    st₁.2.coin = none ∨ st₁.2.coin = some c := by
  let R : ((fcoinFixed c).toProtocol κ C).State → ((fcoinFixed c).toProtocol κ C).State → Prop :=
    fun s₁ s₂ => (s₁.coin = none ∨ s₁.coin = some c) → (s₂.coin = none ∨ s₂.coin = some c)
  refine execMachine_invariant_of_mem_support_runFrom (fcoinFixed c).toProtocol S κ C R
    (fun _ h => h) (fun hab hbd h => hbd (hab h)) (fun q s₁ ⟨r, s₂⟩ hy h₁ => ?_) prog st₀ hx hs
  rcases fcoinFixed_step_preserves_coin c κ C q s₁ hy with h | ⟨_, hc⟩
  · exact h.symm ▸ h₁
  · exact Or.inr hc

private theorem mem_support_corruptRouter_fcoinFixed_coin_locked (c b : Bool) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (protocolSpec 2 CoinTossInput CoinTossOutput
        (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
        (RoutedNetR CoinTossOutput (Option CoinTossStatus))) α)
    (s : CoinTossState) {x : α × CoinTossState}
    (hx : (x.1, fcoinFixedRouterState c κ C x.2) ∈ (Machine.closeEval
      ((corruptRouter C ((fcoinFixed c).toProtocol κ C)).runFrom
        prog (fcoinFixedRouterState c κ C s))).support)
    (hs : s.coin = some b) :
    x.2.coin = some b := by
  let R : ((fcoinFixed c).toProtocol κ C).State → ((fcoinFixed c).toProtocol κ C).State → Prop :=
    fun s₁ s₂ => s₁.coin = some b → s₂.coin = some b
  refine corruptRouter_invariant_of_mem_support_runFrom C ((fcoinFixed c).toProtocol κ C) R
    (fun _ h => h) (fun hab hbd h => hbd (hab h)) (fun q s₁ ⟨r, s₂⟩ hy h₁ => ?_)
    prog (fcoinFixedRouterState c κ C s) hx hs
  rcases fcoinFixed_step_preserves_coin c κ C q s₁ hy with h | ⟨hnone, _⟩
  · exact h.trans h₁
  · exact absurd (hnone.symm.trans h₁) (by intro h; cases h)

private theorem closeEval_fcoin_eq_fcoinFixed_of_coin_some (c b : Bool) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × CoinTossInput) ⊕ CoinTossBackdoor)
    (s : CoinTossState) (hs : s.coin = some b) :
    Machine.closeEval (((fcoin.toProtocol κ C).handle q).run (fcoinProtoState κ C s)) =
      Machine.closeEval
        ((((fcoinFixed c).toProtocol κ C).handle q).run (fcoinFixedProtoState c κ C s)) := by
  rcases q with ⟨i, x⟩ | q
  · refine (Machine.closeEval_sample _).trans ((congrArg ProbComp.eval ?_).trans
      (Machine.closeEval_sample _).symm)
    change (fcoin.onInput i x).run s = ((fcoinFixed c).onInput i x).run s
    dsimp only [fcoin, fcoinFixed, fcoinQuery0, fcoinQuery1, StateT.run]
    by_cases hi : i = 0 <;> cases x <;>
      simp only [hi, hs, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · rfl

private theorem closeEval_corruptRouter_handle_eq_of_coin_some (c b : Bool) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
    (s : CoinTossState) (hs : s.coin = some b) :
    Machine.closeEval
        (((corruptRouter C (fcoin.toProtocol κ C)).handle q).run (fcoinRouterState κ C s)) =
      Machine.closeEval
        (((corruptRouter C ((fcoinFixed c).toProtocol κ C)).handle q).run
          (fcoinFixedRouterState c κ C s)) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | bq⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi, corruptRouter_handle_inl_of_mem _ _ hi]; rfl
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi, corruptRouter_handle_inl_of_notMem _ _ hi]
      exact closeEval_fcoin_eq_fcoinFixed_of_coin_some c b κ C (.inl (i, x)) s hs
  · by_cases hi : i ∈ C
    · exact (closeEval_corruptRouter_inr_inl_mem C (fcoin.toProtocol κ C) hi x s).trans
        ((congrArg (PMF.map (Prod.map Sum.inl _root_.id))
          (closeEval_fcoin_eq_fcoinFixed_of_coin_some c b κ C (.inl (i, x)) s hs)).trans
          (closeEval_corruptRouter_inr_inl_mem C ((fcoinFixed c).toProtocol κ C) hi x s).symm)
    · exact (closeEval_corruptRouter_inr_inl_notMem C (fcoin.toProtocol κ C) hi x s).trans
        (closeEval_corruptRouter_inr_inl_notMem C ((fcoinFixed c).toProtocol κ C) hi x s).symm
  · exact (closeEval_corruptRouter_inr_inr C (fcoin.toProtocol κ C) bq s).trans
      ((congrArg (PMF.map (Prod.map Sum.inr _root_.id))
        (closeEval_fcoin_eq_fcoinFixed_of_coin_some c b κ C (.inr bq) s hs)).trans
        (closeEval_corruptRouter_inr_inr C ((fcoinFixed c).toProtocol κ C) bq s).symm)

private theorem closeEval_corruptRouter_fcoin_eq_of_coin_some (c b : Bool) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type}
    (sub : ProbOracleComp
      (netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
        (RoutedNetR CoinTossOutput (Option CoinTossStatus))) α)
    (s : CoinTossState) (hs : s.coin = some b) :
    Machine.closeEval
        ((corruptRouter C (fcoin.toProtocol κ C)).runFrom (liftNet sub) (fcoinRouterState κ C s)) =
      Machine.closeEval
        ((corruptRouter C ((fcoinFixed c).toProtocol κ C)).runFrom
          (liftNet sub) (fcoinFixedRouterState c κ C s)) := by
  induction sub using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind u cont ih =>
    rcases u with k | rq
    · rw [liftRight_runFrom_sample (partySpec 2 CoinTossInput CoinTossOutput)
          (corruptRouter C (fcoin.toProtocol κ C)) k cont (fcoinRouterState κ C s),
        liftRight_runFrom_sample (partySpec 2 CoinTossInput CoinTossOutput)
          (corruptRouter C ((fcoinFixed c).toProtocol κ C)) k cont (fcoinFixedRouterState c κ C s),
        Machine.closeEval_bind, Machine.closeEval_bind]
      exact congrArg (PMF.bind _) (funext fun a => ih a s hs)
    · rw [liftRight_runFrom_query (partySpec 2 CoinTossInput CoinTossOutput)
          (corruptRouter C (fcoin.toProtocol κ C)) rq cont (fcoinRouterState κ C s),
        liftRight_runFrom_query (partySpec 2 CoinTossInput CoinTossOutput)
          (corruptRouter C ((fcoinFixed c).toProtocol κ C)) rq cont (fcoinFixedRouterState c κ C s),
        Machine.closeEval_bind, Machine.closeEval_bind,
        closeEval_corruptRouter_handle_eq_of_coin_some c b κ C (.inr rq) s hs]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hy => ?_
      have hy0 : (r, fcoinFixedRouterState c κ C s') ∈
          (Machine.closeEval ((corruptRouter C ((fcoinFixed c).toProtocol κ C)).runFrom
            (ProbOracleComp.query (.inr rq)) (fcoinFixedRouterState c κ C s))).support := by
        rw [Machine.runFrom_query]; exact hy
      have hy' : s'.coin = some b :=
        mem_support_corruptRouter_fcoinFixed_coin_locked c b κ C (ProbOracleComp.query (.inr rq)) s
          (x := (r, s')) hy0 hs
      exact ih r s' hy'

private theorem fcoin_runFrom_party {AdvQ AdvR α : Type}
    (S : FcoinAdversary AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : CoinTossInput)
    (cont : Option CoinTossOutput →
      ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (stS : (S κ C).State) (s : CoinTossState) :
    (execMachine fcoin.toProtocol S κ C).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl (i, x)))) cont)
        (fcoinExecSt S κ C stS s) =
      ((corruptRouter C (fcoin.toProtocol κ C)).handle (Sum.inl (i, x))).run
          (fcoinRouterState κ C s) >>= fun y =>
        (execMachine fcoin.toProtocol S κ C).runFrom (cont y.1)
          (fcoinExecSt S κ C stS y.2) :=
  execMachine_runFrom_party fcoin.toProtocol S κ C i x cont stS s

private theorem fcoinFixed_runFrom_party {AdvQ AdvR α : Type}
    (S : FcoinAdversary AdvQ AdvR) (c : Bool) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : CoinTossInput)
    (cont : Option CoinTossOutput →
      ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (stS : (S κ C).State) (s : CoinTossState) :
    (execMachine (fcoinFixed c).toProtocol S κ C).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl (i, x)))) cont)
        (fcoinFixedExecSt S c κ C stS s) =
      ((corruptRouter C ((fcoinFixed c).toProtocol κ C)).handle (Sum.inl (i, x))).run
          (fcoinFixedRouterState c κ C s) >>= fun y =>
        (execMachine (fcoinFixed c).toProtocol S κ C).runFrom (cont y.1)
          (fcoinFixedExecSt S c κ C stS y.2) :=
  execMachine_runFrom_party (fcoinFixed c).toProtocol S κ C i x cont stS s

private theorem fcoin_runFrom_adv {AdvQ AdvR α : Type}
    (S : FcoinAdversary AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2)) (q : AdvQ)
    (cont : AdvR → ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (stS : (S κ C).State) (s : CoinTossState) :
    (execMachine fcoin.toProtocol S κ C).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr q))) cont)
        (fcoinExecSt S κ C stS s) =
      (corruptRouter C (fcoin.toProtocol κ C)).runFrom
          (liftNet (((S κ C).handle q).run stS)) (fcoinRouterState κ C s) >>=
        fun ((r, sA'), sP') => (execMachine fcoin.toProtocol S κ C).runFrom (cont r)
          (fcoinExecSt S κ C sA' sP') :=
  execMachine_runFrom_adv_split fcoin.toProtocol S κ C q cont stS s

private theorem fcoinFixed_runFrom_adv {AdvQ AdvR α : Type}
    (S : FcoinAdversary AdvQ AdvR) (c : Bool) (κ : ℕ) (C : Finset (Fin 2)) (q : AdvQ)
    (cont : AdvR → ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (stS : (S κ C).State) (s : CoinTossState) :
    (execMachine (fcoinFixed c).toProtocol S κ C).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr q))) cont)
        (fcoinFixedExecSt S c κ C stS s) =
      (corruptRouter C ((fcoinFixed c).toProtocol κ C)).runFrom
          (liftNet (((S κ C).handle q).run stS)) (fcoinFixedRouterState c κ C s) >>=
        fun ((r, sA'), sP') => (execMachine (fcoinFixed c).toProtocol S κ C).runFrom (cont r)
          (fcoinFixedExecSt S c κ C sA' sP') :=
  execMachine_runFrom_adv_split (fcoinFixed c).toProtocol S κ C q cont stS s

private theorem closeEval_execMachine_fcoin_eq_of_coin_some {AdvQ AdvR α : Type}
    (S : FcoinAdversary AdvQ AdvR) (c b : Bool) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (stS : (S κ C).State) (s : CoinTossState) (hs : s.coin = some b) :
    Machine.closeEval
        ((execMachine fcoin.toProtocol S κ C).runFrom prog (fcoinExecSt S κ C stS s)) =
      Machine.closeEval
        ((execMachine (fcoinFixed c).toProtocol S κ C).runFrom
          prog (fcoinFixedExecSt S c κ C stS s)) := by
  induction prog using OracleComp.induction generalizing stS s with
  | pure a => rfl
  | query_bind u cont ih =>
    rcases u with k | (⟨i, x⟩ | q)
    · rw [machine_runFrom_sample (execMachine fcoin.toProtocol S κ C) k cont
          (fcoinExecSt S κ C stS s),
        machine_runFrom_sample (execMachine (fcoinFixed c).toProtocol S κ C) k cont
          (fcoinFixedExecSt S c κ C stS s),
        Machine.closeEval_bind, Machine.closeEval_bind]
      exact congrArg (PMF.bind _) (funext fun a => ih a stS s hs)
    · rw [fcoin_runFrom_party, fcoinFixed_runFrom_party, Machine.closeEval_bind,
        Machine.closeEval_bind,
        closeEval_corruptRouter_handle_eq_of_coin_some c b κ C (.inl (i, x)) s hs]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hy => ?_
      have hy0 : (r, fcoinFixedRouterState c κ C s') ∈
          (Machine.closeEval ((corruptRouter C ((fcoinFixed c).toProtocol κ C)).runFrom
            (ProbOracleComp.query (.inl (i, x))) (fcoinFixedRouterState c κ C s))).support := by
        rw [Machine.runFrom_query]; exact hy
      exact ih r stS s' (mem_support_corruptRouter_fcoinFixed_coin_locked c b κ C
        (ProbOracleComp.query (.inl (i, x))) s (x := (r, s')) hy0 hs)
    · rw [fcoin_runFrom_adv, fcoinFixed_runFrom_adv, Machine.closeEval_bind,
        Machine.closeEval_bind,
        closeEval_corruptRouter_fcoin_eq_of_coin_some c b κ C (((S κ C).handle q).run stS) s hs]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨r, stS'⟩, s'⟩ hy => ?_
      exact ih r stS' s' (mem_support_corruptRouter_fcoinFixed_coin_locked c b κ C
        (liftNet (((S κ C).handle q).run stS)) s (x := ((r, stS'), s')) hy hs)

private theorem fcoin_toss_cases_of_coin_none (startedSelf startedOther : Bool)
    (s sMark : CoinTossState) (sFlip : Bool → CoinTossState)
    (hs : s.coin = none) (hMark : sMark.coin = none) (hFlip : ∀ c, (sFlip c).coin = some c) :
    (∃ (r : Option CoinTossOutput) (s' : CoinTossState), s'.coin = none ∧
        (if startedSelf then (pure (none, s) : ProbComp _)
          else if startedOther && s.coin.isNone then unifBool >>= fun c => pure (none, sFlip c)
          else pure (none, sMark)).eval = PMF.pure (r, s') ∧
        ∀ c, (if startedSelf then (pure (none, s) : ProbComp _)
          else if startedOther && s.coin.isNone then pure (none, sFlip c)
          else pure (none, sMark)).eval = PMF.pure (r, s')) ∨
      (∃ (r : Option CoinTossOutput) (s' : Bool → CoinTossState), (∀ c, (s' c).coin = some c) ∧
        (if startedSelf then (pure (none, s) : ProbComp _)
          else if startedOther && s.coin.isNone then unifBool >>= fun c => pure (none, sFlip c)
          else pure (none, sMark)).eval = unifBool.eval.bind (fun c => PMF.pure (r, s' c)) ∧
        ∀ c, (if startedSelf then (pure (none, s) : ProbComp _)
          else if startedOther && s.coin.isNone then pure (none, sFlip c)
          else pure (none, sMark)).eval = PMF.pure (r, s' c)) := by
  by_cases hA : startedSelf
  · left
    refine ⟨none, s, hs, ?_, fun c => ?_⟩ <;>
      simp only [hA, ↓reduceIte, ProbComp.eval_pure]
  · by_cases hB : startedOther
    · right
      refine ⟨none, sFlip, hFlip, ?_, fun c => ?_⟩ <;>
        simp only [hA, hB, hs, Bool.false_eq_true, Option.isNone_none, Bool.and_self, ↓reduceIte,
          ProbComp.eval_bind, ProbComp.eval_pure]
    · left
      refine ⟨none, sMark, hMark, ?_, fun c => ?_⟩ <;>
        simp only [hA, hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_pure]

private theorem fcoin_handle_cases_of_coin_none (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ CoinTossBackdoor) (s : CoinTossState) (hs : s.coin = none) :
    (∃ (r : protocolSpec 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) q)
        (s' : CoinTossState), s'.coin = none ∧
        Machine.closeEval (((fcoin.toProtocol κ C).handle q).run (fcoinProtoState κ C s)) =
          PMF.pure (r, fcoinProtoState κ C s') ∧
        ∀ c, Machine.closeEval
            ((((fcoinFixed c).toProtocol κ C).handle q).run (fcoinFixedProtoState c κ C s)) =
          PMF.pure (r, fcoinFixedProtoState c κ C s')) ∨
      (∃ (r : protocolSpec 2 CoinTossInput CoinTossOutput
            CoinTossBackdoor (Option CoinTossStatus) q)
        (s' : Bool → CoinTossState), (∀ c, (s' c).coin = some c) ∧
        Machine.closeEval (((fcoin.toProtocol κ C).handle q).run (fcoinProtoState κ C s)) =
          unifBool.eval.bind (fun c => PMF.pure (r, fcoinProtoState κ C (s' c))) ∧
        ∀ c, Machine.closeEval
            ((((fcoinFixed c).toProtocol κ C).handle q).run (fcoinFixedProtoState c κ C s)) =
          PMF.pure (r, fcoinFixedProtoState c κ C (s' c))) := by
  rcases q with ⟨i, x⟩ | q
  · have hF : Machine.closeEval
        (((fcoin.toProtocol κ C).handle (.inl (i, x))).run (fcoinProtoState κ C s)) =
        ((fcoin.onInput i x).run s).eval := Machine.closeEval_sample _
    have hX (c : Bool) : Machine.closeEval
        ((((fcoinFixed c).toProtocol κ C).handle (.inl (i, x))).run
          (fcoinFixedProtoState c κ C s)) =
        (((fcoinFixed c).onInput i x).run s).eval := Machine.closeEval_sample _
    simp only [hF, hX]
    cases x with
    | query =>
      left
      refine ⟨if i = 0 then fcoinQuery0 s else fcoinQuery1 s, s, hs, ?_, fun c => ?_⟩ <;>
        (by_cases hi : i = 0 <;>
          simp only [fcoin, fcoinFixed, fcoinQuery0, fcoinQuery1, StateT.run, hi, ↓reduceIte,
            ProbComp.eval_pure] <;> rfl)
    | toss =>
      by_cases hi : i = 0
      · simp only [fcoin, fcoinFixed, fcoinProtoState, fcoinFixedProtoState, StateT.run, hi,
          ↓reduceIte]
        exact fcoin_toss_cases_of_coin_none s.started0 s.started1 s { s with started0 := true }
          (fun c => { s with started0 := true, coin := some c }) hs hs (fun _ => rfl)
      · simp only [fcoin, fcoinFixed, fcoinProtoState, fcoinFixedProtoState, StateT.run, hi,
          ↓reduceIte]
        exact fcoin_toss_cases_of_coin_none s.started1 s.started0 s { s with started1 := true }
          (fun c => { s with started1 := true, coin := some c }) hs hs (fun _ => rfl)
  · left
    have hF : Machine.closeEval
        (((fcoin.toProtocol κ C).handle (.inr q)).run (fcoinProtoState κ C s)) =
        ((fcoin.onBackdoor q).run s).eval := Machine.closeEval_sample _
    have hX (c : Bool) : Machine.closeEval
        ((((fcoinFixed c).toProtocol κ C).handle (.inr q)).run (fcoinFixedProtoState c κ C s)) =
        ((fcoin.onBackdoor q).run s).eval := Machine.closeEval_sample _
    simp only [hF, hX]
    cases q with
    | query => exact ⟨_, _, hs, rfl, fun _ => rfl⟩
    | _ =>
      refine ⟨_, _, ?_, rfl, fun _ => rfl⟩
      split_ifs
      all_goals exact hs

private theorem fcoin_cases_map {R₁ R₂ : Type} (tag : R₁ → R₂)
    {p₁ : PMF (R₂ × CoinTossState)} {q₁ : PMF (R₁ × CoinTossState)}
    {pf₁ : Bool → PMF (R₁ × CoinTossState)} {pf₂ : Bool → PMF (R₂ × CoinTossState)}
    (hp : p₁ = q₁.map (Prod.map tag _root_.id))
    (hpf : ∀ c, pf₂ c = (pf₁ c).map (Prod.map tag _root_.id))
    (h : (∃ (r : R₁) (s' : CoinTossState), s'.coin = none ∧
          q₁ = PMF.pure (r, s') ∧ ∀ c, pf₁ c = PMF.pure (r, s')) ∨
        (∃ (r : R₁) (s' : Bool → CoinTossState), (∀ c, (s' c).coin = some c) ∧
          q₁ = unifBool.eval.bind (fun c => PMF.pure (r, s' c)) ∧
          ∀ c, pf₁ c = PMF.pure (r, s' c))) :
    (∃ (r : R₂) (s' : CoinTossState), s'.coin = none ∧
        p₁ = PMF.pure (r, s') ∧ ∀ c, pf₂ c = PMF.pure (r, s')) ∨
      (∃ (r : R₂) (s' : Bool → CoinTossState), (∀ c, (s' c).coin = some c) ∧
        p₁ = unifBool.eval.bind (fun c => PMF.pure (r, s' c)) ∧
        ∀ c, pf₂ c = PMF.pure (r, s' c)) := by
  rcases h with ⟨r, s', hs', hf, hfix⟩ | ⟨r, s', hs', hf, hfix⟩
  · left
    refine ⟨tag r, s', hs', ?_, fun c => ?_⟩
    · simp only [hp, hf, PMF.pure_map, Prod.map_apply, id_eq]
    · simp only [hpf c, hfix c, PMF.pure_map, Prod.map_apply, id_eq]
  · right
    refine ⟨tag r, s', hs', ?_, fun c => ?_⟩
    · simp only [hp, hf, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
    · simp only [hpf c, hfix c, PMF.pure_map, Prod.map_apply, id_eq]

private theorem corruptRouter_fcoin_handle_cases_of_coin_none (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
    (s : CoinTossState) (hs : s.coin = none) :
    (∃ (r : protocolSpec 2 CoinTossInput CoinTossOutput
          (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
          (RoutedNetR CoinTossOutput (Option CoinTossStatus)) q)
        (s' : CoinTossState), s'.coin = none ∧
        Machine.closeEval
            (((corruptRouter C (fcoin.toProtocol κ C)).handle q).run (fcoinRouterState κ C s)) =
          PMF.pure (r, fcoinRouterState κ C s') ∧
        ∀ c, Machine.closeEval
            (((corruptRouter C ((fcoinFixed c).toProtocol κ C)).handle q).run
              (fcoinFixedRouterState c κ C s)) =
          PMF.pure (r, fcoinFixedRouterState c κ C s')) ∨
      (∃ (r : protocolSpec 2 CoinTossInput CoinTossOutput
            (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
            (RoutedNetR CoinTossOutput (Option CoinTossStatus)) q)
        (s' : Bool → CoinTossState), (∀ c, (s' c).coin = some c) ∧
        Machine.closeEval
            (((corruptRouter C (fcoin.toProtocol κ C)).handle q).run (fcoinRouterState κ C s)) =
          unifBool.eval.bind (fun c => PMF.pure (r, fcoinRouterState κ C (s' c))) ∧
        ∀ c, Machine.closeEval
            (((corruptRouter C ((fcoinFixed c).toProtocol κ C)).handle q).run
              (fcoinFixedRouterState c κ C s)) =
          PMF.pure (r, fcoinFixedRouterState c κ C (s' c))) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | bq⟩
  · by_cases hi : i ∈ C
    · left
      refine ⟨none, s, hs, ?_, fun c => ?_⟩
      · rw [corruptRouter_handle_inl_of_mem _ _ hi]
        rfl
      · rw [corruptRouter_handle_inl_of_mem _ _ hi]
        rfl
    · rcases fcoin_handle_cases_of_coin_none κ C (.inl (i, x)) s hs with
        ⟨r, s', hs', hf, hfix⟩ | ⟨r, s', hs', hf, hfix⟩
      · left
        refine ⟨r, s', hs', ?_, fun c => ?_⟩
        · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
          exact hf
        · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
          exact hfix c
      · right
        refine ⟨r, s', hs', ?_, fun c => ?_⟩
        · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
          exact hf
        · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
          exact hfix c
  · by_cases hi : i ∈ C
    · exact fcoin_cases_map Sum.inl
        (closeEval_corruptRouter_inr_inl_mem C (fcoin.toProtocol κ C) hi x (fcoinProtoState κ C s))
        (fun c => closeEval_corruptRouter_inr_inl_mem C ((fcoinFixed c).toProtocol κ C) hi x
          (fcoinFixedProtoState c κ C s))
        (fcoin_handle_cases_of_coin_none κ C (.inl (i, x)) s hs)
    · left
      refine ⟨.inl none, s, hs, ?_, fun c => ?_⟩
      · exact closeEval_corruptRouter_inr_inl_notMem C (fcoin.toProtocol κ C) hi x s
      · exact closeEval_corruptRouter_inr_inl_notMem C ((fcoinFixed c).toProtocol κ C) hi x s
  · exact fcoin_cases_map Sum.inr
      (closeEval_corruptRouter_inr_inr C (fcoin.toProtocol κ C) bq (fcoinProtoState κ C s))
      (fun c => closeEval_corruptRouter_inr_inr C ((fcoinFixed c).toProtocol κ C) bq
        (fcoinFixedProtoState c κ C s))
      (fcoin_handle_cases_of_coin_none κ C (.inr bq) s hs)

/-- **Continuation-Passing Presampling Decomposition for `corruptRouter C fcoin`:** running any
network subprogram `liftNet sub` against `fcoin` from a state with `s.coin = none` and binding a
continuation `f` that agrees with `g c` once `coin = some c` (and averages `g c` over `unifBool`
while `coin = none`) equals sampling `c <- unifBool` up front and running against `fcoinFixed c`. -/
theorem closeEval_corruptRouter_fcoin_bind_eq (κ : ℕ) (C : Finset (Fin 2)) {α β : Type}
    (sub : ProbOracleComp
      (netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
        (RoutedNetR CoinTossOutput (Option CoinTossStatus))) α)
    (f : α → CoinTossState → PMF β) (g : Bool → α → CoinTossState → PMF β)
    (hnone : ∀ a s', s'.coin = none → f a s' = unifBool.eval.bind fun c => g c a s')
    (hsome : ∀ c a s', s'.coin = some c → f a s' = g c a s')
    (s : CoinTossState) (hs : s.coin = none) :
    (Machine.closeEval
        ((corruptRouter C (fcoin.toProtocol κ C)).runFrom (liftNet sub) s)).bind
        (fun x => f x.1 x.2) =
      unifBool.eval.bind fun c =>
        (Machine.closeEval
          ((corruptRouter C ((fcoinFixed c).toProtocol κ C)).runFrom (liftNet sub) s)).bind
          (fun x => g c x.1 x.2) := by
  change (Machine.closeEval
      ((corruptRouter C (fcoin.toProtocol κ C)).runFrom
        (liftNet sub) (fcoinRouterState κ C s))).bind (fun x => f x.1 x.2) =
    unifBool.eval.bind fun c =>
      (Machine.closeEval
        ((corruptRouter C ((fcoinFixed c).toProtocol κ C)).runFrom
          (liftNet sub) (fcoinFixedRouterState c κ C s))).bind (fun x => g c x.1 x.2)
  induction sub using OracleComp.induction generalizing s with
  | pure a =>
    change (PMF.pure (a, s)).bind (fun x => f x.1 x.2) =
      unifBool.eval.bind fun c => (PMF.pure (a, s)).bind (fun x => g c x.1 x.2)
    simp only [PMF.pure_bind]
    exact hnone a s hs
  | query_bind u cont ih =>
    rcases u with k | rq
    · rw [liftRight_runFrom_sample (partySpec 2 CoinTossInput CoinTossOutput)
          (corruptRouter C (fcoin.toProtocol κ C)) k cont (fcoinRouterState κ C s)]
      have hR (c : Bool) : (corruptRouter C ((fcoinFixed c).toProtocol κ C)).runFrom
            (liftNet (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont))
            (fcoinFixedRouterState c κ C s) = _ :=
        liftRight_runFrom_sample (partySpec 2 CoinTossInput CoinTossOutput)
          (corruptRouter C ((fcoinFixed c).toProtocol κ C)) k cont (fcoinFixedRouterState c κ C s)
      simp only [hR, Machine.closeEval_bind, Machine.closeEval_sample, PMF.bind_bind]
      pmf_swap with a
      exact ih a s hs
    · rw [liftRight_runFrom_query (partySpec 2 CoinTossInput CoinTossOutput)
          (corruptRouter C (fcoin.toProtocol κ C)) rq cont (fcoinRouterState κ C s)]
      have hR (c : Bool) : (corruptRouter C ((fcoinFixed c).toProtocol κ C)).runFrom
            (liftNet (PFunctor.FreeM.bind (OracleComp.query (Sum.inr rq)) cont))
            (fcoinFixedRouterState c κ C s) = _ :=
        liftRight_runFrom_query (partySpec 2 CoinTossInput CoinTossOutput)
          (corruptRouter C ((fcoinFixed c).toProtocol κ C)) rq cont (fcoinFixedRouterState c κ C s)
      simp only [hR, Machine.closeEval_bind, PMF.bind_bind]
      rcases corruptRouter_fcoin_handle_cases_of_coin_none κ C (.inr rq) s hs with
        ⟨r, s', hs', hf, hfix⟩ | ⟨r, s', hs', hf, hfix⟩
      · rw [hf]
        simp only [hfix, PMF.pure_bind]
        exact ih r s' hs'
      · rw [hf]
        simp only [hfix, PMF.bind_bind, PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun c => ?_)
        rw [closeEval_corruptRouter_fcoin_eq_of_coin_some c c κ C (cont r) (s' c) (hs' c)]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, s''⟩ hx => ?_
        exact hsome c a s'' (mem_support_corruptRouter_fcoinFixed_coin_locked c c κ C
          (liftNet (cont r)) (s' c) (x := (a, s'')) hx (hs' c))

/-- **State-Level Presampling Decomposition for `execMachine fcoin`:** from any adversary state
`stS` and functionality state `s` with `s.coin = none`, running any environment program `prog`
against `execMachine fcoin.toProtocol S kappa C` matches presampling `c <- unifBool` and running
against `fcoinFixed c`. -/
theorem eval_execMachine_fcoin_runFrom_eq {AdvQ AdvR α : Type}
    (S : FcoinAdversary AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (stS : (S κ C).State) (s : CoinTossState) (hs : s.coin = none) :
    (Machine.closeEval ((execMachine fcoin.toProtocol S κ C).runFrom prog (stS, s))).map
        Prod.fst =
      unifBool.eval.bind fun c =>
        (Machine.closeEval
          ((execMachine (fcoinFixed c).toProtocol S κ C).runFrom prog (stS, s))).map Prod.fst := by
  change (Machine.closeEval
      ((execMachine fcoin.toProtocol S κ C).runFrom prog (fcoinExecSt S κ C stS s))).map Prod.fst =
    unifBool.eval.bind fun c =>
      (Machine.closeEval
        ((execMachine (fcoinFixed c).toProtocol S κ C).runFrom
          prog (fcoinFixedExecSt S c κ C stS s))).map Prod.fst
  induction prog using OracleComp.induction generalizing stS s with
  | pure a =>
    change (PMF.pure (a, fcoinExecSt S κ C stS s)).map Prod.fst =
      unifBool.eval.bind fun c => (PMF.pure (a, fcoinFixedExecSt S c κ C stS s)).map Prod.fst
    simp only [PMF.pure_map, PMF.bind_const]
  | query_bind u cont ih =>
    rcases u with k | (⟨i, x⟩ | q)
    · rw [machine_runFrom_sample (execMachine fcoin.toProtocol S κ C) k cont
          (fcoinExecSt S κ C stS s)]
      have hR (c : Bool) : (execMachine (fcoinFixed c).toProtocol S κ C).runFrom
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont)
            (fcoinFixedExecSt S c κ C stS s) = _ :=
        machine_runFrom_sample (execMachine (fcoinFixed c).toProtocol S κ C) k cont
          (fcoinFixedExecSt S c κ C stS s)
      simp only [hR, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
      pmf_swap with a
      exact ih a stS s hs
    · rw [fcoin_runFrom_party S κ C i x cont stS s]
      simp only [fcoinFixed_runFrom_party S _ κ C i x cont stS s, Machine.closeEval_bind,
        PMF.map_bind]
      rcases corruptRouter_fcoin_handle_cases_of_coin_none κ C (.inl (i, x)) s hs with
        ⟨r, s', hs', hf, hfix⟩ | ⟨r, s', hs', hf, hfix⟩
      · rw [hf]
        simp only [hfix, PMF.pure_bind]
        exact ih r stS s' hs'
      · rw [hf]
        simp only [hfix, PMF.bind_bind, PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun c => ?_)
        exact congrArg (PMF.map Prod.fst)
          (closeEval_execMachine_fcoin_eq_of_coin_some S c c κ C (cont r) stS (s' c) (hs' c))
    · rw [fcoin_runFrom_adv S κ C q cont stS s]
      simp only [fcoinFixed_runFrom_adv S _ κ C q cont stS s, Machine.closeEval_bind,
        PMF.map_bind]
      exact closeEval_corruptRouter_fcoin_bind_eq κ C (((S κ C).handle q).run stS)
        (fun x s' => (Machine.closeEval
          ((execMachine fcoin.toProtocol S κ C).runFrom (cont x.1) (x.2, s'))).map Prod.fst)
        (fun c x s' => (Machine.closeEval
          ((execMachine (fcoinFixed c).toProtocol S κ C).runFrom (cont x.1) (x.2, s'))).map
            Prod.fst)
        (fun x s' hs' => ih x.1 x.2 s' hs')
        (fun c x s' hs' => congrArg (PMF.map Prod.fst)
          (closeEval_execMachine_fcoin_eq_of_coin_some S c c κ C (cont x.1) x.2 s' hs'))
        s hs

/-- **Exact Presampling Decomposition of `fcoin`:** for every adversary/simulator `S`, static
corruption set `C`, and environment `Z`, executing `fcoin` has the exact same Boolean output
distribution as sampling `c <- unifBool` up front and executing the deterministic fixed-coin
functionality `fcoinFixed c`. -/
theorem eval_exec_fcoin_eq_bind_fcoinFixed {AdvQ AdvR : Type}
    (S : FcoinAdversary AdvQ AdvR) (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec fcoin.toProtocol S C Z κ z).eval =
      unifBool.eval.bind fun c => (exec (fcoinFixed c).toProtocol S C Z κ z).eval := by
  let s₀ : CoinTossState :=
    { corrupt0 := decide ((0 : Fin 2) ∈ C), corrupt1 := decide ((1 : Fin 2) ∈ C) }
  have hinitF : (execMachine fcoin.toProtocol S κ C).init.eval =
      ((S κ C).init.eval).map (fun stS => fcoinExecSt S κ C stS s₀) := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      fcoin, IdealFunctionality.toProtocol, fcoinExecSt, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, s₀]
    rfl
  have hinitX (c : Bool) : (execMachine (fcoinFixed c).toProtocol S κ C).init.eval =
      ((S κ C).init.eval).map (fun stS => fcoinFixedExecSt S c κ C stS s₀) := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      fcoinFixed, IdealFunctionality.toProtocol, fcoinFixedExecSt, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, s₀]
    rfl
  simp only [exec, Machine.eval_run_eq_bind_closeEval, hinitF, hinitX, PMF.bind_map,
    Function.comp_def]
  pmf_swap with stS
  exact eval_execMachine_fcoin_runFrom_eq S κ C (Z κ z) stS s₀ rfl

/-! ### Plain-model three-message two-party coin-tossing schemes -/

/-- Network queries for a plain-model three-message (party `0` -> party `1` -> party `0`)
two-party coin-tossing protocol: reading and delivering each of the three protocol messages. -/
inductive PlainCoinTossNetQ (M1 M2 M3 : Type) : Type
  | readM1
  | deliverM1 (m1 : M1)
  | readM2
  | deliverM2 (m2 : M2)
  | readM3
  | deliverM3 (m3 : M3)
  deriving DecidableEq, Repr

/-- Network responses for a plain-model three-message two-party coin-tossing protocol. -/
inductive PlainCoinTossNetR (M1 M2 M3 : Type) : Type
  | msg1 (m1 : Option M1)
  | msg2 (m2 : Option M2)
  | msg3 (m3 : Option M3)
  | ack
  deriving DecidableEq, Repr

/-- Local state of honest party `0` in a plain-model three-message coin-tossing protocol. -/
inductive CoinParty0State (M1 M3 St0 : Type) : Type
  | idle
  | sentM1 (m1 : M1) (st0 : St0)
  | done (m1 : M1) (m3 : M3) (out0 : CoinTossOutput)
  deriving DecidableEq, Repr

/-- Local state of honest party `1` in a plain-model three-message coin-tossing protocol. -/
inductive CoinParty1State (M2 St1 : Type) : Type
  | idle
  | waitingM1
  | sentM2 (m2 : M2) (st1 : St1)
  | done (m2 : M2) (out1 : CoinTossOutput)
  deriving DecidableEq, Repr

/-- A simulator for the dummy adversary of a plain-model three-message coin-tossing protocol
against `fcoin`. -/
abbrev PlainCoinTossSim (M1 M2 M3 : Type) : Type 1 :=
  FcoinAdversary (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ M1 M2 M3))
    (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3))

/-- A plain-model three-message two-party coin-tossing protocol (`0` -> `1` -> `0`) with no setup:
- `round1 kappa`: party `0` produces first message `m1` and private state `st0`;
- `round2 kappa m1`: party `1` produces reply `m2` and private state `st1`;
- `round3 kappa st0 m2`: party `0` produces final message `m3` and local output `out0`;
- `finish1 kappa st1 m3`: party `1` computes local output `out1`. -/
structure PlainCoinTossScheme (M1 M2 M3 St0 St1 : Type) : Type where
  /-- Party `0`'s round-1 message and private-state sampler. -/
  round1 : ℕ → ProbComp (M1 × St0)
  /-- Party `1`'s round-2 response and private-state sampler. -/
  round2 : ℕ → M1 → ProbComp (M2 × St1)
  /-- Party `0`'s round-3 message and local-output sampler. -/
  round3 : ℕ → St0 → M2 → ProbComp (M3 × CoinTossOutput)
  /-- Party `1`'s finalization output sampler. -/
  finish1 : ℕ → St1 → M3 → ProbComp CoinTossOutput

namespace PlainCoinTossScheme

variable {M1 M2 M3 St0 St1 : Type} [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]

/-- Polynomial call budgets `(p1, p2, p3, pF)` for the four round algorithms of `scheme`. -/
structure IsPolyBounded (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (p1 p2 p3 pF : Polynomial ℕ) : Prop where
  /-- Call budget for `round1`. -/
  round1 : ∀ κ, (scheme.round1 κ).IsQueryBounded (p1.eval κ)
  /-- Call budget for `round2`. -/
  round2 : ∀ κ m1, (scheme.round2 κ m1).IsQueryBounded (p2.eval κ)
  /-- Call budget for `round3`. -/
  round3 : ∀ κ st0 m2, (scheme.round3 κ st0 m2).IsQueryBounded (p3.eval κ)
  /-- Call budget for `finish1`. -/
  finish1 : ∀ κ st1 m3, (scheme.finish1 κ st1 m3).IsQueryBounded (pF.eval κ)

/-- Standalone honest agreement experiment at security parameter `kappa`: runs all four steps
honestly and returns `true` iff both parties output the same coin bit `.coin b` (not `.abort`). -/
@[expose] noncomputable def agreeGame (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) : Game :=
  ProbComp.eval do
    let (m1, st0) ← scheme.round1 κ
    let (m2, st1) ← scheme.round2 κ m1
    let (m3, out0) ← scheme.round3 κ st0 m2
    let out1 ← scheme.finish1 κ st1 m3
    return match out0, out1 with
      | .coin b0, .coin b1 => decide (b0 = b1)
      | _, _ => false

/-- Honest agreement probability: probability that an honest execution terminates with both parties
outputting the same coin bit at security parameter `kappa`. -/
@[expose] noncomputable def agreeProb (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) : ℝ≥0 :=
  Game.succProbability (scheme.agreeGame κ)

/-- Perfect completeness: honest parties agree on a non-abort coin output with probability `1` at
every security parameter. -/
@[expose] def PerfectlyComplete (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1) : Prop :=
  ∀ κ, scheme.agreeProb κ = 1

/-- Compile a `PlainCoinTossScheme` into a two-party UC `Protocol` in the plain model (no setup):
honest parties maintain independent local states `CoinParty0State` and `CoinParty1State`; messages
from an honest sender must match the posted message, while messages from a corrupted sender may be
injected arbitrarily by the adversary. -/
@[expose] def toProtocol (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1) :
    Protocol 2 CoinTossInput CoinTossOutput
      (PlainCoinTossNetQ M1 M2 M3) (PlainCoinTossNetR M1 M2 M3) := fun κ C => {
  State := CoinParty0State M1 M3 St0 × CoinParty1State M2 St1
  init := pure (.idle, .idle)
  handle q s :=
    match q with
    | .inl (i, x) =>
      if i = 0 then
        if (0 : Fin 2) ∈ C then pure (none, s)
        else match x, s.1 with
          | .toss, .idle => do
            let r ← ProbOracleComp.sample (scheme.round1 κ)
            return (none, (.sentM1 r.1 r.2, s.2))
          | .query, .done _ _ out0 => pure (some out0, s)
          | _, _ => pure (none, s)
      else
        if (1 : Fin 2) ∈ C then pure (none, s)
        else match x, s.2 with
          | .toss, .idle => pure (none, (s.1, .waitingM1))
          | .query, .done _ out1 => pure (some out1, s)
          | _, _ => pure (none, s)
    | .inr netQ =>
      match netQ with
      | .readM1 => match s.1 with
        | .sentM1 m1 _ => pure (.msg1 (some m1), s)
        | .done m1 _ _ => pure (.msg1 (some m1), s)
        | .idle => pure (.msg1 none, s)
      | .deliverM1 m1 =>
        if (1 : Fin 2) ∈ C then pure (.ack, s)
        else match s.2 with
          | .waitingM1 =>
            if (0 : Fin 2) ∈ C then do
              let r ← ProbOracleComp.sample (scheme.round2 κ m1)
              return (.ack, (s.1, .sentM2 r.1 r.2))
            else match s.1 with
              | .sentM1 m1' _ =>
                if m1 = m1' then do
                  let r ← ProbOracleComp.sample (scheme.round2 κ m1)
                  return (.ack, (s.1, .sentM2 r.1 r.2))
                else pure (.ack, s)
              | .done m1' _ _ =>
                if m1 = m1' then do
                  let r ← ProbOracleComp.sample (scheme.round2 κ m1)
                  return (.ack, (s.1, .sentM2 r.1 r.2))
                else pure (.ack, s)
              | .idle => pure (.ack, s)
          | _ => pure (.ack, s)
      | .readM2 => match s.2 with
        | .sentM2 m2 _ => pure (.msg2 (some m2), s)
        | .done m2 _ => pure (.msg2 (some m2), s)
        | _ => pure (.msg2 none, s)
      | .deliverM2 m2 =>
        if (0 : Fin 2) ∈ C then pure (.ack, s)
        else match s.1 with
          | .sentM1 m1 st0 =>
            if (1 : Fin 2) ∈ C then do
              let r ← ProbOracleComp.sample (scheme.round3 κ st0 m2)
              return (.ack, (.done m1 r.1 r.2, s.2))
            else match s.2 with
              | .sentM2 m2' _ =>
                if m2 = m2' then do
                  let r ← ProbOracleComp.sample (scheme.round3 κ st0 m2)
                  return (.ack, (.done m1 r.1 r.2, s.2))
                else pure (.ack, s)
              | .done m2' _ =>
                if m2 = m2' then do
                  let r ← ProbOracleComp.sample (scheme.round3 κ st0 m2)
                  return (.ack, (.done m1 r.1 r.2, s.2))
                else pure (.ack, s)
              | _ => pure (.ack, s)
          | _ => pure (.ack, s)
      | .readM3 => match s.1 with
        | .done _ m3 _ => pure (.msg3 (some m3), s)
        | _ => pure (.msg3 none, s)
      | .deliverM3 m3 =>
        if (1 : Fin 2) ∈ C then pure (.ack, s)
        else match s.2 with
          | .sentM2 m2 st1 =>
            if (0 : Fin 2) ∈ C then do
              let out1 ← ProbOracleComp.sample (scheme.finish1 κ st1 m3)
              return (.ack, (s.1, .done m2 out1))
            else match s.1 with
              | .done _ m3' _ =>
                if m3 = m3' then do
                  let out1 ← ProbOracleComp.sample (scheme.finish1 κ st1 m3)
                  return (.ack, (s.1, .done m2 out1))
                else pure (.ack, s)
              | _ => pure (.ack, s)
          | _ => pure (.ack, s) }

/-- If `scheme` has polynomial call budgets `p1, p2, p3, pF`, then `scheme.toProtocol` has
polynomial call budget `p1 + p2 + p3 + pF`. -/
theorem toProtocol_polyBounded {scheme : PlainCoinTossScheme M1 M2 M3 St0 St1}
    {p1 p2 p3 pF : Polynomial ℕ} (h : scheme.IsPolyBounded p1 p2 p3 pF) :
    scheme.toProtocol.PolyBounded (p1 + p2 + p3 + pF) := fun κ C => by
  simp only [Polynomial.eval_add]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q ⟨s0, s1⟩ => ?_⟩
  have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
  have hsample {α β : Type} {p : ProbComp α} {f : α → β} {n : ℕ} (hp : p.IsQueryBounded n)
      (hn : n ≤ p1.eval κ + p2.eval κ + p3.eval κ + pF.eval κ) :
      OracleComp.IsQueryBounded
        (ProbOracleComp.sample (spec := OracleSpec.empty) p >>= fun r => pure (f r))
        (p1.eval κ + p2.eval κ + p3.eval κ + pF.eval κ) :=
    ((Machine.isQueryBounded_sample hp).bind fun r =>
      OracleComp.IsCostBounded.pure (f r) 0).mono (by omega)
  have hite {P : Prop} [Decidable P] {α : Type}
      {p : ProbOracleComp OracleSpec.empty α} {a : α}
      (hp : OracleComp.IsQueryBounded p (p1.eval κ + p2.eval κ + p3.eval κ + pF.eval κ)) :
      OracleComp.IsQueryBounded (if P then p else pure a)
        (p1.eval κ + p2.eval κ + p3.eval κ + pF.eval κ) := by
    split_ifs
    · exact hp
    · exact OracleComp.IsCostBounded.pure _ _
  rcases q with ⟨i, x⟩ | netQ
  · fin_cases i
    · by_cases h0 : (0 : Fin 2) ∈ C <;> [skip; cases x <;> cases s0] <;>
        simp only [toProtocol, StateT.run, h0, ↓reduceIte] <;>
        first
        | exact hsample (h.round1 κ) (by omega)
        | exact OracleComp.IsCostBounded.pure _ _
    · by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; cases x <;> cases s1] <;>
        simp only [toProtocol, StateT.run, h10, h1, ↓reduceIte] <;>
        exact OracleComp.IsCostBounded.pure _ _
  · cases netQ with
    | readM1 | readM3 => cases s0 <;> exact OracleComp.IsCostBounded.pure _ _
    | readM2 => cases s1 <;> exact OracleComp.IsCostBounded.pure _ _
    | deliverM1 m1 =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [toProtocol, StateT.run, h1, ↓reduceIte]
      · exact OracleComp.IsCostBounded.pure _ _
      · cases s1 with
        | waitingM1 =>
          by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
          · exact hsample (h.round2 κ m1) (by omega)
          · cases s0 <;> dsimp only <;> first
              | exact hite (hsample (h.round2 κ m1) (by omega))
              | exact OracleComp.IsCostBounded.pure _ _
        | _ => exact OracleComp.IsCostBounded.pure _ _
    | deliverM2 m2 =>
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [toProtocol, StateT.run, h0, ↓reduceIte]
      · exact OracleComp.IsCostBounded.pure _ _
      · cases s0 with
        | sentM1 m1 st0 =>
          by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
          · exact hsample (h.round3 κ st0 m2) (by omega)
          · cases s1 <;> dsimp only <;> first
              | exact hite (hsample (h.round3 κ st0 m2) (by omega))
              | exact OracleComp.IsCostBounded.pure _ _
        | _ => exact OracleComp.IsCostBounded.pure _ _
    | deliverM3 m3 =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [toProtocol, StateT.run, h1, ↓reduceIte]
      · exact OracleComp.IsCostBounded.pure _ _
      · cases s1 with
        | sentM2 m2 st1 =>
          by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
          · exact hsample (h.finish1 κ st1 m3) (by omega)
          · cases s0 <;> dsimp only <;> first
              | exact hite (hsample (h.finish1 κ st1 m3) (by omega))
              | exact OracleComp.IsCostBounded.pure _ _
        | _ => exact OracleComp.IsCostBounded.pure _ _

end PlainCoinTossScheme

end Cslib.Crypto.Protocols.UC
