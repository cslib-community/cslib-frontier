/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.PullAdvance
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Concrete Step Budgets, Game Transport, and Fuel Sharpness for `PullAdvance`

This module develops concrete call/query preservation, fuel-indexed `advance`-stepping semantics,
`{Resource : Type*}`-general `Game.IndistinguishableWithin` transfers, and exact `= 1` fuel and
coin-collapse separations for `CslibFrontier/Crypto/Protocols/UC/PullAdvance.lean` (toward
`#11047`; all definitions and bounds are library infrastructure rather than a cited theorem).

## Main definitions

* `Cslib.Crypto.Protocols.UC.advanceRunFrom`, `Cslib.Crypto.Protocols.UC.advanceExec`:
  fuel-indexed pull-stepping execution of a closed `Machine` or `UC.exec` via `advance`.
* `Cslib.Crypto.Protocols.UC.ucPullAdvanceGame`,
  `Cslib.Crypto.Protocols.UC.ucPullAdvanceTimeoutGame`: `Game` adapters for `advanceExec` output
  and timeout indicator (`Option.isNone`).
* `Cslib.Crypto.Protocols.UC.pullQueryChainProto`, `Cslib.Crypto.Protocols.UC.pullQueryChainEnv`,
  `Cslib.Crypto.Protocols.UC.pullCoinChainEnv`, `Cslib.Crypto.Protocols.UC.pullCoinPlusQueryEnv`:
  concrete `q`-query and `k`-coin-flip separation witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.mem_support_advance_wait_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.mem_support_advance_wait_isQueryBounded_total`: pointwise external
  query and total-call budget consumption across `advance` `.wait` continuations.
* `Cslib.Crypto.Protocols.UC.eval_advanceRunFrom_eq_closeProgram_of_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.eval_advanceExec_eq_exec_of_isQueryBounded`: exact distributional
  equivalence between `advanceExec` and `UC.exec` once `fuel` covers the external query bound.
* `Cslib.Crypto.Protocols.UC.eval_advanceRunFrom_some_mono`,
  `Cslib.Crypto.Protocols.UC.eval_advanceRunFrom_some_le_add_none`,
  `Cslib.Crypto.Protocols.UC.advantage_ucPullAdvanceGame_le_timeout`: fuel monotonicity and
  exact two-fuel truncation bound by the earlier timeout probability.
* `Cslib.Crypto.Protocols.UC.ucPullAdvanceGame_indistinguishableWithin_ucGame`,
  `Cslib.Crypto.Protocols.UC.ucPullAdvanceGame_indistinguishableWithin_of_ucGame`,
  `Cslib.Crypto.Protocols.UC.ucPullAdvanceGame_indistinguishableWithin_twoFuel`,
  `Cslib.Crypto.Protocols.UC.ucPullAdvanceGame_indistinguishableWithin_of_ucWithinCalls`:
  `{Resource : Type*}`-general game and UC emulation transfers.
* `Cslib.Crypto.Protocols.UC.eval_ucPullAdvanceGame_pullQueryChain_lt`,
  `Cslib.Crypto.Protocols.UC.advantage_ucPullAdvance_pullQueryChain_eq_one`,
  `Cslib.Crypto.Protocols.UC.eval_ucPullAdvanceGame_pullCoinChain_eq_pure_true`,
  `Cslib.Crypto.Protocols.UC.advantage_ucPullAdvance_pullCoinPlusQuery_eq_one`: exact `= 1`
  `q`-vs-`(q - 1)` fuel threshold and `0`-cost coin-collapse separations.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Query/call budget preservation and coin-flip collapse across `advance` -/

/-- Whenever `prog` makes at most `n` external queries and `advance prog` can suspend at
`CompStep.wait q cont`, at least `1` query budget unit was consumed (`1 ≤ n`) and every
continuation `cont r` makes at most `n - 1` external queries. -/
theorem mem_support_advance_wait_isQueryBounded {ι : Type} {spec : ι → Type} {α : Type}
    {prog : ProbOracleComp spec α} {n : ℕ} (hprog : prog.IsQueryBounded n)
    {q : ι} {cont : spec q → ProbOracleComp spec α}
    (hmem : CompStep.wait q cont ∈ (advance prog).eval.support) :
    1 ≤ n ∧ ∀ r, ProbOracleComp.IsQueryBounded (cont r) (n - 1) := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp only [advance_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hmem
    cases hmem
  | query_bind u k ih =>
    rcases u with m | q'
    · have hk : ∀ a, ProbOracleComp.IsQueryBounded (k a) n := fun a => by
        simpa [pure_bind, ProbOracleComp.IsQueryBounded] using
          (OracleComp.IsCostBounded.liftBind_iff.mp hprog).2 a
      change CompStep.wait q cont ∈
          (ProbComp.unifFin m >>= fun a => advance (k a)).eval.support at hmem
      simp only [ProbComp.eval_bind, PMF.support_bind, Set.mem_iUnion] at hmem
      rcases hmem with ⟨a, _, ha⟩
      exact ih a (hk a) ha
    · obtain ⟨hle, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
      simp only [Sum.elim_inr] at hle hk
      change CompStep.wait q cont ∈ (pure (.wait q' k) : ProbComp _).eval.support at hmem
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hmem
      cases hmem
      refine ⟨hle, fun r => ?_⟩
      simpa [pure_bind, ProbOracleComp.IsQueryBounded] using hk r

/-- Total-call analogue of `mem_support_advance_wait_isQueryBounded`: if `prog` makes at most `n`
total calls (`OracleComp.IsQueryBounded`), then every supported `CompStep.wait` continuation makes
at most `n - 1` total calls with `1 ≤ n`. -/
theorem mem_support_advance_wait_isQueryBounded_total {ι : Type} {spec : ι → Type} {α : Type}
    {prog : ProbOracleComp spec α} {n : ℕ} (hprog : OracleComp.IsQueryBounded prog n)
    {q : ι} {cont : spec q → ProbOracleComp spec α}
    (hmem : CompStep.wait q cont ∈ (advance prog).eval.support) :
    1 ≤ n ∧ ∀ r, OracleComp.IsQueryBounded (cont r) (n - 1) := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp only [advance_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hmem
    cases hmem
  | query_bind u k ih =>
    rcases u with m | q'
    · have hk : ∀ a, OracleComp.IsQueryBounded (k a) (n - 1) := fun a => by
        simpa [pure_bind, OracleComp.IsQueryBounded] using
          (OracleComp.IsCostBounded.liftBind_iff.mp hprog).2 a
      change CompStep.wait q cont ∈
          (ProbComp.unifFin m >>= fun a => advance (k a)).eval.support at hmem
      simp only [ProbComp.eval_bind, PMF.support_bind, Set.mem_iUnion] at hmem
      rcases hmem with ⟨a, _, ha⟩
      obtain ⟨h1, hcont⟩ := ih a ((hk a).mono (Nat.sub_le n 1)) ha
      exact ⟨h1, hcont⟩
    · obtain ⟨hle, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
      change CompStep.wait q cont ∈ (pure (.wait q' k) : ProbComp _).eval.support at hmem
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hmem
      cases hmem
      refine ⟨hle, fun r => ?_⟩
      simpa [pure_bind, OracleComp.IsQueryBounded] using hk r

/-- Advancing a sampled computation `ProbOracleComp.sample coin >>= cont` evaluates the `ProbComp`
coin sample first and then advances `cont` without consuming external query budget. -/
theorem advance_sample_bind {ι : Type} {spec : ι → Type} {α β : Type}
    (coin : ProbComp β) (cont : β → ProbOracleComp spec α) :
    advance (ProbOracleComp.sample coin >>= cont) = coin >>= fun b => advance (cont b) := by
  induction coin using OracleComp.induction with
  | pure b => rfl
  | query_bind k f ih =>
    change advance (PFunctor.FreeM.bind (OracleComp.query (.inl k))
        fun a => ProbOracleComp.sample (f a) >>= cont) = _
    rw [advance_sample]
    change (ProbComp.unifFin k >>= fun a => advance (ProbOracleComp.sample (f a) >>= cont)) =
      (ProbComp.unifFin k >>= fun a => f a >>= fun b => advance (cont b))
    exact bind_congr fun a => ih a

/-! ### Fuel-indexed `advance`-stepping execution (`advanceRunFrom` and `advanceExec`) -/

/-- Fuel-indexed `advance`-stepping execution of a closed machine `M` from `prog` and state `s`.
Private coin flips inside `advance prog` consume `0` fuel, while each external `CompStep.wait`
query consumes `1` fuel unit. Returning `.none` indicates fuel exhaustion. -/
@[expose] def advanceRunFrom {ιE : Type} {E : ιE → Type} (M : Machine OracleSpec.empty E)
    {α : Type} : ℕ → ProbOracleComp E α → M.State → ProbComp (Option α × M.State)
  | 0, prog, s => do
    match ← advance prog with
    | .done a => pure (some a, s)
    | .wait _ _ => pure (none, s)
  | fuel + 1, prog, s => do
    match ← advance prog with
    | .done a => pure (some a, s)
    | .wait q cont => do
      let y ← Machine.closeProgram ((M.handle q).run s)
      advanceRunFrom M fuel (cont y.1) y.2

private theorem closeProgram_advanceRunFrom_eq_runFrom_step {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) {α : Type} (fuel : ℕ) (prog : ProbOracleComp E α)
    (s : M.State)
    (hstep : ∀ q cont, CompStep.wait q cont ∈ (advance prog).eval.support →
      ∀ y : E q × M.State,
        ProbComp.eval (Prod.fst <$> advanceRunFrom M fuel (cont y.1) y.2) =
          ProbComp.eval ((some ∘ Prod.fst) <$>
            Machine.closeProgram (M.runFrom (cont y.1) y.2))) :
    ProbComp.eval (Prod.fst <$> advanceRunFrom M (fuel + 1) prog s) =
      ProbComp.eval ((some ∘ Prod.fst) <$> Machine.closeProgram (M.runFrom prog s)) := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp only [advanceRunFrom, advance_pure, pure_bind, Machine.runFrom_pure,
      Machine.closeProgram_pure, map_pure, Function.comp_apply]
  | query_bind u k ih =>
    rcases u with m | q
    · dsimp only [advanceRunFrom]
      erw [advance_sample, machine_runFrom_sample]
      rw [bind_assoc, map_bind, Machine.closeProgram_bind, Machine.closeProgram_sample, map_bind]
      simp only [ProbComp.eval_bind]
      refine congrArg ((ProbComp.unifFin m).eval.bind) (funext fun a => ih a fun q cont ha => ?_)
      refine hstep q cont ?_
      change CompStep.wait q cont ∈ (ProbComp.unifFin m >>= fun x => advance (k x)).eval.support
      simp only [ProbComp.eval_bind, PMF.support_bind, Set.mem_iUnion]
      exact ⟨a, by simp [PMF.mem_support_iff, ProbComp.eval_unifFin,
        Cslib.Probability.PMF.uniformOfFintype_apply], ha⟩
    · have hcont := hstep q k (by
        change CompStep.wait q k ∈ (pure (.wait q k) : ProbComp _).eval.support
        simp [ProbComp.eval_pure])
      dsimp only [advanceRunFrom]
      erw [advance_query, pure_bind, map_bind, PFunctor.FreeM.bind_eq_bind,
        show (OracleComp.query (spec := probOracleSpec E) (.inr q) >>= k) =
          (ProbOracleComp.query q >>= k) from rfl,
        Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
      simp only [ProbComp.eval_bind]
      exact congrArg ((Machine.closeProgram ((M.handle q).run s)).eval.bind) (funext hcont)

private theorem closeProgram_advanceRunFrom_zero_of_isQueryBounded {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) {α : Type} (prog : ProbOracleComp E α)
    (hprog : prog.IsQueryBounded 0) (s : M.State) :
    ProbComp.eval (Prod.fst <$> advanceRunFrom M 0 prog s) =
      ProbComp.eval ((some ∘ Prod.fst) <$> Machine.closeProgram (M.runFrom prog s)) := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp only [advanceRunFrom, advance_pure, pure_bind, Machine.runFrom_pure,
      Machine.closeProgram_pure, map_pure, Function.comp_apply]
  | query_bind u k ih =>
    rcases u with m | q
    · have hk : ∀ a, ProbOracleComp.IsQueryBounded (k a) 0 := fun a => by
        simpa [pure_bind, ProbOracleComp.IsQueryBounded] using
          (OracleComp.IsCostBounded.liftBind_iff.mp hprog).2 a
      dsimp only [advanceRunFrom]
      erw [advance_sample]
      rw [bind_assoc, map_bind]
      erw [machine_runFrom_sample]
      rw [Machine.closeProgram_bind, Machine.closeProgram_sample, map_bind]
      simp only [ProbComp.eval_bind]
      exact congrArg ((ProbComp.unifFin m).eval.bind) (funext fun a => ih a (hk a))
    · have hle := (OracleComp.IsCostBounded.liftBind_iff.mp hprog).1
      simp only [Sum.elim_inr] at hle
      omega

/-- Exact distributional equality between `advanceRunFrom M fuel prog s` (projected to `Option α`)
and `some ∘ Prod.fst <$> Machine.closeProgram (M.runFrom prog s)` whenever `prog` makes at most `q`
external queries and `q ≤ fuel`. -/
theorem eval_advanceRunFrom_eq_closeProgram_of_isQueryBounded {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) {α : Type} (q fuel : ℕ)
    (prog : ProbOracleComp E α) (hprog : prog.IsQueryBounded q) (hq : q ≤ fuel)
    (s : M.State) :
    ProbComp.eval (Prod.fst <$> advanceRunFrom M fuel prog s) =
      ProbComp.eval ((some ∘ Prod.fst) <$> Machine.closeProgram (M.runFrom prog s)) := by
  induction fuel generalizing q prog s with
  | zero =>
    have hq0 : q = 0 := by omega
    subst hq0
    exact closeProgram_advanceRunFrom_zero_of_isQueryBounded M prog hprog s
  | succ fuel ih =>
    refine closeProgram_advanceRunFrom_eq_runFrom_step M fuel prog s fun _ cont hmem y => ?_
    obtain ⟨_, hcont⟩ := mem_support_advance_wait_isQueryBounded hprog hmem
    exact ih (q - 1) (cont y.1) (hcont y.1) (by omega) y.2

private theorem eval_advanceRunFrom_step_of_mem_le {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) {α : Type} (f₁ f₂ : ℕ) (prog : ProbOracleComp E α)
    (s : M.State)
    (hstep : ∀ q cont, CompStep.wait q cont ∈ (advance prog).eval.support →
      ∀ y : E q × M.State,
        ∀ a : α, ProbComp.eval (Prod.fst <$> advanceRunFrom M f₁ (cont y.1) y.2) (some a) ≤
          ProbComp.eval (Prod.fst <$> advanceRunFrom M f₂ (cont y.1) y.2) (some a)) :
    ∀ a : α, ProbComp.eval (Prod.fst <$> advanceRunFrom M (f₁ + 1) prog s) (some a) ≤
      ProbComp.eval (Prod.fst <$> advanceRunFrom M (f₂ + 1) prog s) (some a) := by
  intro a
  rw [ProbComp.eval_map, ProbComp.eval_map]
  simp only [advanceRunFrom, ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply]
  refine tsum_le_tsum fun st => ?_
  rcases st with x | ⟨q, cont⟩
  · exact le_rfl
  · by_cases hmem : CompStep.wait q cont ∈ (advance prog).eval.support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      simp only [ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply]
      refine tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
      simpa only [ProbComp.eval_map] using hstep q cont hmem y a
    · have h0 : (advance prog).eval (CompStep.wait q cont) = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hmem
      simp [h0]

/-- Fuel monotonicity for `advanceRunFrom`: increasing fuel never decreases the halting output
probability of `some a`. -/
theorem eval_advanceRunFrom_some_mono {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) {α : Type} {f₁ f₂ : ℕ} (hle : f₁ ≤ f₂)
    (prog : ProbOracleComp E α) (s : M.State) (a : α) :
    ProbComp.eval (Prod.fst <$> advanceRunFrom M f₁ prog s) (some a) ≤
      ProbComp.eval (Prod.fst <$> advanceRunFrom M f₂ prog s) (some a) := by
  induction f₁ generalizing f₂ prog s a with
  | zero =>
    cases f₂ with
    | zero => exact le_rfl
    | succ f₂ =>
      rw [ProbComp.eval_map, ProbComp.eval_map]
      simp only [advanceRunFrom, ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply]
      refine tsum_le_tsum fun st => ?_
      rcases st with x | ⟨q, cont⟩
      · exact le_rfl
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        simp [ProbComp.eval_pure]
  | succ f₁ ih =>
    obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by omega⟩
    exact eval_advanceRunFrom_step_of_mem_le M f₁ f₂' prog s
      (fun _ _ _ y a' => ih (by omega) _ y.2 a') a

private theorem eval_some_le_add_none_of_mono {α : Type} [Finite α]
    {d₁ d₂ : PMF (Option α)} (hmono : ∀ a, d₁ (some a) ≤ d₂ (some a)) (a : α) :
    d₂ (some a) ≤ d₁ (some a) + d₁ none := by
  classical
  let := Fintype.ofFinite α
  have hsum₂ : d₂ none + ∑ x : α, d₂ (some x) = 1 := by
    simpa [Fintype.sum_option, add_comm] using d₂.tsum_coe
  have hsum₁ : d₁ none + ∑ x : α, d₁ (some x) = 1 := by
    simpa [Fintype.sum_option, add_comm] using d₁.tsum_coe
  have hrest : ∑ x ∈ Finset.univ.erase a, d₁ (some x) ≤
      ∑ x ∈ Finset.univ.erase a, d₂ (some x) :=
    Finset.sum_le_sum fun x _ => hmono x
  have hs₁ : d₁ (some a) + ∑ x ∈ Finset.univ.erase a, d₁ (some x) = ∑ x : α, d₁ (some x) :=
    Finset.add_sum_erase Finset.univ (fun x => d₁ (some x)) (Finset.mem_univ a)
  have hs₂ : d₂ (some a) + ∑ x ∈ Finset.univ.erase a, d₂ (some x) = ∑ x : α, d₂ (some x) :=
    Finset.add_sum_erase Finset.univ (fun x => d₂ (some x)) (Finset.mem_univ a)
  have hle : d₂ (some a) + ∑ x ∈ Finset.univ.erase a, d₁ (some x) ≤ 1 := by
    calc
      d₂ (some a) + ∑ x ∈ Finset.univ.erase a, d₁ (some x)
          ≤ d₂ (some a) + ∑ x ∈ Finset.univ.erase a, d₂ (some x) := by gcongr
      _ = ∑ x : α, d₂ (some x) := hs₂
      _ ≤ d₂ none + ∑ x : α, d₂ (some x) := le_add_self
      _ = 1 := hsum₂
  have hdiff : d₂ (some a) + ∑ x ∈ Finset.univ.erase a, d₁ (some x) ≤
      (d₁ none + d₁ (some a)) + ∑ x ∈ Finset.univ.erase a, d₁ (some x) := by
    rw [add_assoc, hs₁, hsum₁]
    exact hle
  have hfin : (∑ x ∈ Finset.univ.erase a, d₁ (some x)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (by rw [← hsum₁, ← hs₁]; exact le_trans le_add_self le_add_self)
  exact le_trans (ENNReal.le_of_add_le_add_right hfin hdiff) (by rw [add_comm])

/-- Two-fuel truncation bound for `advanceRunFrom`: for any `f₁ ≤ f₂` and finite output type `α`,
increasing fuel increases the probability of `some a` by at most the earlier timeout probability
`Pr[advanceRunFrom f₁ = none]`. -/
theorem eval_advanceRunFrom_some_le_add_none {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) {α : Type} [Finite α]
    {f₁ f₂ : ℕ} (hle : f₁ ≤ f₂) (prog : ProbOracleComp E α) (s : M.State) (a : α) :
    ProbComp.eval (Prod.fst <$> advanceRunFrom M f₂ prog s) (some a) ≤
      ProbComp.eval (Prod.fst <$> advanceRunFrom M f₁ prog s) (some a) +
        ProbComp.eval (Prod.fst <$> advanceRunFrom M f₁ prog s) none :=
  eval_some_le_add_none_of_mono
    (fun x => eval_advanceRunFrom_some_mono M hle prog s x) a

/-- Fuel-indexed `advance`-stepping UC execution experiment matching
`eval_exec_eq_bind_closeProgram`. -/
@[expose] noncomputable def advanceExec {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (fuel : ℕ) (κ : ℕ) (z : List Bool) : ProbComp (Option Bool) := do
  let sA ← (A κ C).init
  let sP ← (π κ C).init
  Prod.fst <$> advanceRunFrom (execMachine π A κ C) fuel (Z κ z) (sA, sP)

/-- Exact distributional equality between `(·.getD false) <$> advanceExec ... fuel` and
`UC.exec` whenever `Z κ z` makes at most `q` external queries and `q ≤ fuel`. -/
theorem eval_advanceExec_eq_exec_of_isQueryBounded {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    {q fuel : ℕ} (κ : ℕ) (z : List Bool)
    (hZ : (Z κ z).IsQueryBounded q) (hq : q ≤ fuel) :
    ((·.getD false) <$> advanceExec π A C Z fuel κ z).eval = (exec π A C Z κ z).eval := by
  rw [eval_exec_eq_bind_closeProgram]
  dsimp only [advanceExec]
  simp only [ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
  refine congrArg ((A κ C).init.eval.bind) (funext fun sA => ?_)
  refine congrArg ((π κ C).init.eval.bind) (funext fun sP => ?_)
  have heq := eval_advanceRunFrom_eq_closeProgram_of_isQueryBounded
    (execMachine π A κ C) q fuel (Z κ z) hZ hq (sA, sP)
  have heq' : PMF.map (Option.getD · false)
      (ProbComp.eval (Prod.fst <$> advanceRunFrom (execMachine π A κ C) fuel
        (Z κ z) (sA, sP))) =
      PMF.map (Option.getD · false)
        (ProbComp.eval ((some ∘ Prod.fst) <$> Machine.closeProgram
          ((execMachine π A κ C).runFrom (Z κ z) (sA, sP)))) := congrArg (PMF.map _) heq
  simpa only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, Option.getD_some] using heq'

/-- Zero timeout probability for `advanceExec` whenever `q ≤ fuel` and `(Z κ z).IsQueryBounded q`.
-/
theorem eval_advanceExec_none_eq_zero_of_isQueryBounded {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    {q fuel : ℕ} (κ : ℕ) (z : List Bool)
    (hZ : (Z κ z).IsQueryBounded q) (hq : q ≤ fuel) :
    (advanceExec π A C Z fuel κ z).eval none = 0 := by
  dsimp only [advanceExec]
  simp only [ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun sA => mul_eq_zero.mpr (.inr ?_)
  refine tsum_eq_zero_iff.mpr fun sP => mul_eq_zero.mpr (.inr ?_)
  have heq := eval_advanceRunFrom_eq_closeProgram_of_isQueryBounded
    (execMachine π A κ C) q fuel (Z κ z) hZ hq (sA, sP)
  rw [heq]
  simp [ProbComp.eval_map, PMF.map_apply]

/-- `Game` adapter evaluating `advanceExec` with `Option.getD · false` truncation at fuel `fuel κ`.
-/
@[expose] noncomputable def ucPullAdvanceGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → ℕ) (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  ((·.getD false) <$> advanceExec π A test.corrupted test.env (fuel κ) κ test.aux).eval

/-- `Game` adapter evaluating the timeout indicator `Option.isNone` of `advanceExec` at `fuel κ`.
-/
@[expose] noncomputable def ucPullAdvanceTimeoutGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → ℕ) (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (Option.isNone <$> advanceExec π A test.corrupted test.env (fuel κ) κ test.aux).eval

private theorem eval_advanceExec_some_mono {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    {f₁ f₂ : ℕ} (hle : f₁ ≤ f₂) (κ : ℕ) (z : List Bool) (b : Bool) :
    (advanceExec π A C Z f₁ κ z).eval (some b) ≤
      (advanceExec π A C Z f₂ κ z).eval (some b) := by
  dsimp only [advanceExec]
  simp only [ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_le_tsum fun sA => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun sP => mul_le_mul_of_nonneg_left
      (eval_advanceRunFrom_some_mono (execMachine π A κ C) hle (Z κ z) (sA, sP) b)
      zero_le)
    zero_le

private theorem ucPullAdvanceGame_apply_true {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → ℕ) (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) :
    (ucPullAdvanceGame π A fuel test κ) true =
      (advanceExec π A test.corrupted test.env (fuel κ) κ test.aux).eval (some true) := by
  dsimp only [ucPullAdvanceGame]
  simp only [ProbComp.eval_map, PMF.map_apply]
  rw [tsum_eq_single (some true)]
  · simp
  · intro x hx
    rcases x with _ | b <;> simp_all

/-- Two-fuel `Game.advantage` truncation bound for `ucPullAdvanceGame`: increasing fuel from `f₁` to
`f₂` changes the output distribution by at most `Game.succProbability` of the earlier timeout
game `ucPullAdvanceTimeoutGame`. -/
theorem advantage_ucPullAdvanceGame_le_timeout {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (f₁ f₂ : ℕ → ℕ) (hle : ∀ κ, f₁ κ ≤ f₂ κ) (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) :
    Game.advantage (ucPullAdvanceGame π A f₁ test κ) (ucPullAdvanceGame π A f₂ test κ) ≤
      Game.succProbability (ucPullAdvanceTimeoutGame π A f₁ test κ) := by
  have hs : ∀ b, (advanceExec π A test.corrupted test.env (f₁ κ) κ test.aux).eval (some b) ≤
      (advanceExec π A test.corrupted test.env (f₂ κ) κ test.aux).eval (some b) :=
    fun b => eval_advanceExec_some_mono π A test.corrupted test.env (hle κ) κ test.aux b
  have hnone : ((advanceExec π A test.corrupted test.env (f₁ κ) κ test.aux).eval none) =
      ((Game.succProbability (ucPullAdvanceTimeoutGame π A f₁ test κ) : ℝ≥0) : ℝ≥0∞) := by
    dsimp only [Game.succProbability, ucPullAdvanceTimeoutGame]
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
    simp only [ProbComp.eval_map, PMF.map_apply]
    rw [tsum_eq_single none]
    · simp
    · intro x hx
      cases x <;> simp_all
  have h12_enn := hs true
  have hadd_enn := (eval_some_le_add_none_of_mono hs true).trans_eq (congrArg _ hnone)
  ennreal_to_real at h12_enn hadd_enn
  have h12 : Game.succProbability (ucPullAdvanceGame π A f₁ test κ) ≤
      Game.succProbability (ucPullAdvanceGame π A f₂ test κ) := by
    rw [← NNReal.coe_le_coe, Game.coe_succProbability, Game.coe_succProbability,
      ucPullAdvanceGame_apply_true, ucPullAdvanceGame_apply_true]
    exact h12_enn
  have hadd : (Game.succProbability (ucPullAdvanceGame π A f₂ test κ) : ℝ) ≤
      Game.succProbability (ucPullAdvanceGame π A f₁ test κ) +
        Game.succProbability (ucPullAdvanceTimeoutGame π A f₁ test κ) := by
    rw [Game.coe_succProbability, Game.coe_succProbability, ucPullAdvanceGame_apply_true,
      ucPullAdvanceGame_apply_true]
    exact hadd_enn
  rw [← NNReal.coe_le_coe, Game.coe_advantage, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h12))]
  linarith

/-! ### Concrete `{Resource : Type*}`-general game and UC emulation transfers -/

/-- Exact `0`-error indistinguishability between `ucPullAdvanceGame π A fuel` and `ucGame π A`
over arbitrary `{Resource : Type*}` and `Within` whenever `fuel κ` covers the environment's
external query bound. -/
theorem ucPullAdvanceGame_indistinguishableWithin_ucGame
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (fuel qZ : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop)
    (hq : ∀ κ r test, Within κ r test →
      (test.env κ test.aux).IsQueryBounded (qZ κ) ∧ qZ κ ≤ fuel κ) :
    Game.IndistinguishableWithin (ucPullAdvanceGame π A fuel) (ucGame π A)
      Within (fun _ _ => 0) := by
  intro κ r test hw
  obtain ⟨hZ, hle⟩ := hq κ r test hw
  dsimp only [ucPullAdvanceGame, ucGame]
  rw [eval_advanceExec_eq_exec_of_isQueryBounded π A test.corrupted test.env κ test.aux hZ hle,
    Game.advantage_self]

/-- Two-fuel `{Resource : Type*}`-general indistinguishability between `ucPullAdvanceGame` runs
at `f₁ κ ≤ f₂ κ` bounded by the earlier timeout probability `Game.SuccWithin`. -/
theorem ucPullAdvanceGame_indistinguishableWithin_twoFuel
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (f₁ f₂ : ℕ → ℕ) (hle : ∀ κ, f₁ κ ≤ f₂ κ)
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop} {τ : ℕ → Resource → ℝ≥0}
    (htau : Game.SuccWithin (ucPullAdvanceTimeoutGame π A f₁) Within τ) :
    Game.IndistinguishableWithin (ucPullAdvanceGame π A f₁)
      (ucPullAdvanceGame π A f₂) Within τ := fun κ r test hw =>
  le_trans (advantage_ucPullAdvanceGame_le_timeout π A f₁ f₂ hle test κ) (htau κ r test hw)

/-- Lifting concrete `ucGame` emulation (`Game.IndistinguishableWithin`) to `ucPullAdvanceGame`
over arbitrary `{Resource : Type*}` and `Within` when `fuel κ` covers external query bounds. -/
theorem ucPullAdvanceGame_indistinguishableWithin_of_ucGame
    {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR}
    {S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR}
    (fuel qZ : ℕ → ℕ) {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hq : ∀ κ r test, Within κ r test →
      (test.env κ test.aux).IsQueryBounded (qZ κ) ∧ qZ κ ≤ fuel κ)
    (hReal : Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) Within ε) :
    Game.IndistinguishableWithin (ucPullAdvanceGame π A fuel)
      (ucPullAdvanceGame φ S fuel) Within ε := by
  intro κ r test hw
  obtain ⟨hZ, hle⟩ := hq κ r test hw
  dsimp only [ucPullAdvanceGame]
  rw [eval_advanceExec_eq_exec_of_isQueryBounded π A test.corrupted test.env κ test.aux hZ hle,
    eval_advanceExec_eq_exec_of_isQueryBounded φ S test.corrupted test.env κ test.aux hZ hle]
  exact hReal κ r test hw

/-- Specialization of `ucPullAdvanceGame_indistinguishableWithin_of_ucGame` to total-call
admissible `ucWithinCalls` test environments (`qZ ≤ fuel κ`). -/
theorem ucPullAdvanceGame_indistinguishableWithin_of_ucWithinCalls
    {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR}
    {S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR}
    (fuel : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hReal : Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) ucWithinCalls ε) :
    Game.IndistinguishableWithin (ucPullAdvanceGame π A fuel) (ucPullAdvanceGame φ S fuel)
      (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ fuel κ) ε := by
  intro κ qZ test ⟨hZ, hle⟩
  have hExt : (test.env κ test.aux).IsQueryBounded qZ :=
    hZ.of_le fun q => by cases q <;> simp
  dsimp only [ucPullAdvanceGame]
  rw [eval_advanceExec_eq_exec_of_isQueryBounded π A test.corrupted test.env κ test.aux hExt hle,
    eval_advanceExec_eq_exec_of_isQueryBounded φ S test.corrupted test.env κ test.aux hExt hle]
  exact hReal κ qZ test hZ

/-! ### Exact `= 1` fuel threshold and `0`-cost coin-collapse sharpness witnesses -/

/-- Simple stateless `1`-party protocol echoing boolean inputs on the party port and answering
`Unit` queries on the backdoor with `true`. -/
@[expose] def pullQueryChainProto : Protocol 1 Bool Bool Unit Bool :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, b) => fun s => pure (some b, s)
      | .inr _ => fun s => pure (true, s) }

/-- Sequential `q`-query environment querying party `0` `q` times on `true`, returning `true` iff
all `q` activations completed. -/
@[expose] def pullQueryChainEnv {AdvQ AdvR : Type} : ℕ → Environment 1 Bool Bool AdvQ AdvR
  | 0 => fun _ _ => pure true
  | q + 1 => fun κ z => do
    let _ ← queryParty (0 : Fin 1) true
    pullQueryChainEnv q κ z

/-- `pullQueryChainEnv q` makes at most `q` total calls and `q` external queries. -/
theorem isQueryBounded_pullQueryChainEnv {AdvQ AdvR : Type} (q κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (pullQueryChainEnv (AdvQ := AdvQ) (AdvR := AdvR) q κ z) q ∧
      (pullQueryChainEnv (AdvQ := AdvQ) (AdvR := AdvR) q κ z).IsQueryBounded q := by
  induction q with
  | zero =>
    exact ⟨OracleComp.IsCostBounded.pure true 0, OracleComp.IsCostBounded.pure true 0⟩
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · dsimp only [pullQueryChainEnv, queryParty, ProbOracleComp.query]
      exact (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (execSpec 1 Bool Bool AdvQ AdvR))
        (cost := fun _ => 1) (Sum.inr (Sum.inl ((0 : Fin 1), true)))).bind
        (m := q) (fun _ => h1) |>.mono (by omega)
    · dsimp only [pullQueryChainEnv, queryParty]
      exact (ProbOracleComp.isCostBounded_query (fun _ => 1)
        (Sum.inl ((0 : Fin 1), true))).bind (m := q) (fun _ => h2) |>.mono (by omega)

private theorem eval_init_bind_const {α β : Type} (p : ProbComp α) (c : PMF β) :
    (p.eval.bind fun _ => c) = c := by
  ext x
  simp only [PMF.bind_apply, ENNReal.tsum_mul_right, p.eval.tsum_coe, one_mul]

private theorem eval_bind_const_of {α β : Type} (p : ProbComp α) (f : α → PMF β) (c : PMF β)
    (hf : ∀ a, f a = c) : (p.eval.bind f) = c := by
  simp only [funext hf, eval_init_bind_const]

private theorem closeProgram_handle_pullQueryChain_inl {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 1))
    (b : Bool) (st : (execMachine pullQueryChainProto A κ C).State) :
    ∃ r₀ : Option Bool,
      Machine.closeProgram (((execMachine pullQueryChainProto A κ C).handle
        (.inl ((0 : Fin 1), b))).run st) = pure (r₀, st) := by
  rcases st with ⟨sA, sP⟩
  by_cases h0 : (0 : Fin 1) ∈ C
  · refine ⟨none, ?_⟩
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      StateT.lift, StateT.run]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    simp only [h0, ↓reduceIte, Machine.runFrom_pure]
    rfl
  · refine ⟨some b, ?_⟩
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      pullQueryChainProto, StateT.lift, StateT.run]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    simp only [h0, ↓reduceIte, Machine.runFrom_pure, Machine.closeProgram_map]
    rcases sP with ⟨⟩
    rfl

private theorem eval_advanceRunFrom_pullQueryChain_lt {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR) (C : Finset (Fin 1))
    {fuel q : ℕ} (hlt : fuel < q) (κ : ℕ) (z : List Bool)
    (st : (execMachine pullQueryChainProto A κ C).State) :
    ProbComp.eval (Prod.fst <$> advanceRunFrom (execMachine pullQueryChainProto A κ C)
      fuel (pullQueryChainEnv q κ z) st) = PMF.pure none := by
  induction fuel generalizing q st with
  | zero =>
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [show pullQueryChainEnv (AdvQ := AdvQ) (AdvR := AdvR) (q' + 1) κ z =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl ((0 : Fin 1), true))))
        (fun _ => pullQueryChainEnv q' κ z) from rfl]
    dsimp only [advanceRunFrom]
    erw [advance_query]
    simp only [pure_bind, map_pure, ProbComp.eval_pure]
  | succ fuel ih =>
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [show pullQueryChainEnv (AdvQ := AdvQ) (AdvR := AdvR) (q' + 1) κ z =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl ((0 : Fin 1), true))))
        (fun _ => pullQueryChainEnv q' κ z) from rfl]
    dsimp only [advanceRunFrom]
    erw [advance_query]
    simp only [pure_bind]
    obtain ⟨r₀, hr₀⟩ := closeProgram_handle_pullQueryChain_inl A κ C true st
    rw [hr₀, pure_bind]
    exact ih (by omega) st

/-- Whenever `fuel κ < q`, `ucPullAdvanceGame pullQueryChainProto A fuel` returns `PMF.pure false`
and `ucPullAdvanceTimeoutGame` returns `PMF.pure true`, for every adversary `A` and corruption
set `C`. -/
theorem eval_ucPullAdvanceGame_pullQueryChain_lt {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR)
    (C : Finset (Fin 1)) (fuel : ℕ → ℕ) (q κ : ℕ) (z : List Bool) (hlt : fuel κ < q) :
    ucPullAdvanceGame pullQueryChainProto A fuel ⟨C, pullQueryChainEnv q, z⟩ κ =
        PMF.pure false ∧
      ucPullAdvanceTimeoutGame pullQueryChainProto A fuel ⟨C, pullQueryChainEnv q, z⟩ κ =
        PMF.pure true := by
  have heq : (advanceExec pullQueryChainProto A C (pullQueryChainEnv q) (fuel κ) κ z).eval =
      PMF.pure none := by
    dsimp only [advanceExec]
    simp only [ProbComp.eval_bind]
    exact eval_bind_const_of _ _ _ fun sA => eval_bind_const_of _ _ _ fun sP =>
      eval_advanceRunFrom_pullQueryChain_lt A C hlt κ z (sA, sP)
  refine ⟨?_, ?_⟩
  · dsimp only [ucPullAdvanceGame]
    simp only [ProbComp.eval_map]
    rw [heq, PMF.pure_map]
    rfl
  · dsimp only [ucPullAdvanceTimeoutGame]
    simp only [ProbComp.eval_map]
    rw [heq, PMF.pure_map]
    rfl

private theorem eval_exec_pullQueryChain_eq_pure_true {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR)
    (C : Finset (Fin 1)) (q κ : ℕ) (z : List Bool) :
    (exec pullQueryChainProto A C (pullQueryChainEnv q) κ z).eval = PMF.pure true := by
  have hAdv := eval_advanceExec_eq_exec_of_isQueryBounded pullQueryChainProto A C
    (pullQueryChainEnv q) κ z (isQueryBounded_pullQueryChainEnv q κ z).2 (le_refl q)
  rw [← hAdv]
  dsimp only [advanceExec]
  simp only [ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
  have hrun : ∀ (f : ℕ) (st : (execMachine pullQueryChainProto A κ C).State),
      ProbComp.eval (Prod.fst <$> advanceRunFrom
        (execMachine pullQueryChainProto A κ C) f (pullQueryChainEnv f κ z) st) =
      PMF.pure (some true) := by
    intro f
    induction f with
    | zero =>
      intro st
      simp only [advanceRunFrom, pullQueryChainEnv, advance_pure, pure_bind, map_pure]
      exact ProbComp.eval_pure _
    | succ f ih =>
      intro st
      rw [show pullQueryChainEnv (AdvQ := AdvQ) (AdvR := AdvR) (f + 1) κ z =
        PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl ((0 : Fin 1), true))))
          (fun _ => pullQueryChainEnv f κ z) from rfl]
      dsimp only [advanceRunFrom]
      erw [advance_query]
      simp only [pure_bind]
      obtain ⟨r₀, hr₀⟩ := closeProgram_handle_pullQueryChain_inl A κ C true st
      rw [hr₀, pure_bind]
      exact ih st
  refine eval_bind_const_of _ _ _ fun sA => eval_bind_const_of _ _ _ fun sP => ?_
  rw [← ProbComp.eval_map, hrun q (sA, sP), PMF.pure_map]
  rfl

/-- Sharp `q` vs `q - 1` fuel separation: whenever `fuel κ < q`, `pullQueryChainEnv q` achieves
exact distinguishing advantage `1` between `ucGame pullQueryChainProto A` and
`ucPullAdvanceGame pullQueryChainProto A fuel` (whereas `q ≤ fuel κ` gives advantage `0`). -/
theorem advantage_ucPullAdvance_pullQueryChain_eq_one {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR)
    (C : Finset (Fin 1)) (fuel : ℕ → ℕ) (q κ : ℕ) (z : List Bool) (hlt : fuel κ < q) :
    Game.advantage
      (ucGame pullQueryChainProto A ⟨C, pullQueryChainEnv q, z⟩ κ)
      (ucPullAdvanceGame pullQueryChainProto A fuel ⟨C, pullQueryChainEnv q, z⟩ κ) = 1 := by
  have hL : ucGame pullQueryChainProto A ⟨C, pullQueryChainEnv q, z⟩ κ =
      PMF.pure true := by
    dsimp only [ucGame]
    exact eval_exec_pullQueryChain_eq_pure_true A C q κ z
  have hR := (eval_ucPullAdvanceGame_pullQueryChain_lt A C fuel q κ z hlt).1
  rw [hL, hR]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

/-- Environment performing `k` private `ProbComp.unifFin 1` coin flips (`0` external queries) and
returning `true`. -/
@[expose] def pullCoinChainEnv {AdvQ AdvR : Type} : ℕ → Environment 1 Bool Bool AdvQ AdvR
  | 0 => fun _ _ => pure true
  | k + 1 => fun κ z => do
    let _ ← ProbOracleComp.sample (ProbComp.unifFin 1)
    pullCoinChainEnv k κ z

/-- Environment performing `k` private coin flips followed by `1` party query (`1` external
query, `k + 1` total calls). -/
@[expose] def pullCoinPlusQueryEnv {AdvQ AdvR : Type} : ℕ → Environment 1 Bool Bool AdvQ AdvR
  | 0 => fun _ _ => do
    let _ ← queryParty (0 : Fin 1) true
    return true
  | k + 1 => fun κ z => do
    let _ ← ProbOracleComp.sample (ProbComp.unifFin 1)
    pullCoinPlusQueryEnv k κ z

/-- `pullCoinChainEnv k` makes at most `0` external queries (`ProbOracleComp.IsQueryBounded 0`)
and at most `k` total calls. -/
theorem isQueryBounded_pullCoinChainEnv {AdvQ AdvR : Type} (k κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (pullCoinChainEnv (AdvQ := AdvQ) (AdvR := AdvR) k κ z) k ∧
      (pullCoinChainEnv (AdvQ := AdvQ) (AdvR := AdvR) k κ z).IsQueryBounded 0 := by
  induction k with
  | zero =>
    exact ⟨OracleComp.IsCostBounded.pure true 0, OracleComp.IsCostBounded.pure true 0⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · dsimp only [pullCoinChainEnv, ProbOracleComp.sample]
      exact (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (execSpec 1 Bool Bool AdvQ AdvR))
        (cost := fun _ => 1) (.inl 1)).bind (m := k) (fun _ => h1) |>.mono (by omega)
    · dsimp only [pullCoinChainEnv]
      exact (ProbOracleComp.isCostBounded_sample (fun _ => 1) (ProbComp.unifFin 1)).bind
        (m := 0) (fun _ => h2)

/-- `pullCoinPlusQueryEnv k` makes `1` external query (`ProbOracleComp.IsQueryBounded 1`) and
`k + 1` total calls. -/
theorem isQueryBounded_pullCoinPlusQueryEnv {AdvQ AdvR : Type} (k κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
        (pullCoinPlusQueryEnv (AdvQ := AdvQ) (AdvR := AdvR) k κ z) (k + 1) ∧
      (pullCoinPlusQueryEnv (AdvQ := AdvQ) (AdvR := AdvR) k κ z).IsQueryBounded 1 := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · dsimp only [pullCoinPlusQueryEnv, queryParty, ProbOracleComp.query]
      exact (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (execSpec 1 Bool Bool AdvQ AdvR))
        (cost := fun _ => 1) (Sum.inr (Sum.inl ((0 : Fin 1), true)))).bind
        (m := 0) (fun _ => OracleComp.IsCostBounded.pure true 0)
    · dsimp only [pullCoinPlusQueryEnv, queryParty]
      exact (ProbOracleComp.isCostBounded_query (fun _ => 1)
        (Sum.inl ((0 : Fin 1), true))).bind
        (m := 0) (fun _ => OracleComp.IsCostBounded.pure true 0)
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · dsimp only [pullCoinPlusQueryEnv, ProbOracleComp.sample]
      exact (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (execSpec 1 Bool Bool AdvQ AdvR))
        (cost := fun _ => 1) (.inl 1)).bind (m := k + 1) (fun _ => h1) |>.mono (by omega)
    · dsimp only [pullCoinPlusQueryEnv]
      exact (ProbOracleComp.isCostBounded_sample (fun _ => 1) (ProbComp.unifFin 1)).bind
        (m := 1) (fun _ => h2)

/-- Private coin-flip collapse invariance: even at `fuel = 0` and for arbitrary `k`,
`ucPullAdvanceGame pullQueryChainProto A (fun _ => 0)` outputs `PMF.pure true` on
`pullCoinChainEnv k` (`0` advantage against `ucGame`). -/
theorem eval_ucPullAdvanceGame_pullCoinChain_eq_pure_true {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR)
    (C : Finset (Fin 1)) (k : ℕ) (fuel : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    ucPullAdvanceGame pullQueryChainProto A fuel ⟨C, pullCoinChainEnv k, z⟩ κ =
      PMF.pure true := by
  have hEq := eval_advanceExec_eq_exec_of_isQueryBounded pullQueryChainProto A C
    (pullCoinChainEnv k) κ z (isQueryBounded_pullCoinChainEnv k κ z).2 (Nat.zero_le (fuel κ))
  dsimp only [ucPullAdvanceGame]
  rw [hEq, eval_exec_eq_bind_closeProgram]
  have hcoin : ∀ (m : ℕ) (st : (execMachine pullQueryChainProto A κ C).State),
      ProbComp.eval (Prod.fst <$> Machine.closeProgram
        ((execMachine pullQueryChainProto A κ C).runFrom (pullCoinChainEnv m κ z) st)) =
      PMF.pure true := by
    intro m st
    induction m with
    | zero =>
      simp only [pullCoinChainEnv, Machine.runFrom_pure, Machine.closeProgram_pure, map_pure,
        ProbComp.eval_pure]
    | succ m ih =>
      rw [show pullCoinChainEnv (AdvQ := AdvQ) (AdvR := AdvR) (m + 1) κ z =
        PFunctor.FreeM.bind (OracleComp.query (.inl 1)) (fun _ => pullCoinChainEnv m κ z) from rfl]
      erw [machine_runFrom_sample]
      rw [Machine.closeProgram_bind, Machine.closeProgram_sample, map_bind, ProbComp.eval_bind]
      exact eval_bind_const_of _ _ _ fun _ => ih
  exact eval_bind_const_of _ _ _ fun sA => eval_bind_const_of _ _ _ fun sP => hcoin k (sA, sP)

private theorem eval_advanceRunFrom_pullCoinPlusQuery_zero {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR)
    (C : Finset (Fin 1)) (m κ : ℕ) (z : List Bool)
    (st : (execMachine pullQueryChainProto A κ C).State) :
    ProbComp.eval (Prod.fst <$> advanceRunFrom (execMachine pullQueryChainProto A κ C) 0
      (pullCoinPlusQueryEnv m κ z) st) = PMF.pure none := by
  induction m with
  | zero =>
    rw [show pullCoinPlusQueryEnv (AdvQ := AdvQ) (AdvR := AdvR) 0 κ z =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl ((0 : Fin 1), true))))
        (fun _ => pure true) from rfl]
    dsimp only [advanceRunFrom]
    erw [advance_query]
    simp only [pure_bind, map_pure, ProbComp.eval_pure]
  | succ m ih =>
    rw [show pullCoinPlusQueryEnv (AdvQ := AdvQ) (AdvR := AdvR) (m + 1) κ z =
      PFunctor.FreeM.bind (OracleComp.query (.inl 1))
        (fun _ => pullCoinPlusQueryEnv m κ z) from rfl]
    dsimp only [advanceRunFrom]
    erw [advance_sample]
    rw [bind_assoc, map_bind, ProbComp.eval_bind]
    exact eval_bind_const_of _ _ _ fun _ => ih

private theorem eval_exec_pullCoinPlusQuery_eq_pure_true {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR)
    (C : Finset (Fin 1)) (m κ : ℕ) (z : List Bool)
    (st : (execMachine pullQueryChainProto A κ C).State) :
    ProbComp.eval (Prod.fst <$> Machine.closeProgram
      ((execMachine pullQueryChainProto A κ C).runFrom (pullCoinPlusQueryEnv m κ z) st)) =
      PMF.pure true := by
  induction m with
  | zero =>
    rcases st with ⟨sA, sP⟩
    rw [show pullCoinPlusQueryEnv (AdvQ := AdvQ) (AdvR := AdvR) 0 κ z =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl ((0 : Fin 1), true))))
        (fun _ => pure true) from rfl]
    erw [execMachine_runFrom_party pullQueryChainProto A κ C (0 : Fin 1) true
      (fun _ => pure true) sA sP]
    by_cases h0 : (0 : Fin 1) ∈ C
    · dsimp only [corruptRouter, StateT.run]
      simp only [h0, ↓reduceIte]
      erw [pure_bind, Machine.runFrom_pure, Machine.closeProgram_pure]
      simp only [map_pure, ProbComp.eval_pure]
    · rcases sP with ⟨⟩
      dsimp only [corruptRouter, pullQueryChainProto, StateT.run]
      simp only [h0, ↓reduceIte]
      erw [pure_bind, Machine.runFrom_pure, Machine.closeProgram_pure]
      simp only [map_pure, ProbComp.eval_pure]
  | succ m ih =>
    rw [show pullCoinPlusQueryEnv (AdvQ := AdvQ) (AdvR := AdvR) (m + 1) κ z =
      PFunctor.FreeM.bind (OracleComp.query (.inl 1))
        (fun _ => pullCoinPlusQueryEnv m κ z) from rfl]
    erw [machine_runFrom_sample]
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample, map_bind, ProbComp.eval_bind]
    exact eval_bind_const_of _ _ _ fun _ => ih

/-- Adding `1` external query after `k` private coin flips separates `fuel = 0` from `ucGame`
(and `fuel = 1`) with exact distinguishing advantage `1`. -/
theorem advantage_ucPullAdvance_pullCoinPlusQuery_eq_one {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR)
    (C : Finset (Fin 1)) (k κ : ℕ) (z : List Bool) :
    Game.advantage
      (ucGame pullQueryChainProto A ⟨C, pullCoinPlusQueryEnv k, z⟩ κ)
      (ucPullAdvanceGame pullQueryChainProto A (fun _ => 0)
        ⟨C, pullCoinPlusQueryEnv k, z⟩ κ) = 1 := by
  have hR : ucPullAdvanceGame pullQueryChainProto A (fun _ => 0)
      ⟨C, pullCoinPlusQueryEnv k, z⟩ κ = PMF.pure false := by
    dsimp only [ucPullAdvanceGame, advanceExec]
    simp only [ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
    refine eval_bind_const_of _ _ _ fun sA => eval_bind_const_of _ _ _ fun sP => ?_
    rw [← ProbComp.eval_map, eval_advanceRunFrom_pullCoinPlusQuery_zero A C k κ z (sA, sP),
      PMF.pure_map]
    rfl
  have hL : ucGame pullQueryChainProto A ⟨C, pullCoinPlusQueryEnv k, z⟩ κ = PMF.pure true := by
    dsimp only [ucGame]
    rw [eval_exec_eq_bind_closeProgram]
    exact eval_bind_const_of _ _ _ fun sA => eval_bind_const_of _ _ _ fun sP =>
      eval_exec_pullCoinPlusQuery_eq_pure_true A C k κ z (sA, sP)
  rw [hL, hR]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

end Cslib.Crypto.Protocols.UC
