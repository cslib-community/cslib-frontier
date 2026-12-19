/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteInit
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Normalization, Invariant, and Bisimulation Spine for UC Ideal Functionalities

This module provides a 4-tier `simp` / `scoped grind` / `uc_func_simps` automation spine for
concrete UC ideal functionalities (`CslibFrontier/Crypto/Protocols/UC/Functionality/*`), composing
with `uc_norm` and `pmf_norm` without modifying `CslibFrontier/Crypto/Protocols/UC/Norm.lean`:

* **Tier 1 (`@[simp, uc_func_simps]` / `@[uc_func_simps, scoped grind =]`):** confluent normal-form
  equations for `IdealFunctionality.toProtocol` handlers, `corruptRouter` pure-program support, and
  honest `execMachine` party-port steps.
* **Tier 2 (`@[scoped grind =]`):** conditional party-port handler dispatch keeping `simp` normal
  forms abstract while letting `grind` close `i ∈ C` / `i ∉ C` branches.
* **Tier 3 (`scoped grind_pattern`):** query-bound preservation across `corruptRouter` and support
  membership patterns.
* **Tier 4 (`uc_func_simps`, declared in `ConcreteInit.lean`):** reusable invariant-lifting engines,
  pure-functionality bisimulation engines, and zero-error concrete game helpers.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Handler, query-party, initialization, and call-budget equations -/

section CoreNorm

variable {n : ℕ} {In Out BackQ BackR NetQ NetR AdvQ AdvR : Type}

/-- Trivial `QueriesSatisfy` witness under everywhere-`True` query predicates. -/
theorem queriesSatisfy_all {ι : Type} {spec : OracleSpec ι} {α : Type}
    (prog : ProbOracleComp spec α) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun _ : ι => True)) prog :=
  OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) prog

/-- Lifting a `netSpec` program satisfying `PNet` via `liftNet` satisfies `Sum.elim PIn PNet`. -/
theorem queriesSatisfy_liftNet {α : Type} {PIn : Fin n × In → Prop} {PNet : NetQ → Prop}
    {netProg : ProbOracleComp (netSpec NetQ NetR) α}
    (hnet : ProbOracleComp.QueriesSatisfy PNet netProg) :
    ProbOracleComp.QueriesSatisfy (Sum.elim PIn PNet)
      (liftNet (n := n) (In := In) (Out := Out) netProg) :=
  OracleComp.IsCostBounded.interpret (fun
    | .inl k => (OracleComp.IsCostBounded.query (Sum.inl k)).mono (by simp)
    | .inr q => by
        by_cases hq : PNet q <;>
          exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q))).mono (by simp [hq])) hnet

/-- Routing static corruptions around any `B`-bounded protocol machine preserves `IsBounded B`. -/
theorem corruptRouter_isBounded (C : Finset (Fin n))
    {P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR)} {B : ℕ}
    (hP : P.IsBounded B) : (corruptRouter C P).IsBounded B := by
  refine ⟨hP.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | q)
  · by_cases hi : i ∈ C
    · simpa [corruptRouter_handle_inl_of_mem C P hi] using OracleComp.IsCostBounded.pure _ B
    · rw [corruptRouter_handle_inl_of_notMem C P hi]
      exact hP.2 (.inl (i, x)) s
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C P hi]
      uc_norm
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hP.2 (.inl (i, x)) s)
    · simpa [corruptRouter_handle_inr_inl_of_notMem C P hi] using OracleComp.IsCostBounded.pure _ B
  · rw [corruptRouter_handle_inr_inr]
    uc_norm
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hP.2 (.inr q) s)

scoped grind_pattern corruptRouter_isBounded => (corruptRouter C P).IsBounded B

/-- Factor `Prod.fst <$> (execMachine π A κ C).runFrom prog st` through `corruptRouter`. -/
theorem execMachine_runFrom_comp_fst {α : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (st : (execMachine π A κ C).State) :
    (Prod.fst <$> (execMachine π A κ C).runFrom prog st) =
      (corruptRouter C (π κ C)).runFrom ((liftAdversary (A κ C)).runFrom prog st.1) st.2 >>=
        fun ((a, _), _) => pure a := by
  rcases st with ⟨sA, sP⟩
  change Prod.fst <$> ((liftAdversary (A κ C)).comp (corruptRouter C (π κ C))).runFrom
    prog (sA, sP) = _
  rw [Machine.runFrom_comp]
  uc_norm [← bind_pure_comp]

/-- Support characterization of `queryParty i x` when `i ∈ C`: reply is `none`, state unchanged. -/
theorem mem_support_execMachine_queryParty_of_mem
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {κ : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C) {x : In}
    {st st' : (execMachine π A κ C).State} {r : Option Out}
    (hsup : (r, st') ∈ (Machine.closeEval
      ((execMachine π A κ C).runFrom (queryParty i x) st)).support) :
    r = none ∧ st' = st := by
  have hrun : (execMachine π A κ C).runFrom (queryParty i x) st = pure (none, st) := by
    uc_norm [queryParty, execMachine_handle_inl_of_mem π A κ C hi]
  exact Prod.mk.inj (Machine.mem_support_closeEval_pure.mp (hrun ▸ hsup))

section IdealCore

variable (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))

attribute [uc_func_simps]
  execMachine_handle_inl_of_mem corruptRouter_handle_inl_of_mem
  corruptRouter_handle_inr_inl_of_notMem

/-- Honest party-port handler for `corruptRouter C (F.toProtocol κ C)` when `i ∉ C`. -/
theorem corruptRouter_ideal_handle_inl_of_notMem
    {i : Fin n} (hi : i ∉ C) (x : In) (s : (corruptRouter C (F.toProtocol κ C)).State) :
    (((corruptRouter C (F.toProtocol κ C)).handle (.inl (i, x))).run s) =
      ProbOracleComp.sample ((F.onInput i x).run s) := by
  rw [corruptRouter_handle_inl_of_notMem C (F.toProtocol κ C) hi]
  rfl

/-- Backdoor handler for `corruptRouter C (F.toProtocol κ C)` on `.inr (.inr q)`. -/
@[uc_func_simps, scoped grind =] theorem corruptRouter_ideal_handle_inr_inr
    (q : BackQ) (s : (corruptRouter C (F.toProtocol κ C)).State) :
    (((corruptRouter C (F.toProtocol κ C)).handle (.inr (.inr q))).run s) =
      (fun p : BackR × F.State =>
        ((Sum.inr p.1, p.2) :
          RoutedNetR Out BackR × (corruptRouter C (F.toProtocol κ C)).State))
        <$> ProbOracleComp.sample ((F.onBackdoor q).run s) := by
  rw [corruptRouter_handle_inr_inr]
  uc_norm

/-- Running `pure a` against `corruptRouter C (F.toProtocol κ C)` includes `(a, s)` in support. -/
@[simp, uc_func_simps] theorem mem_support_closeEval_corruptRouter_ideal_pure
    {α : Type} (a : α) (s : F.State) :
    (a, s) ∈ (Machine.closeEval
      ((corruptRouter C (F.toProtocol κ C)).runFrom (pure a) s)).support := by
  let s' : (corruptRouter C (F.toProtocol κ C)).State := s
  exact show (a, s') ∈ (Machine.closeEval
      ((corruptRouter C (F.toProtocol κ C)).runFrom (pure a) s')).support by
    rw [Machine.runFrom_pure, Machine.mem_support_closeEval_pure]

scoped grind_pattern mem_support_closeEval_corruptRouter_ideal_pure =>
  (corruptRouter C (F.toProtocol κ C)).runFrom (pure a) s

/-- Dummy-adversary backdoor handler equation when `(F.onBackdoor bq).run st.2 = pure (r, s')`. -/
theorem execMachine_dummy_handle_inr_inr_of_pure
    (bq : BackQ) (st : (execMachine F.toProtocol (dummyAdversary n _ _) κ C).State)
    {r : BackR} {s' : F.State} (hpure : (F.onBackdoor bq).run st.2 = pure (r, s')) :
    ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).handle (.inr (.inr bq))).run st =
      pure (.inr r, ((st.1, s') :
        (execMachine F.toProtocol (dummyAdversary n _ _) κ C).State)) := by
  refine (execMachine_handle_inr F.toProtocol (dummyAdversary n _ _) κ C (.inr bq) st).trans ?_
  uc_norm [dummyAdversary, Machine.id, liftNet, queryNet, corruptRouter_handle_inr_inr]
  change (ProbOracleComp.sample ((F.onBackdoor bq).run st.2) >>=
    fun a => pure ((Sum.inr a.1 : RoutedNetR Out BackR), (st.1, a.2))) = _
  rw [hpure]
  uc_norm

end IdealCore

section IdealExec

variable (F : IdealFunctionality n In Out BackQ BackR)
  (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))

/-- When `F.init κ C = pure sF`, `(execMachine F.toProtocol A κ C).init` maps `sA ↦ (sA, sF)`. -/
theorem execMachine_ideal_init_of_pure {sF : F.State} (hinit : F.init κ C = pure sF) :
    (execMachine F.toProtocol A κ C).init =
      (fun sA => ((sA, sF) : (execMachine F.toProtocol A κ C).State)) <$> (A κ C).init := by
  simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, hinit, bind_pure_comp]

/-- Pure initial-state equation when `F.init κ C = pure sF` and `(A κ C).init = pure sA`. -/
theorem execMachine_ideal_init_of_pure_pair {sA : (A κ C).State} {sF : F.State}
    (hA : (A κ C).init = pure sA) (hF : F.init κ C = pure sF) :
    (execMachine F.toProtocol A κ C).init =
      pure ((sA, sF) : (execMachine F.toProtocol A κ C).State) := by
  uc_norm [execMachine_ideal_init_of_pure F A κ C hF, hA]

/-- Honest party-port handler equation for `execMachine F.toProtocol A κ C` when `i ∉ C`. -/
@[uc_func_simps, scoped grind =] theorem execMachine_ideal_handle_inl_of_notMem
    {i : Fin n} (hi : i ∉ C) (x : In) (st : (execMachine F.toProtocol A κ C).State) :
    ((execMachine F.toProtocol A κ C).handle (.inl (i, x))).run st =
      (fun p : Option Out × F.State =>
        ((p.1, (st.1, p.2)) : Option Out × (execMachine F.toProtocol A κ C).State)) <$>
        ProbOracleComp.sample ((F.onInput i x).run st.2) := by
  rw [execMachine_handle_inl_of_notMem F.toProtocol A κ C hi]
  rfl

/-- Conditional party-port handler equation for `execMachine F.toProtocol A κ C`. -/
@[scoped grind =] theorem execMachine_ideal_handle_inl
    (i : Fin n) (x : In) (st : (execMachine F.toProtocol A κ C).State) :
    ((execMachine F.toProtocol A κ C).handle (.inl (i, x))).run st =
      if i ∈ C then pure (none, st)
      else (fun p : Option Out × F.State =>
        ((p.1, (st.1, p.2)) : Option Out × (execMachine F.toProtocol A κ C).State)) <$>
        ProbOracleComp.sample ((F.onInput i x).run st.2) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, execMachine_handle_inl_of_mem F.toProtocol A κ C hi, StateT.run_pure]
  · simp only [hi, ↓reduceIte, execMachine_ideal_handle_inl_of_notMem F A κ C hi]

/-- Pure honest party-port handler equation for `execMachine F.toProtocol A κ C`. -/
theorem execMachine_ideal_handle_inl_of_pure
    {i : Fin n} (hi : i ∉ C) (x : In) (st : (execMachine F.toProtocol A κ C).State)
    {r : Option Out} {s' : F.State} (hpure : (F.onInput i x).run st.2 = pure (r, s')) :
    ((execMachine F.toProtocol A κ C).handle (.inl (i, x))).run st =
      pure (r, ((st.1, s') : (execMachine F.toProtocol A κ C).State)) := by
  rw [execMachine_ideal_handle_inl_of_notMem F A κ C hi x st, hpure,
    ProbOracleComp.sample_pure, map_pure]
  rfl

end IdealExec

section IdealExecImplicit

variable {F : IdealFunctionality n In Out BackQ BackR}
  {A : ExecAdversary n In Out BackQ BackR AdvQ AdvR} {κ : ℕ} {C : Finset (Fin n)}

/-- When `F.init κ C = pure sF`, every supported initial state `st₀` satisfies `st₀.2 = sF`. -/
theorem mem_support_execMachine_ideal_init_of_pure {sF : F.State} (hinit : F.init κ C = pure sF)
    {st₀ : (execMachine F.toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine F.toProtocol A κ C).init.eval.support) : st₀.2 = sF := by
  let s₀ : F.State := st₀.2
  have hP : s₀ ∈ (F.init κ C).eval.support := (mem_support_execMachine_init hst₀).2
  rwa [hinit, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP

/-- Support characterization of `execMachine` honest party-port step (`i ∉ C`). -/
theorem mem_support_execMachine_ideal_handle_inl_of_notMem
    {i : Fin n} (hi : i ∉ C) {x : In} {st st' : (execMachine F.toProtocol A κ C).State}
    {r : Option Out}
    (hsup : (r, st') ∈ (Machine.closeEval
      (((execMachine F.toProtocol A κ C).handle (.inl (i, x))).run st)).support) :
    ∃ sF' : F.State, (r, sF') ∈ ((F.onInput i x).run st.2).eval.support ∧
      st'.1 = st.1 ∧ st'.2 = sF' := by
  rw [execMachine_ideal_handle_inl_of_notMem F A κ C hi] at hsup
  uc_norm at hsup
  supp_cases hsup with ⟨⟨_, sF'⟩, hr, hmk⟩
  obtain ⟨rfl, hst⟩ := Prod.mk.inj hmk
  exact hst ▸ ⟨sF', hr, rfl, rfl⟩

/-- Support characterization of `queryParty i x` when `i ∉ C` and `F.onInput` is pure. -/
theorem mem_support_execMachine_ideal_queryParty_of_pure
    {i : Fin n} (hi : i ∉ C) {x : In} {r : Option Out} {s' : F.State}
    {st st' : (execMachine F.toProtocol A κ C).State}
    (hpure : (F.onInput i x).run st.2 = pure (r, s')) {r' : Option Out}
    (hsup : (r', st') ∈ (Machine.closeEval
      ((execMachine F.toProtocol A κ C).runFrom (queryParty i x) st)).support) :
    r' = r ∧ st'.1 = st.1 ∧ st'.2 = s' := by
  rw [queryParty, Machine.runFrom_query, execMachine_ideal_handle_inl_of_pure F A κ C hi x st hpure]
    at hsup
  obtain ⟨hr, hst⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hsup)
  exact hst ▸ ⟨hr, rfl, rfl⟩

/-- Unpack support of `(execMachine F.toProtocol A κ C).run prog` when `F.init κ C = pure sF`. -/
theorem mem_support_execMachine_run_ideal_of_init_pure {α : Type}
    {prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α} {sF : F.State}
    (hinit : F.init κ C = pure sF) {a : α}
    (ha : a ∈ ((execMachine F.toProtocol A κ C).run prog).eval.support) :
    ∃ (st₀ st' : (execMachine F.toProtocol A κ C).State),
      st₀.2 = sF ∧ st₀ ∈ (execMachine F.toProtocol A κ C).init.eval.support ∧
      (a, st') ∈ (Machine.closeEval
        ((execMachine F.toProtocol A κ C).runFrom prog st₀)).support := by
  change a ∈ (Machine.closeEval ((execMachine F.toProtocol A κ C).link prog)).support at ha
  supp_cases ha [Machine.link, Machine.closeEval_bind, Machine.closeEval_map,
    Machine.closeEval_sample] with ⟨st₀, hst₀, ⟨_, st'⟩, hrun, rfl⟩
  exact ⟨st₀, st', mem_support_execMachine_ideal_init_of_pure hinit hst₀, hst₀, hrun⟩

end IdealExecImplicit

end CoreNorm

/-! ### 2. Shared invariant-lifting engines for `IdealFunctionality` -/

section Invariants

variable {n : ℕ} {In Out BackQ BackR AdvQ AdvR α : Type}
  (F : IdealFunctionality n In Out BackQ BackR)

section CorruptRouterInv

variable (κ : ℕ) (C : Finset (Fin n))

/-- Query-guarded invariant preservation for `corruptRouter C (F.toProtocol κ C)`. -/
theorem corruptRouter_ideal_invariant_of_mem_support_runFrom
    (InvQ : (Fin n × In) ⊕ RoutedNetQ n In BackQ → Prop) (P : F.State → Prop)
    (hHonest : ∀ i x s, InvQ (.inl (i, x)) → i ∉ C → P s →
      ∀ r ∈ ((F.onInput i x).run s).eval.support, P r.2)
    (hCorrupt : ∀ i x s, InvQ (.inr (.inl (i, x))) → i ∈ C → P s →
      ∀ r ∈ ((F.onInput i x).run s).eval.support, P r.2)
    (hBack : ∀ bq s, InvQ (.inr (.inr bq)) → P s →
      ∀ r ∈ ((F.onBackdoor bq).run s).eval.support, P r.2)
    (prog : ProbOracleComp
      (protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) InvQ) prog)
    {s₀ : F.State} (hs₀ : P s₀) {a : α} {s' : F.State}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C (F.toProtocol κ C)).runFrom prog s₀)).support) : P s' := by
  refine Machine.mem_support_closeEval_runFrom_invariant
    (corruptRouter C (F.toProtocol κ C)) InvQ (fun s₁ s₂ => P s₁ → P s₂)
    (fun _ h => h) (fun h12 h23 h => h23 (h12 h)) prog hprog s₀ hx ?_ hs₀
  rintro (⟨i, x⟩ | ⟨i, x⟩ | bq) s₁ y hq hy hs₁
  · by_cases hi : i ∈ C
    · supp_cases hy [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure,
        Machine.closeEval_pure]
      exact hs₁
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hy
      exact hHonest i x s₁ hq hi hs₁ y (Machine.closeEval_sample ((F.onInput i x).run s₁) ▸ hy)
  · by_cases hi : i ∈ C
    · have hy' := (closeEval_corruptRouter_inr_inl_mem C (F.toProtocol κ C) hi x s₁) ▸ hy
      supp_cases hy' with ⟨r, hr, rfl⟩
      exact hCorrupt i x s₁ hq hi hs₁ r (Machine.closeEval_sample _ ▸ hr)
    · have hy' := (closeEval_corruptRouter_inr_inl_notMem C (F.toProtocol κ C) hi x s₁) ▸ hy
      supp_cases hy'
      exact hs₁
  · have hy' := (closeEval_corruptRouter_inr_inr C (F.toProtocol κ C) bq s₁) ▸ hy
    supp_cases hy' with ⟨r, hr, rfl⟩
    exact hBack bq s₁ hq hs₁ r (Machine.closeEval_sample _ ▸ hr)

/-- Invariant preservation for any `liftNet netProg` executed against `corruptRouter`. -/
theorem corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom
    (P : F.State → Prop)
    (hCorrupt : ∀ i x s, i ∈ C → P s → ∀ r ∈ ((F.onInput i x).run s).eval.support, P r.2)
    (hBack : ∀ bq s, P s → ∀ r ∈ ((F.onBackdoor bq).run s).eval.support, P r.2)
    (netProg : ProbOracleComp (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) α)
    {s₀ : F.State} (hs₀ : P s₀) {a : α} {s' : F.State}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C (F.toProtocol κ C)).runFrom (liftNet netProg) s₀)).support) : P s' :=
  corruptRouter_ideal_invariant_of_mem_support_runFrom F κ C
    (Sum.elim (fun _ => False) (fun _ => True)) P (fun _ _ _ h => h.elim)
    (fun i x s _ hi hs r hr => hCorrupt i x s hi hs r hr)
    (fun bq s _ hs r hr => hBack bq s hs r hr) (liftNet netProg)
    (queriesSatisfy_liftNet (queriesSatisfy_all netProg)) hs₀ hx

end CorruptRouterInv

section ExecMachineInv

variable (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))

/-- Query-guarded invariant preservation for `execMachine F.toProtocol A κ C`. -/
theorem execMachine_ideal_invariant_of_mem_support_runFrom
    (InvQ : (Fin n × In) ⊕ AdvQ → Prop) (P : F.State → Prop)
    (hHonest : ∀ i x s, InvQ (.inl (i, x)) → i ∉ C → P s →
      ∀ r ∈ ((F.onInput i x).run s).eval.support, P r.2)
    (hCorrupt : ∀ i x s, i ∈ C → P s → ∀ r ∈ ((F.onInput i x).run s).eval.support, P r.2)
    (hBack : ∀ bq s, P s → ∀ r ∈ ((F.onBackdoor bq).run s).eval.support, P r.2)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) InvQ) prog)
    {st₀ : (execMachine F.toProtocol A κ C).State} (hs₀ : P st₀.2)
    {a : α} {st₁ : (execMachine F.toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine F.toProtocol A κ C).runFrom prog st₀)).support) : P st₁.2 := by
  refine Machine.mem_support_closeEval_runFrom_invariant
    (execMachine F.toProtocol A κ C) InvQ (fun s₁ s₂ => P s₁.2 → P s₂.2)
    (fun _ h => h) (fun h12 h23 h => h23 (h12 h)) prog hprog st₀ hx ?_ hs₀
  rintro (⟨i, x⟩ | aq) st' y hq hy hs'
  · by_cases hi : i ∈ C
    · supp_cases hy [execMachine_handle_inl_of_mem F.toProtocol A κ C hi, StateT.run_pure,
        Machine.closeEval_pure]
      exact hs'
    · obtain ⟨sF', hr, _, hs''⟩ := mem_support_execMachine_ideal_handle_inl_of_notMem hi hy
      exact hs'' ▸ hHonest i x st'.2 hq hi hs' (y.1, sF') hr
  · rw [execMachine_handle_inr, Machine.mem_support_closeEval_map] at hy
    rcases hy with ⟨⟨⟨_, _⟩, _⟩, hz, rfl⟩
    exact corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom F κ C P hCorrupt hBack
      (((A κ C).handle aq).run st'.1) hs' hz

/-- Relational invariant preservation for deterministic (`pure`) ideal functionalities. -/
theorem execMachine_ideal_rel_of_pure
    {inF : Fin n → In → F.State → Option Out × F.State}
    {bkF : BackQ → F.State → BackR × F.State}
    (hin_eq : ∀ i x s, (F.onInput i x).run s = pure (inF i x s))
    (hbk_eq : ∀ q s, (F.onBackdoor q).run s = pure (bkF q s))
    (R : F.State → F.State → Prop) (hrefl : ∀ s, R s s)
    (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hIn : ∀ i x s, R s (inF i x s).2) (hBack : ∀ q s, R s (bkF q s).2)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (st₀ : (execMachine F.toProtocol A κ C).State)
    {a : α} {st₁ : (execMachine F.toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine F.toProtocol A κ C).runFrom prog st₀)).support) : R st₀.2 st₁.2 :=
  execMachine_invariant_of_mem_support_runFrom F.toProtocol A κ C R hrefl htrans
    (fun q₀ s r hr => by
      rcases q₀ with ⟨i, x⟩ | bq
      · have h : r ∈ (Machine.closeEval (ProbOracleComp.sample (pure (inF i x s)))).support :=
          hin_eq i x s ▸ hr
        exact (Machine.mem_support_closeEval_pure.mp (ProbOracleComp.sample_pure _ ▸ h)) ▸ hIn i x s
      · have h : r ∈ (Machine.closeEval (ProbOracleComp.sample (pure (bkF bq s)))).support :=
          hbk_eq bq s ▸ hr
        exact (Machine.mem_support_closeEval_pure.mp (ProbOracleComp.sample_pure _ ▸ h)) ▸
          hBack bq s)
    prog st₀ hx

/-- Unary invariant specialization of `execMachine_ideal_rel_of_pure`. -/
theorem execMachine_ideal_inv_of_pure
    {inF : Fin n → In → F.State → Option Out × F.State}
    {bkF : BackQ → F.State → BackR × F.State}
    (hin_eq : ∀ i x s, (F.onInput i x).run s = pure (inF i x s))
    (hbk_eq : ∀ q s, (F.onBackdoor q).run s = pure (bkF q s))
    (P : F.State → Prop)
    (hIn : ∀ i x s, P s → P (inF i x s).2) (hBack : ∀ q s, P s → P (bkF q s).2)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    {st₀ : (execMachine F.toProtocol A κ C).State} (hs₀ : P st₀.2)
    {a : α} {st₁ : (execMachine F.toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine F.toProtocol A κ C).runFrom prog st₀)).support) : P st₁.2 :=
  execMachine_ideal_rel_of_pure F A κ C hin_eq hbk_eq (fun a b => P a → P b)
    (fun _ h => h) (fun h12 h23 h => h23 (h12 h)) hIn hBack prog st₀ hx hs₀

/-- Prove a final-state observable evaluates to `PMF.pure false` via a state invariant `P`. -/
theorem execMachine_ideal_obs_eq_pure_false_of_inv
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α) (obs : F.State → Bool)
    {inF : Fin n → In → F.State → Option Out × F.State}
    {bkF : BackQ → F.State → BackR × F.State}
    (hin_eq : ∀ i x s, (F.onInput i x).run s = pure (inF i x s))
    (hbk_eq : ∀ q s, (F.onBackdoor q).run s = pure (bkF q s))
    (P : F.State → Prop)
    (hInit : ∀ st₀ ∈ (execMachine F.toProtocol A κ C).init.eval.support, P st₀.2)
    (hIn : ∀ i x s, P s → P (inF i x s).2) (hBack : ∀ q s, P s → P (bkF q s).2)
    (hObs : ∀ s, P s → obs s = false) :
    ((execMachine F.toProtocol A κ C).init.eval.bind fun st₀ =>
      (Machine.closeEval ((execMachine F.toProtocol A κ C).runFrom prog st₀)).map
        fun (_, (_, s)) => obs s) = PMF.pure false :=
  PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ =>
    PMF.map_eq_pure_iff.mpr fun ⟨_, st₁⟩ hrun =>
      hObs st₁.2 (execMachine_ideal_inv_of_pure F A κ C hin_eq hbk_eq P hIn hBack prog
        (hInit st₀ hst₀) hrun)

end ExecMachineInv

end Invariants

/-! ### 3. Pure-functionality `corruptRouter` intertwining and dummy-adversary bisimulation -/

section Bisimulation

variable {n : ℕ} {In Out BackQ BackR α β : Type}
  (f₁ f₂ : IdealFunctionality n In Out BackQ BackR)

/-- `corruptRouter` intertwining engine for two deterministic (`pure`) ideal functionalities. -/
theorem corruptRouter_ideal_runFrom_intertwine_of_pure (κ : ℕ) (C : Finset (Fin n))
    {in₁ : Fin n → In → f₁.State → Option Out × f₁.State}
    {in₂ : Fin n → In → f₂.State → Option Out × f₂.State}
    {bk₁ : BackQ → f₁.State → BackR × f₁.State}
    {bk₂ : BackQ → f₂.State → BackR × f₂.State}
    (hin₁ : ∀ i x s, (f₁.onInput i x).run s = pure (in₁ i x s))
    (hin₂ : ∀ i x s, (f₂.onInput i x).run s = pure (in₂ i x s))
    (hbk₁ : ∀ q s, (f₁.onBackdoor q).run s = pure (bk₁ q s))
    (hbk₂ : ∀ q s, (f₂.onBackdoor q).run s = pure (bk₂ q s))
    (PIn : Fin n × In → Prop) (PNet : RoutedNetQ n In BackQ → Prop)
    (R : f₁.State → f₂.State → Prop)
    (hHonest : ∀ i x {s₁ s₂}, i ∉ C → PIn (i, x) → R s₁ s₂ →
      (in₁ i x s₁).1 = (in₂ i x s₂).1 ∧ R (in₁ i x s₁).2 (in₂ i x s₂).2)
    (hCorrupt : ∀ i x {s₁ s₂}, i ∈ C → PNet (.inl (i, x)) → R s₁ s₂ →
      (in₁ i x s₁).1 = (in₂ i x s₂).1 ∧ R (in₁ i x s₁).2 (in₂ i x s₂).2)
    (hBack : ∀ bq {s₁ s₂}, PNet (.inr bq) → R s₁ s₂ →
      (bk₁ bq s₁).1 = (bk₂ bq s₂).1 ∧ R (bk₁ bq s₁).2 (bk₂ bq s₂).2)
    (prog : ProbOracleComp
      (protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) α)
    (hprog : ProbOracleComp.QueriesSatisfy (Sum.elim PIn PNet) prog)
    (s₁ : f₁.State) (s₂ : f₂.State) (hR₀ : R s₁ s₂)
    (f : α × f₁.State → ProbOracleComp OracleSpec.empty β)
    (g : α × f₂.State → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a s₁' s₂', R s₁' s₂' → f (a, s₁') = g (a, s₂')) :
    ((corruptRouter C (f₁.toProtocol κ C)).runFrom prog s₁ >>= f) =
      ((corruptRouter C (f₂.toProtocol κ C)).runFrom prog s₂ >>= g) := by
  have step {γ δ : Type} {c₁ : ProbComp (γ × f₁.State)} {c₂ : ProbComp (γ × f₂.State)}
      {p₁ : γ × f₁.State} {p₂ : γ × f₂.State} {w : γ → δ}
      {k₁ : δ × f₁.State → ProbOracleComp OracleSpec.empty β}
      {k₂ : δ × f₂.State → ProbOracleComp OracleSpec.empty β}
      (hc₁ : c₁ = pure p₁) (hc₂ : c₂ = pure p₂) (hp : p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)
      (hk : ∀ r s₁' s₂', R s₁' s₂' → k₁ (r, s₁') = k₂ (r, s₂')) :
      (ProbOracleComp.sample c₁ >>= fun p => k₁ (w p.1, p.2)) =
        (ProbOracleComp.sample c₂ >>= fun p => k₂ (w p.1, p.2)) := by
    rw [hc₁, hc₂, show p₂ = (p₁.1, p₂.2) from Prod.ext hp.1.symm rfl]
    uc_norm
    exact hk _ _ _ hp.2
  refine Machine.runFrom_intertwine
    (corruptRouter C (f₁.toProtocol κ C)) (corruptRouter C (f₂.toProtocol κ C))
    (Sum.elim PIn PNet) R prog hprog s₁ s₂ hR₀ f g hfg
    fun q sf₁ sf₂ k₁ k₂ hq hsf hk => ?_
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inl_of_mem C _ hi]
      exact hk none sf₁ sf₂ hsf
    · rw [corruptRouter_handle_inl_of_notMem C _ hi, corruptRouter_handle_inl_of_notMem C _ hi]
      exact step (w := _root_.id) (hin₁ i x sf₁) (hin₂ i x sf₂) (hHonest i x hi hq hsf) hk
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi, corruptRouter_handle_inr_inl_of_mem C _ hi]
      uc_norm
      exact step (w := Sum.inl) (hin₁ i x sf₁) (hin₂ i x sf₂) (hCorrupt i x hi hq hsf) hk
    · uc_norm [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      exact hk (.inl none) sf₁ sf₂ hsf
  · rw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr]
    uc_norm
    exact step (w := Sum.inr) (hbk₁ bq sf₁) (hbk₂ bq sf₂) (hBack bq hq hsf) hk

/-- Dummy-adversary execution equality for two deterministic (`pure`) ideal functionalities. -/
theorem exec_ideal_dummy_eq_of_pure_rel (C : Finset (Fin n))
    (env : Environment n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    (κ : ℕ) (z : List Bool)
    {init₁ : f₁.State} {init₂ : f₂.State}
    {in₁ : Fin n → In → f₁.State → Option Out × f₁.State}
    {in₂ : Fin n → In → f₂.State → Option Out × f₂.State}
    {bk₁ : BackQ → f₁.State → BackR × f₁.State}
    {bk₂ : BackQ → f₂.State → BackR × f₂.State}
    (hinit : f₁.init κ C = pure init₁ ∧ f₂.init κ C = pure init₂)
    (hin_eq : (∀ i x s, (f₁.onInput i x).run s = pure (in₁ i x s)) ∧
      (∀ i x s, (f₂.onInput i x).run s = pure (in₂ i x s)))
    (hbk_eq : (∀ q s, (f₁.onBackdoor q).run s = pure (bk₁ q s)) ∧
      (∀ q s, (f₂.onBackdoor q).run s = pure (bk₂ q s)))
    (R : f₁.State → f₂.State → Prop)
    (QAllow : (Fin n × In) ⊕ RoutedNetQ n In BackQ → Prop) (IAllow : In → Prop)
    (hQ : ∀ i x, QAllow (.inl (i, x)) ∨ QAllow (.inr (.inl (i, x))) → IAllow x)
    (hR₀ : R init₁ init₂)
    (hinput : ∀ i x s₁ s₂, R s₁ s₂ → IAllow x →
      (in₁ i x s₁).1 = (in₂ i x s₂).1 ∧ R (in₁ i x s₁).2 (in₂ i x s₂).2)
    (hback : ∀ bq s₁ s₂, QAllow (.inr (.inr bq)) → R s₁ s₂ →
      (bk₁ bq s₁).1 = (bk₂ bq s₂).1 ∧ R (bk₁ bq s₁).2 (bk₂ bq s₂).2)
    (hprog : (env κ z).QueriesSatisfy QAllow) :
    exec f₁.toProtocol (dummyAdversary n _ _) C env κ z =
      exec f₂.toProtocol (dummyAdversary n _ _) C env κ z := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  have hrun := corruptRouter_ideal_runFrom_intertwine_of_pure f₁ f₂ κ C
    hin_eq.1 hin_eq.2 hbk_eq.1 hbk_eq.2 (fun q => QAllow (.inl q)) (fun q => QAllow (.inr q)) R
    (fun i x _ _ _ hq hr => hinput i x _ _ hr (hQ i x (.inl hq)))
    (fun i x _ _ _ hq hr => hinput i x _ _ hr (hQ i x (.inr hq)))
    (fun bq _ _ hq hr => hback bq _ _ hq hr)
    (env κ z) (hprog.mono fun q hq => by rcases q with _ | (_ | _) <;> exact hq)
    init₁ init₂ hR₀ (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
  change Machine.closeProgram (ProbOracleComp.sample (f₁.init κ C) >>= fun s =>
      Prod.fst <$> (corruptRouter C (f₁.toProtocol κ C)).runFrom (env κ z) s) =
    Machine.closeProgram (ProbOracleComp.sample (f₂.init κ C) >>= fun s =>
      Prod.fst <$> (corruptRouter C (f₂.toProtocol κ C)).runFrom (env κ z) s)
  rw [hinit.1, hinit.2]
  uc_norm
  rw [← Machine.closeProgram_map, ← Machine.closeProgram_map, ← bind_pure_comp, ← bind_pure_comp]
  exact congrArg Machine.closeProgram hrun

end Bisimulation

/-! ### 4. Concrete `Game.SuccWithin` and `Game.IndistinguishableWithin` zero-error helpers -/

section ConcreteGames

variable {Adv Resource : Type*} {G G₁ G₂ : Adv → ℕ → Game} {Within : ℕ → Resource → Adv → Prop}

/-- Concrete `0`-error `Game.SuccWithin` when every supported outcome is `false`. -/
theorem succWithin_zero_of_support_false
    (h : ∀ κ r adv, Within κ r adv → ∀ b ∈ (G adv κ).support, b = false) :
    Game.SuccWithin G Within (fun _ _ => 0) := fun κ r adv hw => by
  have hzero : (G adv κ) true = 0 :=
    (PMF.apply_eq_zero_iff _ true).mpr fun hmem =>
      Bool.false_ne_true (h κ r adv hw true hmem).symm
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

/-- Concrete `0`-error `Game.SuccWithin` when `G adv κ = PMF.pure false`. -/
theorem succWithin_zero_of_eq_pure_false
    (h : ∀ κ r adv, Within κ r adv → G adv κ = PMF.pure false) :
    Game.SuccWithin G Within (fun _ _ => 0) :=
  fun κ r adv hw => by simp [h κ r adv hw, Game.succProbability]

/-- Concrete `0`-error `Game.IndistinguishableWithin` when `G₁ adv κ = G₂ adv κ`. -/
theorem indistinguishableWithin_zero_of_eq
    (h : ∀ κ r adv, Within κ r adv → G₁ adv κ = G₂ adv κ) :
    Game.IndistinguishableWithin G₁ G₂ Within (fun _ _ => 0) :=
  fun κ r adv hw => by rw [h κ r adv hw, Game.advantage_self]

end ConcreteGames

end Cslib.Crypto.Protocols.UC

end
