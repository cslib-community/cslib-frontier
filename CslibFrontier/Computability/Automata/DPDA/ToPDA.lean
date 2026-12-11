/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.DPDA.Basic
public import CslibFrontier.Computability.Automata.PDA.Basic
public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Translation from deterministic to nondeterministic pushdown automata

This module connects `Cslib.Automata.DPDA` to the shared one-stack `MPDA`/`PDA` model without
altering `DPDA`'s executable `enabledMove?` / `step?` interface or its step-exact memory-machine
translation (`Cslib.Automata.DPDA.toMemoryMachine`).

Each `DPDA` transition is expressed as a `PushdownRule`, compiled into primitive one-stack `MPDA`
operations (`PushdownRule.compileMPDA`), and prefixed with an initial push of `M.bottom`
(`MPDA.prependPush`). The resulting `PDA.FinalState` (and via `PDA.FinalState.toPDA`, `PDA`)
accepts the exact same language as `M`, preserves finiteness of states, stack symbols and
transitions, and matches each `DPDA` step of replacement `w` by `1 + w.length` primitive `MPDA`
steps.

## Main definitions

* `Cslib.Automata.DPDA.toPushdownRules`: the stack-replacement rule set of a `DPDA`.
* `Cslib.Automata.DPDA.toPDAFinalState`: translation of a `DPDA` to `PDA.FinalState`.
* `Cslib.Automata.DPDA.toPDA`: translation of a `DPDA` to `PDA` (final state and empty stack).

## Main results

* `Cslib.Automata.DPDA.relatesInSteps_iff_replaceLTS_mTr`: exact step-count correspondence between
  `DPDA.Step` and `PushdownRule.replaceLTS`.
* `Cslib.Automata.DPDA.toPDAFinalState_step_cost`: every `DPDA` move `m` executes in
  `1 + m.replacement.length` primitive `MPDA` steps.
* `Cslib.Automata.DPDA.language_toPDAFinalState`, `Cslib.Automata.DPDA.language_toPDA`: exact
  language preservation.
-/

public section

namespace Cslib.Automata.DPDA

variable {State Symbol Γ : Type*}

/-- The stack-replacement rules induced by the transition table of `M`. -/
@[expose] def toPushdownRules (M : DPDA State Symbol Γ) : Set (PushdownRule State Symbol Γ) :=
  {r | M.transition r.src r.pop r.label = some ⟨r.dst, r.push⟩}

/-- The rule set of a finite `DPDA` is finite. -/
theorem toPushdownRules_finite [Finite State] [Finite Symbol] [Finite Γ]
    (M : DPDA State Symbol Γ) : M.toPushdownRules.Finite := by
  let f : State × Γ × Option Symbol → Option (PushdownRule State Symbol Γ) :=
    fun ⟨q, γ, a⟩ => (M.transition q γ a).map fun m => ⟨q, a, γ, m.state, m.replacement⟩
  have hsub : some '' M.toPushdownRules ⊆ Set.range f := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨⟨r.src, r.pop, r.label⟩, ?_⟩
    simp only [f, Option.map_eq_some_iff]
    exact ⟨⟨r.dst, r.push⟩, hr, rfl⟩
  exact Set.Finite.of_finite_image ((Set.finite_range f).subset hsub)
    (fun _ _ _ _ h => Option.some.inj h)

/-- Single-step correspondence between `DPDA.Step` and `PushdownRule.replaceLTS`. -/
theorem step_iff_replaceLTS_tr (M : DPDA State Symbol Γ)
    {q q' : State} {input input' : List Symbol} {s s' : List Γ} :
    M.Step ⟨q, input, s⟩ ⟨q', input', s'⟩ ↔
      (input' = input ∧ (PushdownRule.replaceLTS M.toPushdownRules).Tr
        ⟨q, MPDA.Stacks.single s⟩ none ⟨q', MPDA.Stacks.single s'⟩) ∨
      ∃ a : Symbol, input = a :: input' ∧
        (PushdownRule.replaceLTS M.toPushdownRules).Tr
          ⟨q, MPDA.Stacks.single s⟩ (some a) ⟨q', MPDA.Stacks.single s'⟩ := by
  constructor
  · intro h
    unfold Step step? enabledMove? at h
    cases s with
    | nil => simp at h
    | cons γ tail =>
      simp only [List.head?_cons, List.tail_cons, Option.bind_some] at h
      cases he : M.transition q γ none with
      | some move =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        cases h
        exact Or.inl ⟨rfl, PushdownRule.replaceLTS_tr.mpr
          ⟨⟨q, none, γ, move.state, move.replacement⟩, he, rfl, rfl, rfl, tail, rfl, rfl⟩⟩
      | none =>
        simp only [he] at h
        cases input with
        | nil => simp at h
        | cons a rest =>
          simp only [List.head?_cons, List.tail_cons, Option.bind_some] at h
          cases hs : M.transition q γ (some a) with
          | none => simp [hs] at h
          | some move =>
            simp only [hs, Option.map_some, Option.some.injEq] at h
            cases h
            exact Or.inr ⟨a, rfl, PushdownRule.replaceLTS_tr.mpr
              ⟨⟨q, some a, γ, move.state, move.replacement⟩, hs, rfl, rfl, rfl, tail, rfl, rfl⟩⟩
  · rintro (⟨rfl, htr⟩ | ⟨a, rfl, htr⟩)
    · obtain ⟨r, hr, rfl, hlab, rfl, tail, hs, hs'⟩ := PushdownRule.replaceLTS_tr.mp htr
      simp only [MPDA.Stacks.single] at hs hs'
      subst hs; subst hs'
      change M.transition r.src r.pop r.label = some ⟨r.dst, r.push⟩ at hr
      rw [hlab] at hr
      exact step_of_epsilon hr
    · obtain ⟨r, hr, rfl, hlab, rfl, tail, hs, hs'⟩ := PushdownRule.replaceLTS_tr.mp htr
      simp only [MPDA.Stacks.single] at hs hs'
      subst hs; subst hs'
      change M.transition r.src r.pop r.label = some ⟨r.dst, r.push⟩ at hr
      rw [hlab] at hr
      exact step_of_symbol hr

/-- Exact step-count correspondence between `DPDA.Step` runs consuming `word` and `replaceLTS`
multistep runs whose non-ε labels are `word`. -/
theorem relatesInSteps_iff_replaceLTS_mTr (M : DPDA State Symbol Γ)
    {q q' : State} {word : List Symbol} {s s' : List Γ} {n : ℕ} :
    Relation.RelatesInSteps M.Step ⟨q, word, s⟩ ⟨q', [], s'⟩ n ↔
      ∃ νs : List (Option Symbol), νs.length = n ∧ νs.reduceOption = word ∧
        (PushdownRule.replaceLTS M.toPushdownRules).MTr
          ⟨q, MPDA.Stacks.single s⟩ νs ⟨q', MPDA.Stacks.single s'⟩ := by
  induction n generalizing q word s with
  | zero =>
    rw [Relation.RelatesInSteps.zero_iff]
    constructor
    · intro h
      cases h
      exact ⟨[], rfl, rfl, .refl⟩
    · rintro ⟨νs, hlen, rfl, hrun⟩
      obtain rfl : νs = [] := List.eq_nil_of_length_eq_zero hlen
      have hEq := LTS.MTr.nil_eq _ hrun
      obtain rfl : q = q' := congrArg MPDA.Config.state hEq
      obtain rfl : s = s' := congrFun (congrArg MPDA.Config.contents hEq) 0
      rfl
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨⟨q₁, inp₁, s₁⟩, hstep, hrest⟩ := h.succ'
      rcases (step_iff_replaceLTS_tr M).mp hstep with ⟨rfl, htr⟩ | ⟨a, rfl, htr⟩
      · obtain ⟨νs, hlen, hred, hm⟩ := ih.mp hrest
        exact ⟨none :: νs, by simp [hlen], by simpa using hred, .stepL htr hm⟩
      · obtain ⟨νs, hlen, hred, hm⟩ := ih.mp hrest
        exact ⟨some a :: νs, by simp [hlen], by simpa using hred, .stepL htr hm⟩
    · rintro ⟨νs, hlen, rfl, hrun⟩
      cases νs with
      | nil => simp at hlen
      | cons l νs' =>
        obtain ⟨c₁, htr, hrest⟩ := LTS.MTr.cons_iff.mp hrun
        have hσ₁ : c₁.contents = MPDA.Stacks.single (c₁.contents 0) :=
          MPDA.Stacks.eq_single_iff.mpr rfl
        have hc₁ : c₁ = ⟨c₁.state, MPDA.Stacks.single (c₁.contents 0)⟩ :=
          MPDA.Config.ext rfl hσ₁
        have htr' : (PushdownRule.replaceLTS M.toPushdownRules).Tr
            ⟨q, MPDA.Stacks.single s⟩ l ⟨c₁.state, MPDA.Stacks.single (c₁.contents 0)⟩ :=
          hc₁ ▸ htr
        have hrest' : (PushdownRule.replaceLTS M.toPushdownRules).MTr
            ⟨c₁.state, MPDA.Stacks.single (c₁.contents 0)⟩ νs' ⟨q', MPDA.Stacks.single s'⟩ :=
          hc₁ ▸ hrest
        have hsub := ih.mpr ⟨νs', by simpa using hlen, rfl, hrest'⟩
        cases l with
        | none =>
          exact .head _ ⟨c₁.state, νs'.reduceOption, c₁.contents 0⟩ _ n
            ((step_iff_replaceLTS_tr M).mpr (Or.inl ⟨rfl, htr'⟩)) hsub
        | some a =>
          have hred : (some a :: νs').reduceOption = a :: νs'.reduceOption := by
            rw [← List.singleton_append, List.reduceOption_append]; rfl
          rw [hred]
          exact .head _ ⟨c₁.state, νs'.reduceOption, c₁.contents 0⟩ _ n
            ((step_iff_replaceLTS_tr M).mpr (Or.inr ⟨a, rfl, htr'⟩)) hsub

/-- Translate a `DPDA` to a `PDA.FinalState` built on the shared one-stack `MPDA` model. -/
@[expose] def toPDAFinalState (M : DPDA State Symbol Γ) :
    PDA.FinalState (Option (PushdownRule.SimState M.toPushdownRules)) Symbol Γ :=
  ⟨(PushdownRule.compileMPDA M.toPushdownRules {M.start} M.accept).prependPush M.bottom⟩

/-- Every transition `M.transition q γ a = some move` executes in `M.toPDAFinalState.configLTS` in
exactly `1 + move.replacement.length` primitive one-stack `MPDA` steps. -/
theorem toPDAFinalState_step_cost (M : DPDA State Symbol Γ) {q : State} {γ : Γ}
    {a : Option Symbol} {move : Move State Γ} (h : M.transition q γ a = some move)
    (tail : List Γ) :
    ∃ μs : List (Option Symbol × MPDA.Op 1 Γ),
      μs.length = 1 + move.replacement.length ∧
      (μs.map Prod.fst).reduceOption = Option.toList a ∧
      M.toPDAFinalState.configLTS.MTr
        ⟨some (.ready q), MPDA.Stacks.single (γ :: tail)⟩ μs
        ⟨some (.ready move.state), MPDA.Stacks.single (move.replacement ++ tail)⟩ := by
  let r : PushdownRule State Symbol Γ := ⟨q, a, γ, move.state, move.replacement⟩
  obtain ⟨μs, hlen, hred, hrun⟩ :=
    PushdownRule.compileMPDA_configLTS_step (rules := M.toPushdownRules)
      (start := {M.start}) (accept := M.accept) (r := r) h tail
  exact ⟨μs, hlen, hred, MPDA.prependPush_configLTS_mTr_lift hrun⟩

/-- `DPDA.toPDAFinalState` preserves the accepted language exactly. -/
theorem language_toPDAFinalState (M : DPDA State Symbol Γ) :
    Acceptor.language M.toPDAFinalState = Acceptor.language M := by
  ext xs
  rw [Acceptor.mem_language, Acceptor.mem_language, DPDA.accepts_iff]
  simp only [Acceptor.Accepts, toPDAFinalState, MPDA.prependPush_start, MPDA.prependPush_accept,
    PushdownRule.compileMPDA_accept, Set.mem_singleton_iff, Set.mem_image]
  have hvis : ∀ μ ∈ xs.map some, μ ≠ (HasTau.τ : Option Symbol) := by
    intro μ hμ
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hμ
    exact Option.some_ne_none x
  constructor
  · rintro ⟨_, rfl, _, ⟨_, ⟨q', hq', rfl⟩, rfl⟩, σ, hrun⟩
    obtain ⟨_, hs₀, hrun'⟩ := MPDA.prependPush_inputLTS_sMTr_iff.mp hrun
    simp only [PushdownRule.compileMPDA_start, Set.mem_image, Set.mem_singleton_iff] at hs₀
    obtain ⟨_, rfl, rfl⟩ := hs₀
    have hsm : (PushdownRule.replaceLTS M.toPushdownRules).SMTr
        ⟨M.start, MPDA.Stacks.single [M.bottom]⟩ (xs.map some) ⟨q', σ⟩ :=
      (PushdownRule.compileMPDA_sMTr_iff M.toPushdownRules {M.start} M.accept).mp hrun'
    obtain ⟨νs, hνs, hmtr⟩ := (LTS.sMTr_iff_exists_mTr_filter hvis).mp hsm
    rw [εNA.filter_ne_τ_eq_map_some] at hνs
    have hred : νs.reduceOption = xs :=
      List.map_injective_iff.mpr (fun _ _ => Option.some.inj) hνs
    have hσ : σ = MPDA.Stacks.single (σ 0) := MPDA.Stacks.eq_single_iff.mpr rfl
    have hsteps := (relatesInSteps_iff_replaceLTS_mTr M).mpr
      ⟨νs, rfl, hred, hσ ▸ hmtr⟩
    exact ⟨q', hq', σ 0, hsteps.reflTransGen⟩
  · rintro ⟨q', hq', stack, hrun⟩
    obtain ⟨n, hsteps⟩ := hrun.relatesInSteps
    obtain ⟨νs, -, hred, hmtr⟩ := (relatesInSteps_iff_replaceLTS_mTr M).mp hsteps
    have hsm : (PushdownRule.replaceLTS M.toPushdownRules).SMTr
        ⟨M.start, MPDA.Stacks.single [M.bottom]⟩ (xs.map some)
        ⟨q', MPDA.Stacks.single stack⟩ :=
      (LTS.sMTr_iff_exists_mTr_filter hvis).mpr
        ⟨νs, by rw [εNA.filter_ne_τ_eq_map_some, hred], hmtr⟩
    have hcomp :=
      (PushdownRule.compileMPDA_sMTr_iff M.toPushdownRules {M.start} M.accept).mpr hsm
    refine ⟨none, rfl, some (.ready q'), ⟨.ready q', ⟨q', hq', rfl⟩, rfl⟩,
      MPDA.Stacks.single stack, ?_⟩
    exact MPDA.prependPush_inputLTS_sMTr_iff.mpr
      ⟨PushdownRule.SimState.ready M.start, ⟨M.start, rfl, rfl⟩, hcomp⟩

/-- `DPDA.toPDAFinalState` has finitely many transitions when `M` is finite. -/
theorem toPDAFinalState_finiteTransitions [Finite State] [Finite Symbol] [Finite Γ]
    (M : DPDA State Symbol Γ) : M.toPDAFinalState.FiniteTransitions :=
  MPDA.prependPush_finiteTransitions
    ((Set.finite_singleton M.start).image _)
    (PushdownRule.compileMPDA_finiteTransitions {M.start} M.accept M.toPushdownRules_finite)

/-- Translate a `DPDA` to a `PDA` (accepting by final state and empty stack). -/
@[expose] def toPDA (M : DPDA State Symbol Γ) :
    PDA (Option (Option (PushdownRule.SimState M.toPushdownRules))) Symbol Γ :=
  M.toPDAFinalState.toPDA

/-- `DPDA.toPDA` preserves the accepted language exactly. -/
theorem language_toPDA (M : DPDA State Symbol Γ) :
    Acceptor.language M.toPDA = Acceptor.language M :=
  M.toPDAFinalState.language_toPDA.trans M.language_toPDAFinalState

/-- `DPDA.toPDA` has finitely many transitions when `M` is finite. -/
theorem toPDA_finiteTransitions [Finite State] [Finite Symbol] [Finite Γ]
    (M : DPDA State Symbol Γ) : M.toPDA.FiniteTransitions :=
  have : Finite M.toPushdownRules := M.toPushdownRules_finite.to_subtype
  M.toPDAFinalState.toPDA_finiteTransitions (Set.toFinite _) M.toPDAFinalState_finiteTransitions

end Cslib.Automata.DPDA
