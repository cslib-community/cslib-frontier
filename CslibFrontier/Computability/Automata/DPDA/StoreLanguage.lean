/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.DPDA.Basic
public import Mathlib.Computability.DFA
import CslibFrontier.Computability.Automata.DPDA.ToPDA
import CslibFrontier.Computability.Automata.MPDA.StoreLanguage
import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Regularity of deterministic pushdown store languages

This file derives regularity of accessible stacks, co-accessible stacks, and pushdown store
languages for finite deterministic pushdown automata (`Cslib.Automata.DPDA`) from the general
single-stack `MPDA` theorem in `CslibFrontier.Computability.Automata.MPDA.StoreLanguage`
([AutebertBerstelBoasson1997], Section 5.3, Theorem 5.3; `1997CFLPDA.pdf`, p. 42).

Each replace-top transition of a `DPDA` pops one top symbol `γ` and pushes an arbitrary finite
word `move.replacement : List Γ`. Compiling `M.toPushdownRules` via `PushdownRule.compileMPDA`
yields a finite-control `MPDA 1` whose runs between `.ready` control states coincide with `DPDA`
runs (after forgetting the input stream). Restricting the `MPDA` store language to `.ready` states
via `MPDA.isRegular_acceptingRunStacksOn` preserves the exact stack contents of the `DPDA` without
leaking intermediate push-chain stacks.

## Main definitions

* `DPDA.reachableStacks`, `DPDA.coaccessibleStacks`: per-state accessible and co-accessible stack
  languages of a `DPDA`.
* `DPDA.acceptingRunStacks`: the pushdown store language of stack contents occurring on accepting
  runs of a `DPDA`.

## Main results

* `DPDA.isRegular_reachableStacks`, `DPDA.isRegular_coaccessibleStacks`: per-state accessible and
  co-accessible stacks of a finite `DPDA` are regular.
* `DPDA.isRegular_acceptingRunStacks`: regularity of `DPDA.acceptingRunStacks` for any regular
  family of accepting stack sets per control state.
* `DPDA.isRegular_acceptingRunStacks_finalState`: specialization to `DPDA`'s standard final-state
  `Acceptor` acceptance mode.

## References

* [J.-M. Autebert, J. Berstel, L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
-/

public section

namespace Cslib.Automata.DPDA

open Cslib.Language

variable {State Symbol Γ : Type*}

/-! ### Input-stream suffix invariance -/

private theorem step_append_input {M : DPDA State Symbol Γ} {q q' : State}
    {u u' suf : List Symbol} {s s' : List Γ}
    (h : M.Step ⟨q, u, s⟩ ⟨q', u', s'⟩) :
    M.Step ⟨q, u ++ suf, s⟩ ⟨q', u' ++ suf, s'⟩ := by
  rw [step_iff_replaceLTS_tr] at h ⊢
  rcases h with ⟨rfl, htr⟩ | ⟨a, rfl, htr⟩
  · exact Or.inl ⟨rfl, htr⟩
  · exact Or.inr ⟨a, rfl, htr⟩

private theorem reflTransGen_step_append_input {M : DPDA State Symbol Γ}
    {c₁ c₂ : Config State Symbol Γ} {suf : List Symbol}
    (h : Relation.ReflTransGen M.Step c₁ c₂) :
    Relation.ReflTransGen M.Step
      ⟨c₁.state, c₁.input ++ suf, c₁.stack⟩ ⟨c₂.state, c₂.input ++ suf, c₂.stack⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ hlast ih => exact ih.tail (step_append_input hlast)

private theorem step_exists_prefix_input {M : DPDA State Symbol Γ} {q q' : State}
    {u u' : List Symbol} {s s' : List Γ}
    (h : M.Step ⟨q, u, s⟩ ⟨q', u', s'⟩) :
    ∃ pref, u = pref ++ u' ∧ M.Step ⟨q, pref, s⟩ ⟨q', [], s'⟩ := by
  rcases (step_iff_replaceLTS_tr M).mp h with ⟨rfl, htr⟩ | ⟨a, rfl, htr⟩
  · exact ⟨[], rfl, (step_iff_replaceLTS_tr M).mpr (Or.inl ⟨rfl, htr⟩)⟩
  · exact ⟨[a], rfl, (step_iff_replaceLTS_tr M).mpr (Or.inr ⟨a, rfl, htr⟩)⟩

private theorem reflTransGen_step_strip_input {M : DPDA State Symbol Γ}
    {c₁ c₂ : Config State Symbol Γ} (h : Relation.ReflTransGen M.Step c₁ c₂) :
    ∃ pref, c₁.input = pref ++ c₂.input ∧
      Relation.ReflTransGen M.Step ⟨c₁.state, pref, c₁.stack⟩ ⟨c₂.state, [], c₂.stack⟩ := by
  induction h with
  | refl => exact ⟨[], rfl, .refl⟩
  | tail _ hlast ih =>
    obtain ⟨pref₁, hw₁, hrun₁⟩ := ih
    obtain ⟨pref₂, hu', hstep₂⟩ := step_exists_prefix_input hlast
    have hrun₁' := reflTransGen_step_append_input (suf := pref₂) hrun₁
    simp only [List.nil_append] at hrun₁'
    exact ⟨pref₁ ++ pref₂, by rw [hw₁, hu', List.append_assoc], hrun₁'.tail hstep₂⟩

/-! ### Reachability equivalence with `PushdownRule.compileMPDA` -/

private theorem simMPDA_reach_iff {M : DPDA State Symbol Γ} {q₁ q₂ : State}
    {s₁ s₂ : List Γ} :
    (∃ μs, (PushdownRule.compileMPDA M.toPushdownRules {M.start} M.accept).configLTS.MTr
      ⟨.ready q₁, MPDA.Stacks.single s₁⟩ μs ⟨.ready q₂, MPDA.Stacks.single s₂⟩) ↔
    (∃ w, Relation.ReflTransGen M.Step ⟨q₁, w, s₁⟩ ⟨q₂, [], s₂⟩) := by
  constructor
  · rintro ⟨μs, hrun⟩
    have hsm := (PushdownRule.compileMPDA_sMTr_iff M.toPushdownRules {M.start} M.accept).mp
      (MPDA.inputLTS_sMTr_iff.mpr ⟨μs, rfl, hrun⟩)
    obtain ⟨νs, hred, hmtr⟩ := LTS.sMTr_map_some_iff.mp hsm
    exact ⟨_, ((relatesInSteps_iff_replaceLTS_mTr M).mpr ⟨νs, rfl, hred, hmtr⟩).reflTransGen⟩
  · rintro ⟨w, hrun⟩
    obtain ⟨n, hsteps⟩ := hrun.relatesInSteps
    obtain ⟨νs, -, hred, hmtr⟩ := (relatesInSteps_iff_replaceLTS_mTr M).mp hsteps
    have hsm := (PushdownRule.compileMPDA_sMTr_iff M.toPushdownRules {M.start} M.accept).mpr
      (LTS.sMTr_map_some_iff.mpr ⟨νs, hred, hmtr⟩)
    obtain ⟨μs, -, hrun'⟩ := MPDA.inputLTS_sMTr_iff.mp hsm
    exact ⟨μs, hrun'⟩

/-! ### Accessible, co-accessible, and accepting-run stacks of a `DPDA` -/

/-- The language of stacks reachable in control state `q` from an initial configuration of `M`. -/
def reachableStacks (M : DPDA State Symbol Γ) (q : State) : Language Γ :=
  {s | ∃ word, Relation.ReflTransGen M.Step (M.initial word) ⟨q, [], s⟩}

@[simp]
theorem mem_reachableStacks {M : DPDA State Symbol Γ} {q : State} {s : List Γ} :
    s ∈ M.reachableStacks q ↔
      ∃ word, Relation.ReflTransGen M.Step (M.initial word) ⟨q, [], s⟩ :=
  Iff.rfl

/-- Reachability in `DPDA` is unchanged when arbitrary unread input `rem` remains. -/
theorem mem_reachableStacks_iff_exists_input {M : DPDA State Symbol Γ} {q : State} {s : List Γ} :
    s ∈ M.reachableStacks q ↔
      ∃ word rem, Relation.ReflTransGen M.Step (M.initial word) ⟨q, rem, s⟩ := by
  constructor
  · rintro ⟨word, h⟩
    exact ⟨word, [], h⟩
  · rintro ⟨word, rem, h⟩
    obtain ⟨pref, -, hpref⟩ := reflTransGen_step_strip_input h
    exact ⟨pref, hpref⟩

/-- The language of stacks in control state `q` that can reach an accepting configuration with
stack in `final qf` and empty unread input. -/
def coaccessibleStacks (M : DPDA State Symbol Γ) (final : State → Language Γ)
    (q : State) : Language Γ :=
  {s | ∃ word qf sf, sf ∈ final qf ∧ Relation.ReflTransGen M.Step ⟨q, word, s⟩ ⟨qf, [], sf⟩}

@[simp]
theorem mem_coaccessibleStacks {M : DPDA State Symbol Γ} {final : State → Language Γ}
    {q : State} {s : List Γ} :
    s ∈ M.coaccessibleStacks final q ↔
      ∃ word qf sf, sf ∈ final qf ∧ Relation.ReflTransGen M.Step ⟨q, word, s⟩ ⟨qf, [], sf⟩ :=
  Iff.rfl

/-- The pushdown store language of `M`: all stacks occurring on accepting runs from `M.initial`
to an accepting configuration with stack in `final qf` and empty unread input. -/
def acceptingRunStacks (M : DPDA State Symbol Γ) (final : State → Language Γ) : Language Γ :=
  {s | ∃ word rem q qf sf, sf ∈ final qf ∧
    Relation.ReflTransGen M.Step (M.initial word) ⟨q, rem, s⟩ ∧
    Relation.ReflTransGen M.Step ⟨q, rem, s⟩ ⟨qf, [], sf⟩}

@[simp]
theorem mem_acceptingRunStacks {M : DPDA State Symbol Γ} {final : State → Language Γ}
    {s : List Γ} :
    s ∈ M.acceptingRunStacks final ↔
      ∃ word rem q qf sf, sf ∈ final qf ∧
        Relation.ReflTransGen M.Step (M.initial word) ⟨q, rem, s⟩ ∧
        Relation.ReflTransGen M.Step ⟨q, rem, s⟩ ⟨qf, [], sf⟩ :=
  Iff.rfl

/-- A stack occurs on an accepting run of `M` iff it is both accessible and co-accessible at some
control state. -/
theorem mem_acceptingRunStacks_iff {M : DPDA State Symbol Γ} {final : State → Language Γ}
    {s : List Γ} :
    s ∈ M.acceptingRunStacks final ↔
      ∃ q, s ∈ M.reachableStacks q ∧ s ∈ M.coaccessibleStacks final q := by
  constructor
  · rintro ⟨word, rem, q, qf, sf, hsf, h₁, h₂⟩
    exact ⟨q, mem_reachableStacks_iff_exists_input.mpr ⟨word, rem, h₁⟩,
      ⟨rem, qf, sf, hsf, h₂⟩⟩
  · rintro ⟨q, ⟨u₁, h₁⟩, ⟨u₂, qf, sf, hsf, h₂⟩⟩
    have h₁' : Relation.ReflTransGen M.Step (M.initial (u₁ ++ u₂)) ⟨q, u₂, s⟩ := by
      simpa [initial] using reflTransGen_step_append_input (suf := u₂) h₁
    exact ⟨u₁ ++ u₂, u₂, q, qf, sf, hsf, h₁', h₂⟩

private def simInit (M : DPDA State Symbol Γ) :
    PushdownRule.SimState M.toPushdownRules → Language Γ
  | .ready q => { s | q = M.start ∧ s = [M.bottom] }
  | .pushing _ _ _ => 0

private def simFinal (M : DPDA State Symbol Γ) (final : State → Language Γ) :
    PushdownRule.SimState M.toPushdownRules → Language Γ
  | .ready q => final q
  | .pushing _ _ _ => 0

private theorem isRegular_simInit (M : DPDA State Symbol Γ)
    (x : PushdownRule.SimState M.toPushdownRules) :
    (simInit M x).IsRegular := by
  cases x with
  | ready q =>
    by_cases hq : q = M.start
    · have heq : simInit M (.ready q) = {[M.bottom]} :=
        Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
      rw [heq]
      exact IsRegular.singleton [M.bottom]
    · have heq : simInit M (.ready q) = 0 :=
        Set.ext fun _ => iff_of_false (fun h => hq h.1) id
      rw [heq]
      exact IsRegular.zero
  | pushing _ _ _ => exact IsRegular.zero

private theorem isRegular_simFinal (M : DPDA State Symbol Γ) {final : State → Language Γ}
    (hfinal : ∀ q, (final q).IsRegular) (x : PushdownRule.SimState M.toPushdownRules) :
    (simFinal M final x).IsRegular := by
  cases x with
  | ready q => exact hfinal q
  | pushing _ _ _ => exact IsRegular.zero

private theorem reachableStacks_eq_sim (M : DPDA State Symbol Γ) (q : State) :
    M.reachableStacks q =
      (PushdownRule.compileMPDA M.toPushdownRules {M.start} M.accept).reachableStacks
        (simInit M) (.ready q) := by
  ext s
  rw [mem_reachableStacks, MPDA.mem_reachableStacks]
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨μs, hμs⟩ := simMPDA_reach_iff.mpr ⟨w, h⟩
    exact ⟨.ready M.start, [M.bottom], μs, ⟨rfl, rfl⟩, hμs⟩
  · rintro ⟨q₀, s₀, μs, hs₀, hμs⟩
    cases q₀ with
    | pushing _ _ _ => exact False.elim hs₀
    | ready q₀ =>
      obtain ⟨rfl, rfl⟩ := hs₀
      exact simMPDA_reach_iff.mp ⟨μs, hμs⟩

private theorem coaccessibleStacks_eq_sim (M : DPDA State Symbol Γ)
    (final : State → Language Γ) (q : State) :
    M.coaccessibleStacks final q =
      (PushdownRule.compileMPDA M.toPushdownRules {M.start} M.accept).coaccessibleStacks
        (simFinal M final) (.ready q) := by
  ext s
  rw [mem_coaccessibleStacks, MPDA.mem_coaccessibleStacks]
  constructor
  · rintro ⟨w, qf, sf, hsf, h⟩
    obtain ⟨μs, hμs⟩ := simMPDA_reach_iff.mpr ⟨w, h⟩
    exact ⟨.ready qf, sf, μs, hsf, hμs⟩
  · rintro ⟨qf, sf, μs, hsf, hμs⟩
    cases qf with
    | pushing _ _ _ => exact False.elim hsf
    | ready qf =>
      obtain ⟨w, hw⟩ := simMPDA_reach_iff.mp ⟨μs, hμs⟩
      exact ⟨w, qf, sf, hsf, hw⟩

/-- For a finite `DPDA`, the stacks reachable in each control state form a regular language. -/
theorem isRegular_reachableStacks [Finite State] [Finite Symbol] [Finite Γ]
    (M : DPDA State Symbol Γ) (q : State) :
    (M.reachableStacks q).IsRegular := by
  rw [reachableStacks_eq_sim]
  exact (PushdownRule.compileMPDA M.toPushdownRules {M.start} M.accept).isRegular_reachableStacks
    (isRegular_simInit M) (.ready q)

/-- For a finite `DPDA` and regular accepting stack sets per control state, the co-accessible
stacks in each control state form a regular language. -/
theorem isRegular_coaccessibleStacks [Finite State] [Finite Symbol] [Finite Γ]
    (M : DPDA State Symbol Γ) {final : State → Language Γ}
    (hfinal : ∀ qf, (final qf).IsRegular) (q : State) :
    (M.coaccessibleStacks final q).IsRegular := by
  rw [coaccessibleStacks_eq_sim]
  exact (PushdownRule.compileMPDA M.toPushdownRules {M.start} M.accept).isRegular_coaccessibleStacks
    (isRegular_simFinal M hfinal) (.ready q)

/-- Theorem 5.3 in Section 5.3 (`1997CFLPDA.pdf`, p. 42) of [AutebertBerstelBoasson1997] for
finite deterministic pushdown automata with replace-top transitions and regular accepting stack
sets per state. -/
theorem isRegular_acceptingRunStacks [Finite State] [Finite Symbol] [Finite Γ]
    (M : DPDA State Symbol Γ) {final : State → Language Γ}
    (hfinal : ∀ qf, (final qf).IsRegular) :
    (M.acceptingRunStacks final).IsRegular := by
  have heq : M.acceptingRunStacks final =
      (PushdownRule.compileMPDA M.toPushdownRules {M.start} M.accept).acceptingRunStacksOn
        (simInit M) (simFinal M final) (Set.range PushdownRule.SimState.ready) := by
    ext s
    rw [mem_acceptingRunStacks_iff, MPDA.mem_acceptingRunStacksOn]
    constructor
    · rintro ⟨q, hacc, hco⟩
      exact ⟨.ready q, ⟨q, rfl⟩, reachableStacks_eq_sim M q ▸ hacc,
        coaccessibleStacks_eq_sim M final q ▸ hco⟩
    · rintro ⟨_, ⟨q, rfl⟩, hacc, hco⟩
      exact ⟨q, (reachableStacks_eq_sim M q).symm ▸ hacc,
        (coaccessibleStacks_eq_sim M final q).symm ▸ hco⟩
  rw [heq]
  exact (PushdownRule.compileMPDA M.toPushdownRules {M.start} M.accept)
    |>.isRegular_acceptingRunStacksOn
      (isRegular_simInit M) (isRegular_simFinal M hfinal) (Set.range PushdownRule.SimState.ready)

/-- Regularity of stacks occurring on accepting runs of a finite `DPDA` under its standard
final-state `Acceptor` acceptance mode. -/
theorem isRegular_acceptingRunStacks_finalState [Finite State] [Finite Symbol] [Finite Γ]
    (M : DPDA State Symbol Γ) :
    Language.IsRegular ({s : List Γ |
      ∃ word rem q qf sf, qf ∈ M.accept ∧
        Relation.ReflTransGen M.Step (M.initial word) ⟨q, rem, s⟩ ∧
        Relation.ReflTransGen M.Step ⟨q, rem, s⟩ ⟨qf, [], sf⟩} : Language Γ) := by
  let final : State → Language Γ := (MPDA.AcceptanceMode.finalState M.accept).stacks
  have heq : ({s : List Γ |
      ∃ word rem q qf sf, qf ∈ M.accept ∧
        Relation.ReflTransGen M.Step (M.initial word) ⟨q, rem, s⟩ ∧
        Relation.ReflTransGen M.Step ⟨q, rem, s⟩ ⟨qf, [], sf⟩} : Language Γ) =
      M.acceptingRunStacks final := by
    ext s
    exact (mem_acceptingRunStacks (final := final)).symm
  rw [heq]
  exact M.isRegular_acceptingRunStacks (MPDA.AcceptanceMode.finalState M.accept).isRegular_stacks

/-! ### Multi-symbol replace-top witness -/

/-- Non-vacuity witness exercising a `DPDA` with a two-symbol replacement rule `[true, false]`. -/
private example :
    ∃ M : DPDA Unit Unit Bool,
      [true, false] ∈ M.acceptingRunStacks (fun _ => ⊤) ∧
      (M.acceptingRunStacks (fun _ => ⊤)).IsRegular := by
  let M : DPDA Unit Unit Bool :=
    { start := ()
      bottom := false
      accept := {()}
      transition := fun _ γ a =>
        match γ, a with
        | false, some () => some ⟨(), [true, false]⟩
        | _, _ => none
      epsilon_exclusive := fun _ γ _ h => by cases γ <;> simp at h }
  refine ⟨M, ?_, M.isRegular_acceptingRunStacks fun _ => IsRegular.top⟩
  have hstep : M.Step (M.initial [()]) ⟨(), [], [true, false]⟩ :=
    step_of_symbol (M := M) (q := ()) (γ := false) (a := ()) (input := []) (tail := []) rfl
  exact mem_acceptingRunStacks.mpr ⟨[()], [], (), (), [true, false], trivial, .single hstep, .refl⟩

end Cslib.Automata.DPDA
