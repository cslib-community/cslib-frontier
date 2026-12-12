/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.DPDA.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Complementation of deterministic pushdown automata

Given a deterministic pushdown automaton `M : DPDA State Symbol Γ`, this module constructs a
complemented deterministic pushdown automaton `M.compl : DPDA (DPDA.ComplState State) Symbol
(Option Γ)` accepting the exact complement of `Acceptor.language M` (`DPDA.language_compl`).

Directly complementing `M.accept` fails for three reasons:
1. `M` can get stuck mid-word (empty stack or missing input transition), rejecting without
   exhausting the input.
2. After exhausting the input (or between input symbols), `M` can execute a burst of ε-moves
   that visits both accepting and non-accepting states; acceptance holds as soon as *any*
   configuration with empty remaining input is accepting.
3. `M` can enter an infinite ε-computation (either a finite-stack ε-cycle or an unbounded-stack
   ε-loop), which never reads further input symbols and accepts an empty remaining input iff
   some step along the infinite ε-run visits `M.accept`.

## Construction

The complemented automaton `M.compl` adds a permanent bottom-of-stack sentinel `none : Option Γ`
below `M`'s stack symbols `some γ`, so its stack never empties. Its control states track the
phase of each ε-burst:

* `ComplState.init` pushes `some M.bottom` above `none` and enters simulation of `M.start`.
* `ComplState.sim q seenAcc` simulates `M`'s ε-moves from `q` while tracking in `seenAcc`
  whether an accepting state of `M` has been visited in the current ε-burst (including `q`).
  Whenever the top symbol `γ` of `M`'s stack starts an infinite ε-computation from `(q, [γ])`,
  `M.compl` exits the ε-burst immediately: to `ComplState.endRej` if `seenAcc` holds or the
  infinite ε-run visits `M.accept`, and to `ComplState.deadAcc` otherwise. Because any infinite
  ε-run attains a minimum stack height and never drops below that height afterward, every
  infinite ε-run reaches such a pair `(q, γ)` in finitely many steps, guaranteeing that every
  ε-burst of `M.compl` terminates.
* `ComplState.read q acc` is entered once a terminating ε-burst finishes with no further
  ε-move at `(q, γ)`; it accepts on empty remaining input iff `acc = true` (i.e. `!seenAcc`),
  and on any input symbol `a` either follows `M.transition q γ (some a)` (resetting `seenAcc`)
  or moves to `ComplState.deadAcc` if `M` is blocked.
* `ComplState.endRej` rejects on empty remaining input and moves to `ComplState.deadAcc` on any
  further input symbol.
* `ComplState.deadAcc` consumes all remaining input symbols and accepts.

`DPDA.compl` is `noncomputable` because its transitions branch classically on membership in
`M.accept : Set State` and on whether `(q, [γ])` initiates an infinite (or accepting infinite)
ε-computation; it establishes language closure without asserting a decision procedure or runtime
bound.

## Main definitions

* `Cslib.Automata.DPDA.ComplState`: control states of the complemented DPDA.
* `Cslib.Automata.DPDA.compl`: the complemented DPDA recognizing `(Acceptor.language M)ᶜ`.

## Main results

* `Cslib.Automata.DPDA.accepts_compl_iff`: `M.compl` accepts a word iff `M` does not.
* `Cslib.Automata.DPDA.language_compl`: `Acceptor.language M.compl = (Acceptor.language M)ᶜ`.

## References

* [J.-M. Autebert, J. Berstel, and L. Boasson, *Context-Free Languages and Pushdown Automata*,
  §5.2, Theorem 5.2][AutebertBerstelBoasson1997]
* [S. Ginsburg and S. A. Greibach, *Deterministic Context Free Languages*,
  Theorem 2.1][GinsburgGreibach1966]
* [J. E. Hopcroft, R. Motwani, and J. D. Ullman, *Introduction to Automata Theory, Languages,
  and Computation*, §6.4][Hopcroft2006]
-/

public section

namespace Cslib.Automata.DPDA

variable {State Symbol Γ : Type*}

/-! ### Pure ε-computations and infinite ε-runs -/

/-- A control state and stack snapshot used to analyze ε-computations independently of input. -/
private structure EpsCfg (State Γ : Type*) where
  state : State
  stack : List Γ

/-- One ε-transition step of `M` on an ε-configuration. -/
private def epsStep? (M : DPDA State Symbol Γ) (c : EpsCfg State Γ) :
    Option (EpsCfg State Γ) :=
  match c.stack with
  | [] => none
  | γ :: tail =>
      (M.transition c.state γ none).map fun move => ⟨move.state, move.replacement ++ tail⟩

/-- Result of iterating `epsStep?` for `n` steps from `c`. -/
private def epsIter (M : DPDA State Symbol Γ) (c : EpsCfg State Γ) :
    ℕ → Option (EpsCfg State Γ)
  | 0 => some c
  | n + 1 => (M.epsIter c n).bind M.epsStep?

/-- Starting from control state `q` and singleton stack `[γ]`, `M` performs infinitely many
consecutive ε-transitions (never emptying `[γ]` and never reaching a non-ε configuration). -/
private def EpsLoops (M : DPDA State Symbol Γ) (q : State) (γ : Γ) : Prop :=
  ∀ n : ℕ, (M.epsIter ⟨q, [γ]⟩ n).isSome

/-- `(q, [γ])` initiates an infinite ε-computation that visits at least one accepting state. -/
private def EpsLoopsAccepts (M : DPDA State Symbol Γ) (q : State) (γ : Γ) : Prop :=
  M.EpsLoops q γ ∧ ∃ n d, M.epsIter ⟨q, [γ]⟩ n = some d ∧ d.state ∈ M.accept

private theorem epsIter_add (M : DPDA State Symbol Γ) (c : EpsCfg State Γ) (m n : ℕ) :
    M.epsIter c (m + n) = (M.epsIter c m).bind (fun d => M.epsIter d n) := by
  induction n with
  | zero =>
    simp [epsIter]
  | succ n ih =>
    rw [← Nat.add_assoc, epsIter, ih, Option.bind_assoc]
    rfl

private theorem epsStep?_append (M : DPDA State Symbol Γ) {q : State} {s tail : List Γ}
    (hs : s ≠ []) :
    M.epsStep? ⟨q, s ++ tail⟩ =
      (M.epsStep? ⟨q, s⟩).map fun d => ⟨d.state, d.stack ++ tail⟩ := by
  cases s with
  | nil => exact absurd rfl hs
  | cons γ rest =>
    simp [epsStep?, Option.map_map, Function.comp_def, List.append_assoc]

private theorem epsStep?_eq_some_ne_nil {M : DPDA State Symbol Γ} {c d : EpsCfg State Γ}
    (h : M.epsStep? c = some d) : c.stack ≠ [] := by
  intro hnil
  cases c with
  | mk q s =>
    simp only at hnil
    subst hnil
    simp [epsStep?] at h

private theorem epsIter_append (M : DPDA State Symbol Γ) {q : State} {s tail : List Γ}
    {n : ℕ} {d : EpsCfg State Γ} (h : M.epsIter ⟨q, s⟩ n = some d) :
    M.epsIter ⟨q, s ++ tail⟩ n = some ⟨d.state, d.stack ++ tail⟩ := by
  induction n generalizing d with
  | zero =>
    simp only [epsIter, Option.some.injEq] at h ⊢
    cases h
    rfl
  | succ n ih =>
    simp only [epsIter, Option.bind_eq_some_iff] at h
    rcases h with ⟨e, he, hstep⟩
    have hne : e.stack ≠ [] := epsStep?_eq_some_ne_nil hstep
    rw [epsIter, ih he, Option.bind_some, epsStep?_append M hne, hstep]
    rfl

private theorem epsIter_strip_tail (M : DPDA State Symbol Γ) {q : State} {s tail : List Γ}
    {n : ℕ} {d : EpsCfg State Γ}
    (hgt : ∀ j < n, ∃ e, M.epsIter ⟨q, s ++ tail⟩ j = some e ∧ tail.length < e.stack.length)
    (hd : M.epsIter ⟨q, s ++ tail⟩ n = some d) :
    ∃ u : List Γ, d.stack = u ++ tail ∧ M.epsIter ⟨q, s⟩ n = some ⟨d.state, u⟩ := by
  induction n generalizing d with
  | zero =>
    cases Option.some.inj hd
    exact ⟨s, rfl, rfl⟩
  | succ n ih =>
    rcases Option.bind_eq_some_iff.mp hd with ⟨⟨eq, es⟩, he, hstep⟩
    obtain ⟨u, hstack, he'⟩ := ih (fun j hj => hgt j (Nat.lt_succ_of_lt hj)) he
    obtain ⟨e', he'', hlen⟩ := hgt n (Nat.lt_succ_self n)
    cases Option.some.inj (he''.symm.trans he)
    have hu : u ≠ [] := fun hnil => by
      rw [hstack, hnil, List.nil_append] at hlen
      exact Nat.lt_irrefl _ hlen
    subst hstack
    rw [epsStep?_append M hu, Option.map_eq_some_iff] at hstep
    rcases hstep with ⟨x, hx, rfl⟩
    exact ⟨x.stack, rfl, by simp [epsIter, he', hx]⟩

/-- Every infinite ε-run reaches a configuration whose stack top itself initiates an infinite
ε-run (at a step attaining the global minimum stack height). -/
private theorem exists_epsLoops_of_infinite (M : DPDA State Symbol Γ) {c : EpsCfg State Γ}
    (hinf : ∀ n, (M.epsIter c n).isSome) :
    ∃ n₀ q γ tail, M.epsIter c n₀ = some ⟨q, γ :: tail⟩ ∧ M.EpsLoops q γ := by
  classical
  let len : ℕ → ℕ := fun n => ((M.epsIter c n).get (hinf n)).stack.length
  have hex : ∃ m, ∃ n, len n = m := ⟨len 0, 0, rfl⟩
  obtain ⟨n₀, hn₀⟩ := Nat.find_spec hex
  have hmin : ∀ n, len n₀ ≤ len n := fun n => hn₀.symm ▸ Nat.find_min' hex ⟨n, rfl⟩
  set d₀ := (M.epsIter c n₀).get (hinf n₀)
  have hd₀ : M.epsIter c n₀ = some d₀ := (Option.some_get (hinf n₀)).symm
  have hne : d₀.stack ≠ [] := by
    have hnext := hinf (n₀ + 1)
    rw [epsIter, hd₀, Option.bind_some] at hnext
    exact epsStep?_eq_some_ne_nil (Option.some_get hnext).symm
  cases hst : d₀.stack with
  | nil => exact absurd hst hne
  | cons γ tail =>
    refine ⟨n₀, d₀.state, γ, tail, hst ▸ hd₀, fun k => ?_⟩
    have hshift : ∀ j, M.epsIter ⟨d₀.state, [γ] ++ tail⟩ j = M.epsIter c (n₀ + j) := fun j => by
      rw [epsIter_add, hd₀, Option.bind_some, List.singleton_append, ← hst]
    have hgt : ∀ j < k, ∃ e,
        M.epsIter ⟨d₀.state, [γ] ++ tail⟩ j = some e ∧ tail.length < e.stack.length := by
      intro j _
      refine ⟨(M.epsIter c (n₀ + j)).get (hinf (n₀ + j)), by rw [hshift j, Option.some_get], ?_⟩
      have hlen0 : tail.length + 1 = len n₀ := by simp [len, d₀, hst]
      exact Nat.lt_of_succ_le (hlen0.trans_le (hmin (n₀ + j)))
    obtain ⟨u, _, hu⟩ :=
      epsIter_strip_tail M hgt (by rw [hshift k]; exact (Option.some_get (hinf (n₀ + k))).symm)
    simp [hu]

/-! ### Finite-step simulation termination -/

/-- Inductive witness that `M.compl` exits its ε-simulation phase from `c` in `n` steps. -/
private inductive SimStopsIn (M : DPDA State Symbol Γ) : EpsCfg State Γ → ℕ → Prop
  | empty (q : State) : SimStopsIn M ⟨q, []⟩ 0
  | loops (q : State) (γ : Γ) (tail : List Γ) (h : M.EpsLoops q γ) :
      SimStopsIn M ⟨q, γ :: tail⟩ 0
  | noEps (q : State) (γ : Γ) (tail : List Γ) (h : M.transition q γ none = none) :
      SimStopsIn M ⟨q, γ :: tail⟩ 0
  | step (q : State) (γ : Γ) (tail : List Γ) (move : Move State Γ) (n : ℕ)
      (hnl : ¬ M.EpsLoops q γ)
      (htr : M.transition q γ none = some move)
      (hnext : SimStopsIn M ⟨move.state, move.replacement ++ tail⟩ n) :
      SimStopsIn M ⟨q, γ :: tail⟩ (n + 1)

private theorem exists_simStopsIn_of_event (M : DPDA State Symbol Γ) :
    ∀ n c,
      (M.epsIter c n = none ∨
        ∃ q γ tail, M.epsIter c n = some ⟨q, γ :: tail⟩ ∧ M.EpsLoops q γ) →
      ∃ k, SimStopsIn M c k
  | 0, c, h => by
    rcases h with hnone | ⟨q, γ, tail, heq, hloop⟩
    · simp [epsIter] at hnone
    · simp only [epsIter, Option.some.injEq] at heq
      cases heq
      exact ⟨0, .loops q γ tail hloop⟩
  | n + 1, ⟨q₀, []⟩, _ => ⟨0, .empty q₀⟩
  | n + 1, ⟨q₀, γ₀ :: tail₀⟩, h => by
    by_cases hloop₀ : M.EpsLoops q₀ γ₀
    · exact ⟨0, .loops q₀ γ₀ tail₀ hloop₀⟩
    · cases htr : M.transition q₀ γ₀ none with
      | none => exact ⟨0, .noEps q₀ γ₀ tail₀ htr⟩
      | some move =>
        have hstep : M.epsIter ⟨q₀, γ₀ :: tail₀⟩ 1 =
            some ⟨move.state, move.replacement ++ tail₀⟩ := by
          simp [epsIter, epsStep?, htr]
        have hshift : M.epsIter ⟨q₀, γ₀ :: tail₀⟩ (n + 1) =
            M.epsIter ⟨move.state, move.replacement ++ tail₀⟩ n := by
          have hadd := epsIter_add M ⟨q₀, γ₀ :: tail₀⟩ 1 n
          rw [Nat.add_comm] at hadd
          rw [hadd, hstep, Option.bind_some]
        rw [hshift] at h
        obtain ⟨k, hk⟩ := exists_simStopsIn_of_event M n _ h
        exact ⟨k + 1, .step q₀ γ₀ tail₀ move k hloop₀ htr hk⟩

private theorem exists_simStopsIn (M : DPDA State Symbol Γ) (c : EpsCfg State Γ) :
    ∃ k, SimStopsIn M c k := by
  by_cases hinf : ∀ n, (M.epsIter c n).isSome
  · obtain ⟨n₀, q, γ, tail, hreach, hloop⟩ := exists_epsLoops_of_infinite M hinf
    exact exists_simStopsIn_of_event M n₀ c (Or.inr ⟨q, γ, tail, hreach, hloop⟩)
  · push Not at hinf
    obtain ⟨n, hn⟩ := hinf
    exact exists_simStopsIn_of_event M n c (Or.inl (Option.not_isSome_iff_eq_none.mp hn))

/-! ### Configuration runs and acceptance from a configuration -/

/-- Result of iterating `M.step?` for `n` steps from configuration `c`. -/
private def runSteps (M : DPDA State Symbol Γ) (c : Config State Symbol Γ) :
    ℕ → Option (Config State Symbol Γ)
  | 0 => some c
  | n + 1 => (M.runSteps c n).bind M.step?

private theorem reflTransGen_step_iff_exists_runSteps (M : DPDA State Symbol Γ)
    (c d : Config State Symbol Γ) :
    Relation.ReflTransGen M.Step c d ↔ ∃ n, M.runSteps c n = some d := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, by simp [runSteps, hn, show M.step? _ = some _ from hstep]⟩
  · rintro ⟨n, hn⟩
    induction n generalizing d with
    | zero =>
      simp only [runSteps, Option.some.injEq] at hn
      cases hn
      exact .refl
    | succ n ih =>
      simp only [runSteps, Option.bind_eq_some_iff] at hn
      rcases hn with ⟨e, he, hstep⟩
      exact (ih e he).tail hstep

private theorem runSteps_eq_of_epsIter (M : DPDA State Symbol Γ) {q : State} {s : List Γ}
    {w : List Symbol} {n : ℕ} {d : EpsCfg State Γ} (h : M.epsIter ⟨q, s⟩ n = some d) :
    M.runSteps ⟨q, w, s⟩ n = some ⟨d.state, w, d.stack⟩ := by
  induction n generalizing d with
  | zero =>
    simp only [epsIter, Option.some.injEq] at h
    cases h
    rfl
  | succ n ih =>
    simp only [epsIter, Option.bind_eq_some_iff] at h
    rcases h with ⟨e, he, hstep⟩
    cases hst : e.stack with
    | nil => exact absurd hst (epsStep?_eq_some_ne_nil hstep)
    | cons γ tail =>
      simp only [epsStep?, hst, Option.map_eq_some_iff] at hstep
      rcases hstep with ⟨move, htr, hmove⟩
      cases hmove
      have hms : M.step? ⟨e.state, w, γ :: tail⟩ =
          some ⟨move.state, w, move.replacement ++ tail⟩ :=
        step_of_epsilon htr
      rw [runSteps, ih he, Option.bind_some, hst, hms]

/-- `M` accepts starting from configuration `c` if some finite run from `c` consumes all
remaining input and reaches an accepting state. -/
private def AcceptsFrom (M : DPDA State Symbol Γ) (c : Config State Symbol Γ) : Prop :=
  ∃ q ∈ M.accept, ∃ stack, Relation.ReflTransGen M.Step c ⟨q, [], stack⟩

private theorem acceptsFrom_of_step {M : DPDA State Symbol Γ} {c d : Config State Symbol Γ}
    (hstep : M.step? c = some d) :
    M.AcceptsFrom c ↔ (c.input = [] ∧ c.state ∈ M.accept) ∨ M.AcceptsFrom d := by
  constructor
  · rintro ⟨q, hq, stack, hrun⟩
    rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨e, he, hrest⟩
    · exact Or.inl ⟨rfl, hq⟩
    · have hed : e = d := step_deterministic he hstep
      subst hed
      exact Or.inr ⟨q, hq, stack, hrest⟩
  · rintro (⟨hin, hacc⟩ | ⟨q, hq, stack, hrun⟩)
    · cases c with
      | mk q inp st =>
        simp only at hin hacc
        subst hin
        exact ⟨q, hacc, st, .refl⟩
    · exact ⟨q, hq, stack, Relation.ReflTransGen.head hstep hrun⟩

private theorem acceptsFrom_of_step_none {M : DPDA State Symbol Γ} {c : Config State Symbol Γ}
    (hnone : M.step? c = none) :
    M.AcceptsFrom c ↔ c.input = [] ∧ c.state ∈ M.accept := by
  constructor
  · rintro ⟨q, hq, stack, hrun⟩
    rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨e, he, _⟩
    · exact ⟨rfl, hq⟩
    · cases hnone.symm.trans he
  · rintro ⟨hin, hacc⟩
    cases c with
    | mk q inp st =>
      simp only at hin hacc
      subst hin
      exact ⟨q, hacc, st, .refl⟩

private theorem acceptsFrom_of_epsLoops (M : DPDA State Symbol Γ) {q : State} {γ : Γ}
    {w : List Symbol} {tail : List Γ} (hloop : M.EpsLoops q γ) :
    M.AcceptsFrom ⟨q, w, γ :: tail⟩ ↔ w = [] ∧ M.EpsLoopsAccepts q γ := by
  constructor
  · rintro ⟨qf, hqf, stack, hrun⟩
    rw [reflTransGen_step_iff_exists_runSteps] at hrun
    rcases hrun with ⟨n, hn⟩
    set d := (M.epsIter ⟨q, [γ]⟩ n).get (hloop n)
    have hd : M.epsIter ⟨q, [γ]⟩ n = some d := (Option.some_get (hloop n)).symm
    have hrun' : M.runSteps ⟨q, w, γ :: tail⟩ n = some ⟨d.state, w, d.stack ++ tail⟩ :=
      runSteps_eq_of_epsIter M (epsIter_append M (tail := tail) hd)
    have heq : Config.mk d.state w (d.stack ++ tail) = ⟨qf, [], stack⟩ :=
      Option.some.inj (hrun'.symm.trans hn)
    cases heq
    exact ⟨rfl, hloop, n, d, hd, hqf⟩
  · rintro ⟨rfl, _, n, d, hd, hacc⟩
    refine ⟨d.state, hacc, d.stack ++ tail, ?_⟩
    rw [reflTransGen_step_iff_exists_runSteps]
    exact ⟨n, runSteps_eq_of_epsIter M (epsIter_append M (tail := tail) hd)⟩

/-! ### The complemented DPDA -/

/-- Control states of the complemented deterministic pushdown automaton `DPDA.compl`. -/
inductive ComplState (State : Type*) where
  /-- Initial state that pushes `M.bottom` above the bottom-of-stack sentinel `none`. -/
  | init
  /-- Simulating `M` in control state `q` during an ε-burst; `seenAcc` records whether `M` has
  visited an accepting state in the current ε-burst (including `q`). -/
  | sim (q : State) (seenAcc : Bool)
  /-- Reading state entered once a terminating ε-burst reaches `(q, γ)` with no ε-move; accepts
  on empty remaining input iff `acc = true`, and otherwise reads the next symbol like `M`. -/
  | read (q : State) (acc : Bool)
  /-- Non-accepting boundary state reached after an accepting ε-burst that empties `M`'s stack
  or enters an infinite ε-computation: rejects on empty input and enters `deadAcc` on any
  further input symbol. -/
  | endRej
  /-- Accepting sink state that consumes all remaining input symbols and accepts. -/
  | deadAcc

instance [Finite State] : Finite (ComplState State) := by
  let enc : ComplState State → (State × Bool ⊕ State × Bool) ⊕ (Unit ⊕ Unit ⊕ Unit)
    | .init => .inr (.inl ())
    | .endRej => .inr (.inr (.inl ()))
    | .deadAcc => .inr (.inr (.inr ()))
    | .sim q b => .inl (.inl (q, b))
    | .read q b => .inl (.inr (q, b))
  refine Finite.of_injective enc ?_
  intro x y h
  cases x <;> cases y <;> simp [enc] at h <;> simp [h]

open Classical in
/-- The complemented deterministic pushdown automaton of `M`, recognizing `(Acceptor.language M)ᶜ`.

This definition is `noncomputable` because its transition table branches classically on membership
in `M.accept : Set State` and on whether a state-symbol pair `(q, γ)` initiates an infinite (or
accepting infinite) ε-computation. -/
noncomputable def compl (M : DPDA State Symbol Γ) :
    DPDA (ComplState State) Symbol (Option Γ) where
  start := .init
  bottom := none
  accept := { s | s = .deadAcc ∨ ∃ q, s = .read q true }
  transition := fun s top inp =>
    match s, top, inp with
    | .init, none, none =>
        some ⟨.sim M.start (decide (M.start ∈ M.accept)), [some M.bottom, none]⟩
    | .init, some _, none => none
    | .init, _, some _ => none
    | .sim _ seen, none, none =>
        some ⟨if seen then .endRej else .deadAcc, [none]⟩
    | .sim q seen, some γ, none =>
        if M.EpsLoops q γ then
          some ⟨if seen = true ∨ M.EpsLoopsAccepts q γ then .endRej else .deadAcc,
            [some γ]⟩
        else
          match M.transition q γ none with
          | some move =>
              some ⟨.sim move.state (seen || decide (move.state ∈ M.accept)),
                move.replacement.map some⟩
          | none =>
              some ⟨.read q (!seen), [some γ]⟩
    | .sim _ _, _, some _ => none
    | .read _ _, _, none => none
    | .read q _, some γ, some a =>
        match M.transition q γ (some a) with
        | some move =>
            some ⟨.sim move.state (decide (move.state ∈ M.accept)),
              move.replacement.map some⟩
        | none =>
            some ⟨.deadAcc, [some γ]⟩
    | .read _ _, none, some _ =>
        some ⟨.deadAcc, [none]⟩
    | .endRej, _, none => none
    | .endRej, x, some _ => some ⟨.deadAcc, [x]⟩
    | .deadAcc, _, none => none
    | .deadAcc, x, some _ => some ⟨.deadAcc, [x]⟩
  epsilon_exclusive := by
    intro q γ a h
    cases q <;> cases γ <;> simp at h ⊢

/-! ### Correctness of `DPDA.compl` -/

private theorem acceptsFrom_of_step_notMem {M : DPDA State Symbol Γ} {c d : Config State Symbol Γ}
    (hstep : M.step? c = some d) (hnot : c.state ∉ M.accept) :
    M.AcceptsFrom c ↔ M.AcceptsFrom d := by
  rw [acceptsFrom_of_step hstep]
  simp [hnot]

private theorem acceptsFrom_deadAcc (M : DPDA State Symbol Γ) (w : List Symbol)
    (x : Option Γ) (rest : List (Option Γ)) :
    M.compl.AcceptsFrom ⟨.deadAcc, w, x :: rest⟩ := by
  induction w with
  | nil => exact ⟨.deadAcc, Or.inl rfl, x :: rest, .refl⟩
  | cons a w ih =>
    exact (acceptsFrom_of_step (by simp [compl, step?, enabledMove?])).mpr (Or.inr ih)

private theorem acceptsFrom_endRej_iff (M : DPDA State Symbol Γ) (w : List Symbol)
    (x : Option Γ) (rest : List (Option Γ)) :
    M.compl.AcceptsFrom ⟨.endRej, w, x :: rest⟩ ↔ w ≠ [] := by
  cases w with
  | nil =>
    rw [acceptsFrom_of_step_none (by simp [compl, step?, enabledMove?])]
    simp [compl]
  | cons a w =>
    rw [acceptsFrom_of_step_notMem
        (d := ⟨.deadAcc, w, x :: rest⟩) (by simp [compl, step?, enabledMove?]) (by simp [compl])]
    simp [acceptsFrom_deadAcc]

private theorem acceptsFrom_ite_endRej_deadAcc_iff (M : DPDA State Symbol Γ) (P : Prop)
    [Decidable P] (w : List Symbol) (x : Option Γ) (rest : List (Option Γ)) :
    M.compl.AcceptsFrom ⟨if P then .endRej else .deadAcc, w, x :: rest⟩ ↔ ¬ (w = [] ∧ P) := by
  split_ifs with hP
  · rw [acceptsFrom_endRej_iff]
    exact ⟨fun hw h => hw h.1, fun h hw => h ⟨hw, hP⟩⟩
  · simp [acceptsFrom_deadAcc, hP]

private theorem acceptsFrom_read_iff (M : DPDA State Symbol Γ) (w : List Symbol)
    (ihw : ∀ a rest, w = a :: rest → ∀ q seen s, (q ∈ M.accept → seen = true) →
      (M.compl.AcceptsFrom ⟨.sim q seen, rest, s.map some ++ [none]⟩ ↔
        ¬ ((rest = [] ∧ seen = true) ∨ M.AcceptsFrom ⟨q, rest, s⟩)))
    {q : State} {γ : Γ} {tail : List Γ} {seen : Bool}
    (hnoeps : M.transition q γ none = none) (hseen : q ∈ M.accept → seen = true) :
    M.compl.AcceptsFrom ⟨.read q (!seen), w, some γ :: (tail.map some ++ [none])⟩ ↔
      ¬ ((w = [] ∧ seen = true) ∨ M.AcceptsFrom ⟨q, w, γ :: tail⟩) := by
  cases w with
  | nil =>
    rw [acceptsFrom_of_step_none (by simp [compl, step?, enabledMove?]),
      acceptsFrom_of_step_none (by simp [step?, enabledMove?, hnoeps])]
    cases seen
    · simp only [Bool.not_false, Bool.false_eq_true, and_false, false_or, true_and, compl,
        Set.mem_ofPred_eq, reduceCtorEq, ComplState.read.injEq, and_true, exists_eq', true_iff]
      exact fun hacc => Bool.false_ne_true (hseen hacc)
    · simp [compl]
  | cons a rest =>
    cases htr : M.transition q γ (some a) with
    | none =>
      rw [acceptsFrom_of_step (d := ⟨.deadAcc, rest, some γ :: (tail.map some ++ [none])⟩)
          (by simp [compl, step?, enabledMove?, htr]),
        acceptsFrom_of_step_none (M := M) (by simp [step?, enabledMove?, hnoeps, htr])]
      simp [acceptsFrom_deadAcc]
    | some move =>
      classical
      rw [acceptsFrom_of_step
          (d := ⟨.sim move.state (decide (move.state ∈ M.accept)), rest,
            (move.replacement ++ tail).map some ++ [none]⟩)
          (by simp [compl, step?, enabledMove?, htr, List.map_append, List.append_assoc]),
        acceptsFrom_of_step (step_of_symbol htr)]
      simp only [List.cons_ne_nil, false_and, false_or]
      rw [ihw a rest rfl move.state (decide (move.state ∈ M.accept))
        (move.replacement ++ tail) (fun h => decide_eq_true h)]
      refine not_congr ⟨?_, Or.inr⟩
      rintro (⟨rfl, hdec⟩ | hacc)
      · exact ⟨move.state, of_decide_eq_true hdec, move.replacement ++ tail, .refl⟩
      · exact hacc

private theorem acceptsFrom_sim_iff_of_simStopsIn (M : DPDA State Symbol Γ)
    (w : List Symbol)
    (ihw : ∀ a rest, w = a :: rest → ∀ q seen s, (q ∈ M.accept → seen = true) →
      (M.compl.AcceptsFrom ⟨.sim q seen, rest, s.map some ++ [none]⟩ ↔
        ¬ ((rest = [] ∧ seen = true) ∨ M.AcceptsFrom ⟨q, rest, s⟩)))
    {c : EpsCfg State Γ} {n : ℕ} (hstop : SimStopsIn M c n) :
    ∀ seen : Bool, (c.state ∈ M.accept → seen = true) →
      (M.compl.AcceptsFrom ⟨.sim c.state seen, w, c.stack.map some ++ [none]⟩ ↔
        ¬ ((w = [] ∧ seen = true) ∨ M.AcceptsFrom ⟨c.state, w, c.stack⟩)) := by
  induction hstop with
  | empty q =>
    intro seen hseen
    rw [List.map_nil, List.nil_append,
      acceptsFrom_of_step_notMem (d := ⟨if seen = true then .endRej else .deadAcc, w, [none]⟩)
        (by simp [compl, step?, enabledMove?]) (by simp [compl]),
      acceptsFrom_ite_endRej_deadAcc_iff,
      acceptsFrom_of_step_none (by simp [step?, enabledMove?])]
    exact not_congr ⟨Or.inl, fun h => h.elim id fun ⟨hw, hq⟩ => ⟨hw, hseen hq⟩⟩
  | loops q γ tail hloop =>
    intro seen _
    classical
    rw [List.map_cons, List.cons_append,
      acceptsFrom_of_step_notMem
        (d := ⟨if seen = true ∨ M.EpsLoopsAccepts q γ then .endRej else .deadAcc,
          w, some γ :: (tail.map some ++ [none])⟩)
        (by simp [compl, step?, enabledMove?, hloop]) (by simp [compl]),
      acceptsFrom_ite_endRej_deadAcc_iff, acceptsFrom_of_epsLoops M hloop]
    exact not_congr (and_or_left (a := w = []))
  | noEps q γ tail hnoeps =>
    intro seen hseen
    have hnl : ¬ M.EpsLoops q γ := fun hloop => by
      simpa [epsIter, epsStep?, hnoeps] using hloop 1
    rw [List.map_cons, List.cons_append,
      acceptsFrom_of_step_notMem
        (d := ⟨.read q (!seen), w, some γ :: (tail.map some ++ [none])⟩)
        (by simp [compl, step?, enabledMove?, hnl, hnoeps]) (by simp [compl])]
    exact acceptsFrom_read_iff M w ihw hnoeps hseen
  | step q γ tail move n hnl htr _ ih =>
    intro seen hseen
    classical
    let seen' : Bool := seen || decide (move.state ∈ M.accept)
    rw [List.map_cons, List.cons_append,
      acceptsFrom_of_step_notMem
        (d := ⟨.sim move.state seen', w, (move.replacement ++ tail).map some ++ [none]⟩)
        (by simp [compl, step?, enabledMove?, hnl, htr, seen', List.map_append, List.append_assoc])
        (by simp [compl]),
      acceptsFrom_of_step (step_of_epsilon htr),
      ih seen' (fun h => by simp [seen', h])]
    refine not_congr ⟨?_, ?_⟩
    · rintro (⟨rfl, hs'⟩ | hacc)
      · simp only [seen', Bool.or_eq_true, decide_eq_true_eq] at hs'
        exact hs'.elim (fun h => Or.inl ⟨rfl, h⟩)
          (fun hm => Or.inr (Or.inr ⟨move.state, hm, move.replacement ++ tail, .refl⟩))
      · exact Or.inr (Or.inr hacc)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, hq⟩ | hacc)
      · exact Or.inl ⟨rfl, by simp [seen']⟩
      · exact Or.inl ⟨rfl, by simp [seen', hseen hq]⟩
      · exact Or.inr hacc

private theorem acceptsFrom_sim_iff (M : DPDA State Symbol Γ) (w : List Symbol) :
    ∀ q seen s, (q ∈ M.accept → seen = true) →
      (M.compl.AcceptsFrom ⟨.sim q seen, w, s.map some ++ [none]⟩ ↔
        ¬ ((w = [] ∧ seen = true) ∨ M.AcceptsFrom ⟨q, w, s⟩)) := by
  induction w with
  | nil =>
    intro q seen s hseen
    obtain ⟨n, hstop⟩ := exists_simStopsIn M ⟨q, s⟩
    exact acceptsFrom_sim_iff_of_simStopsIn M [] (fun _ _ h => by cases h) hstop seen hseen
  | cons a rest ih =>
    intro q seen s hseen
    obtain ⟨n, hstop⟩ := exists_simStopsIn M ⟨q, s⟩
    refine acceptsFrom_sim_iff_of_simStopsIn M (a :: rest) (fun _ _ h => ?_) hstop seen hseen
    cases h
    exact ih

/-- `M.compl` accepts a word if and only if `M` does not accept it. -/
theorem accepts_compl_iff (M : DPDA State Symbol Γ) (word : List Symbol) :
    Acceptor.Accepts M.compl word ↔ ¬ Acceptor.Accepts M word := by
  classical
  change M.compl.AcceptsFrom (M.compl.initial word) ↔ ¬ M.AcceptsFrom (M.initial word)
  have hstep : M.compl.step? (M.compl.initial word) =
      some ⟨.sim M.start (decide (M.start ∈ M.accept)), word,
        [M.bottom].map some ++ [none]⟩ := by
    simp [compl, initial, step?, enabledMove?]
  have hninit : M.compl.start ∉ M.compl.accept := by simp [compl]
  rw [acceptsFrom_of_step hstep]
  simp only [initial, hninit, and_false, false_or]
  rw [acceptsFrom_sim_iff M word M.start (decide (M.start ∈ M.accept)) [M.bottom]
    (fun h => decide_eq_true h)]
  refine not_congr ⟨?_, Or.inr⟩
  rintro (⟨rfl, hdec⟩ | hacc)
  · exact ⟨M.start, of_decide_eq_true hdec, [M.bottom], .refl⟩
  · exact hacc

/-- The language of `M.compl` is the complement of the language of `M`. -/
theorem language_compl (M : DPDA State Symbol Γ) :
    Acceptor.language M.compl = (Acceptor.language M)ᶜ := by
  ext word
  exact accepts_compl_iff M word

end Cslib.Automata.DPDA
