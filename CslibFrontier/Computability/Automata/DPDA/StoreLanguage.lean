/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.DPDA.Basic
public import Mathlib.Computability.DFA
import CslibFrontier.Computability.Automata.MPDA.StoreLanguage
import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Regularity of deterministic pushdown store languages

This file derives regularity of accessible stacks, co-accessible stacks, and pushdown store
languages for finite deterministic pushdown automata (`Cslib.Automata.DPDA`) from the general
single-stack `MPDA` theorem in `CslibFrontier.Computability.Automata.MPDA.StoreLanguage`
([AutebertBerstelBoasson1997], Section 5.3, Theorem 5.3, p. 151).

Each replace-top transition of a `DPDA` pops one top symbol `γ` and pushes an arbitrary finite
word `move.replacement : List Γ`. Compiling each transition into one `pop` followed by a finite
chain of `push` transitions yields a finite-control `MPDA 1` whose runs between original control
states coincide with `DPDA` runs (after forgetting the input stream). Restricting the `MPDA` store
language to original states via `MPDA.isRegular_acceptingRunStacksOn` preserves the exact stack
contents of the `DPDA` without leaking intermediate push-chain stacks.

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

private theorem step_cases {M : DPDA State Symbol Γ} {q q' : State}
    {u u' : List Symbol} {s s' : List Γ}
    (h : M.Step ⟨q, u, s⟩ ⟨q', u', s'⟩) :
    ∃ γ tail move, s = γ :: tail ∧ q' = move.state ∧ s' = move.replacement ++ tail ∧
      ((M.transition q γ none = some move ∧ u' = u) ∨
       (∃ a, u = a :: u' ∧ M.transition q γ (some a) = some move)) := by
  cases s with
  | nil => simp [Step, step?, enabledMove?] at h
  | cons γ tail =>
    cases he : M.transition q γ none with
    | some move =>
      simp only [Step, step?, enabledMove?, he, List.head?_cons, List.tail_cons, Option.bind_some,
        Option.map_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Config.mk.injEq] at h
      exact ⟨γ, tail, move, rfl, h.1.symm, h.2.2.symm, Or.inl ⟨he, h.2.1.symm⟩⟩
    | none =>
      cases u with
      | nil => simp [Step, step?, enabledMove?, he] at h
      | cons a u₁ =>
        cases ha : M.transition q γ (some a) with
        | none => simp [Step, step?, enabledMove?, he, ha] at h
        | some move =>
          simp only [Step, step?, enabledMove?, he, ha, List.head?_cons, List.tail_cons,
            Option.bind_some, Option.map_some, ↓reduceIte, Option.some.injEq, Config.mk.injEq] at h
          exact ⟨γ, tail, move, rfl, h.1.symm, h.2.2.symm, Or.inr ⟨a, by rw [h.2.1], ha⟩⟩

private theorem step_append_input {M : DPDA State Symbol Γ} {q q' : State}
    {u u' suf : List Symbol} {s s' : List Γ}
    (h : M.Step ⟨q, u, s⟩ ⟨q', u', s'⟩) :
    M.Step ⟨q, u ++ suf, s⟩ ⟨q', u' ++ suf, s'⟩ := by
  obtain ⟨γ, tail, move, rfl, rfl, rfl, ⟨he, rfl⟩ | ⟨a, rfl, ha⟩⟩ := step_cases h
  · exact step_of_epsilon he
  · exact step_of_symbol ha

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
  obtain ⟨γ, tail, move, rfl, rfl, rfl, ⟨he, rfl⟩ | ⟨a, rfl, ha⟩⟩ := step_cases h
  · exact ⟨[], rfl, step_of_epsilon he⟩
  · exact ⟨[a], rfl, step_of_symbol ha⟩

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

/-! ### Compilation of a `DPDA` to a `1`-stack `MPDA` -/

private abbrev SimState (M : DPDA State Symbol Γ) :=
  State ⊕ Σ x : State × Γ × Option Symbol,
    Fin ((M.transition x.1 x.2.1 x.2.2).elim 0 (·.replacement.length))

private inductive SimTr (M : DPDA State Symbol Γ) :
    SimState M → Option Symbol × MPDA.Op 1 Γ → SimState M → Prop where
  | popNil {q : State} {γ : Γ} {a : Option Symbol} {move : Move State Γ} :
      M.transition q γ a = some move → move.replacement = [] →
      SimTr M (.inl q) (a, .pop 0 γ) (.inl move.state)
  | popCons {q : State} {γ : Γ} {a : Option Symbol} {move : Move State Γ}
      (h : M.transition q γ a = some move) (hne : 0 < move.replacement.length) :
      SimTr M (.inl q) (a, .pop 0 γ)
        (.inr ⟨(q, γ, a), ⟨move.replacement.length - 1, by simp [h, hne]⟩⟩)
  | pushSucc {q : State} {γ : Γ} {a : Option Symbol} {move : Move State Γ}
      (h : M.transition q γ a = some move) (j : ℕ) (hj : j + 1 < move.replacement.length) :
      SimTr M (.inr ⟨(q, γ, a), ⟨j + 1, by simp [h, hj]⟩⟩)
        (none, .push 0 move.replacement[j + 1])
        (.inr ⟨(q, γ, a), ⟨j, by simpa [h] using Nat.lt_of_succ_lt hj⟩⟩)
  | pushZero {q : State} {γ : Γ} {a : Option Symbol} {move : Move State Γ}
      (h : M.transition q γ a = some move) (h0 : 0 < move.replacement.length) :
      SimTr M (.inr ⟨(q, γ, a), ⟨0, by simp [h, h0]⟩⟩)
        (none, .push 0 move.replacement[0])
        (.inl move.state)

private def simMPDA (M : DPDA State Symbol Γ) : MPDA 1 (SimState M) (Option Symbol) Γ where
  Tr := SimTr M
  start := {.inl M.start}
  accept := Sum.inl '' M.accept

private theorem simMPDA_push_chain {M : DPDA State Symbol Γ}
    {q : State} {γ : Γ} {a : Option Symbol} {move : Move State Γ}
    (h : M.transition q γ a = some move) :
    ∀ (j : ℕ) (hj : j < move.replacement.length) (t : List Γ),
      ∃ μs, (simMPDA M).configLTS.MTr
        ⟨.inr ⟨(q, γ, a), ⟨j, by simp [h, hj]⟩⟩, MPDA.Stacks.single t⟩ μs
        ⟨.inl move.state, MPDA.Stacks.single (move.replacement.take (j + 1) ++ t)⟩
  | 0, hj, t => by
    refine ⟨[(none, .push 0 move.replacement[0])], LTS.MTr.single _ ?_⟩
    exact MPDA.configLTS_tr.mpr ⟨SimTr.pushZero h hj, MPDA.Op.apply_push_single.mpr
      (by simp [List.take_one, List.head?_eq_getElem?, hj])⟩
  | j + 1, hj, t => by
    obtain ⟨μs, hμs⟩ :=
      simMPDA_push_chain h j (Nat.lt_of_succ_lt hj) (move.replacement[j + 1] :: t)
    have htake : move.replacement.take (j + 1) ++ move.replacement[j + 1] :: t =
        move.replacement.take (j + 2) ++ t := by
      rw [List.take_succ_eq_append_getElem hj, List.append_assoc, List.singleton_append]
    refine ⟨(none, .push 0 move.replacement[j + 1]) :: μs, .stepL ?_ (htake ▸ hμs)⟩
    exact MPDA.configLTS_tr.mpr ⟨SimTr.pushSucc h j hj, MPDA.Op.apply_push_single.mpr rfl⟩

private theorem simMPDA_mTr_of_step {M : DPDA State Symbol Γ} {q q' : State}
    {u u' : List Symbol} {s s' : List Γ}
    (h : M.Step ⟨q, u, s⟩ ⟨q', u', s'⟩) :
    ∃ μs, (simMPDA M).configLTS.MTr ⟨.inl q, MPDA.Stacks.single s⟩ μs
      ⟨.inl q', MPDA.Stacks.single s'⟩ := by
  obtain ⟨γ, tail, move, rfl, rfl, rfl, htr⟩ := step_cases h
  obtain ⟨a, htr⟩ : ∃ a, M.transition q γ a = some move := by
    rcases htr with ⟨he, -⟩ | ⟨a, -, ha⟩
    · exact ⟨none, he⟩
    · exact ⟨some a, ha⟩
  have hpop : (MPDA.Op.pop (0 : Fin 1) γ).Apply (MPDA.Stacks.single (γ :: tail))
      (MPDA.Stacks.single tail) :=
    MPDA.Op.apply_pop_single.mpr ⟨tail, rfl, rfl⟩
  by_cases hnil : move.replacement = []
  · rw [hnil, List.nil_append]
    exact ⟨[(a, .pop 0 γ)],
      LTS.MTr.single _ (MPDA.configLTS_tr.mpr ⟨SimTr.popNil htr hnil, hpop⟩)⟩
  · have hpos : 0 < move.replacement.length := List.length_pos_iff.mpr hnil
    obtain ⟨μs, hμs⟩ :=
      simMPDA_push_chain htr (move.replacement.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one) tail
    have htake : move.replacement.take (move.replacement.length - 1 + 1) = move.replacement := by
      rw [Nat.sub_add_cancel hpos, List.take_length]
    rw [htake] at hμs
    have hstep : (simMPDA M).configLTS.Tr ⟨.inl q, MPDA.Stacks.single (γ :: tail)⟩ (a, .pop 0 γ)
        ⟨.inr ⟨(q, γ, a), ⟨move.replacement.length - 1, by simp [htr, hpos]⟩⟩,
          MPDA.Stacks.single tail⟩ :=
      MPDA.configLTS_tr.mpr ⟨SimTr.popCons htr hpos, hpop⟩
    exact ⟨(a, .pop 0 γ) :: μs, .stepL hstep hμs⟩

private theorem simMPDA_mTr_of_reflTransGen {M : DPDA State Symbol Γ}
    {c₁ c₂ : Config State Symbol Γ} (h : Relation.ReflTransGen M.Step c₁ c₂) :
    ∃ μs, (simMPDA M).configLTS.MTr ⟨.inl c₁.state, MPDA.Stacks.single c₁.stack⟩ μs
      ⟨.inl c₂.state, MPDA.Stacks.single c₂.stack⟩ := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | tail _ hlast ih =>
    obtain ⟨μs₁, h₁⟩ := ih
    obtain ⟨μs₂, h₂⟩ := simMPDA_mTr_of_step hlast
    exact ⟨μs₁ ++ μs₂, h₁.comp _ h₂⟩

private theorem simMPDA_drain_inr {M : DPDA State Symbol Γ}
    {q q₂ : State} {γ : Γ} {a : Option Symbol} {move : Move State Γ}
    (h : M.transition q γ a = some move) :
    ∀ (j : ℕ) (hj : j < move.replacement.length) {t s₂ : List Γ}
      {μs : List (Option Symbol × MPDA.Op 1 Γ)},
      (simMPDA M).configLTS.MTr
        ⟨.inr ⟨(q, γ, a), ⟨j, by simp [h, hj]⟩⟩, MPDA.Stacks.single t⟩ μs
        ⟨.inl q₂, MPDA.Stacks.single s₂⟩ →
      ∃ μs', μs'.length < μs.length ∧
        (simMPDA M).configLTS.MTr
          ⟨.inl move.state, MPDA.Stacks.single (move.replacement.take (j + 1) ++ t)⟩ μs'
          ⟨.inl q₂, MPDA.Stacks.single s₂⟩
  | 0, hj, t, s₂, μs, hrun => by
    cases μs with
    | nil => cases congrArg MPDA.Config.state (LTS.MTr.nil_eq _ hrun)
    | cons μ μs' =>
      obtain ⟨⟨q₁, σ₁⟩, htr, hrest⟩ := LTS.MTr.cons_iff.mp hrun
      obtain ⟨hctrl, hop⟩ := MPDA.configLTS_tr.mp htr
      cases hctrl with
      | pushZero h' _ =>
        obtain rfl : move = _ := Option.some.inj (h.symm.trans h')
        obtain rfl := MPDA.Op.apply_push_single.mp hop
        refine ⟨μs', Nat.lt_succ_self _, ?_⟩
        simpa [List.take_one, List.head?_eq_getElem?, hj] using hrest
  | j + 1, hj, t, s₂, μs, hrun => by
    cases μs with
    | nil => cases congrArg MPDA.Config.state (LTS.MTr.nil_eq _ hrun)
    | cons μ μs' =>
      obtain ⟨⟨q₁, σ₁⟩, htr, hrest⟩ := LTS.MTr.cons_iff.mp hrun
      obtain ⟨hctrl, hop⟩ := MPDA.configLTS_tr.mp htr
      cases hctrl with
      | pushSucc h' _ _ =>
        obtain rfl : move = _ := Option.some.inj (h.symm.trans h')
        obtain rfl := MPDA.Op.apply_push_single.mp hop
        obtain ⟨μs'', hlen, hrest'⟩ :=
          simMPDA_drain_inr h j (Nat.lt_of_succ_lt hj) hrest
        have htake : move.replacement.take (j + 1) ++ move.replacement[j + 1] :: t =
            move.replacement.take (j + 2) ++ t := by
          rw [List.take_succ_eq_append_getElem hj, List.append_assoc, List.singleton_append]
        exact ⟨μs'', Nat.lt_trans hlen (Nat.lt_succ_self _), htake ▸ hrest'⟩

private theorem exists_run_of_simMPDA_mTr_aux {M : DPDA State Symbol Γ} :
    ∀ (k : ℕ) {q₁ q₂ : State} {s₁ s₂ : List Γ} {μs : List (Option Symbol × MPDA.Op 1 Γ)},
      μs.length ≤ k →
      (simMPDA M).configLTS.MTr ⟨.inl q₁, MPDA.Stacks.single s₁⟩ μs
        ⟨.inl q₂, MPDA.Stacks.single s₂⟩ →
      ∃ w, Relation.ReflTransGen M.Step ⟨q₁, w, s₁⟩ ⟨q₂, [], s₂⟩
  | k, q₁, q₂, s₁, s₂, μs, hlen, hrun => by
    cases μs with
    | nil =>
      have hq : q₁ = q₂ := Sum.inl.inj (congrArg MPDA.Config.state (LTS.MTr.nil_eq _ hrun))
      have hs : s₁ = s₂ :=
        MPDA.Stacks.eq_single_iff.mp (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ hrun))
      subst hq
      subst hs
      exact ⟨[], .refl⟩
    | cons μ μs' =>
      obtain ⟨⟨q_mid, σ₁⟩, htr, hrest⟩ := LTS.MTr.cons_iff.mp hrun
      obtain ⟨hctrl, hop⟩ := MPDA.configLTS_tr.mp htr
      have hlen' : μs'.length < k := by
        simp only [List.length_cons] at hlen
        omega
      have hlift {γ : Γ} {a : Option Symbol} {move : Move State Γ} {t : List Γ} {w : List Symbol}
          (hs₁ : s₁ = γ :: t) (htrans : M.transition q₁ γ a = some move)
          (hw : Relation.ReflTransGen M.Step ⟨move.state, w, move.replacement ++ t⟩ ⟨q₂, [], s₂⟩) :
          ∃ w', Relation.ReflTransGen M.Step ⟨q₁, w', s₁⟩ ⟨q₂, [], s₂⟩ := by
        cases a with
        | none => exact ⟨w, Relation.ReflTransGen.head (hs₁ ▸ step_of_epsilon htrans) hw⟩
        | some c => exact ⟨c :: w, Relation.ReflTransGen.head (hs₁ ▸ step_of_symbol htrans) hw⟩
      cases hctrl with
      | @popNil _ γ a move htrans hnil =>
        obtain ⟨t, hs₁, rfl⟩ := MPDA.Op.apply_pop_single.mp hop
        obtain ⟨w, hw⟩ := exists_run_of_simMPDA_mTr_aux (k - 1) (by omega) hrest
        exact hlift hs₁ htrans (by simpa [hnil] using hw)
      | @popCons _ γ a move htrans hpos =>
        obtain ⟨t, hs₁, rfl⟩ := MPDA.Op.apply_pop_single.mp hop
        obtain ⟨μs'', hlt, hrest'⟩ :=
          simMPDA_drain_inr htrans (move.replacement.length - 1)
            (Nat.sub_lt hpos Nat.zero_lt_one) hrest
        have htake : move.replacement.take (move.replacement.length - 1 + 1) =
            move.replacement := by
          rw [Nat.sub_add_cancel hpos, List.take_length]
        rw [htake] at hrest'
        obtain ⟨w, hw⟩ := exists_run_of_simMPDA_mTr_aux (k - 1) (by omega) hrest'
        exact hlift hs₁ htrans hw

private theorem simMPDA_reach_iff {M : DPDA State Symbol Γ} {q₁ q₂ : State}
    {s₁ s₂ : List Γ} :
    (∃ μs, (simMPDA M).configLTS.MTr ⟨.inl q₁, MPDA.Stacks.single s₁⟩ μs
      ⟨.inl q₂, MPDA.Stacks.single s₂⟩) ↔
    (∃ w, Relation.ReflTransGen M.Step ⟨q₁, w, s₁⟩ ⟨q₂, [], s₂⟩) := by
  constructor
  · rintro ⟨μs, h⟩
    exact exists_run_of_simMPDA_mTr_aux μs.length le_rfl h
  · rintro ⟨w, h⟩
    exact simMPDA_mTr_of_reflTransGen h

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

private def simInit (M : DPDA State Symbol Γ) : SimState M → Language Γ
  | .inl q => { s | q = M.start ∧ s = [M.bottom] }
  | .inr _ => 0

private def simFinal (M : DPDA State Symbol Γ) (final : State → Language Γ) :
    SimState M → Language Γ
  | .inl q => final q
  | .inr _ => 0

private theorem isRegular_simInit (M : DPDA State Symbol Γ) (x : SimState M) :
    (simInit M x).IsRegular := by
  cases x with
  | inl q =>
    by_cases hq : q = M.start
    · have heq : simInit M (.inl q) = {[M.bottom]} :=
        Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
      rw [heq]
      exact IsRegular.singleton [M.bottom]
    · have heq : simInit M (.inl q) = 0 :=
        Set.ext fun _ => iff_of_false (fun h => hq h.1) id
      rw [heq]
      exact IsRegular.zero
  | inr _ => exact IsRegular.zero

private theorem isRegular_simFinal (M : DPDA State Symbol Γ) {final : State → Language Γ}
    (hfinal : ∀ q, (final q).IsRegular) (x : SimState M) :
    (simFinal M final x).IsRegular := by
  cases x with
  | inl q => exact hfinal q
  | inr _ => exact IsRegular.zero

private theorem reachableStacks_eq_sim (M : DPDA State Symbol Γ) (q : State) :
    M.reachableStacks q = (simMPDA M).reachableStacks (simInit M) (.inl q) := by
  ext s
  rw [mem_reachableStacks, MPDA.mem_reachableStacks]
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨μs, hμs⟩ := simMPDA_reach_iff.mpr ⟨w, h⟩
    exact ⟨.inl M.start, [M.bottom], μs, ⟨rfl, rfl⟩, hμs⟩
  · rintro ⟨q₀, s₀, μs, hs₀, hμs⟩
    cases q₀ with
    | inr _ => exact False.elim hs₀
    | inl q₀ =>
      obtain ⟨rfl, rfl⟩ := hs₀
      exact simMPDA_reach_iff.mp ⟨μs, hμs⟩

private theorem coaccessibleStacks_eq_sim (M : DPDA State Symbol Γ)
    (final : State → Language Γ) (q : State) :
    M.coaccessibleStacks final q = (simMPDA M).coaccessibleStacks (simFinal M final) (.inl q) := by
  ext s
  rw [mem_coaccessibleStacks, MPDA.mem_coaccessibleStacks]
  constructor
  · rintro ⟨w, qf, sf, hsf, h⟩
    obtain ⟨μs, hμs⟩ := simMPDA_reach_iff.mpr ⟨w, h⟩
    exact ⟨.inl qf, sf, μs, hsf, hμs⟩
  · rintro ⟨qf, sf, μs, hsf, hμs⟩
    cases qf with
    | inr _ => exact False.elim hsf
    | inl qf =>
      obtain ⟨w, hw⟩ := simMPDA_reach_iff.mp ⟨μs, hμs⟩
      exact ⟨w, qf, sf, hsf, hw⟩

/-- For a finite `DPDA`, the stacks reachable in each control state form a regular language. -/
theorem isRegular_reachableStacks [Finite State] [Finite Symbol] [Finite Γ]
    (M : DPDA State Symbol Γ) (q : State) :
    (M.reachableStacks q).IsRegular := by
  rw [reachableStacks_eq_sim]
  exact (simMPDA M).isRegular_reachableStacks (isRegular_simInit M) (.inl q)

/-- For a finite `DPDA` and regular accepting stack sets per control state, the co-accessible
stacks in each control state form a regular language. -/
theorem isRegular_coaccessibleStacks [Finite State] [Finite Symbol] [Finite Γ]
    (M : DPDA State Symbol Γ) {final : State → Language Γ}
    (hfinal : ∀ qf, (final qf).IsRegular) (q : State) :
    (M.coaccessibleStacks final q).IsRegular := by
  rw [coaccessibleStacks_eq_sim]
  exact (simMPDA M).isRegular_coaccessibleStacks (isRegular_simFinal M hfinal) (.inl q)

/-- Theorem 5.3 in Section 5.3 (p. 151) of [AutebertBerstelBoasson1997] for finite deterministic
pushdown automata with replace-top transitions and regular accepting stack sets per state. -/
theorem isRegular_acceptingRunStacks [Finite State] [Finite Symbol] [Finite Γ]
    (M : DPDA State Symbol Γ) {final : State → Language Γ}
    (hfinal : ∀ qf, (final qf).IsRegular) :
    (M.acceptingRunStacks final).IsRegular := by
  have heq : M.acceptingRunStacks final =
      (simMPDA M).acceptingRunStacksOn (simInit M) (simFinal M final) (Set.range Sum.inl) := by
    ext s
    rw [mem_acceptingRunStacks_iff, MPDA.mem_acceptingRunStacksOn]
    constructor
    · rintro ⟨q, hacc, hco⟩
      exact ⟨.inl q, ⟨q, rfl⟩, reachableStacks_eq_sim M q ▸ hacc,
        coaccessibleStacks_eq_sim M final q ▸ hco⟩
    · rintro ⟨_, ⟨q, rfl⟩, hacc, hco⟩
      exact ⟨q, (reachableStacks_eq_sim M q).symm ▸ hacc,
        (coaccessibleStacks_eq_sim M final q).symm ▸ hco⟩
  rw [heq]
  exact (simMPDA M).isRegular_acceptingRunStacksOn (isRegular_simInit M)
    (isRegular_simFinal M hfinal) (Set.range Sum.inl)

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
