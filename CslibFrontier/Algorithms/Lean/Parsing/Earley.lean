/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Parsing.CYK
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Foundations.Data.List.Extract
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bottom-up Earley and Earley parsing schemata and finite chart recognition

Derives Earley recognition from CYK through the parsing-schema framework of Sikkel and Nijholt
[SikkelNijholt1997] [Sikkel1997], sharing Mathlib's `ContextFreeGrammar` semantics and
`ContextFreeGrammar.ParseTree` with `Cslib.Algorithms.Lean.Parsing.cykSchema` and
`Cslib.Algorithms.Lean.CYK`:

1. **Bottom-up Earley (`buEarleySchema`)** generalizes CYK from Chomsky normal form to arbitrary
   context-free grammars (including nullable `ε`-rules, left recursion, and unit cycles) by
   tracking dotted items `[A → α • β, i, j]`. For every `ChomskyNormalFormGrammar G`,
   `buEarleySchema G.toCFG` simulates `cykSchema G` (`simulates_cykSchema_buEarleySchema`).
2. **Earley (`earleySchema`)** [Earley1970] applies top-down filtering to `buEarleySchema`:
   every step of `earleySchema g` is admissible in `buEarleySchema g`
   (`isFiltering_earleySchema_buEarleySchema`), transferring soundness directly. Completeness and
   the exact classical item invariant (`derivable_earley_dotted_iff`) are proved by structural
   induction on `ContextFreeGrammar.ParseTree` and `ContextFreeGrammar.ParseForest`.
3. **Certified finite chart recognizer (`earleyChart`, `earleyRecognize`)**: a computable
   fixed-point closure over `Finset (DottedItem T g.NT)` bounded by `itemUniverseBound g w`, giving
   exact chart equality (`mem_earleyChart_iff_derivable`), recognition correctness
   (`earleyRecognize_eq_true_iff`), and `DecidablePred (· ∈ g.language)` for any
   `ContextFreeGrammar` with decidable equality on terminals and nonterminals.

## Main definitions

* `Cslib.Algorithms.Lean.Parsing.DottedItem`: dotted production item
  `[lhs → seen • todo, start, stop]`.
* `Cslib.Algorithms.Lean.Parsing.EarleyItem`: terminal hypotheses and dotted items.
* `Cslib.Algorithms.Lean.Parsing.buEarleySchema`: bottom-up Earley parsing schema.
* `Cslib.Algorithms.Lean.Parsing.earleySchema`: top-down filtered Earley parsing schema.
* `Cslib.Algorithms.Lean.Parsing.earleyChart` and `Cslib.Algorithms.Lean.Parsing.earleyRecognize`:
  terminating computable finite chart closure and boolean recognizer.

## Main results

* `Cslib.Algorithms.Lean.Parsing.simulates_cykSchema_buEarleySchema`: bottom-up Earley refines and
  simulates CYK on every grammar in Chomsky normal form.
* `Cslib.Algorithms.Lean.Parsing.derivable_buEarley_dotted_iff` and
  `Cslib.Algorithms.Lean.Parsing.language_buEarleySchema`: exact item invariant and correctness of
  bottom-up Earley for arbitrary context-free grammars.
* `Cslib.Algorithms.Lean.Parsing.isFiltering_earleySchema_buEarleySchema`: Earley is a top-down
  filtering of bottom-up Earley.
* `Cslib.Algorithms.Lean.Parsing.derivable_earley_dotted_iff` and
  `Cslib.Algorithms.Lean.Parsing.language_earleySchema`: exact Earley item invariant and
  recognition correctness for arbitrary context-free grammars (including nullable and
  left-recursive productions).
* `Cslib.Algorithms.Lean.Parsing.recognizes_earleySchema_iff_cyk`: exact compatibility between
  Earley and executable CYK on Chomsky normal form grammars.
* `Cslib.Algorithms.Lean.Parsing.mem_earleyChart_iff_derivable` and
  `Cslib.Algorithms.Lean.Parsing.earleyRecognize_eq_true_iff`: termination, soundness, and
  completeness of the computable finite chart recognizer.

## References

* [J. Earley, *An Efficient Context-Free Parsing Algorithm*][Earley1970]
* [K. Sikkel and A. Nijholt, *Parsing of Context-Free Languages*, Handbook of Formal Languages,
  Vol. 2, Ch. 2, pp. 61–100][SikkelNijholt1997]
* [K. Sikkel, *Parsing Schemata*][Sikkel1997]
-/

public section

namespace Cslib.Algorithms.Lean.Parsing

open Cslib

/-- A dotted Earley item `[lhs → seen • todo, start, stop]` recording that `seen` matches
`w.extract start stop` in a rule `⟨lhs, seen ++ todo⟩ ∈ g.rules`. -/
structure DottedItem (T N : Type*) where
  /-- Left-hand side nonterminal of the production. -/
  lhs : N
  /-- Prefix of the right-hand side already recognized over `[start, stop)`. -/
  seen : List (Symbol T N)
  /-- Suffix of the right-hand side remaining to be recognized starting at `stop`. -/
  todo : List (Symbol T N)
  /-- Left endpoint of the recognized span in the input word. -/
  start : ℕ
  /-- Current dot position in the input word. -/
  stop : ℕ
  deriving DecidableEq, Repr

/-- Items of the bottom-up Earley and Earley parsing schemata. -/
inductive EarleyItem (T N : Type*)
  /-- Input hypothesis recording terminal `a` at position `pos`. -/
  | terminal (a : T) (pos : ℕ)
  /-- Dotted production item `[lhs → seen • todo, start, stop]`. -/
  | dotted (item : DottedItem T N)
  deriving DecidableEq, Repr

/-! ## Bottom-up Earley schema -/

/-- Deduction steps of the bottom-up Earley parsing schema for `g` on a word of length `n`. -/
inductive BUEarleyStep {T : Type*} (g : ContextFreeGrammar T) (n : ℕ) :
    DeductionStep (EarleyItem T g.NT) → Prop
  /-- Bottom-up initialization: for any rule `r ∈ g.rules` and position `i ≤ n`, deduce
  `[r.input → • r.output, i, i]`. -/
  | init {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {i : ℕ} (hi : i ≤ n) :
      BUEarleyStep g n ⟨[], .dotted ⟨r.input, [], r.output, i, i⟩⟩
  /-- Scanner: advance the dot across a matching terminal hypothesis `a` at `j`. -/
  | scan {A : g.NT} {α β : List (Symbol T g.NT)} {a : T} {i j : ℕ} :
      BUEarleyStep g n
        ⟨[.dotted ⟨A, α, .terminal a :: β, i, j⟩, .terminal a j],
         .dotted ⟨A, α ++ [.terminal a], β, i, j + 1⟩⟩
  /-- Completer: advance the dot across `B` using a completed item `[B → γ •, k, j]`. -/
  | complete {A B : g.NT} {α β γ : List (Symbol T g.NT)} {i k j : ℕ} :
      BUEarleyStep g n
        ⟨[.dotted ⟨A, α, .nonterminal B :: β, i, k⟩, .dotted ⟨B, γ, [], k, j⟩],
         .dotted ⟨A, α ++ [.nonterminal B], β, i, j⟩⟩

/-- The bottom-up Earley parsing schema for an arbitrary `ContextFreeGrammar`. -/
@[expose] def buEarleySchema {T : Type*} (g : ContextFreeGrammar T) :
    ParsingSchema T (EarleyItem T g.NT) where
  system w :=
    { hypotheses := { x | ∃ a i, x = .terminal a i ∧ w[i]? = some a }
      steps := { s | BUEarleyStep g w.length s } }
  isFinal w x := ∃ γ, x = .dotted ⟨g.initial, γ, [], 0, w.length⟩

/-! ## Earley schema (top-down filtering of bottom-up Earley) -/

/-- Deduction steps of the Earley parsing schema for `g`. -/
inductive EarleyStep {T : Type*} (g : ContextFreeGrammar T) :
    DeductionStep (EarleyItem T g.NT) → Prop
  /-- Start-symbol initialization: for `S → γ`, deduce `[S → • γ, 0, 0]`. -/
  | start {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) (hS : r.input = g.initial) :
      EarleyStep g ⟨[], .dotted ⟨g.initial, [], r.output, 0, 0⟩⟩
  /-- Predictor: from `[A → α • B β, i, j]` and `B → γ`, deduce `[B → • γ, j, j]`. -/
  | predict {A B : g.NT} {α β : List (Symbol T g.NT)} {r : ContextFreeRule T g.NT} {i j : ℕ}
      (hr : r ∈ g.rules) (hB : r.input = B) :
      EarleyStep g
        ⟨[.dotted ⟨A, α, .nonterminal B :: β, i, j⟩], .dotted ⟨B, [], r.output, j, j⟩⟩
  /-- Scanner: advance the dot across a matching terminal hypothesis `a` at `j`. -/
  | scan {A : g.NT} {α β : List (Symbol T g.NT)} {a : T} {i j : ℕ} :
      EarleyStep g
        ⟨[.dotted ⟨A, α, .terminal a :: β, i, j⟩, .terminal a j],
         .dotted ⟨A, α ++ [.terminal a], β, i, j + 1⟩⟩
  /-- Completer: advance the dot across `B` using a completed item `[B → γ •, k, j]`. -/
  | complete {A B : g.NT} {α β γ : List (Symbol T g.NT)} {i k j : ℕ} :
      EarleyStep g
        ⟨[.dotted ⟨A, α, .nonterminal B :: β, i, k⟩, .dotted ⟨B, γ, [], k, j⟩],
         .dotted ⟨A, α ++ [.nonterminal B], β, i, j⟩⟩

/-- The Earley parsing schema for an arbitrary `ContextFreeGrammar`. -/
@[expose] def earleySchema {T : Type*} (g : ContextFreeGrammar T) :
    ParsingSchema T (EarleyItem T g.NT) where
  system w :=
    { hypotheses := { x | ∃ a i, x = .terminal a i ∧ w[i]? = some a }
      steps := { s | EarleyStep g s } }
  isFinal w x := ∃ γ, x = .dotted ⟨g.initial, γ, [], 0, w.length⟩

/-! ## Shared parse-forest advance closure -/

section Deductive

variable {T : Type*} {g : ContextFreeGrammar T} {w : List T}

private structure EarleyClosed (g : ContextFreeGrammar T) (w : List T)
    (P : ParsingSystem (EarleyItem T g.NT)) : Prop where
  pred : ∀ {A B : g.NT} {α β : List (Symbol T g.NT)} {r : ContextFreeRule T g.NT} {i j : ℕ},
    r ∈ g.rules → r.input = B → j ≤ w.length →
    P.Derivable (.dotted ⟨A, α, .nonterminal B :: β, i, j⟩) →
    P.Derivable (.dotted ⟨B, [], r.output, j, j⟩)
  scan : ∀ {A : g.NT} {α β : List (Symbol T g.NT)} {a : T} {i j : ℕ},
    P.Derivable (.dotted ⟨A, α, .terminal a :: β, i, j⟩) → w[j]? = some a →
    P.Derivable (.dotted ⟨A, α ++ [.terminal a], β, i, j + 1⟩)
  comp : ∀ {A B : g.NT} {α β γ : List (Symbol T g.NT)} {i k j : ℕ},
    P.Derivable (.dotted ⟨A, α, .nonterminal B :: β, i, k⟩) →
    P.Derivable (.dotted ⟨B, γ, [], k, j⟩) →
    P.Derivable (.dotted ⟨A, α ++ [.nonterminal B], β, i, j⟩)

mutual
  private theorem derivable_advance_tree {P : ParsingSystem (EarleyItem T g.NT)}
      (hP : EarleyClosed g w P) :
      ∀ {s : Symbol T g.NT} {u : List T}, ContextFreeGrammar.ParseTree g s u →
      ∀ {A : g.NT} {pre suf : List (Symbol T g.NT)} {i : ℕ} (m k : ℕ),
        m ≤ k → k ≤ w.length → u = w.extract m k →
        P.Derivable (.dotted ⟨A, pre, s :: suf, i, m⟩) →
        P.Derivable (.dotted ⟨A, pre ++ [s], suf, i, k⟩)
    | _, _, .leaf a, _, _, _, _, m, k, hmk, hk, hu, hstart => by
      have hlen : k - m = 1 := by
        have := congrArg List.length hu
        simp only [List.length_singleton, List.extract_eq_take_drop, List.length_take,
          List.length_drop] at this
        omega
      have hk1 : k = m + 1 := by omega
      subst hk1
      have hwm : w[m]? = some a := by
        have hm : m < w.length := by omega
        have heq := List.extract_eq_singleton (l := w) (List.getElem?_eq_getElem hm)
        rw [heq, List.singleton_inj] at hu
        exact hu ▸ List.getElem?_eq_getElem hm
      exact hP.scan hstart hwm
    | _, _, @ContextFreeGrammar.ParseTree.node _ _ B rhs hr _ children, _, _, _, _, m, k, hmk, hk,
        hu, hstart => by
      have hpred : P.Derivable (.dotted ⟨B, [], rhs ++ [], m, m⟩) := by
        simpa using hP.pred hr rfl (hmk.trans hk) hstart
      have hdone : P.Derivable (.dotted ⟨B, rhs, [], m, k⟩) := by
        simpa using derivable_advance_forest hP children m k hmk hk hu hpred
      exact hP.comp hstart hdone

  private theorem derivable_advance_forest {P : ParsingSystem (EarleyItem T g.NT)}
      (hP : EarleyClosed g w P) :
      ∀ {α : List (Symbol T g.NT)} {u : List T}, ContextFreeGrammar.ParseForest g α u →
      ∀ {A : g.NT} {pre suf : List (Symbol T g.NT)} {i : ℕ} (m j : ℕ),
        m ≤ j → j ≤ w.length → u = w.extract m j →
        P.Derivable (.dotted ⟨A, pre, α ++ suf, i, m⟩) →
        P.Derivable (.dotted ⟨A, pre ++ α, suf, i, j⟩)
    | _, _, .nil, _, _, _, _, m, j, hmj, hj, hu, hstart => by
      have hlen : j - m = 0 := by
        have := congrArg List.length hu
        simp only [List.length_nil, List.extract_eq_take_drop, List.length_take,
          List.length_drop] at this
        omega
      have heq : j = m := by omega
      subst heq
      simpa using hstart
    | _, _, .cons (u := u₁) (v := u₂) head tail, _, _, _, _, m, j, hmj, hj, hu, hstart => by
      have hlen : u₁.length + u₂.length = j - m := by
        have := congrArg List.length hu
        simp only [List.length_append, List.extract_eq_take_drop, List.length_take,
          List.length_drop] at this
        omega
      set k := m + u₁.length
      have hmk : m ≤ k := Nat.le_add_right m _
      have hkj : k ≤ j := by omega
      have hu₁ : u₁ = w.extract m k := by
        have h1 := List.take_extract w hmk hkj
        rw [← hu, show k - m = u₁.length by omega, List.take_left] at h1
        exact h1
      have hu₂ : u₂ = w.extract k j := by
        have hcat := List.extract_append_extract w hmk hkj
        rw [← hu₁, ← hu] at hcat
        exact (List.append_cancel_left hcat).symm
      have hstep := derivable_advance_tree hP head m k hmk (hkj.trans hj) hu₁ hstart
      have hrest := derivable_advance_forest hP tail k j hkj hj hu₂ hstep
      simpa [List.append_assoc] using hrest
end

private theorem buEarley_init {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {i : ℕ}
    (hi : i ≤ w.length) :
    ((buEarleySchema g).system w).Derivable (.dotted ⟨r.input, [], r.output, i, i⟩) :=
  ParsingSystem.Derivable.deduce (P := (buEarleySchema g).system w)
    (s := ⟨[], .dotted ⟨r.input, [], r.output, i, i⟩⟩) (BUEarleyStep.init hr hi) (by simp)

private theorem earley_start {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    (hS : r.input = g.initial) :
    ((earleySchema g).system w).Derivable (.dotted ⟨g.initial, [], r.output, 0, 0⟩) :=
  ParsingSystem.Derivable.deduce (P := (earleySchema g).system w)
    (s := ⟨[], .dotted ⟨g.initial, [], r.output, 0, 0⟩⟩) (EarleyStep.start hr hS) (by simp)

private theorem derivable_pair {P : ParsingSystem (EarleyItem T g.NT)} {a b c : EarleyItem T g.NT}
    (hs : ⟨[a, b], c⟩ ∈ P.steps) (ha : P.Derivable a) (hb : P.Derivable b) : P.Derivable c :=
  ParsingSystem.Derivable.deduce hs fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact List.mem_singleton.mp hx ▸ hb

private theorem buEarleyClosed (g : ContextFreeGrammar T) (w : List T) :
    EarleyClosed g w ((buEarleySchema g).system w) where
  pred hr hB hj _ := by
    subst hB
    exact buEarley_init hr hj
  scan {A α β a i j} h hwi :=
    derivable_pair (P := (buEarleySchema g).system w)
      (a := EarleyItem.dotted ⟨A, α, Symbol.terminal a :: β, i, j⟩) (b := EarleyItem.terminal a j)
      (c := EarleyItem.dotted ⟨A, α ++ [Symbol.terminal a], β, i, j + 1⟩)
      BUEarleyStep.scan h (.hyp ⟨a, j, rfl, hwi⟩)
  comp {A B α β γ i k j} h₁ h₂ :=
    derivable_pair (P := (buEarleySchema g).system w)
      (a := EarleyItem.dotted ⟨A, α, Symbol.nonterminal B :: β, i, k⟩)
      (b := EarleyItem.dotted ⟨B, γ, [], k, j⟩)
      (c := EarleyItem.dotted ⟨A, α ++ [Symbol.nonterminal B], β, i, j⟩)
      BUEarleyStep.complete h₁ h₂

private theorem earleyClosed (g : ContextFreeGrammar T) (w : List T) :
    EarleyClosed g w ((earleySchema g).system w) where
  pred {A B α β r i j} hr hB _ h :=
    ParsingSystem.Derivable.deduce (P := (earleySchema g).system w)
      (s := ⟨[EarleyItem.dotted ⟨A, α, Symbol.nonterminal B :: β, i, j⟩],
        EarleyItem.dotted ⟨B, [], r.output, j, j⟩⟩) (EarleyStep.predict hr hB)
      (fun _ hx => List.mem_singleton.mp hx ▸ h)
  scan {A α β a i j} h hwi :=
    derivable_pair (P := (earleySchema g).system w)
      (a := EarleyItem.dotted ⟨A, α, Symbol.terminal a :: β, i, j⟩) (b := EarleyItem.terminal a j)
      (c := EarleyItem.dotted ⟨A, α ++ [Symbol.terminal a], β, i, j + 1⟩)
      EarleyStep.scan h (.hyp ⟨a, j, rfl, hwi⟩)
  comp {A B α β γ i k j} h₁ h₂ :=
    derivable_pair (P := (earleySchema g).system w)
      (a := EarleyItem.dotted ⟨A, α, Symbol.nonterminal B :: β, i, k⟩)
      (b := EarleyItem.dotted ⟨B, γ, [], k, j⟩)
      (c := EarleyItem.dotted ⟨A, α ++ [Symbol.nonterminal B], β, i, j⟩)
      EarleyStep.complete h₁ h₂

/-! ## Bottom-up Earley correctness and refinement from CYK -/

private theorem buEarley_sound {x : EarleyItem T g.NT}
    (hx : ((buEarleySchema g).system w).Derivable x) :
    match x with
    | .terminal a i => w[i]? = some a
    | .dotted it =>
        ⟨it.lhs, it.seen ++ it.todo⟩ ∈ g.rules ∧ it.start ≤ it.stop ∧ it.stop ≤ w.length ∧
          g.Derives it.seen ((w.extract it.start it.stop).map .terminal) := by
  induction hx with
  | hyp h =>
    obtain ⟨a, i, rfl, hwi⟩ := h
    exact hwi
  | deduce hs _ ih =>
    cases hs with
    | init hr hi =>
      refine ⟨by simpa using hr, le_rfl, hi, ?_⟩
      simpa [List.extract_eq_take_drop] using ContextFreeGrammar.Derives.refl (g := g) []
    | scan =>
      obtain ⟨hr, hij, -, hα⟩ := ih _ List.mem_cons_self
      have hwi : w[_]? = some _ := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hwi
      refine ⟨by simpa [List.append_assoc] using hr, Nat.le_succ_of_le hij, hj, ?_⟩
      rw [← List.extract_append_extract w hij (Nat.le_succ _), List.extract_eq_singleton hwi,
        List.map_append, List.map_singleton]
      exact hα.append (.refl [.terminal _])
    | complete =>
      obtain ⟨hrA, hik, -, hα⟩ := ih _ List.mem_cons_self
      obtain ⟨hrB, hkj, hj, hγ⟩ := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨by simpa [List.append_assoc] using hrA, hik.trans hkj, hj, ?_⟩
      rw [← List.extract_append_extract w hik hkj, List.map_append]
      rw [List.append_nil] at hrB
      exact hα.append ((ContextFreeGrammar.Produces.single ⟨_, hrB, .input_output⟩).trans hγ)

/-- **Exact item invariant of bottom-up Earley**: `[A → α • β, i, j]` is derivable iff
`A → α β ∈ g.rules`, `i ≤ j ≤ w.length`, and `α` derives `w.extract i j`. -/
theorem derivable_buEarley_dotted_iff {it : DottedItem T g.NT} :
    ((buEarleySchema g).system w).Derivable (.dotted it) ↔
      ⟨it.lhs, it.seen ++ it.todo⟩ ∈ g.rules ∧ it.start ≤ it.stop ∧ it.stop ≤ w.length ∧
        g.Derives it.seen ((w.extract it.start it.stop).map .terminal) := by
  refine ⟨fun h => buEarley_sound h, fun ⟨hr, hij, hj, hder⟩ => ?_⟩
  obtain ⟨f⟩ := ContextFreeGrammar.nonempty_parseForest_iff_derives.mpr hder
  have hinit := buEarley_init (w := w) hr (hij.trans hj)
  simpa using derivable_advance_forest (buEarleyClosed g w) f it.start it.stop hij hj rfl hinit

/-- **Parse-tree bridge for bottom-up Earley**: a completed item `[A → γ •, i, j]` is derivable
iff `i ≤ j ≤ w.length` and there is a `ParseTree` of `g` rooted at `A` yielding `w.extract i j`. -/
theorem exists_derivable_buEarley_complete_iff_nonempty_parseTree {A : g.NT} {i j : ℕ} :
    (∃ γ, ((buEarleySchema g).system w).Derivable (.dotted ⟨A, γ, [], i, j⟩)) ↔
      i ≤ j ∧ j ≤ w.length ∧
        Nonempty (ContextFreeGrammar.ParseTree g (.nonterminal A) (w.extract i j)) := by
  constructor
  · rintro ⟨γ, h⟩
    obtain ⟨hr, hij, hj, hder⟩ := derivable_buEarley_dotted_iff.mp h
    rw [List.append_nil] at hr
    obtain ⟨f⟩ := ContextFreeGrammar.nonempty_parseForest_iff_derives.mpr hder
    exact ⟨hij, hj, ⟨.node hr f⟩⟩
  · rintro ⟨hij, hj, ⟨t⟩⟩
    cases t with
    | @node _ rhs hr _ children =>
      refine ⟨rhs, derivable_buEarley_dotted_iff.mpr ?_⟩
      exact ⟨by simpa using hr, hij, hj, children.derives⟩

/-- **Correctness of bottom-up Earley**: `(buEarleySchema g).language = g.language`. -/
theorem language_buEarleySchema (g : ContextFreeGrammar T) :
    (buEarleySchema g).language = g.language := by
  ext w
  change (∃ x, (∃ γ, x = EarleyItem.dotted ⟨g.initial, γ, [], 0, w.length⟩) ∧
      ((buEarleySchema g).system w).Derivable x) ↔ w ∈ g.language
  have heq : (∃ x, (∃ γ, x = EarleyItem.dotted ⟨g.initial, γ, [], 0, w.length⟩) ∧
      ((buEarleySchema g).system w).Derivable x) ↔
      ∃ γ, ((buEarleySchema g).system w).Derivable (.dotted ⟨g.initial, γ, [], 0, w.length⟩) :=
    ⟨fun ⟨_, ⟨γ, rfl⟩, h⟩ => ⟨γ, h⟩, fun ⟨γ, h⟩ => ⟨_, ⟨γ, rfl⟩, h⟩⟩
  rw [heq, exists_derivable_buEarley_complete_iff_nonempty_parseTree]
  simp only [Nat.zero_le, le_rfl, true_and, List.extract_eq_take_drop, List.drop_zero,
    Nat.sub_zero, List.take_length]
  exact ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language

/-- Simulation relation refining CYK items into completed dotted items of bottom-up Earley. -/
@[expose] def cykToEarleyRel (G : ChomskyNormalFormGrammar T) :
    CYKItem T G.NT → EarleyItem T G.NT → Prop
  | .terminal a i, .terminal a' i' => a = a' ∧ i = i'
  | .nonterminal A i j, .dotted it => it.lhs = A ∧ it.todo = [] ∧ it.start = i ∧ it.stop = j
  | _, _ => False

/-- **Derivation of bottom-up Earley from CYK** [SikkelNijholt1997]: for every grammar in Chomsky
normal form, bottom-up Earley on `G.toCFG` simulates `cykSchema G` along `cykToEarleyRel G`. -/
theorem simulates_cykSchema_buEarleySchema (G : ChomskyNormalFormGrammar T) (w : List T) :
    ((buEarleySchema G.toCFG).system w).Simulates (cykToEarleyRel G) ((cykSchema G).system w) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, i, rfl, hwi⟩
    exact ⟨.terminal a i, ⟨rfl, rfl⟩, .hyp ⟨a, i, rfl, hwi⟩⟩
  · intro s hs hants
    cases hs with
    | @leaf A a i hr =>
      obtain ⟨y, hrel, hy⟩ := hants _ List.mem_cons_self
      cases y with
      | dotted _ => cases hrel
      | terminal a' i' =>
        obtain ⟨rfl, rfl⟩ := hrel
        have hwi : w[i]? = some a := buEarley_sound hy
        obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hwi
        have hr' : ⟨A, [.terminal a]⟩ ∈ G.toCFG.rules :=
          G.mem_toCFG_rules.mpr (Or.inl ⟨_, hr, rfl⟩)
        have hinit := buEarley_init (w := w) hr' hi.le
        refine ⟨.dotted ⟨A, [.terminal a], [], i, i + 1⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
        exact (buEarleyClosed G.toCFG w).scan hinit hwi
    | @node A B C i k j hr hik hkj =>
      obtain ⟨yB, hrelB, hyB⟩ := hants _ List.mem_cons_self
      obtain ⟨yC, hrelC, hyC⟩ := hants _ (List.mem_cons_of_mem _ List.mem_cons_self)
      cases yB with
      | terminal _ _ => cases hrelB
      | dotted itB =>
        cases yC with
        | terminal _ _ => cases hrelC
        | dotted itC =>
          obtain ⟨rfl, htB, rfl, rfl⟩ := hrelB
          obtain ⟨rfl, htC, hstC, rfl⟩ := hrelC
          cases itB with
          | mk B' γB todoB i' k' =>
            cases itC with
            | mk C' γC todoC k'' j' =>
              dsimp only at htB htC hstC
              subst htB; subst htC; subst hstC
              obtain ⟨-, -, hk, -⟩ := buEarley_sound hyB
              have hr' : ⟨A, [.nonterminal B', .nonterminal C']⟩ ∈ G.toCFG.rules :=
                G.mem_toCFG_rules.mpr (Or.inl ⟨_, hr, rfl⟩)
              have h0 := buEarley_init (w := w) hr' (hik.le.trans hk)
              have h1 := (buEarleyClosed G.toCFG w).comp h0 hyB
              have h2 := (buEarleyClosed G.toCFG w).comp h1 hyC
              exact ⟨.dotted ⟨A, [.nonterminal B', .nonterminal C'], [], i', j'⟩,
                ⟨rfl, rfl, rfl, rfl⟩, h2⟩
    | nil hn =>
      have hr' : ⟨G.initial, []⟩ ∈ G.toCFG.rules := G.mem_toCFG_rules.mpr (Or.inr ⟨hn, rfl⟩)
      exact ⟨.dotted ⟨G.initial, [], [], 0, 0⟩, ⟨rfl, rfl, rfl, rfl⟩,
        buEarley_init (w := w) hr' (Nat.zero_le w.length)⟩

/-! ## Top-down filtering and Earley correctness -/

/-- **Derivation of Earley from bottom-up Earley** [SikkelNijholt1997]: `earleySchema g` is a
top-down filtering of `buEarleySchema g`. -/
theorem isFiltering_earleySchema_buEarleySchema (g : ContextFreeGrammar T) (w : List T) :
    ((earleySchema g).system w).IsFiltering ((buEarleySchema g).system w) := by
  refine ⟨subset_rfl, fun s hs hants => ?_⟩
  cases hs with
  | start hr hS =>
    simpa [hS] using buEarley_init (w := w) hr (Nat.zero_le w.length)
  | predict hr hB =>
    have hpred := hants _ List.mem_cons_self
    obtain ⟨-, -, hj, -⟩ := buEarley_sound hpred
    simpa [hB] using buEarley_init (w := w) hr hj
  | @scan A α β a i j =>
    exact ParsingSystem.Derivable.deduce (P := (buEarleySchema g).system w)
      (s := ⟨[EarleyItem.dotted ⟨A, α, Symbol.terminal a :: β, i, j⟩, EarleyItem.terminal a j],
        EarleyItem.dotted ⟨A, α ++ [Symbol.terminal a], β, i, j + 1⟩⟩) BUEarleyStep.scan hants
  | @complete A B α β γ i k j =>
    exact ParsingSystem.Derivable.deduce (P := (buEarleySchema g).system w)
      (s := ⟨[EarleyItem.dotted ⟨A, α, Symbol.nonterminal B :: β, i, k⟩,
        EarleyItem.dotted ⟨B, γ, [], k, j⟩],
        EarleyItem.dotted ⟨A, α ++ [Symbol.nonterminal B], β, i, j⟩⟩) BUEarleyStep.complete hants

private theorem earley_sound {x : EarleyItem T g.NT}
    (hx : ((earleySchema g).system w).Derivable x) :
    match x with
    | .terminal a i => w[i]? = some a
    | .dotted it =>
        ⟨it.lhs, it.seen ++ it.todo⟩ ∈ g.rules ∧ it.start ≤ it.stop ∧ it.stop ≤ w.length ∧
          (∃ δ, g.Derives [.nonterminal g.initial]
            ((w.take it.start).map .terminal ++ [.nonterminal it.lhs] ++ δ)) ∧
          g.Derives it.seen ((w.extract it.start it.stop).map .terminal) := by
  have hbu := (isFiltering_earleySchema_buEarleySchema g w).derivable hx
  induction hx with
  | hyp h =>
    obtain ⟨a, i, rfl, hwi⟩ := h
    exact hwi
  | deduce hs hants ih =>
    have hbu_self := buEarley_sound hbu
    cases hs with
    | start hr hS =>
      refine ⟨hbu_self.1, hbu_self.2.1, hbu_self.2.2.1,
        ⟨[], by simpa using ContextFreeGrammar.Derives.refl (g := g) [.nonterminal g.initial]⟩,
        hbu_self.2.2.2⟩
    | @predict A B α β r i j hr hB =>
      obtain ⟨hrA, hij, hj, ⟨δ, hreach⟩, hα⟩ := ih _ List.mem_cons_self
        ((isFiltering_earleySchema_buEarleySchema g w).derivable (hants _ List.mem_cons_self))
      refine ⟨hbu_self.1, hbu_self.2.1, hbu_self.2.2.1, ⟨β ++ δ, ?_⟩, hbu_self.2.2.2⟩
      have hstep : g.Produces
          ((w.take i).map .terminal ++ [.nonterminal A] ++ δ)
          ((w.take i).map .terminal ++ (α ++ [.nonterminal B] ++ β) ++ δ) :=
        ⟨⟨A, α ++ [.nonterminal B] ++ β⟩, by simpa [List.append_assoc] using hrA,
          ContextFreeRule.rewrites_of_exists_parts _ _ _⟩
      have hpre : g.Derives
          ((w.take i).map .terminal ++ (α ++ [.nonterminal B] ++ β) ++ δ)
          ((w.take j).map .terminal ++ [.nonterminal B] ++ (β ++ δ)) := by
        rw [List.take_eq_take_append_extract w hij, List.map_append]
        simpa [List.append_assoc, List.singleton_append] using
          (hα.append_left ((w.take i).map .terminal)).append_right (.nonterminal B :: (β ++ δ))
      exact (hreach.trans_produces hstep).trans hpre
    | scan =>
      obtain ⟨-, -, -, hreach, -⟩ := ih _ List.mem_cons_self
        ((isFiltering_earleySchema_buEarleySchema g w).derivable (hants _ List.mem_cons_self))
      exact ⟨hbu_self.1, hbu_self.2.1, hbu_self.2.2.1, hreach, hbu_self.2.2.2⟩
    | complete =>
      obtain ⟨-, -, -, hreach, -⟩ := ih _ List.mem_cons_self
        ((isFiltering_earleySchema_buEarleySchema g w).derivable (hants _ List.mem_cons_self))
      exact ⟨hbu_self.1, hbu_self.2.1, hbu_self.2.2.1, hreach, hbu_self.2.2.2⟩

private theorem list_triple_eq_split {α : Type*} {p m q pre suf : List α} {s : α}
    (h : p ++ m ++ q = pre ++ [s] ++ suf) :
    (∃ p₂, p = pre ++ [s] ++ p₂) ∨
    (∃ q₁, pre = p ++ m ++ q₁ ∧ q = q₁ ++ [s] ++ suf) ∨
    (∃ a b, m = a ++ [s] ++ b ∧ pre = p ++ a) := by
  rw [List.append_assoc, List.append_assoc, List.singleton_append] at h
  rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
  · rcases List.append_eq_append_iff.mp hc with ⟨d, rfl, hq⟩ | ⟨e, rfl, he⟩
    · exact Or.inr (Or.inl ⟨d, by simp [List.append_assoc], by simpa using hq⟩)
    · cases e with
      | nil =>
        simp only [List.append_nil, List.nil_append] at he ⊢
        exact Or.inr (Or.inl ⟨[], by simp, by simpa using he.symm⟩)
      | cons s' e' =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact Or.inr (Or.inr ⟨c, e', by simp, rfl⟩)
  · cases c with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hc ⊢
      cases m with
      | nil =>
        simp only [List.nil_append] at hc
        exact Or.inr (Or.inl ⟨[], by simp, by simpa using hc.symm⟩)
      | cons s' m' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        exact Or.inr (Or.inr ⟨[], m', by simp, by simp⟩)
    | cons s' c' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      exact Or.inl ⟨c', by simp⟩

private def Predicted (g : ContextFreeGrammar T) (w : List T) (i : ℕ) (A : g.NT) : Prop :=
  (A = g.initial ∧ i = 0) ∨
    ∃ B α β k, ((earleySchema g).system w).Derivable (.dotted ⟨B, α, .nonterminal A :: β, k, i⟩)

private theorem derivable_init_of_predicted {i : ℕ} {A : g.NT} {r : ContextFreeRule T g.NT}
    (hp : Predicted g w i A) (hr : r ∈ g.rules) (hA : r.input = A) :
    ((earleySchema g).system w).Derivable (.dotted ⟨A, [], r.output, i, i⟩) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨B, α, β, k, hder⟩
  · exact earley_start hr hA
  · exact (earleyClosed g w).pred hr hA
      (buEarley_sound ((isFiltering_earleySchema_buEarleySchema g w).derivable hder)).2.2.1 hder

private theorem predicted_of_derives {u : List (Symbol T g.NT)}
    (hu : g.Derives [.nonterminal g.initial] u) :
    ∀ {pre suf : List (Symbol T g.NT)} {A : g.NT} {i : ℕ},
      u = pre ++ [.nonterminal A] ++ suf → i ≤ w.length →
      g.Derives pre ((w.take i).map .terminal) → Predicted g w i A := by
  induction hu with
  | refl =>
    intro pre suf A i heq hi hpre
    cases pre with
    | nil =>
      simp only [List.nil_append, List.singleton_append, List.cons.injEq,
        Symbol.nonterminal.injEq] at heq
      have hnil := ContextFreeGrammar.derives_map_terminal_iff (w := []).mp hpre
      have hi0 : i = 0 := by
        have := congrArg List.length hnil
        simp only [List.length_map, List.length_take, List.map_nil, List.length_nil] at this
        omega
      exact Or.inl ⟨heq.1.symm, hi0⟩
    | cons _ _ =>
      have := congrArg List.length heq
      simp only [List.length_append, List.length_cons] at this
      omega
  | tail _ hp ih =>
    intro pre suf A i heq hi hpre
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    rcases list_triple_eq_split heq with ⟨p₂, rfl⟩ | ⟨q₁, rfl, rfl⟩ | ⟨α, β, hrout, rfl⟩
    · exact ih (pre := pre) (suf := p₂ ++ [.nonterminal r.input] ++ q)
        (by simp [List.append_assoc]) hi hpre
    · have hstep : g.Produces (p ++ [.nonterminal r.input] ++ q₁) (p ++ r.output ++ q₁) :=
        ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p q₁⟩
      exact ih (pre := p ++ [.nonterminal r.input] ++ q₁) (suf := suf)
        (by simp [List.append_assoc]) hi (hstep.trans_derives hpre)
    · obtain ⟨x, y, hx, hy, hxy⟩ := hpre.append_split
      obtain ⟨u₁, u₂, hu12, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
      set k := u₁.length
      have hlen : u₁.length + u₂.length = i := by
        have := congrArg List.length hu12
        simp only [List.length_take, List.length_append] at this
        omega
      have hki : k ≤ i := by omega
      have hu₁ : u₁ = w.take k := by
        have h1 := congrArg (List.take k) hu12
        rw [List.take_take, Nat.min_eq_left hki, List.take_left] at h1
        exact h1.symm
      have hu₂ : u₂ = w.extract k i := by
        have h1 := List.take_eq_take_append_extract w hki
        rw [hu12, hu₁] at h1
        exact List.append_cancel_left h1
      have hpredR : Predicted g w k r.input :=
        ih rfl (hki.trans hi) (hu₁ ▸ hx)
      have hinit : ((earleySchema g).system w).Derivable
          (.dotted ⟨r.input, [], α ++ (.nonterminal A :: β), k, k⟩) := by
        simpa [hrout, List.append_assoc] using derivable_init_of_predicted hpredR hr rfl
      obtain ⟨f⟩ := ContextFreeGrammar.nonempty_parseForest_iff_derives.mpr (hu₂ ▸ hy)
      have hadv := derivable_advance_forest (earleyClosed g w) f k i hki hi rfl hinit
      exact Or.inr ⟨r.input, α, β, k, by simpa using hadv⟩

/-- **Exact Earley item invariant** [Earley1970] [SikkelNijholt1997]: for an arbitrary
`ContextFreeGrammar` (including nullable and left-recursive rules), `[A → α • β, i, j]` is
derivable in `earleySchema g` iff `A → α β ∈ g.rules`, `i ≤ j ≤ w.length`, `A` is reachable from
`g.initial` after `w.take i`, and `α` derives `w.extract i j`. -/
theorem derivable_earley_dotted_iff {it : DottedItem T g.NT} :
    ((earleySchema g).system w).Derivable (.dotted it) ↔
      ⟨it.lhs, it.seen ++ it.todo⟩ ∈ g.rules ∧ it.start ≤ it.stop ∧ it.stop ≤ w.length ∧
        (∃ δ, g.Derives [.nonterminal g.initial]
          ((w.take it.start).map .terminal ++ [.nonterminal it.lhs] ++ δ)) ∧
        g.Derives it.seen ((w.extract it.start it.stop).map .terminal) := by
  refine ⟨fun h => earley_sound h, fun ⟨hr, hij, hj, ⟨δ, hreach⟩, hder⟩ => ?_⟩
  have hpred : Predicted g w it.start it.lhs :=
    predicted_of_derives hreach rfl (hij.trans hj) (.refl _)
  have hinit : ((earleySchema g).system w).Derivable
      (.dotted ⟨it.lhs, [], it.seen ++ it.todo, it.start, it.start⟩) :=
    derivable_init_of_predicted hpred hr rfl
  obtain ⟨f⟩ := ContextFreeGrammar.nonempty_parseForest_iff_derives.mpr hder
  simpa using derivable_advance_forest (earleyClosed g w) f it.start it.stop hij hj rfl hinit

/-- **Correctness of the Earley parsing schema** [Earley1970] [SikkelNijholt1997]:
`(earleySchema g).language = g.language` for every `ContextFreeGrammar`, including grammars with
nullable (`ε`), left-recursive, and cyclic rules. -/
theorem language_earleySchema (g : ContextFreeGrammar T) :
    (earleySchema g).language = g.language := by
  apply le_antisymm
  · rw [← language_buEarleySchema g]
    exact ParsingSchema.language_le_of_filtering
      (isFiltering_earleySchema_buEarleySchema g) (fun _ _ h => h)
  · intro w hw
    obtain ⟨t⟩ := ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mpr hw
    cases t with
    | @node _ rhs hr _ children =>
      have hstart : ((earleySchema g).system w).Derivable
          (.dotted ⟨g.initial, [], rhs ++ [], 0, 0⟩) := by
        simpa using earley_start (w := w) hr rfl
      have hfin : ((earleySchema g).system w).Derivable
          (.dotted ⟨g.initial, rhs, [], 0, w.length⟩) := by
        have hwext : w = w.extract 0 w.length := by simp [List.extract_eq_take_drop]
        simpa using derivable_advance_forest (earleyClosed g w) children 0 w.length
          (Nat.zero_le _) le_rfl hwext hstart
      exact ⟨_, ⟨rhs, rfl⟩, hfin⟩

/-- **Compatibility between Earley and executable CYK**: on every Chomsky normal form grammar,
`earleySchema G.toCFG` recognizes `w` iff `Cslib.Algorithms.Lean.CYK.cyk G w = true`. -/
theorem recognizes_earleySchema_iff_cyk [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] (w : List T) :
    (earleySchema G.toCFG).Recognizes w ↔ Cslib.Algorithms.Lean.CYK.cyk G w = true := by
  rw [Cslib.Algorithms.Lean.CYK.cyk_eq_true_iff, ← language_earleySchema]
  rfl

end Deductive

/-! ## Computable finite Earley chart recognizer -/

section Executable

variable {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]

/-- Finite universe of all dotted items for `g` and `w` with endpoints in `0..w.length`. -/
private def itemUniverse (w : List T) : Finset (DottedItem T g.NT) :=
  g.rules.biUnion fun r =>
    (Finset.range (r.output.length + 1)).biUnion fun k =>
      (Finset.range (w.length + 1)).biUnion fun i =>
        (Finset.range (w.length + 1)).image fun j =>
          ⟨r.input, r.output.take k, r.output.drop k, i, j⟩

/-- Explicit arithmetic upper bound `(∑ r ∈ g.rules, (|r.output| + 1)) * (|w| + 1)²` on the number
of dotted items for `g` and `w`, used as fuel for `closeChart`. -/
@[expose] def itemUniverseBound (w : List T) : ℕ :=
  (∑ r ∈ g.rules, (r.output.length + 1)) * (w.length + 1) * (w.length + 1)

/-- Start items `[S → • γ, 0, 0]` for all start productions `S → γ ∈ g.rules`. -/
@[expose] def startItems : Finset (DottedItem T g.NT) :=
  (g.rules.filter fun r => r.input = g.initial).image fun r => ⟨g.initial, [], r.output, 0, 0⟩

/-- One prediction round over a chart `C`. -/
@[expose] def predictItems (C : Finset (DottedItem T g.NT)) : Finset (DottedItem T g.NT) :=
  C.biUnion fun it =>
    match it.todo with
    | .nonterminal B :: _ =>
      (g.rules.filter fun r => r.input = B).image fun r => ⟨B, [], r.output, it.stop, it.stop⟩
    | _ => ∅

/-- One scanning round over a chart `C` against input word `w`. -/
@[expose] def scanItems (w : List T) (C : Finset (DottedItem T g.NT)) :
    Finset (DottedItem T g.NT) :=
  C.biUnion fun it =>
    match it.todo with
    | .terminal a :: β =>
      if w[it.stop]? = some a then
        {⟨it.lhs, it.seen ++ [.terminal a], β, it.start, it.stop + 1⟩}
      else ∅
    | _ => ∅

/-- One completion round over a chart `C`. -/
@[expose] def completeItems (C : Finset (DottedItem T g.NT)) : Finset (DottedItem T g.NT) :=
  C.biUnion fun it =>
    match it.todo with
    | .nonterminal B :: β =>
      (C.filter fun done => done.lhs = B ∧ done.todo = [] ∧ done.start = it.stop).image fun done =>
        ⟨it.lhs, it.seen ++ [.nonterminal B], β, it.start, done.stop⟩
    | _ => ∅

/-- One monotone closure step adding start, predicted, scanned, and completed items to `C`. -/
@[expose] def earleyStep (w : List T) (C : Finset (DottedItem T g.NT)) :
    Finset (DottedItem T g.NT) :=
  C ∪ startItems g ∪ predictItems g C ∪ scanItems g w C ∪ completeItems g C

/-- Iterated chart closure stopping as soon as `earleyStep` reaches a fixed point, with fuel bound
ensuring structural termination. -/
@[expose] def closeChart (w : List T) :
    ℕ → Finset (DottedItem T g.NT) → Finset (DottedItem T g.NT)
  | 0, C => C
  | fuel + 1, C =>
    let C' := earleyStep g w C
    if C' = C then C else closeChart w fuel C'

/-- The full Earley chart of `g` on `w`, computed as the least fixed point within
`itemUniverseBound g w` closure rounds. -/
@[expose] def earleyChart (w : List T) : Finset (DottedItem T g.NT) :=
  closeChart g w (itemUniverseBound g w) ∅

/-- Computable Earley membership test for an arbitrary `ContextFreeGrammar`. -/
@[expose] def earleyRecognize (w : List T) : Bool :=
  decide (∃ it ∈ earleyChart g w,
    it.lhs = g.initial ∧ it.todo = [] ∧ it.start = 0 ∧ it.stop = w.length)

variable {g}

private theorem mem_itemUniverse_of_derivable {w : List T} {it : DottedItem T g.NT}
    (h : ((earleySchema g).system w).Derivable (.dotted it)) : it ∈ itemUniverse g w := by
  obtain ⟨hr, hij, hj, -, -⟩ := derivable_earley_dotted_iff.mp h
  simp only [itemUniverse, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  refine ⟨⟨it.lhs, it.seen ++ it.todo⟩, hr, it.seen.length, ?_, it.start, ?_, it.stop, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · omega
  · omega
  · cases it
    simp

private theorem earleyStep_sound {w : List T} {C : Finset (DottedItem T g.NT)}
    (hC : ∀ it ∈ C, ((earleySchema g).system w).Derivable (.dotted it))
    {it : DottedItem T g.NT} (hit : it ∈ earleyStep g w C) :
    ((earleySchema g).system w).Derivable (.dotted it) := by
  simp only [earleyStep, Finset.mem_union] at hit
  rcases hit with (((h | h) | h) | h) | h
  · exact hC it h
  · simp only [startItems, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨r, ⟨hr, hS⟩, rfl⟩ := h
    exact earley_start hr hS
  · simp only [predictItems, Finset.mem_biUnion] at h
    obtain ⟨⟨lhs, seen, todo, start, stop⟩, hsrc, hmem⟩ := h
    dsimp only at hmem
    cases todo with
    | nil => simp at hmem
    | cons sym β =>
      cases sym with
      | terminal _ => simp at hmem
      | nonterminal B =>
        simp only [Finset.mem_image, Finset.mem_filter] at hmem
        obtain ⟨r, ⟨hr, hB⟩, rfl⟩ := hmem
        have hsrc' := hC _ hsrc
        have hstop := (buEarley_sound
          ((isFiltering_earleySchema_buEarleySchema g w).derivable hsrc')).2.2.1
        exact (earleyClosed g w).pred hr hB hstop hsrc'
  · simp only [scanItems, Finset.mem_biUnion] at h
    obtain ⟨⟨lhs, seen, todo, start, stop⟩, hsrc, hmem⟩ := h
    dsimp only at hmem
    cases todo with
    | nil => simp at hmem
    | cons sym β =>
      cases sym with
      | nonterminal _ => simp at hmem
      | terminal a =>
        dsimp only at hmem
        split_ifs at hmem with hwa
        · rw [Finset.mem_singleton] at hmem
          subst hmem
          exact (earleyClosed g w).scan (hC _ hsrc) hwa
        · simp at hmem
  · simp only [completeItems, Finset.mem_biUnion] at h
    obtain ⟨⟨lhs, seen, todo, start, stop⟩, hsrc, hmem⟩ := h
    dsimp only at hmem
    cases todo with
    | nil => simp at hmem
    | cons sym β =>
      cases sym with
      | terminal _ => simp at hmem
      | nonterminal B =>
        simp only [Finset.mem_image, Finset.mem_filter] at hmem
        obtain ⟨⟨dlhs, dseen, dtodo, dstart, dstop⟩, ⟨hdone, hB, hdtodo, hstart⟩, rfl⟩ := hmem
        dsimp only at hB hdtodo hstart
        subst hB; subst hdtodo; subst hstart
        exact (earleyClosed g w).comp (hC _ hsrc) (hC _ hdone)

private theorem subset_earleyStep (w : List T) (C : Finset (DottedItem T g.NT)) :
    C ⊆ earleyStep g w C := by
  intro x hx
  simp [earleyStep, hx]

private theorem closeChart_spec (w : List T) :
    ∀ fuel (C : Finset (DottedItem T g.NT)),
      (∀ it ∈ C, ((earleySchema g).system w).Derivable (.dotted it)) →
      (itemUniverse g w).card - C.card ≤ fuel →
      (∀ it ∈ closeChart g w fuel C, ((earleySchema g).system w).Derivable (.dotted it)) ∧
        earleyStep g w (closeChart g w fuel C) = closeChart g w fuel C := by
  intro fuel
  induction fuel with
  | zero =>
    intro C hC hcard
    simp only [closeChart]
    have hsub : C ⊆ itemUniverse g w := fun it hit => mem_itemUniverse_of_derivable (hC it hit)
    have hstep_sub : earleyStep g w C ⊆ itemUniverse g w :=
      fun it hit => mem_itemUniverse_of_derivable (earleyStep_sound hC hit)
    have hCU : C = itemUniverse g w :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨hC, Finset.Subset.antisymm ?_ (subset_earleyStep w C)⟩
    simpa [hCU] using hstep_sub
  | succ fuel ih =>
    intro C hC hcard
    simp only [closeChart]
    split_ifs with heq
    · exact ⟨hC, heq⟩
    · have hC' : ∀ it ∈ earleyStep g w C, ((earleySchema g).system w).Derivable (.dotted it) :=
        fun _ hit => earleyStep_sound hC hit
      have hss : C ⊂ earleyStep g w C :=
        Finset.ssubset_iff_subset_ne.mpr ⟨subset_earleyStep w C, Ne.symm heq⟩
      have hlt : C.card < (earleyStep g w C).card := Finset.card_lt_card hss
      exact ih (earleyStep g w C) hC' (by omega)

private theorem mem_of_derivable_of_fixpoint {w : List T} {C : Finset (DottedItem T g.NT)}
    (hfix : earleyStep g w C = C) {x : EarleyItem T g.NT}
    (hx : ((earleySchema g).system w).Derivable x) :
    match x with
    | .terminal a i => w[i]? = some a
    | .dotted it => it ∈ C := by
  induction hx with
  | hyp h =>
    obtain ⟨a, i, rfl, hwi⟩ := h
    exact hwi
  | deduce hs _ ih =>
    rw [← hfix]
    cases hs with
    | start hr hS =>
      simp only [earleyStep, startItems, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, ⟨hr, hS⟩, rfl⟩)))
    | predict hr hB =>
      have hsrc : _ ∈ C := ih _ List.mem_cons_self
      simp only [earleyStep, predictItems, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl (Or.inr ⟨_, hsrc, by
        simp only [Finset.mem_image, Finset.mem_filter]
        exact ⟨_, ⟨hr, hB⟩, rfl⟩⟩))
    | scan =>
      have hsrc : _ ∈ C := ih _ List.mem_cons_self
      have hwa : w[_]? = some _ := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [earleyStep, scanItems, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨_, hsrc, by simp [hwa]⟩)
    | complete =>
      have hsrc : _ ∈ C := ih _ List.mem_cons_self
      have hdone : _ ∈ C := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [earleyStep, completeItems, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨_, hsrc, by
        simp only [Finset.mem_image, Finset.mem_filter]
        exact ⟨_, ⟨hdone, rfl, rfl, rfl⟩, rfl⟩⟩

private theorem card_itemUniverse_le (w : List T) :
    (itemUniverse g w).card ≤ itemUniverseBound g w := by
  calc
    (itemUniverse g w).card
      ≤ ∑ r ∈ g.rules, ((Finset.range (r.output.length + 1)).biUnion fun k =>
          (Finset.range (w.length + 1)).biUnion fun i =>
            (Finset.range (w.length + 1)).image fun j =>
              (⟨r.input, r.output.take k, r.output.drop k, i, j⟩ : DottedItem T g.NT)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ r ∈ g.rules, (r.output.length + 1) * (w.length + 1) * (w.length + 1) := by
        refine Finset.sum_le_sum fun r _ => Finset.card_biUnion_le.trans ?_
        calc
          _ ≤ ∑ _k ∈ Finset.range (r.output.length + 1), (w.length + 1) * (w.length + 1) := by
            refine Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le.trans ?_
            calc
              _ ≤ ∑ _i ∈ Finset.range (w.length + 1), (w.length + 1) :=
                Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
              _ = (w.length + 1) * (w.length + 1) := by simp
          _ = (r.output.length + 1) * (w.length + 1) * (w.length + 1) := by
            simp [Nat.mul_assoc]
    _ = itemUniverseBound g w := by
        simp [itemUniverseBound, Finset.sum_mul]

/-- **Exactness of the finite Earley chart**: `earleyChart g w` contains precisely the dotted items
derivable in `earleySchema g` on `w`. -/
theorem mem_earleyChart_iff_derivable (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (w : List T) (it : DottedItem T g.NT) :
    it ∈ earleyChart g w ↔ ((earleySchema g).system w).Derivable (.dotted it) := by
  obtain ⟨hsound, hfix⟩ := closeChart_spec (g := g) w (itemUniverseBound g w) ∅
    (by simp) (by simpa using card_itemUniverse_le (g := g) w)
  exact ⟨fun h => hsound it h, fun h => mem_of_derivable_of_fixpoint hfix h⟩

/-- **Correctness of computable Earley recognition**: `earleyRecognize g w = true` iff
`w ∈ g.language`, for every `ContextFreeGrammar` with decidable equality on terminals and
nonterminals (including nullable, left-recursive, and cyclic grammars). -/
theorem earleyRecognize_eq_true_iff (g : ContextFreeGrammar T) [DecidableEq g.NT] (w : List T) :
    earleyRecognize g w = true ↔ w ∈ g.language := by
  rw [← language_earleySchema g]
  change earleyRecognize g w = true ↔ (earleySchema g).Recognizes w
  simp only [earleyRecognize, decide_eq_true_eq, mem_earleyChart_iff_derivable,
    ParsingSchema.Recognizes, earleySchema]
  constructor
  · rintro ⟨⟨lhs, seen, todo, start, stop⟩, hder, rfl, rfl, rfl, rfl⟩
    exact ⟨_, ⟨seen, rfl⟩, hder⟩
  · rintro ⟨_, ⟨γ, rfl⟩, hder⟩
    exact ⟨⟨g.initial, γ, [], 0, w.length⟩, hder, rfl, rfl, rfl, rfl⟩

/-- Membership in the language of any context-free grammar with decidable equality on terminals
and nonterminals is decidable, via Earley recognition. -/
scoped instance decidableMemLanguage (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    DecidablePred (· ∈ g.language) :=
  fun w => decidable_of_iff _ (earleyRecognize_eq_true_iff g w)

end Executable

/-! ## Boundary witnesses (nullable, left-recursive, and cyclic grammars) -/

section Witnesses

private inductive NullableNT
  | S | A | B
  deriving DecidableEq

/-- Grammar with cascading nullable productions (`S → A B | a`, `A → B | a`, `B → ε`), exercising
nullable completion where `B → ε` is predicted and completed at the same position. -/
private abbrev nullableGrammar : ContextFreeGrammar Char where
  NT := NullableNT
  initial := .S
  rules :=
    { ⟨.S, [.nonterminal .A, .nonterminal .B]⟩,
      ⟨.A, [.nonterminal .B]⟩,
      ⟨.A, [.terminal 'a']⟩,
      ⟨.B, []⟩ }

private example : earleyRecognize nullableGrammar [] = true := by decide
private example : earleyRecognize nullableGrammar ['a'] = true := by decide
private example : earleyRecognize nullableGrammar ['a', 'a'] = false := by decide

private inductive LeftRecNT
  | E | T
  deriving DecidableEq

/-- Left-recursive expression grammar (`E → E + T | T`, `T → x`). -/
private abbrev leftRecGrammar : ContextFreeGrammar Char where
  NT := LeftRecNT
  initial := .E
  rules :=
    { ⟨.E, [.nonterminal .E, .terminal '+', .nonterminal .T]⟩,
      ⟨.E, [.nonterminal .T]⟩,
      ⟨.T, [.terminal 'x']⟩ }

private example : earleyRecognize leftRecGrammar ['x'] = true := by decide
private example : earleyRecognize leftRecGrammar ['x', '+', 'x'] = true := by decide
private example : earleyRecognize leftRecGrammar ['x', '+', 'x', '+', 'x'] = true := by decide
private example : earleyRecognize leftRecGrammar [] = false := by decide
private example : earleyRecognize leftRecGrammar ['x', '+'] = false := by decide
private example : earleyRecognize leftRecGrammar ['+', 'x'] = false := by decide

/-- Cyclic grammar (`S → S | S S | a`) exercising unit-cycle termination of `earleyChart`. -/
private abbrev cyclicGrammar : ContextFreeGrammar Char where
  NT := Unit
  initial := ()
  rules :=
    { ⟨(), [.nonterminal ()]⟩,
      ⟨(), [.nonterminal (), .nonterminal ()]⟩,
      ⟨(), [.terminal 'a']⟩ }

private example : earleyRecognize cyclicGrammar [] = false := by decide
private example : earleyRecognize cyclicGrammar ['a'] = true := by decide
private example : earleyRecognize cyclicGrammar ['a', 'a'] = true := by decide
private example : earleyRecognize cyclicGrammar ['b'] = false := by decide

end Witnesses

end Cslib.Algorithms.Lean.Parsing
