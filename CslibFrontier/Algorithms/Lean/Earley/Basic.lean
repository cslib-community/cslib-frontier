/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Earley recognition parsing schemata

Deductive parsing schemata for bottom-up Earley and canonical Earley recognition over arbitrary
context-free grammars, proved sound and complete against Mathlib's `ContextFreeGrammar.Derives`
and `ContextFreeGrammar.language` [Earley][Earley1970] [Sikkel and Nijholt, Chapter 2, §§3–5]
[SikkelNijholt1997]. Unlike `Cslib.Algorithms.Lean.CYK`, no normal form is assumed: nullable
(`ε`) productions, unit cycles, and direct or mutual left-recursive productions are all handled
directly.

In the parsing-schema presentation of [Sikkel and Nijholt][SikkelNijholt1997]:
* An item `[A → α • β, i, j]` (`Item`) records a grammar production `A → α ++ β` together with
  input positions `0 ≤ i ≤ j ≤ |w|`.
* **Bottom-up Earley** (`BottomUpDerives`, Schema 3.10) initializes every rule at every position
  `0 ≤ j ≤ |w|` and closes under Scan and Complete. Its derivable items are exactly the valid
  items whose recognized prefix `α` derives `w[i..j)` (`bottomUpDerives_iff`).
* **Canonical Earley** (`Derives`, Schema 3.11, p. 72) initializes only start productions at
  `(0, 0)` and replaces unrestricted initialization by top-down Predict. Its derivable items are
  exactly the bottom-up Earley items whose left-hand side `A` is top-down reachable after the
  input prefix `w[0..i)`, i.e. `S ⇒* w[0..i) A δ` (`derives_iff`, correctness on p. 74; filtering
  relationship from bottom-up to canonical Earley in Proposition 5.4, p. 81).
* The canonical goal items (`IsGoalItem`) are completed start productions `[S → γ •, 0, |w|]`.
  Filtering preserves every goal item (`derives_iff_bottomUpDerives_of_isGoalItem`), so both
  schemata recognize exactly `g.language` (`derives_recognizes_iff`,
  `bottomUpDerives_recognizes_iff`), while canonical Earley strictly filters out unreachable and
  dynamically unpredicted items.

An executable terminating finite chart implementation matching `Derives` lives in
`CslibFrontier.Algorithms.Lean.Earley.Chart`.

## Main definitions

* `Cslib.Algorithms.Lean.Earley.Item`: a dotted context-free production `[A → α • β, i, j]`.
* `Cslib.Algorithms.Lean.Earley.IsGoalItem`: predicate for canonical Earley goal items
  `[S → γ •, 0, |w|]`.
* `Cslib.Algorithms.Lean.Earley.LeftReachable`: top-down left-context reachability
  `S ⇒* w[0..i) A δ`.
* `Cslib.Algorithms.Lean.Earley.BottomUpDerives`: bottom-up Earley parsing schema (Schema 3.10).
* `Cslib.Algorithms.Lean.Earley.Derives`: canonical Earley parsing schema (Schema 3.11).

## Main results

* `Cslib.Algorithms.Lean.Earley.bottomUpDerives_iff`: exact characterization of bottom-up Earley
  items.
* `Cslib.Algorithms.Lean.Earley.bottomUpDerives_recognizes_iff`: soundness and completeness of
  bottom-up Earley recognition.
* `Cslib.Algorithms.Lean.Earley.derives_iff`: exact characterization of canonical Earley items
  [Sikkel and Nijholt, p. 74][SikkelNijholt1997].
* `Cslib.Algorithms.Lean.Earley.derives_iff_bottomUpDerives_and_leftReachable`,
  `Cslib.Algorithms.Lean.Earley.derives_iff_bottomUpDerives_of_isGoalItem`: dynamic top-down
  filtering from bottom-up Earley to canonical Earley and preservation of goal items
  [Sikkel and Nijholt, Proposition 5.4, p. 81][SikkelNijholt1997].
* `Cslib.Algorithms.Lean.Earley.derives_recognizes_iff`: soundness and completeness of canonical
  Earley recognition against `ContextFreeGrammar.language`
  [Earley][Earley1970] [Sikkel and Nijholt, Schema 3.11 & p. 74][SikkelNijholt1997].

## References

* [J. Earley, *An Efficient Context-Free Parsing Algorithm*][Earley1970]
* [K. Sikkel and A. Nijholt, *Parsing of Context-Free Languages*][SikkelNijholt1997]
-/

public section

namespace Cslib.Algorithms.Lean.Earley

/-! ### Items, goal items, and parsing schemata -/

/-- An Earley item `[lhs → seen • rest, start, finish]` representing recognition of `seen` over
the subword `w[start..finish)` of an input word `w`, with `rest` still to be matched. -/
structure Item (T N : Type*) where
  /-- Left-hand side nonterminal `A` of the underlying production. -/
  lhs : N
  /-- Symbols already recognized (before the dot `•`). -/
  seen : List (Symbol T N)
  /-- Symbols still expected (after the dot `•`). -/
  rest : List (Symbol T N)
  /-- Start index `i` of the recognized subword. -/
  start : ℕ
  /-- Current index `j` of the dot in the input word. -/
  finish : ℕ
deriving Repr

/-- Decidable equality on Earley items, written as an explicit instance so executable chart
closure reduces under `module`. -/
instance {T N : Type*} [DecidableEq T] [DecidableEq N] : DecidableEq (Item T N)
  | ⟨a₁, s₁, r₁, i₁, j₁⟩, ⟨a₂, s₂, r₂, i₂, j₂⟩ =>
    if h : a₁ = a₂ ∧ s₁ = s₂ ∧ r₁ = r₂ ∧ i₁ = i₂ ∧ j₁ = j₂ then
      isTrue (by
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        rfl)
    else
      isFalse fun heq => h (by
        cases heq
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- The context-free production `lhs → seen ++ rest` underlying an Earley item. -/
@[expose] def Item.rule {T N : Type*} (it : Item T N) : ContextFreeRule T N :=
  ⟨it.lhs, it.seen ++ it.rest⟩

/-- A canonical Earley goal item: a completed production `[S → γ •, 0, |w|]` for the grammar's
start symbol `S` spanning the entire input word `w`. -/
@[expose] def IsGoalItem {T : Type*} (g : ContextFreeGrammar T) (w : List T)
    (it : Item T g.NT) : Prop :=
  it.lhs = g.initial ∧ it.rest = [] ∧ it.start = 0 ∧ it.finish = w.length

/-- Top-down left-context reachability: the start nonterminal derives the input prefix `w[0..i)`
followed by nonterminal `A` and some suffix `δ`. This is the dynamic filter predicate separating
canonical Earley from bottom-up Earley [Sikkel and Nijholt, §3 & Proposition 5.4]
[SikkelNijholt1997]. -/
@[expose] def LeftReachable {T : Type*} (g : ContextFreeGrammar T) (w : List T)
    (A : g.NT) (i : ℕ) : Prop :=
  ∃ δ : List (Symbol T g.NT),
    g.Derives [.nonterminal g.initial] ((w.take i).map .terminal ++ [.nonterminal A] ++ δ)

/-- Bottom-up Earley parsing schema [Sikkel and Nijholt, Schema 3.10][SikkelNijholt1997]:
every production is initialized at every input position `0 ≤ j ≤ |w|` without top-down filtering,
and items advance by Scan and Complete. -/
inductive BottomUpDerives {T : Type*} (g : ContextFreeGrammar T) (w : List T) :
    Item T g.NT → Prop
  /-- Bottom-up initialization of any production `A → γ` at any position `j ≤ |w|`. -/
  | init {A : g.NT} {γ : List (Symbol T g.NT)} {j : ℕ}
      (hr : ⟨A, γ⟩ ∈ g.rules) (hj : j ≤ w.length) :
      BottomUpDerives g w ⟨A, [], γ, j, j⟩
  /-- Advance the dot past a terminal symbol matching `w[j]`. -/
  | scan {A : g.NT} {α β : List (Symbol T g.NT)} {a : T} {i j : ℕ}
      (h : BottomUpDerives g w ⟨A, α, .terminal a :: β, i, j⟩) (hw : w[j]? = some a) :
      BottomUpDerives g w ⟨A, α ++ [.terminal a], β, i, j + 1⟩
  /-- Advance the dot past a nonterminal `B` using a completed item `[B → γ •, k, j]`. -/
  | complete {A B : g.NT} {α β γ : List (Symbol T g.NT)} {i k j : ℕ}
      (h₁ : BottomUpDerives g w ⟨A, α, .nonterminal B :: β, i, k⟩)
      (h₂ : BottomUpDerives g w ⟨B, γ, [], k, j⟩) :
      BottomUpDerives g w ⟨A, α ++ [.nonterminal B], β, i, j⟩

/-- Canonical Earley parsing schema [Earley][Earley1970]
[Sikkel and Nijholt, Schema 3.11, p. 72][SikkelNijholt1997]:
only start productions are initialized at `(0, 0)`, and other productions are introduced only by
top-down prediction when a nonterminal immediately follows the dot. -/
inductive Derives {T : Type*} (g : ContextFreeGrammar T) (w : List T) :
    Item T g.NT → Prop
  /-- Initialize a start production `S → γ` at `(0, 0)`. -/
  | init {γ : List (Symbol T g.NT)} (hr : ⟨g.initial, γ⟩ ∈ g.rules) :
      Derives g w ⟨g.initial, [], γ, 0, 0⟩
  /-- Top-down prediction of `B → γ` at position `j` from an item expecting `B` at `j`. -/
  | predict {A B : g.NT} {α β γ : List (Symbol T g.NT)} {i j : ℕ}
      (h : Derives g w ⟨A, α, .nonterminal B :: β, i, j⟩) (hr : ⟨B, γ⟩ ∈ g.rules) :
      Derives g w ⟨B, [], γ, j, j⟩
  /-- Advance the dot past a terminal symbol matching `w[j]`. -/
  | scan {A : g.NT} {α β : List (Symbol T g.NT)} {a : T} {i j : ℕ}
      (h : Derives g w ⟨A, α, .terminal a :: β, i, j⟩) (hw : w[j]? = some a) :
      Derives g w ⟨A, α ++ [.terminal a], β, i, j + 1⟩
  /-- Advance the dot past a nonterminal `B` using a completed item `[B → γ •, k, j]`. -/
  | complete {A B : g.NT} {α β γ : List (Symbol T g.NT)} {i k j : ℕ}
      (h₁ : Derives g w ⟨A, α, .nonterminal B :: β, i, k⟩)
      (h₂ : Derives g w ⟨B, γ, [], k, j⟩) :
      Derives g w ⟨A, α ++ [.nonterminal B], β, i, j⟩

/-! ### Subword slicing and step-counted derivation helpers -/

section Helpers

variable {T : Type*}

private theorem slice_append_slice (w : List T) {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) :
    (w.drop i).take (k - i) ++ (w.drop k).take (j - k) = (w.drop i).take (j - i) := by
  have hdrop : w.drop k = (w.drop i).drop (k - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  have hj : (k - i) + (j - k) = j - i := by omega
  rw [hdrop, ← List.take_add, hj]

private theorem slice_append_singleton {w : List T} {i j : ℕ} {a : T}
    (hij : i ≤ j) (hw : w[j]? = some a) :
    (w.drop i).take (j - i) ++ [a] = (w.drop i).take (j + 1 - i) := by
  have hj : j < w.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hw
    cases hw
  have h1 : (w.drop j).take 1 = [a] := by
    rw [List.drop_eq_getElem_cons hj, List.take_succ_cons, List.take_zero]
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hw
    rw [hw]
  rw [← h1]
  simpa using slice_append_slice w hij (Nat.le_succ j)

private theorem take_append_slice (w : List T) {i j : ℕ} (hij : i ≤ j) :
    w.take i ++ (w.drop i).take (j - i) = w.take j := by
  simpa using slice_append_slice w (Nat.zero_le i) hij

private theorem slice_eq_append_split {w : List T} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length)
    {u v : List T} (h : (w.drop i).take (j - i) = u ++ v) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ u = (w.drop i).take (k - i) ∧ v = (w.drop k).take (j - k) := by
  have hlen : u.length + v.length = j - i := by
    have := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_append] at this
    omega
  refine ⟨i + u.length, Nat.le_add_right i u.length, by omega, ?_, ?_⟩
  · have := congrArg (List.take u.length) h
    rw [List.take_left, List.take_take, Nat.min_eq_left (by omega)] at this
    simpa [Nat.add_sub_cancel_left] using this.symm
  · have := congrArg (List.drop u.length) h
    rw [List.drop_left, List.drop_take, List.drop_drop] at this
    simpa [Nat.sub_sub] using this.symm

private theorem slice_eq_singleton {w : List T} {i j : ℕ} {a : T}
    (hij : i ≤ j) (hj : j ≤ w.length) (h : (w.drop i).take (j - i) = [a]) :
    j = i + 1 ∧ w[i]? = some a := by
  have hlen : j - i = 1 := by
    have := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_singleton] at this
    omega
  have hi : i < w.length := by omega
  have h1 : (w.drop i).take 1 = [w[i]] := by
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
  rw [hlen, h1, List.singleton_inj] at h
  exact ⟨by omega, by rw [List.getElem?_eq_getElem hi, h]⟩

private theorem relatesInSteps_append {g : ContextFreeGrammar T}
    {u v x y : List (Symbol T g.NT)} {n₁ n₂ : ℕ}
    (hu : Relation.RelatesInSteps g.Produces u x n₁)
    (hv : Relation.RelatesInSteps g.Produces v y n₂) :
    Relation.RelatesInSteps g.Produces (u ++ v) (x ++ y) (n₁ + n₂) :=
  (hu.map (· ++ v) fun _ _ h => h.append_right v).trans
    (hv.map (x ++ ·) fun _ _ h => h.append_left x)

private theorem relatesInSteps_append_split {g : ContextFreeGrammar T}
    {u v w : List (Symbol T g.NT)} {n : ℕ}
    (h : Relation.RelatesInSteps g.Produces (u ++ v) w n) :
    ∃ n₁ n₂ x y, n₁ + n₂ = n ∧
      Relation.RelatesInSteps g.Produces u x n₁ ∧
      Relation.RelatesInSteps g.Produces v y n₂ ∧
      w = x ++ y := by
  induction h with
  | refl => exact ⟨0, 0, u, v, rfl, .refl _, .refl _, rfl⟩
  | tail _ _ _ _ hp ih =>
    obtain ⟨n₁, n₂, x, y, rfl, hx, hy, rfl⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    rw [List.append_assoc, List.singleton_append, List.append_eq_append_iff] at hpq
    rcases hpq with ⟨c, rfl, rfl⟩ | ⟨_ | ⟨d, c⟩, rfl, hc⟩
    · refine ⟨n₁, n₂ + 1, x, c ++ r.output ++ q, by omega, hx,
        .tail _ _ _ _ hy ⟨r, hr, ?_⟩, by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r c q
    · rw [List.nil_append] at hc
      subst hc
      refine ⟨n₁, n₂ + 1, p, r.output ++ q, by omega, by simpa using hx,
        .tail _ _ _ _ hy ⟨r, hr, ?_⟩, by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
    · rw [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨n₁ + 1, n₂, p ++ r.output ++ c, y, by omega,
        .tail _ _ _ _ hx ⟨r, hr, ?_⟩, hy, by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r p c

private theorem relatesInSteps_nonterminal_terminal_word {g : ContextFreeGrammar T}
    {B : g.NT} {s : List T} {n : ℕ}
    (h : Relation.RelatesInSteps g.Produces [.nonterminal B] (s.map .terminal) n) :
    ∃ m γ, m < n ∧ ⟨B, γ⟩ ∈ g.rules ∧
      Relation.RelatesInSteps g.Produces γ (s.map .terminal) m := by
  cases n with
  | zero =>
    have hEq := h.zero
    cases s <;> simp at hEq
  | succ m =>
    obtain ⟨v, hp, hv⟩ := h.succ'
    obtain ⟨r, hr, hA, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
    rcases r with ⟨A', γ⟩
    dsimp only at hA
    subst hA
    exact ⟨m, γ, Nat.lt_succ_self m, hr, hv⟩

private theorem relatesInSteps_split_middle {g : ContextFreeGrammar T}
    {rhs p q : List (Symbol T g.NT)} {y : Symbol T g.NT} {n : ℕ}
    (h : Relation.RelatesInSteps g.Produces rhs (p ++ [y] ++ q) n) :
    ∃ α x β p₁ p₂ q₁ q₂ n₁ n₂ n₃,
      rhs = α ++ [x] ++ β ∧ p = p₁ ++ p₂ ∧ q = q₁ ++ q₂ ∧ n₁ + n₂ + n₃ = n ∧
      Relation.RelatesInSteps g.Produces α p₁ n₁ ∧
      Relation.RelatesInSteps g.Produces [x] (p₂ ++ [y] ++ q₁) n₂ ∧
      Relation.RelatesInSteps g.Produces β q₂ n₃ := by
  induction rhs generalizing p q n with
  | nil =>
    have hEq := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp h.reflTransGen
    simp at hEq
  | cons x rest ih =>
    obtain ⟨n₁, n₂, u, v, rfl, hx, hrest, huv⟩ :=
      relatesInSteps_append_split (u := [x]) (v := rest) h
    rw [List.append_assoc, List.singleton_append, List.append_eq_append_iff] at huv
    rcases huv with ⟨c, rfl, hc⟩ | ⟨c, rfl, rfl⟩
    · cases c with
      | nil =>
        rw [List.nil_append] at hc
        rw [← hc] at hrest
        obtain ⟨α', x', β', p₁', p₂', q₁', q₂', m₁, m₂, m₃, rfl, hp', rfl, rfl, hα', hx', hβ'⟩ :=
          ih (p := []) (q := q) (by simpa using hrest)
        obtain ⟨rfl, rfl⟩ : p₁' = [] ∧ p₂' = [] := List.append_eq_nil_iff.mp hp'.symm
        refine ⟨x :: α', x', β', p, [], q₁', q₂', n₁ + m₁, m₂, m₃, by simp, by simp, rfl,
          by omega, ?_, hx', hβ'⟩
        simpa using relatesInSteps_append hx hα'
      | cons c₀ c' =>
        rw [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨[], x, rest, [], p, c', v, 0, n₁, n₂, rfl, rfl, rfl, by omega, .refl _,
          by simpa [List.append_assoc] using hx, hrest⟩
    · obtain ⟨α', x', β', c₁, c₂, q₁, q₂, m₁, m₂, m₃, rfl, rfl, rfl, rfl, hα', hx', hβ'⟩ :=
        ih (p := c) (q := q) (by simpa [List.append_assoc] using hrest)
      exact ⟨x :: α', x', β', u ++ c₁, c₂, q₁, q₂, n₁ + m₁, m₂, m₃, by simp,
        by simp [List.append_assoc], rfl, by omega, relatesInSteps_append hx hα', hx', hβ'⟩

end Helpers

/-! ### Bottom-up Earley soundness and completeness -/

section Correctness

variable {T : Type*} {g : ContextFreeGrammar T} {w : List T}

private theorem bottomUpDerives_sound {it : Item T g.NT} (h : BottomUpDerives g w it) :
    it.rule ∈ g.rules ∧ it.start ≤ it.finish ∧ it.finish ≤ w.length ∧
      g.Derives it.seen (((w.drop it.start).take (it.finish - it.start)).map .terminal) := by
  induction h with
  | init hr hj =>
    exact ⟨hr, le_rfl, hj, by simpa using ContextFreeGrammar.Derives.refl _⟩
  | @scan A α β a i j _ hw ih =>
    obtain ⟨hr, hij, -, hα⟩ := ih
    have hj : j < w.length := by
      by_contra hlt
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hw
      cases hw
    refine ⟨by simpa [Item.rule] using hr, Nat.le_succ_of_le hij, hj, ?_⟩
    rw [← slice_append_singleton hij hw, List.map_append]
    exact hα.append (.refl [.terminal a])
  | @complete A B α β γ i k j _ _ ih₁ ih₂ =>
    obtain ⟨hr₁, hik, -, hα⟩ := ih₁
    obtain ⟨hr₂, hkj, hj, hγ⟩ := ih₂
    have hB : g.Derives [.nonterminal B] (((w.drop k).take (j - k)).map .terminal) :=
      ContextFreeGrammar.Produces.trans_derives
        (ContextFreeGrammar.produces_nonterminal_iff.mpr
          ⟨⟨B, γ⟩, by simpa [Item.rule] using hr₂, rfl, rfl⟩) hγ
    refine ⟨by simpa [Item.rule] using hr₁, hik.trans hkj, hj, ?_⟩
    rw [← slice_append_slice w hik hkj, List.map_append]
    exact hα.append hB

private theorem advance_of_closed {P : Item T g.NT → Prop}
    (hpred : ∀ {A B : g.NT} {α β γ : List (Symbol T g.NT)} {i j : ℕ},
      P ⟨A, α, .nonterminal B :: β, i, j⟩ → ⟨B, γ⟩ ∈ g.rules → P ⟨B, [], γ, j, j⟩)
    (hscan : ∀ {A : g.NT} {α β : List (Symbol T g.NT)} {a : T} {i j : ℕ},
      P ⟨A, α, .terminal a :: β, i, j⟩ → w[j]? = some a →
        P ⟨A, α ++ [.terminal a], β, i, j + 1⟩)
    (hcomp : ∀ {A B : g.NT} {α β γ : List (Symbol T g.NT)} {i k j : ℕ},
      P ⟨A, α, .nonterminal B :: β, i, k⟩ → P ⟨B, γ, [], k, j⟩ →
        P ⟨A, α ++ [.nonterminal B], β, i, j⟩) :
    ∀ n : ℕ, ∀ {A : g.NT} {α β : List (Symbol T g.NT)} {i j : ℕ},
      P ⟨A, [], α ++ β, i, i⟩ → i ≤ j → j ≤ w.length →
      Relation.RelatesInSteps g.Produces α (((w.drop i).take (j - i)).map .terminal) n →
      P ⟨A, α, β, i, j⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro A α β i j hinit hij hj hd
    suffices hgen : ∀ (α : List (Symbol T g.NT)) {β : List (Symbol T g.NT)} {i j m : ℕ},
        m ≤ n → P ⟨A, [], α ++ β, i, i⟩ → i ≤ j → j ≤ w.length →
        Relation.RelatesInSteps g.Produces α (((w.drop i).take (j - i)).map .terminal) m →
        P ⟨A, α, β, i, j⟩ from hgen α le_rfl hinit hij hj hd
    intro α
    induction α using List.reverseRecOn with
    | nil =>
      intro β i j m _ hinit hij hj hd
      have hnil := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hd.reflTransGen
      have hlen := congrArg List.length hnil
      simp only [List.length_map, List.length_take, List.length_drop, List.length_nil] at hlen
      have hEq : i = j := by omega
      subst hEq
      simpa using hinit
    | append_singleton α' x ihα =>
      intro β i j m hm hinit hij hj hd
      obtain ⟨n₁, n₂, sx, sy, hn, hα', hx, hxy⟩ := relatesInSteps_append_split hd
      obtain ⟨u, v, huv, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
      obtain ⟨k, hik, hkj, rfl, rfl⟩ := slice_eq_append_split hij hj huv
      have hinit' : P ⟨A, [], α' ++ (x :: β), i, i⟩ := by
        simpa [List.append_assoc] using hinit
      have hprev : P ⟨A, α', x :: β, i, k⟩ :=
        ihα (by omega) hinit' hik (hkj.trans hj) hα'
      cases x with
      | terminal a =>
        have hEq := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hx.reflTransGen
        have hv : (w.drop k).take (j - k) = [a] :=
          (List.map_injective_iff.mpr fun _ _ h => Symbol.terminal.inj h) hEq
        obtain ⟨rfl, hwk⟩ := slice_eq_singleton hkj hj hv
        exact hscan hprev hwk
      | nonterminal B =>
        obtain ⟨m', γ, hm', hrB, hγ⟩ := relatesInSteps_nonterminal_terminal_word hx
        have hBinit : P ⟨B, [], γ, k, k⟩ := hpred hprev hrB
        have hBcomp : P ⟨B, γ, [], k, j⟩ :=
          ihn m' (by omega) (by simpa using hBinit) hkj hj hγ
        exact hcomp hprev hBcomp

/-- **Characterization of bottom-up Earley items**
[Sikkel and Nijholt, Schema 3.10][SikkelNijholt1997]: an item `[A → α • β, i, j]` is derivable in
`BottomUpDerives` iff `A → α ++ β` is a rule of `g`, `0 ≤ i ≤ j ≤ |w|`, and `α` derives `w[i..j)`.
-/
theorem bottomUpDerives_iff {it : Item T g.NT} :
    BottomUpDerives g w it ↔
      it.rule ∈ g.rules ∧ it.start ≤ it.finish ∧ it.finish ≤ w.length ∧
        g.Derives it.seen (((w.drop it.start).take (it.finish - it.start)).map .terminal) := by
  refine ⟨bottomUpDerives_sound, ?_⟩
  rcases it with ⟨A, α, β, i, j⟩
  rintro ⟨hr, hij, hj, hd⟩
  obtain ⟨n, hn⟩ := hd.relatesInSteps
  exact advance_of_closed
    (fun h hrB => .init hrB (bottomUpDerives_sound h).2.2.1)
    BottomUpDerives.scan BottomUpDerives.complete
    n (.init hr (hij.trans hj)) hij hj hn

/-- **Soundness and completeness of bottom-up Earley recognition**: a goal item `[S → γ •, 0, |w|]`
is derivable in `BottomUpDerives` iff `w ∈ g.language`. -/
theorem bottomUpDerives_recognizes_iff :
    (∃ it, BottomUpDerives g w it ∧ IsGoalItem g w it) ↔ w ∈ g.language := by
  constructor
  · rintro ⟨⟨A, α, β, i, j⟩, hit, hA, hβ, hi, hj⟩
    dsimp only at hA hβ hi hj
    subst hA
    subst hβ
    subst hi
    subst hj
    obtain ⟨hr, -, -, hα⟩ := bottomUpDerives_iff.mp hit
    rw [ContextFreeGrammar.mem_language_iff]
    exact ContextFreeGrammar.Produces.trans_derives
      (ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨g.initial, α⟩, by simpa [Item.rule] using hr, rfl, rfl⟩)
      (by simpa using hα)
  · intro hw
    rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff] at hw
    rcases hw with hEq | ⟨⟨A', rhs⟩, hr, hinit, hder⟩
    · cases w <;> simp at hEq
    · dsimp only at hinit hder
      subst hinit
      refine ⟨⟨g.initial, rhs, [], 0, w.length⟩, ?_, rfl, rfl, rfl, rfl⟩
      exact bottomUpDerives_iff.mpr
        ⟨by simpa [Item.rule] using hr, Nat.zero_le _, le_rfl, by simpa using hder⟩

/-! ### Canonical Earley soundness, completeness, and filtering (Schema 3.11 & Proposition 5.4) -/

private theorem derives_sound {it : Item T g.NT} (h : Derives g w it) :
    BottomUpDerives g w it ∧ LeftReachable g w it.lhs it.start := by
  induction h with
  | init hr =>
    exact ⟨.init hr (Nat.zero_le _), [], by simpa using ContextFreeGrammar.Derives.refl _⟩
  | @predict A B α β γ i j _ hr ih =>
    obtain ⟨hbu, δ, hS⟩ := ih
    obtain ⟨hrA, hij, hj, hα⟩ := bottomUpDerives_iff.mp hbu
    refine ⟨.init hr hj, β ++ δ, ?_⟩
    have hstep : g.Produces
        ((w.take i).map .terminal ++ [.nonterminal A] ++ δ)
        ((w.take i).map .terminal ++ (α ++ [.nonterminal B] ++ β) ++ δ) := by
      refine ⟨⟨A, α ++ .nonterminal B :: β⟩, by simpa [Item.rule] using hrA, ?_⟩
      simpa [List.append_assoc] using
        ContextFreeRule.rewrites_of_exists_parts ⟨A, α ++ .nonterminal B :: β⟩
          ((w.take i).map .terminal) δ
    have h1 := hS.trans_produces hstep
    have h2 : g.Derives
        ((w.take i).map .terminal ++ α ++ ([.nonterminal B] ++ (β ++ δ)))
        ((w.take i).map .terminal ++ ((w.drop i).take (j - i)).map .terminal ++
          ([.nonterminal B] ++ (β ++ δ))) :=
      (hα.append_left _).append_right _
    have hcomb : g.Derives [.nonterminal g.initial]
        (((w.take i).map .terminal ++ ((w.drop i).take (j - i)).map .terminal) ++
          [.nonterminal B] ++ (β ++ δ)) := by
      simpa [List.append_assoc] using h1.trans (by simpa [List.append_assoc] using h2)
    have hpref : (w.take i).map (Symbol.terminal (N := g.NT)) ++
        ((w.drop i).take (j - i)).map .terminal = (w.take j).map .terminal := by
      rw [← List.map_append, take_append_slice w hij]
    rwa [hpref] at hcomb
  | scan _ hw ih =>
    exact ⟨.scan ih.1 hw, ih.2⟩
  | complete _ _ ih₁ ih₂ =>
    exact ⟨.complete ih₁.1 ih₂.1, ih₁.2⟩

private theorem derives_advance {A : g.NT} {α β : List (Symbol T g.NT)} {i j n : ℕ}
    (hinit : Derives g w ⟨A, [], α ++ β, i, i⟩) (hij : i ≤ j) (hj : j ≤ w.length)
    (hd : Relation.RelatesInSteps g.Produces α (((w.drop i).take (j - i)).map .terminal) n) :
    Derives g w ⟨A, α, β, i, j⟩ :=
  advance_of_closed Derives.predict Derives.scan Derives.complete n hinit hij hj hd

private theorem derives_predict_of_derives :
    ∀ n : ℕ, ∀ {C A : g.NT} {l i : ℕ} {δ γ : List (Symbol T g.NT)},
      l ≤ i → i ≤ w.length →
      (∀ γ', ⟨C, γ'⟩ ∈ g.rules → Derives g w ⟨C, [], γ', l, l⟩) →
      Relation.RelatesInSteps g.Produces [.nonterminal C]
        (((w.drop l).take (i - l)).map .terminal ++ [.nonterminal A] ++ δ) n →
      ⟨A, γ⟩ ∈ g.rules →
      Derives g w ⟨A, [], γ, i, i⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro C A l i δ γ hli hi hC hd hrA
    cases n with
    | zero =>
      have hEq := hd.zero
      have hlen := congrArg List.length hEq
      simp only [List.length_append, List.length_map, List.length_take, List.length_drop,
        List.length_singleton] at hlen
      have hliEq : l = i := by omega
      subst hliEq
      simp only [Nat.sub_self, List.take_zero, List.map_nil, List.nil_append,
        List.singleton_append, List.cons.injEq, Symbol.nonterminal.injEq] at hEq
      obtain ⟨rfl, -⟩ := hEq
      exact hC γ hrA
    | succ m =>
      obtain ⟨rhs, hp, hrest⟩ := hd.succ'
      obtain ⟨⟨C', rhs⟩, hr, hCr, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      dsimp only at hCr
      subst hCr
      obtain ⟨α, x, β, p₁, p₂, q₁, q₂, n₁, n₂, n₃, hrhs, hpEq, -, hn, hα, hx, -⟩ :=
        relatesInSteps_split_middle hrest
      obtain ⟨u₁, u₂, huEq, rfl, rfl⟩ := List.map_eq_append_iff.mp hpEq
      obtain ⟨k, hlk, hki, rfl, rfl⟩ := slice_eq_append_split hli hi huEq
      cases x with
      | terminal a =>
        have hEq := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hx.reflTransGen
        have hmem : Symbol.nonterminal A ∈ [Symbol.terminal a] := by
          rw [← List.map_singleton, ← hEq]
          simp
        simp at hmem
      | nonterminal B =>
        have hCinit : Derives g w ⟨C', [], α ++ .nonterminal B :: β, l, l⟩ := by
          simpa [hrhs, List.append_assoc] using hC rhs hr
        have hCadv : Derives g w ⟨C', α, .nonterminal B :: β, l, k⟩ :=
          derives_advance hCinit hlk (hki.trans hi) hα
        have hB : ∀ γ', ⟨B, γ'⟩ ∈ g.rules → Derives g w ⟨B, [], γ', k, k⟩ :=
          fun γ' hr' => .predict hCadv hr'
        exact ihn n₂ (by omega) hki hi hB hx hrA

/-- **Dynamic filtering from bottom-up Earley to canonical Earley**
[Sikkel and Nijholt, Proposition 5.4, p. 81][SikkelNijholt1997]:
an item `[A → α • β, i, j]` is derivable in canonical `Derives` iff it is derivable in
`BottomUpDerives` and its left-hand side `A` is top-down reachable after the input prefix
`w[0..i)`. -/
theorem derives_iff_bottomUpDerives_and_leftReachable {it : Item T g.NT} :
    Derives g w it ↔ BottomUpDerives g w it ∧ LeftReachable g w it.lhs it.start := by
  refine ⟨derives_sound, ?_⟩
  rcases it with ⟨A, α, β, i, j⟩
  rintro ⟨hbu, δ, hS⟩
  obtain ⟨hr, hij, hj, hα⟩ := bottomUpDerives_iff.mp hbu
  obtain ⟨nS, hnS⟩ := hS.relatesInSteps
  obtain ⟨nα, hnα⟩ := hα.relatesInSteps
  have hinit : Derives g w ⟨A, [], α ++ β, i, i⟩ :=
    derives_predict_of_derives nS (Nat.zero_le i) (hij.trans hj)
      (fun γ' hr' => .init hr') (by simpa using hnS) hr
  exact derives_advance hinit hij hj hnα

/-- **Exact characterization of canonical Earley items**
[Sikkel and Nijholt, Schema 3.11 & p. 74][SikkelNijholt1997]:
an item `[A → α • β, i, j]` is derivable in `Derives` iff `A → α ++ β ∈ g.rules`,
`0 ≤ i ≤ j ≤ |w|`, `α` derives `w[i..j)`, and `S` derives `w[0..i) A δ` for some `δ`. -/
theorem derives_iff {it : Item T g.NT} :
    Derives g w it ↔
      it.rule ∈ g.rules ∧ it.start ≤ it.finish ∧ it.finish ≤ w.length ∧
        g.Derives it.seen (((w.drop it.start).take (it.finish - it.start)).map .terminal) ∧
        LeftReachable g w it.lhs it.start := by
  rw [derives_iff_bottomUpDerives_and_leftReachable, bottomUpDerives_iff]
  tauto

/-- **Goal-item preservation under filtering**
[Sikkel and Nijholt, Proposition 5.4, p. 81][SikkelNijholt1997]:
every canonical goal item `[S → γ •, 0, |w|]` is trivially left-reachable, so filtering from
`BottomUpDerives` to `Derives` preserves the exact set of derivable goal items. -/
theorem derives_iff_bottomUpDerives_of_isGoalItem {it : Item T g.NT} (hg : IsGoalItem g w it) :
    Derives g w it ↔ BottomUpDerives g w it := by
  obtain ⟨hA, -, hi, -⟩ := hg
  rw [derives_iff_bottomUpDerives_and_leftReachable]
  refine ⟨And.left, fun hbu => ⟨hbu, [], ?_⟩⟩
  rw [hA, hi]
  simpa using ContextFreeGrammar.Derives.refl _

/-- **Soundness and completeness of canonical Earley recognition**
[Earley][Earley1970] [Sikkel and Nijholt, Schema 3.11 & p. 74][SikkelNijholt1997]:
for any context-free grammar `g` (including grammars with nullable and left-recursive
productions) and any word `w`, a canonical goal item `[S → γ •, 0, |w|]` is derivable in `Derives`
iff `w ∈ g.language`. -/
theorem derives_recognizes_iff :
    (∃ it, Derives g w it ∧ IsGoalItem g w it) ↔ w ∈ g.language := by
  rw [← bottomUpDerives_recognizes_iff]
  exact exists_congr fun it =>
    ⟨fun ⟨h, hg⟩ => ⟨(derives_iff_bottomUpDerives_of_isGoalItem hg).mp h, hg⟩,
     fun ⟨h, hg⟩ => ⟨(derives_iff_bottomUpDerives_of_isGoalItem hg).mpr h, hg⟩⟩

end Correctness

/-! ### Dynamic filtering distinction witness -/

section Examples

/-- Dynamic filtering separates `Derives` from `BottomUpDerives` even when every nonterminal is
reachable in the grammar: for `S → true B, B → false` on `[false]`, bottom-up Earley derives
`[B → false •, 0, 1]`, whereas canonical Earley filters it out because `B` is not left-reachable
at position `0`. -/
private example :
    let g : ContextFreeGrammar Bool :=
      { NT := Bool
        initial := true
        rules := {⟨true, [.terminal true, .nonterminal false]⟩, ⟨false, [.terminal false]⟩} }
    let it : Item Bool g.NT := ⟨false, [.terminal false], [], 0, 1⟩
    BottomUpDerives g [false] it ∧ ¬ Derives g [false] it := by
  intro g it
  constructor
  · exact bottomUpDerives_iff.mpr
      ⟨by simp [g, it, Item.rule], by decide, by decide,
        by simpa [it] using ContextFreeGrammar.Derives.refl _⟩
  · intro h
    obtain ⟨-, -, -, -, δ, hS⟩ := derives_iff.mp h
    simp only [it, List.take_zero, List.map_nil, List.nil_append] at hS
    rw [ContextFreeGrammar.derives_nonterminal_iff] at hS
    rcases hS with hEq | ⟨r, hr, hinit, hder⟩
    · simp at hEq
    · simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · dsimp only at hder
        have hder' : g.Derives ([Symbol.terminal true] ++ [Symbol.nonterminal false]) _ := hder
        obtain ⟨x, y, hx, -, hxy⟩ := hder'.append_split
        have hxEq := (ContextFreeGrammar.derives_map_terminal_iff (w := [true])).mp hx
        subst hxEq
        simp at hxy
      · simp at hinit

end Examples

end Cslib.Algorithms.Lean.Earley
