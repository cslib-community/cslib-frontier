/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.WordRewrite
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Computability.ContextFreeGrammar
import Cslib.Foundations.Relation.Preserves

/-!
# Growing context-sensitive grammars

Each rule rewrites a substring containing a nonterminal. Rules strictly increase length
except for rules whose entire left-hand side is the start symbol. The start symbol never
appears on a right-hand side, so the exception is confined to the first rewrite. The induced
language consists of the terminal words derivable from the start symbol.

This is the growing-grammar model of [Dahlhaus and Warmuth][DahlhausWarmuth1986], with the
start-rule convention of [Buntrock and Otto][BuntrockOtto1998]. The nonterminal alphabet and
the rule list are finite. The terminal type `T` is arbitrary, which generalizes the sources'
finite terminal alphabet: a grammar mentions only the finitely many terminals in its rules.

Only the definitions and the derivation invariants below are provided. Polynomial-time
membership, the result of [Dahlhaus and Warmuth][DahlhausWarmuth1986], is not proved here;
coverage of this class is tracked in cslib-frontier #6641.

## Main definitions

* `Cslib.GrowingGrammar`: a growing context-sensitive grammar over a terminal type `T`.
* `Cslib.GrowingGrammar.Produces`: one-step substring rewriting by the grammar's rules.
* `Cslib.GrowingGrammar.language`: the terminal language derivable from the start symbol.
* `Cslib.GCSL`: the class of growing context-sensitive languages over `T`.

## Main results

* `Cslib.GrowingGrammar.initial_notMem_of_first_produces`,
  `Cslib.GrowingGrammar.initial_notMem_of_produces`,
  `Cslib.GrowingGrammar.initial_notMem_of_reflTransGen`: the start symbol disappears on the
  first rewrite and never reappears along a derivation.
* `Cslib.GrowingGrammar.length_lt_of_produces`,
  `Cslib.GrowingGrammar.length_add_le_of_relatesInSteps`: once the start symbol is gone, each
  step strictly increases word length, so a `k`-step derivation adds at least `k` symbols.
* `Cslib.GrowingGrammar.steps_le_max_one_length`,
  `Cslib.GrowingGrammar.mem_language_iff_relatesWithinSteps`: every derivation from the start
  symbol to `v` has at most `max 1 v.length` steps, so membership in `G.language` is equivalent
  to derivability within `max 1 w.length` steps.

## References

* [E. Dahlhaus and M. K. Warmuth, *Membership for Growing Context-Sensitive Grammars Is
  Polynomial*][DahlhausWarmuth1986]
* [G. Buntrock and F. Otto, *Growing Context-Sensitive Languages and Church–Rosser
  Languages*][BuntrockOtto1998]
-/

public section

namespace Cslib

open PostCorrespondence

/-- A strictly length-increasing grammar with a start-rule exception. -/
structure GrowingGrammar (T : Type*) where
  /-- The nonterminal alphabet. -/
  NT : Type
  /-- The nonterminal alphabet is finite. -/
  finiteNT : Finite NT
  /-- The start nonterminal. -/
  initial : NT
  /-- The finitely many string-rewriting rules. -/
  rules : List (Domino (Symbol T NT))
  /-- Each left-hand side contains a nonterminal. -/
  hasNonterminal : ∀ d ∈ rules, ∃ n : NT, Symbol.nonterminal n ∈ d.top
  /-- The start symbol is absent from every right-hand side. -/
  initial_notMem : ∀ d ∈ rules, Symbol.nonterminal initial ∉ d.bottom
  /-- Every rule increases length, except a rewrite of the isolated start symbol. -/
  grows : ∀ d ∈ rules, d.top ≠ [Symbol.nonterminal initial] → d.top.length < d.bottom.length

namespace GrowingGrammar

variable {T : Type*} (G : GrowingGrammar T)

/-- Apply one of the grammar's rules in a word. -/
@[expose] def Produces : List (Symbol T G.NT) → List (Symbol T G.NT) → Prop :=
  Rewrites (· ∈ G.rules)

/-- The language generated from the start symbol. -/
@[expose] def language : Language T :=
  {w | Relation.ReflTransGen G.Produces [Symbol.nonterminal G.initial] (w.map Symbol.terminal)}

/-- Rewriting the isolated start symbol yields a word with no start symbol. -/
theorem initial_notMem_of_first_produces {v : List (Symbol T G.NT)}
    (h : G.Produces [Symbol.nonterminal G.initial] v) : Symbol.nonterminal G.initial ∉ v := by
  obtain ⟨p, d, s, hd, heq, rfl⟩ := h
  obtain ⟨n, hn⟩ := G.hasNonterminal d hd
  have hpos := List.length_pos_of_mem hn
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_singleton] at hlen
  have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
  have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
  simpa only [hp, hs, List.nil_append, List.append_nil] using G.initial_notMem d hd

/-- Rewrites preserve the absence of the start symbol. -/
theorem initial_notMem_of_produces {u v : List (Symbol T G.NT)}
    (h : G.Produces u v) (hu : Symbol.nonterminal G.initial ∉ u) :
    Symbol.nonterminal G.initial ∉ v := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  simp only [List.mem_append, not_or] at hu ⊢
  exact ⟨⟨hu.1.1, G.initial_notMem d hd⟩, hu.2⟩

/-- Every rewrite of a word without the start symbol strictly increases its length. -/
theorem length_lt_of_produces {u v : List (Symbol T G.NT)}
    (h : G.Produces u v) (hu : Symbol.nonterminal G.initial ∉ u) : u.length < v.length := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  have hne : d.top ≠ [Symbol.nonterminal G.initial] := by
    intro htop
    exact hu (by simp [htop])
  have hg := G.grows d hd hne
  simp only [List.length_append]
  omega

/-- Derivations preserve the absence of the start symbol. -/
theorem initial_notMem_of_reflTransGen {u v : List (Symbol T G.NT)}
    (h : Relation.ReflTransGen G.Produces u v) (hu : Symbol.nonterminal G.initial ∉ u) :
    Symbol.nonterminal G.initial ∉ v :=
  (Relation.preserves_reflTransGen_iff (r := G.Produces)
    (P := (Symbol.nonterminal G.initial ∉ ·))).mpr (fun _ _ => G.initial_notMem_of_produces) h hu

/-- A `k`-step derivation from a start-free word increases word length by at least `k`. -/
theorem length_add_le_of_relatesInSteps {u v : List (Symbol T G.NT)} {k : ℕ}
    (h : Relation.RelatesInSteps G.Produces u v k) (hu : Symbol.nonterminal G.initial ∉ u) :
    u.length + k ≤ v.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ _ _ hprev hstep ih =>
    have hno := G.initial_notMem_of_reflTransGen hprev.reflTransGen hu
    have hlt := G.length_lt_of_produces hstep hno
    omega

/-- A derivation from the start symbol to `v` has at most `max 1 v.length` steps: the first
step removes the start symbol, and every later step rewrites a nonempty word and strictly
increases its length. -/
theorem steps_le_max_one_length {v : List (Symbol T G.NT)} {k : ℕ}
    (h : Relation.RelatesInSteps G.Produces [Symbol.nonterminal G.initial] v k) :
    k ≤ max 1 v.length := by
  match k with
  | 0 => exact Nat.zero_le _
  | 1 => exact Nat.le_max_left _ _
  | m + 2 =>
    obtain ⟨u₁, h₁, hrest⟩ := h.succ'
    have hu₁ := G.initial_notMem_of_first_produces h₁
    obtain ⟨u₂, h₂, -⟩ := hrest.succ'
    obtain ⟨p, d, s, hd, rfl, -⟩ := h₂
    obtain ⟨_, hn⟩ := G.hasNonterminal d hd
    have hpos := List.length_pos_of_mem hn
    have hle := G.length_add_le_of_relatesInSteps hrest hu₁
    simp only [List.length_append] at hle
    omega

/-- A word belongs to `G.language` if and only if it is derivable from the start symbol in at
most `max 1 w.length` steps. -/
theorem mem_language_iff_relatesWithinSteps {w : List T} :
    w ∈ G.language ↔
      Relation.RelatesWithinSteps G.Produces [Symbol.nonterminal G.initial]
        (w.map Symbol.terminal) (max 1 w.length) := by
  refine ⟨fun hw => ?_, fun ⟨_, _, hk⟩ => hk.reflTransGen⟩
  obtain ⟨k, hk⟩ := hw.relatesInSteps
  exact ⟨k, by simpa only [List.length_map] using G.steps_le_max_one_length hk, hk⟩

end GrowingGrammar

/-- The growing context-sensitive languages over the alphabet `T`. -/
@[expose] def GCSL (T : Type*) : Set (Language T) := {L | ∃ G : GrowingGrammar T, G.language = L}

end Cslib
