/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/ContextFreeGrammar.lean`)

public import CslibFrontier.Init
public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Computability.ContextFreeGrammar
import Cslib.Foundations.Relation.Termination

/-!
# Derivations from concatenations and from single nonterminals

Mathlib's `ContextFreeGrammar.Derives` is closed under adding context on either side
(`Derives.append_left`, `Derives.append_right`). This file proves the converse decomposition:
a derivation from a concatenation `u ++ v` splits into independent derivations from `u` and
from `v`, the basic fact behind parse trees and the CYK algorithm. It also describes the
derivations from a terminal word (there are none but the trivial one) and from a single
nonterminal (the trivial one, or a first step by a rule).

Splitting lemmas of this kind appear in unmerged Mathlib work: `DerivesIn.append_split`, for
derivations of bounded length, in Loitzl and Dvořák's leanprover-community/mathlib4#19943
(closed), and the private special case `head_tail_split` (for `s :: ss`) in Mündler-Sasahara's
open leanprover-community/mathlib4#33601.

## Main definitions

* `ContextFreeGrammar.UnitStep`: one-step unit-rule reachability `A → B` on nonterminals.

## Main results

* `ContextFreeGrammar.relatesInSteps_append_split`: step-counting decomposition of derivations
  from `u ++ v` into derivations from `u` and `v`.
* `ContextFreeGrammar.derives_append_iff`: `u ++ v` derives `w` iff `w = x ++ y` with `u`
  deriving `x` and `v` deriving `y`; `Derives.append_split` is the forward direction and
  `Derives.append` the converse.
* `ContextFreeGrammar.relatesInSteps_map_terminal_iff`,
  `ContextFreeGrammar.derives_map_terminal_iff`: a word of terminals derives only itself (in `0`
  steps).
* `ContextFreeGrammar.normal_produces_iff`: a sentential form is normal (blocked) for `g` iff no
  rule of `g` has its left-hand side occurring in it.
* `ContextFreeGrammar.produces_nonterminal_iff`, `ContextFreeGrammar.derives_nonterminal_iff`:
  one-step rewrites and derivations from a single nonterminal.
* `ContextFreeGrammar.derives_of_unitReach`: reflexive-transitive unit-rule reachability implies
  derivation.
* `Symbol.flatMap_terminal_eq`: flattening a terminal-preserving symbol-to-word map over a terminal
  word leaves it unchanged.
* `Language.IsContextFree.of_finite`: every finite language is context-free.
-/

public section

namespace ContextFreeGrammar

variable {T : Type*} {g : ContextFreeGrammar T}

/-- Step-counting version of `ContextFreeGrammar.Derives.append_split`: a derivation of length `n`
from `u ++ v` splits into derivations from `u` and `v` whose step counts sum to `n`. -/
theorem relatesInSteps_append_split {u v w : List (Symbol T g.NT)} {n : ℕ}
    (h : Relation.RelatesInSteps g.Produces (u ++ v) w n) :
    ∃ x y n₁ n₂, Relation.RelatesInSteps g.Produces u x n₁ ∧
      Relation.RelatesInSteps g.Produces v y n₂ ∧ n₁ + n₂ = n ∧ w = x ++ y := by
  induction h with
  | refl => exact ⟨u, v, 0, 0, .refl _, .refl _, rfl, rfl⟩
  | tail _ _ _ _ hp ih =>
    obtain ⟨x, y, n₁, n₂, hx, hy, hsum, rfl⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    rw [List.append_assoc, List.singleton_append, List.append_eq_append_iff] at hpq
    rcases hpq with ⟨c, rfl, rfl⟩ | ⟨_ | ⟨d, c⟩, rfl, hc⟩
    · refine ⟨x, c ++ r.output ++ q, n₁, n₂ + 1, hx, .tail _ _ _ _ hy ⟨r, hr, ?_⟩, by omega,
        by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r c q
    · rw [List.nil_append] at hc
      subst hc
      refine ⟨p, r.output ++ q, n₁, n₂ + 1, by simpa using hx, .tail _ _ _ _ hy ⟨r, hr, ?_⟩,
        by omega, by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
    · rw [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨p ++ r.output ++ c, y, n₁ + 1, n₂, .tail _ _ _ _ hx ⟨r, hr, ?_⟩, hy, by omega,
        by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r p c

/-- A derivation from a concatenation splits into derivations from the two parts. -/
theorem Derives.append_split {u v w : List (Symbol T g.NT)} (h : g.Derives (u ++ v) w) :
    ∃ x y, g.Derives u x ∧ g.Derives v y ∧ w = x ++ y := by
  obtain ⟨n, hn⟩ := h.relatesInSteps
  obtain ⟨x, y, _, _, hx, hy, -, rfl⟩ := relatesInSteps_append_split hn
  exact ⟨x, y, hx.reflTransGen, hy.reflTransGen, rfl⟩

/-- Derivations from two words combine into a derivation from their concatenation. -/
theorem Derives.append {u v x y : List (Symbol T g.NT)} (hu : g.Derives u x)
    (hv : g.Derives v y) : g.Derives (u ++ v) (x ++ y) :=
  (hu.append_right v).trans (hv.append_left x)

/-- `u ++ v` derives `w` exactly when `w` splits into a word derived from `u` followed by a word
derived from `v`. -/
theorem derives_append_iff {u v w : List (Symbol T g.NT)} :
    g.Derives (u ++ v) w ↔ ∃ x y, g.Derives u x ∧ g.Derives v y ∧ w = x ++ y :=
  ⟨Derives.append_split, fun ⟨_, _, hx, hy, h⟩ => h ▸ hx.append hy⟩

/-- A word of terminals rewrites in `n` steps only to itself in `0` steps. -/
theorem relatesInSteps_map_terminal_iff {w : List T} {v : List (Symbol T g.NT)} {n : ℕ} :
    Relation.RelatesInSteps g.Produces (w.map Symbol.terminal) v n ↔
      v = w.map Symbol.terminal ∧ n = 0 := by
  constructor
  · intro h
    cases n with
    | zero => exact ⟨h.zero.symm, rfl⟩
    | succ _ =>
      obtain ⟨_, hu, -⟩ := h.succ'
      obtain ⟨r, -, hr⟩ := hu.exists_nonterminal_input_mem
      simp at hr
  · rintro ⟨rfl, rfl⟩
    exact .refl _

/-- A word of terminals derives only itself. -/
theorem derives_map_terminal_iff {w : List T} {v : List (Symbol T g.NT)} :
    g.Derives (w.map Symbol.terminal) v ↔ v = w.map Symbol.terminal := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl _⟩
  obtain ⟨n, hn⟩ := h.relatesInSteps
  exact (relatesInSteps_map_terminal_iff.mp hn).1

/-- A sentential form `v` is normal (blocked) for `g` iff no rule of `g` has its left-hand side
occurring in `v`. -/
theorem normal_produces_iff (v : List (Symbol T g.NT)) :
    Relation.Normal g.Produces v ↔ ∀ r ∈ g.rules, Symbol.nonterminal r.input ∉ v := by
  rw [Relation.normal_iff]
  constructor
  · intro hnorm r hr hmem
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hmem
    have hrw := ContextFreeRule.rewrites_of_exists_parts r p q
    exact hnorm (p ++ r.output ++ q) ⟨r, hr, by simpa [List.append_assoc] using hrw⟩
  · intro hno w ⟨r, hr, hrw⟩
    exact hno r hr hrw.nonterminal_input_mem

/-- A single nonterminal `A` rewrites in one step to `v` exactly when `v` is the output of a rule
with input `A`. -/
theorem produces_nonterminal_iff {A : g.NT} {v : List (Symbol T g.NT)} :
    g.Produces [Symbol.nonterminal A] v ↔ ∃ r ∈ g.rules, r.input = A ∧ v = r.output := by
  constructor
  · rintro ⟨r, hr, hrw⟩
    obtain ⟨_ | ⟨_, _⟩, q, hpq, rfl⟩ := hrw.exists_parts
    · simp only [List.nil_append, List.singleton_append, List.cons.injEq,
        Symbol.nonterminal.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      exact ⟨r, hr, rfl, by simp⟩
    · simp at hpq
  · rintro ⟨r, hr, rfl, rfl⟩
    exact ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

/-- A single nonterminal `A` derives `w` exactly when `w = [A]` or some rule with input `A` has an
output deriving `w`. -/
theorem derives_nonterminal_iff {A : g.NT} {w : List (Symbol T g.NT)} :
    g.Derives [Symbol.nonterminal A] w ↔
      w = [Symbol.nonterminal A] ∨ ∃ r ∈ g.rules, r.input = A ∧ g.Derives r.output w := by
  rw [derives_iff_eq_or_head]
  refine or_congr eq_comm ⟨fun ⟨v, hv, hvw⟩ => ?_, fun ⟨r, hr, hA, hw⟩ => ?_⟩
  · obtain ⟨r, hr, hA, rfl⟩ := produces_nonterminal_iff.mp hv
    exact ⟨r, hr, hA, hvw⟩
  · exact ⟨r.output, produces_nonterminal_iff.mpr ⟨r, hr, hA, rfl⟩, hw⟩

/-- One-step unit-rule reachability on nonterminals of `g`: `g` has the unit rule `A → B`. -/
@[expose] def UnitStep (g : ContextFreeGrammar T) (A B : g.NT) : Prop :=
  ⟨A, [.nonterminal B]⟩ ∈ g.rules

/-- Reflexive-transitive unit-rule reachability implies derivation in `g`. -/
theorem derives_of_unitReach {A B : g.NT}
    (h : Relation.ReflTransGen (UnitStep g) A B) :
    g.Derives [.nonterminal A] [.nonterminal B] := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    exact ih.trans_produces (produces_nonterminal_iff.mpr ⟨_, hstep, rfl, rfl⟩)

end ContextFreeGrammar

namespace Symbol

/-- Flattening a terminal-preserving symbol-to-word map over a terminal word leaves the word
unchanged. -/
theorem flatMap_terminal_eq {T N₁ N₂ : Type*}
    (f : Symbol T N₁ → List (Symbol T N₂)) (ht : ∀ a, f (.terminal a) = [.terminal a])
    (w : List T) : (w.map Symbol.terminal).flatMap f = w.map Symbol.terminal := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ht, ih]

end Symbol

variable {T : Type*}

/-- Every finite language is context-free, generated by one nonterminal with a rule `S → w` for
each word `w` of the language. -/
theorem Language.IsContextFree.of_finite {L : Language T} (h : Set.Finite (α := List T) L) :
    L.IsContextFree := by
  classical
  obtain ⟨s, hs⟩ := Set.Finite.exists_finset_coe h
  refine ⟨⟨Unit, (), s.image fun w => ⟨(), w.map Symbol.terminal⟩⟩, Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff, ← hs]
  change _ ↔ w ∈ s
  constructor
  · rintro (h | ⟨r, hr, -, hd⟩)
    · cases w <;> simp at h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
      have hwv := ContextFreeGrammar.derives_map_terminal_iff.mp hd
      rwa [(List.map_injective_iff.mpr fun _ _ h => Symbol.terminal.inj h) hwv]
  · exact fun hw => .inr ⟨_, Finset.mem_image_of_mem _ hw, rfl, .refl _⟩
