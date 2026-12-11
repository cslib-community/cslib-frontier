/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Computability.ContextFreeGrammar
import Cslib.Foundations.Relation.Termination

/-!
# Cooperating distributed grammar systems

This module defines cooperating distributed (`CD`) grammar systems and their derivation modes
following Dassow, Păun, and Rozenberg [DassowPaunRozenberg1997, §3.1] and Csuhaj-Varjú and
Dassow [CsuhajVarjuDassow1990].

A `CDGrammarSystem T` consists of `degree` finite sets of context-free rules (`components`) over a
shared nonterminal type `NT` and start symbol `initial`. Each component is directly read as a
Mathlib `ContextFreeGrammar T`, and phase boundaries reuse Mathlib's `ContextFreeGrammar.Derives`
together with CSLib's `Relation.Normal`, `Relation.RelatesInSteps`, and
`Relation.RelatesWithinSteps`.

## Main definitions

* `Cslib.DerivationMode`: the five standard `CD` derivation modes (`*`, `t`, `=k`, `≤k`, `≥k`).
* `Cslib.CDGrammarSystem`: a cooperating distributed grammar system over terminal type `T`.
* `Cslib.CDGrammarSystem.PhaseStep`: a single phase of component `i` in a given derivation mode.
* `Cslib.CDGrammarSystem.language`: the terminal language generated under a derivation mode.
* `Cslib.CDLanguageClass`, `Cslib.CDLanguageClassInf`: language families of degree `n` and
  unbounded degree for a given derivation mode.

## Main results

* `Cslib.CDGrammarSystem.normal_component_produces_iff`: a sentential form is terminal for
  component `i` iff no left-hand side of component `i` occurs in it.
* `Cslib.CDGrammarSystem.derives_terminal_iff_transGen`: allowing zero-step terminal phases
  (`ReflTransGen`) and requiring at least one step (`TransGen`) induce the same derivation
  relation and language in `t`-mode.
* `Cslib.cdLanguageClass_mono`: padding with empty components preserves the generated language in
  every derivation mode, so `CDLanguageClass T n mode` is monotone in `n`.
* `Cslib.CDGrammarSystem.language_eq_unionCFG_of_allowsSingleStep`,
  `Cslib.cdLanguageClass_eq_contextFree_of_allowsSingleStep`,
  `Cslib.cdLanguageClassInf_eq_contextFree_of_allowsSingleStep`: for every mode admitting single
  steps (`*`, `=1`, `≥1`, `≥0`, and `≤k` for `k ≥ 1`), every `CD` grammar system generates the
  language of its union context-free grammar, so `CD_n(f) = CD_∞(f) = CF` for all `n ≥ 1`
  [DassowPaunRozenberg1997, §3.3].

## References

* [E. Csuhaj-Varjú and J. Dassow, *On Cooperating/Distributed Grammar
  Systems*][CsuhajVarjuDassow1990]
* [J. Dassow, G. Păun, and G. Rozenberg, *Grammar Systems*, Handbook of Formal Languages,
  Vol. 2, Ch. 4][DassowPaunRozenberg1997]
-/

public section

namespace Cslib

/-- The standard derivation modes of a cooperating distributed grammar system
[DassowPaunRozenberg1997, §3.1]. -/
inductive DerivationMode where
  /-- Unrestricted (`*`-mode): an active component applies arbitrarily many (`≥ 0`) steps. -/
  | star
  /-- Terminal / maximal competence (`t`-mode): an active component derives until no rule of that
  component is applicable. -/
  | terminal
  /-- Exact step count (`=k`-mode): an active component applies exactly `k` steps. -/
  | exact (k : ℕ)
  /-- Bounded step count (`≤k`-mode): an active component applies at most `k` steps. -/
  | atMost (k : ℕ)
  /-- Lower-bounded step count (`≥k`-mode): an active component applies at least `k` steps. -/
  | atLeast (k : ℕ)
deriving DecidableEq, Repr

namespace DerivationMode

/-- Whether a derivation mode admits single-step phases (`*`, `=1`, `≤k` with `k ≥ 1`, and
`≥k` with `k ≤ 1`). -/
@[expose] def AllowsSingleStep : DerivationMode → Prop
  | .star => True
  | .terminal => False
  | .exact k => k = 1
  | .atMost k => 1 ≤ k
  | .atLeast k => k ≤ 1

end DerivationMode

/-- A cooperating distributed (`CD`) grammar system of `degree` context-free components sharing
a nonterminal alphabet `NT` and start symbol `initial` [DassowPaunRozenberg1997, §3.1]. -/
structure CDGrammarSystem (T : Type*) where
  /-- Type of nonterminals. -/
  NT : Type
  /-- Start nonterminal. -/
  initial : NT
  /-- Number of component grammars. -/
  degree : ℕ
  /-- The context-free rule sets of the components. -/
  components : Fin degree → Finset (ContextFreeRule T NT)

namespace CDGrammarSystem

variable {T : Type*} (Γ : CDGrammarSystem T)

/-- View the `i`-th component of `Γ` as a Mathlib `ContextFreeGrammar`. -/
abbrev component (i : Fin Γ.degree) : ContextFreeGrammar T where
  NT := Γ.NT
  initial := Γ.initial
  rules := Γ.components i

open Classical in
/-- The single context-free grammar obtained by taking the union of all components' rule sets. -/
noncomputable abbrev unionCFG : ContextFreeGrammar T where
  NT := Γ.NT
  initial := Γ.initial
  rules := Finset.univ.biUnion Γ.components

theorem mem_unionCFG_rules_iff (r : ContextFreeRule T Γ.NT) :
    r ∈ Γ.unionCFG.rules ↔ ∃ i : Fin Γ.degree, r ∈ Γ.components i := by
  classical
  simp

/-- One phase of component `i` in derivation mode `mode`. -/
@[expose] def PhaseStep (mode : DerivationMode) (i : Fin Γ.degree)
    (u v : List (Symbol T Γ.NT)) : Prop :=
  match mode with
  | .star => (Γ.component i).Derives u v
  | .terminal => (Γ.component i).Derives u v ∧ Relation.Normal (Γ.component i).Produces v
  | .exact k => Relation.RelatesInSteps (Γ.component i).Produces u v k
  | .atMost k => Relation.RelatesWithinSteps (Γ.component i).Produces u v k
  | .atLeast k => ∃ m, k ≤ m ∧ Relation.RelatesInSteps (Γ.component i).Produces u v m

/-- One cooperative phase step by some component of `Γ` in mode `mode`. -/
@[expose] def Step (mode : DerivationMode) (u v : List (Symbol T Γ.NT)) : Prop :=
  ∃ i : Fin Γ.degree, Γ.PhaseStep mode i u v

/-- Multi-phase derivation in `Γ` under mode `mode`. -/
abbrev Derives (mode : DerivationMode) :
    List (Symbol T Γ.NT) → List (Symbol T Γ.NT) → Prop :=
  Relation.ReflTransGen (Γ.Step mode)

/-- The terminal language generated by `Γ` in derivation mode `mode`. -/
@[expose] def language (mode : DerivationMode) : _root_.Language T :=
  { w : List T | Γ.Derives mode [.nonterminal Γ.initial] (w.map Symbol.terminal) }

@[simp]
theorem mem_language_iff (mode : DerivationMode) (w : List T) :
    w ∈ Γ.language mode ↔ Γ.Derives mode [.nonterminal Γ.initial] (w.map Symbol.terminal) :=
  Iff.rfl

/-- A sentential form `v` is normal (blocked) for component `i` iff no rule of component `i` has
its left-hand side occurring in `v`. -/
theorem normal_component_produces_iff (i : Fin Γ.degree) (v : List (Symbol T Γ.NT)) :
    Relation.Normal (Γ.component i).Produces v ↔
      ∀ r ∈ Γ.components i, Symbol.nonterminal r.input ∉ v := by
  rw [Relation.normal_iff]
  constructor
  · intro hnorm r hr hmem
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hmem
    have hrw : r.Rewrites (p ++ [Symbol.nonterminal r.input] ++ q) (p ++ r.output ++ q) :=
      ContextFreeRule.rewrites_of_exists_parts r p q
    exact hnorm (p ++ r.output ++ q) ⟨r, hr, by simpa [List.append_assoc] using hrw⟩
  · intro hno w ⟨r, hr, hrw⟩
    exact hno r hr hrw.nonterminal_input_mem

/-- Every terminal word is normal for every component. -/
theorem normal_component_produces_map_terminal (i : Fin Γ.degree) (w : List T) :
    Relation.Normal (Γ.component i).Produces (w.map Symbol.terminal) := by
  rw [normal_component_produces_iff]
  intro r _ hmem
  simp at hmem

/-- A `t`-mode phase of component `i` starting from a word with no rule left-hand sides of
component `i` leaves the word unchanged. -/
theorem phaseStep_terminal_eq_of_forall_notMem {i : Fin Γ.degree}
    {u v : List (Symbol T Γ.NT)}
    (hno : ∀ r ∈ Γ.components i, Symbol.nonterminal r.input ∉ u)
    (h : Γ.PhaseStep .terminal i u v) : u = v :=
  Relation.Normal.reflTransGen_eq ((Γ.normal_component_produces_iff i u).mpr hno) h.1

/-- Allowing zero-step terminal phases (`ReflTransGen`) and requiring nonempty terminal phases
(`TransGen`) generate the same multi-phase derivation relation in `t`-mode. -/
theorem derives_terminal_iff_transGen (u v : List (Symbol T Γ.NT)) :
    Γ.Derives .terminal u v ↔
      Relation.ReflTransGen
        (fun x y => ∃ i : Fin Γ.degree,
          Relation.TransGen (Γ.component i).Produces x y ∧
          Relation.Normal (Γ.component i).Produces y) u v := by
  have heq :
      Relation.ReflTransGen
        (fun x y => ∃ i : Fin Γ.degree,
          Relation.TransGen (Γ.component i).Produces x y ∧
          Relation.Normal (Γ.component i).Produces y) =
      Relation.ReflTransGen (Γ.Step .terminal) := by
    apply Relation.reflTransGen_mono_closed
    · rintro x y ⟨i, htr, hnorm⟩
      exact ⟨i, htr.to_reflTransGen, hnorm⟩
    · rintro x y ⟨i, hder, hnorm⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hder with rfl | htr
      · exact .refl
      · exact .single ⟨i, htr, hnorm⟩
  exact Iff.of_eq (congrFun (congrFun heq u) v).symm

/-- Every single step in component `i` is a step in `Γ.unionCFG`. -/
theorem unionCFG_produces_of_component {i : Fin Γ.degree} {u v : List (Symbol T Γ.NT)}
    (h : (Γ.component i).Produces u v) : Γ.unionCFG.Produces u v := by
  obtain ⟨r, hr, hrw⟩ := h
  exact ⟨r, (Γ.mem_unionCFG_rules_iff r).mpr ⟨i, hr⟩, hrw⟩

/-- Every derivation in component `i` is a derivation in `Γ.unionCFG`. -/
theorem unionCFG_derives_of_component {i : Fin Γ.degree} {u v : List (Symbol T Γ.NT)}
    (h : (Γ.component i).Derives u v) : Γ.unionCFG.Derives u v :=
  Relation.ReflTransGen.mono (fun _ _ => Γ.unionCFG_produces_of_component) u v h

/-- Every phase step in any mode is a derivation in `Γ.unionCFG`. -/
theorem phaseStep_derives_unionCFG {mode : DerivationMode} {i : Fin Γ.degree}
    {u v : List (Symbol T Γ.NT)} (h : Γ.PhaseStep mode i u v) : Γ.unionCFG.Derives u v := by
  cases mode with
  | star => exact Γ.unionCFG_derives_of_component h
  | terminal => exact Γ.unionCFG_derives_of_component h.1
  | exact k => exact Γ.unionCFG_derives_of_component h.reflTransGen
  | atMost k =>
    obtain ⟨m, -, hm⟩ := h
    exact Γ.unionCFG_derives_of_component hm.reflTransGen
  | atLeast k =>
    obtain ⟨m, -, hm⟩ := h
    exact Γ.unionCFG_derives_of_component hm.reflTransGen

/-- Multi-phase derivations in any mode embed into derivations of `Γ.unionCFG`. -/
theorem unionCFG_derives_of_derives {mode : DerivationMode} {u v : List (Symbol T Γ.NT)}
    (h : Γ.Derives mode u v) : Γ.unionCFG.Derives u v := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    exact ih.trans (Γ.phaseStep_derives_unionCFG hi)

/-- In every derivation mode, the generated language is contained in that of `Γ.unionCFG`. -/
theorem language_le_unionCFG (mode : DerivationMode) :
    Γ.language mode ≤ Γ.unionCFG.language :=
  fun _ hw => Γ.unionCFG_derives_of_derives hw

/-! ### Degenerate `k = 0` boundaries -/

/-- Exact `0`-step phases leave every sentential form unchanged, so `L_{=0}(Γ) = 0`. -/
@[simp]
theorem language_exact_zero : Γ.language (.exact 0) = 0 := by
  ext w
  rw [Language.zero_def]
  change w ∈ Γ.language (.exact 0) ↔ False
  simp only [mem_language_iff, iff_false]
  intro h
  have heq : ∀ {u v}, Γ.Derives (.exact 0) u v → u = v := by
    intro u v huv
    induction huv with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨i, hi⟩ := hstep
      exact ih.trans hi.zero
  have hst := heq h
  cases w <;> simp at hst

/-- At-most-`0`-step phases leave every sentential form unchanged, so `L_{≤0}(Γ) = 0`. -/
@[simp]
theorem language_atMost_zero : Γ.language (.atMost 0) = 0 := by
  ext w
  rw [Language.zero_def]
  change w ∈ Γ.language (.atMost 0) ↔ False
  simp only [mem_language_iff, iff_false]
  intro h
  have heq : ∀ {u v}, Γ.Derives (.atMost 0) u v → u = v := by
    intro u v huv
    induction huv with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨i, hi⟩ := hstep
      exact ih.trans hi.zero
  have hst := heq h
  cases w <;> simp at hst

/-- At-least-`0`-step mode coincides with `*`-mode. -/
@[simp]
theorem language_atLeast_zero : Γ.language (.atLeast 0) = Γ.language .star := by
  ext w
  simp only [mem_language_iff]
  have hstep : Γ.Step (.atLeast 0) = Γ.Step .star := by
    ext u v
    constructor
    · rintro ⟨i, m, -, hm⟩; exact ⟨i, hm.reflTransGen⟩
    · rintro ⟨i, h⟩
      obtain ⟨m, hm⟩ := h.relatesInSteps
      exact ⟨i, m, Nat.zero_le m, hm⟩
  rw [Derives, Derives, hstep]

/-! ### Padding with empty components and lifting a single CFG -/

/-- Pad a `CD` grammar system with empty components up to degree `n ≥ Γ.degree`. -/
@[expose] def pad (n : ℕ) : CDGrammarSystem T where
  NT := Γ.NT
  initial := Γ.initial
  degree := n
  components i := if h : i.val < Γ.degree then Γ.components ⟨i.val, h⟩ else ∅

private theorem phaseStep_empty_eq {n : ℕ} {mode : DerivationMode} {i : Fin (Γ.pad n).degree}
    (hi : ¬ i.val < Γ.degree) {u v : List (Symbol T Γ.NT)}
    (h : (Γ.pad n).PhaseStep mode i u v) : u = v := by
  have hno : ∀ x y, ¬ ((Γ.pad n).component i).Produces x y := by
    rintro x y ⟨r, hr, -⟩
    change r ∈ (if h : i.val < Γ.degree then Γ.components ⟨i.val, h⟩ else ∅) at hr
    simp only [hi, ↓reduceDIte] at hr
    exact Finset.notMem_empty r hr
  have hrefl : ∀ {x y}, ((Γ.pad n).component i).Derives x y → x = y := by
    intro x y hxy
    exact Relation.Normal.reflTransGen_eq (by rw [Relation.normal_iff]; exact hno x) hxy
  cases mode with
  | star => exact hrefl h
  | terminal => exact hrefl h.1
  | exact k => exact hrefl h.reflTransGen
  | atMost k =>
    obtain ⟨m, -, hm⟩ := h
    exact hrefl hm.reflTransGen
  | atLeast k =>
    obtain ⟨m, -, hm⟩ := h
    exact hrefl hm.reflTransGen

private theorem pad_component_produces_eq {n : ℕ} {i : Fin (Γ.pad n).degree}
    (hlt : i.val < Γ.degree) :
    ((Γ.pad n).component i).Produces = (Γ.component ⟨i.val, hlt⟩).Produces := by
  funext u v
  exact propext (by
    simp only [ContextFreeGrammar.Produces, component, pad, hlt, ↓reduceDIte]
    exact Iff.rfl)

private theorem pad_phaseStep_iff {n : ℕ} {mode : DerivationMode} {i : Fin (Γ.pad n).degree}
    (hlt : i.val < Γ.degree) {u v : List (Symbol T Γ.NT)} :
    (Γ.pad n).PhaseStep mode i u v ↔ Γ.PhaseStep mode ⟨i.val, hlt⟩ u v := by
  have hp := Γ.pad_component_produces_eq hlt
  cases mode with
  | star =>
    change Relation.ReflTransGen ((Γ.pad n).component i).Produces u v ↔
      Relation.ReflTransGen (Γ.component ⟨i.val, hlt⟩).Produces u v
    rw [hp]
    exact Iff.rfl
  | terminal =>
    change (Relation.ReflTransGen ((Γ.pad n).component i).Produces u v ∧
        Relation.Normal ((Γ.pad n).component i).Produces v) ↔
      (Relation.ReflTransGen (Γ.component ⟨i.val, hlt⟩).Produces u v ∧
        Relation.Normal (Γ.component ⟨i.val, hlt⟩).Produces v)
    rw [hp]
    exact Iff.rfl
  | exact k =>
    simp only [PhaseStep, hp]
    exact Iff.rfl
  | atMost k =>
    simp only [PhaseStep, hp]
    exact Iff.rfl
  | atLeast k =>
    simp only [PhaseStep, hp]
    exact Iff.rfl

/-- Padding with empty components up to `n ≥ Γ.degree` preserves the language in every mode. -/
theorem pad_language {n : ℕ} (hn : Γ.degree ≤ n) (mode : DerivationMode) :
    (Γ.pad n).language mode = Γ.language mode := by
  have hder : ∀ {u v : List (Symbol T Γ.NT)},
      (Γ.pad n).Derives mode u v ↔ Γ.Derives mode u v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | @tail u₁ u₂ _ hstep ih =>
        obtain ⟨i, hi⟩ := hstep
        by_cases hlt : i.val < Γ.degree
        · exact ih.tail ⟨⟨i.val, hlt⟩, (Γ.pad_phaseStep_iff hlt).mp hi⟩
        · have heq := Γ.phaseStep_empty_eq hlt hi
          rwa [← heq]
    · intro h
      induction h with
      | refl => exact .refl
      | @tail u₁ u₂ _ hstep ih =>
        obtain ⟨i, hi⟩ := hstep
        let i' : Fin (Γ.pad n).degree := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
        exact ih.tail ⟨i', (Γ.pad_phaseStep_iff (i := i') i.isLt).mpr hi⟩
  ext w
  exact hder

/-- Lift a Mathlib `ContextFreeGrammar` to a 1-component `CD` grammar system. -/
@[expose] def ofCFG (g : ContextFreeGrammar T) : CDGrammarSystem T where
  NT := g.NT
  initial := g.initial
  degree := 1
  components _ := g.rules

@[simp]
theorem ofCFG_degree (g : ContextFreeGrammar T) : (ofCFG g).degree = 1 := rfl

@[simp]
theorem ofCFG_component (g : ContextFreeGrammar T) (i : Fin 1) :
    (ofCFG g).component i = g := rfl

/-- The union CFG of `ofCFG g` equals `g`. -/
theorem ofCFG_unionCFG (g : ContextFreeGrammar T) : (ofCFG g).unionCFG = g := by
  classical
  cases g with | mk NT initial rules =>
  have hrules : Finset.univ.biUnion (fun _ : Fin 1 => rules) = rules := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, exists_const]
  exact congrArg (ContextFreeGrammar.mk NT initial) hrules

/-- A 1-component `CD` grammar system in `t`-mode generates the language of its component. -/
theorem ofCFG_language_terminal (g : ContextFreeGrammar T) :
    (ofCFG g).language .terminal = g.language := by
  ext w
  constructor
  · intro hw
    have hsub := (ofCFG g).language_le_unionCFG .terminal hw
    rwa [ofCFG_unionCFG] at hsub
  · intro hw
    exact Relation.ReflTransGen.single
      ⟨(0 : Fin 1), hw, (ofCFG g).normal_component_produces_map_terminal (0 : Fin 1) w⟩

/-! ### Single-step modes collapse to context-free languages -/

/-- Whenever a derivation mode allows single steps, a single step in any component is a valid
phase step. -/
theorem phaseStep_of_produces {mode : DerivationMode} (hm : mode.AllowsSingleStep)
    {i : Fin Γ.degree} {u v : List (Symbol T Γ.NT)} (h : (Γ.component i).Produces u v) :
    Γ.PhaseStep mode i u v := by
  cases mode with
  | star => exact ContextFreeGrammar.Produces.single h
  | terminal => cases hm
  | exact k =>
    subst hm
    exact Relation.RelatesInSteps.single h
  | atMost k =>
    exact ⟨1, hm, Relation.RelatesInSteps.single h⟩
  | atLeast k =>
    exact ⟨1, hm, Relation.RelatesInSteps.single h⟩

/-- For every derivation mode admitting single steps (`*`, `=1`, `≤k` with `k ≥ 1`, `≥k` with
`k ≤ 1`), `Γ` generates the language of its union context-free grammar
[DassowPaunRozenberg1997, §3.3]. -/
theorem language_eq_unionCFG_of_allowsSingleStep {mode : DerivationMode}
    (hm : mode.AllowsSingleStep) : Γ.language mode = Γ.unionCFG.language := by
  have hrev : ∀ {u v : List (Symbol T Γ.NT)},
      Γ.unionCFG.Derives u v → Γ.Derives mode u v := by
    intro u v huv
    induction huv with
    | refl => exact .refl
    | tail _ hprod ih =>
      obtain ⟨r, hr, hrw⟩ := hprod
      obtain ⟨i, hi⟩ := (Γ.mem_unionCFG_rules_iff r).mp hr
      exact ih.tail ⟨i, Γ.phaseStep_of_produces hm ⟨r, hi, hrw⟩⟩
  exact le_antisymm (Γ.language_le_unionCFG mode) (fun _ hw => hrev hw)

end CDGrammarSystem

/-- The family of languages over `T` generated by `CD` grammar systems of degree `n` in mode
`mode` (equivalently, of degree at most `n`). -/
@[expose] def CDLanguageClass (T : Type*) (n : ℕ) (mode : DerivationMode) :
    Set (_root_.Language T) :=
  { L | ∃ Γ : CDGrammarSystem T, Γ.degree = n ∧ Γ.language mode = L }

/-- The family of languages over `T` generated by `CD` grammar systems of arbitrary finite degree
in mode `mode`. -/
@[expose] def CDLanguageClassInf (T : Type*) (mode : DerivationMode) :
    Set (_root_.Language T) :=
  { L | ∃ Γ : CDGrammarSystem T, Γ.language mode = L }

/-- `CDLanguageClass` is monotone in the degree `n`. -/
theorem cdLanguageClass_mono {T : Type*} {n m : ℕ} (hnm : n ≤ m) (mode : DerivationMode) :
    CDLanguageClass T n mode ⊆ CDLanguageClass T m mode := by
  rintro L ⟨Γ, rfl, rfl⟩
  exact ⟨Γ.pad m, rfl, Γ.pad_language hnm mode⟩

theorem cdLanguageClass_subset_inf {T : Type*} (n : ℕ) (mode : DerivationMode) :
    CDLanguageClass T n mode ⊆ CDLanguageClassInf T mode := by
  rintro L ⟨Γ, -, rfl⟩
  exact ⟨Γ, rfl⟩

/-- **Single-step mode collapse** [DassowPaunRozenberg1997, §3.3]: for every degree `n ≥ 1` and
every mode admitting single steps (`*`, `=1`, `≤k` for `k ≥ 1`, `≥1`), the `CD` language family
coincides with the context-free languages. -/
theorem cdLanguageClass_eq_contextFree_of_allowsSingleStep {T : Type*} {n : ℕ} (hn : 1 ≤ n)
    {mode : DerivationMode} (hm : mode.AllowsSingleStep) :
    CDLanguageClass T n mode = { L : _root_.Language T | L.IsContextFree } := by
  ext L
  constructor
  · rintro ⟨Γ, -, rfl⟩
    exact ⟨Γ.unionCFG, (Γ.language_eq_unionCFG_of_allowsSingleStep hm).symm⟩
  · rintro ⟨g, rfl⟩
    have h1 : g.language ∈ CDLanguageClass T 1 mode := by
      refine ⟨CDGrammarSystem.ofCFG g, rfl, ?_⟩
      rw [(CDGrammarSystem.ofCFG g).language_eq_unionCFG_of_allowsSingleStep hm,
        CDGrammarSystem.ofCFG_unionCFG]
    exact cdLanguageClass_mono hn mode h1

/-- Unbounded-degree single-step mode collapse [DassowPaunRozenberg1997, §3.3]: for every mode
admitting single steps, `CD_∞(f) = CF`. -/
theorem cdLanguageClassInf_eq_contextFree_of_allowsSingleStep {T : Type*}
    {mode : DerivationMode} (hm : mode.AllowsSingleStep) :
    CDLanguageClassInf T mode = { L : _root_.Language T | L.IsContextFree } := by
  ext L
  constructor
  · rintro ⟨Γ, rfl⟩
    exact ⟨Γ.unionCFG, (Γ.language_eq_unionCFG_of_allowsSingleStep hm).symm⟩
  · intro hcf
    have h1 : L ∈ CDLanguageClass T 1 mode := by
      rw [cdLanguageClass_eq_contextFree_of_allowsSingleStep le_rfl hm]
      exact hcf
    exact cdLanguageClass_subset_inf 1 mode h1

end Cslib
