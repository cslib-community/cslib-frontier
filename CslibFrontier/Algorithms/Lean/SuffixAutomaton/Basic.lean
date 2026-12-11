/-
Copyright (c) 2026 Chris Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.EditDistance.PatternMatching
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import CslibFrontier.Foundations.Data.List.Factors
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Suffix Automaton (DAWG) and Factor Automaton

This module formalizes the suffix automaton (Directed Acyclic Word Graph, DAWG) and factor
automaton of a finite word `w : List α` over an arbitrary alphabet with decidable equality
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7), built
directly on Mathlib's `DFA` and Frontier's computable Myhill–Nerode library
(`CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid`).

Every factor `u <:+: w` is mapped to its nonempty set of right-end positions
`endpos w u = {i ≤ |w| | u <:+ w.take i}`. Two words share the same `endpos` set if and only if
they are right-congruent for `suffixLang w = {u | u <:+ w}`
(`endpos_eq_iff_suffix_rightCongruence`),
so the nonempty `endpos` classes (`EndposState w`) form the exact active states of the minimal
suffix automaton, with `Option (EndposState w)` adding the unique sink state `none` for
non-factors. Single-character transitions `stepEndpos` advance each end position by one where the
next letter matches, making the entire construction completely computable (`0 noncomputable`) with
no representative choice.

Size bounds (`|w| + 1 ≤ |Q| ≤ 2|w| - 1`, `|E| ≤ 3|w| - 4`, tightness witnesses, and the
`2|w| - 2` bound for the minimal factor automaton) are proved in
`CslibFrontier.Algorithms.Lean.SuffixAutomaton.SizeBounds`.

## Main definitions

* `Cslib.Algorithms.Lean.SuffixAutomaton.suffixLang`, `factorLang`: the languages `{u | u <:+ w}`
  of suffixes and `{u | u <:+: w}` of factors of `w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.endpos`: right-end positions `{i ≤ |w| | u <:+ w.take i}`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.stepEndpos`: computable one-letter `endpos` transition.
* `Cslib.Algorithms.Lean.SuffixAutomaton.endposClasses`, `EndposState`, `rootState`, `stepState`:
  active (trim) states and partial transition function of the DAWG.
* `Cslib.Algorithms.Lean.SuffixAutomaton.suffixDFA`: complete DFA on `Option (EndposState w)`
  recognizing `suffixLang w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.factorDFA`: complete DFA on `Option (EndposState w)`
  (same transitions, all active states accepting) recognizing `factorLang w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.dawgTransitions`: finite set of active transitions
  `(p, a, q)` of the DAWG.
* `Cslib.Algorithms.Lean.SuffixAutomaton.longestWord`: computable unique longest factor in an
  `endpos` equivalence class.

## Main results

* `Cslib.Algorithms.Lean.SuffixAutomaton.endpos_nonempty_iff_isInfix` and
  `endpos_eq_iff_suffix_rightCongruence`: exact characterization of factors and Myhill–Nerode
  right-congruence for `suffixLang w` via `endpos`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.stepEndpos_endpos` and `eval_suffixDFA`: exact
  transition and state-evaluation semantics.
* `Cslib.Algorithms.Lean.SuffixAutomaton.accepts_suffixDFA`, `accepts_factorDFA`, and
  `patternDist_eq_zero_iff_mem_accepts_factorDFA`: exact suffix recognition, factor recognition,
  and equivalence with zero unit-cost edit-distance pattern matching.
* `Cslib.Algorithms.Lean.SuffixAutomaton.isReduced_suffixDFA`, `isReachable_suffixDFA`,
  `card_le_of_accepts_suffixLang`, and `existsUnique_iso_suffixDFA`: Myhill–Nerode minimality and
  canonical uniqueness of `suffixDFA w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.endpos_laminar` and `longestWord_spec`: laminar tree
  structure of `endpos` classes and unique longest representative (with prefix closure
  `longestWord_append_left`).

## References

* [A. Blumer, J. Blumer, D. Haussler, A. Ehrenfeucht, M.-T. Chen, and J. Seiferas, *The smallest
  automaton recognizing the subwords of a text*][BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985].
* [M. Crochemore and C. Hancart, *Automata for Matching Patterns*][CrochemoreHancart1997], §7.
-/

public section

assert_not_exists Real

namespace Cslib.Algorithms.Lean.SuffixAutomaton

open Cslib.Algorithms.Lean

variable {α : Type*}

/-! ## Suffix and factor languages -/

/-- The language of all suffixes of `w`. -/
@[expose] def suffixLang (w : List α) : Language α :=
  {u | u <:+ w}

/-- The language of all contiguous factors (substrings) of `w`. -/
@[expose] def factorLang (w : List α) : Language α :=
  {u | u <:+: w}

@[simp]
theorem mem_suffixLang {w u : List α} : u ∈ suffixLang w ↔ u <:+ w :=
  Iff.rfl

@[simp]
theorem mem_factorLang {w u : List α} : u ∈ factorLang w ↔ u <:+: w :=
  Iff.rfl

variable [DecidableEq α]

/-! ## End-position sets and right congruence -/

/-- The finite set of right-end positions `i ≤ w.length` where `u` ends as a suffix of
`w.take i`. -/
@[expose] def endpos (w u : List α) : Finset ℕ :=
  (Finset.range (w.length + 1)).filter fun i => u <:+ w.take i

theorem mem_endpos_iff {w u : List α} {i : ℕ} :
    i ∈ endpos w u ↔ i ≤ w.length ∧ u <:+ w.take i := by
  simp only [endpos, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

@[simp]
theorem endpos_nil (w : List α) : endpos w [] = Finset.range (w.length + 1) := by
  ext i
  simp [mem_endpos_iff]

theorem zero_mem_endpos_iff {w u : List α} : 0 ∈ endpos w u ↔ u = [] := by
  simp [mem_endpos_iff]

theorem length_mem_endpos_iff {w u : List α} : w.length ∈ endpos w u ↔ u <:+ w := by
  simp [mem_endpos_iff]

theorem le_of_mem_endpos {w u : List α} {i : ℕ} (hi : i ∈ endpos w u) : u.length ≤ i := by
  obtain ⟨hi_le, hsuf⟩ := mem_endpos_iff.mp hi
  have := hsuf.length_le
  rwa [List.length_take_of_le hi_le] at this

theorem mem_endpos_take_self (w : List α) {k : ℕ} (hk : k ≤ w.length) :
    k ∈ endpos w (w.take k) :=
  mem_endpos_iff.mpr ⟨hk, List.suffix_rfl⟩

theorem endpos_nonempty_iff_isInfix {w u : List α} : (endpos w u).Nonempty ↔ u <:+: w := by
  constructor
  · rintro ⟨i, hi⟩
    exact ((mem_endpos_iff.mp hi).2.isInfix).trans (List.take_prefix i w).isInfix
  · rintro ⟨x, y, rfl⟩
    refine ⟨(x ++ u).length, mem_endpos_iff.mpr ⟨by simp, ?_⟩⟩
    rw [List.take_left]
    exact List.suffix_append x u

theorem endpos_eq_empty_iff {w u : List α} : endpos w u = ∅ ↔ ¬ u <:+: w := by
  rw [← Finset.not_nonempty_iff_eq_empty, endpos_nonempty_iff_isInfix]

theorem endpos_subset_of_suffix {w u v : List α} (h : u <:+ v) :
    endpos w v ⊆ endpos w u := fun _ hi =>
  let ⟨hi_le, hv⟩ := mem_endpos_iff.mp hi
  mem_endpos_iff.mpr ⟨hi_le, h.trans hv⟩

/-- Two words sharing an end position are comparable in the suffix order. -/
theorem suffix_of_mem_endpos_of_length_le {w u v : List α} {i : ℕ}
    (hu : i ∈ endpos w u) (hv : i ∈ endpos w v) (hlen : u.length ≤ v.length) :
    u <:+ v :=
  List.suffix_of_suffix_length_le (mem_endpos_iff.mp hu).2 (mem_endpos_iff.mp hv).2 hlen

/-- Two equal-length words sharing an end position are equal. -/
theorem eq_of_mem_endpos_of_length_eq {w u v : List α} {i : ℕ}
    (hu : i ∈ endpos w u) (hv : i ∈ endpos w v) (hlen : u.length = v.length) :
    u = v :=
  (suffix_of_mem_endpos_of_length_le hu hv hlen.le).eq_of_length hlen

/-- Any two `endpos` sets of `w` are either disjoint or nested. -/
theorem endpos_laminar_words (w u v : List α) :
    Disjoint (endpos w u) (endpos w v) ∨ endpos w u ⊆ endpos w v ∨ endpos w v ⊆ endpos w u := by
  by_cases hdisj : Disjoint (endpos w u) (endpos w v)
  · exact Or.inl hdisj
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨i, hiu, hiv⟩ := hdisj
    rcases le_total u.length v.length with hle | hle
    · exact Or.inr (Or.inr
        (endpos_subset_of_suffix (suffix_of_mem_endpos_of_length_le hiu hiv hle)))
    · exact Or.inr (Or.inl
        (endpos_subset_of_suffix (suffix_of_mem_endpos_of_length_le hiv hiu hle)))

/-- A concatenation `u ++ z` is a suffix of `w` iff `z` is a suffix of `w` and `|w| - |z|` lies in
`endpos w u`. -/
theorem append_isSuffix_iff_mem_endpos {w u z : List α} :
    u ++ z <:+ w ↔ z <:+ w ∧ w.length - z.length ∈ endpos w u := by
  constructor
  · rintro ⟨x, hx⟩
    have hlen : (x ++ u).length = w.length - z.length := by
      have := congrArg List.length hx
      simp only [List.length_append] at this ⊢
      omega
    refine ⟨⟨x ++ u, by simpa only [List.append_assoc] using hx⟩,
      mem_endpos_iff.mpr ⟨Nat.sub_le _ _, ?_⟩⟩
    have htake : w.take (w.length - z.length) = x ++ u := by
      rw [← hlen, ← hx, ← List.append_assoc, List.take_left]
    rw [htake]
    exact List.suffix_append x u
  · rintro ⟨hz, hu⟩
    obtain ⟨x, hx⟩ := (mem_endpos_iff.mp hu).2
    refine ⟨x, ?_⟩
    rw [← List.append_assoc, hx]
    conv_lhs => rhs; rw [List.suffix_iff_eq_drop.mp hz]
    exact List.take_append_drop _ _

/-- Exact Myhill–Nerode characterization: two words (factors or non-factors) have equal `endpos`
sets iff they are right-congruent with respect to `suffixLang w`. -/
theorem endpos_eq_iff_suffix_rightCongruence (w u v : List α) :
    endpos w u = endpos w v ↔ ∀ z : List α, u ++ z <:+ w ↔ v ++ z <:+ w := by
  constructor
  · intro heq z
    rw [append_isSuffix_iff_mem_endpos, append_isSuffix_iff_mem_endpos, heq]
  · intro hcong
    ext i
    by_cases hi : i ≤ w.length
    · have hz : w.drop i <:+ w := List.drop_suffix i w
      have hsub : w.length - (w.drop i).length = i := by rw [List.length_drop]; omega
      have h := hcong (w.drop i)
      rw [append_isSuffix_iff_mem_endpos, append_isSuffix_iff_mem_endpos, hsub] at h
      simpa only [hz, true_and] using h
    · simp only [mem_endpos_iff, hi, false_and]

/-! ## Computable transition function on end-position sets -/

/-- Single-character transition on end-position sets: shift every position `i ∈ E` where `w[i] = a`
to `i + 1`. -/
@[expose] def stepEndpos (w : List α) (E : Finset ℕ) (a : α) : Finset ℕ :=
  (E.filter fun i => ∃ h : i < w.length, w[i]'h = a).image (· + 1)

theorem mem_stepEndpos_iff {w : List α} {E : Finset ℕ} {a : α} {j : ℕ} :
    j ∈ stepEndpos w E a ↔ ∃ i ∈ E, ∃ h : i < w.length, w[i]'h = a ∧ i + 1 = j := by
  simp only [stepEndpos, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨i, ⟨hiE, hlt, ha⟩, hij⟩ => ⟨i, hiE, hlt, ha, hij⟩,
    fun ⟨i, hiE, hlt, ha, hij⟩ => ⟨i, ⟨hiE, hlt, ha⟩, hij⟩⟩

omit [DecidableEq α] in
private theorem append_singleton_isSuffix_iff {u t : List α} {a c : α} :
    u ++ [a] <:+ t ++ [c] ↔ u <:+ t ∧ a = c := by
  constructor
  · rintro ⟨s, hs⟩
    rw [← List.append_assoc] at hs
    have hlen : (s ++ u).length = t.length := by
      have := congrArg List.length hs
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    obtain ⟨hsu, hac⟩ := List.append_inj hs hlen
    exact ⟨⟨s, hsu⟩, List.singleton_inj.mp hac⟩
  · rintro ⟨⟨s, rfl⟩, rfl⟩
    exact ⟨s, (List.append_assoc s u [a]).symm⟩

/-- `stepEndpos` tracks right-extension by one character exactly on `endpos`. -/
theorem stepEndpos_endpos (w u : List α) (a : α) :
    stepEndpos w (endpos w u) a = endpos w (u ++ [a]) := by
  ext j
  rw [mem_stepEndpos_iff, mem_endpos_iff]
  constructor
  · rintro ⟨i, hiE, hlt, ha, rfl⟩
    obtain ⟨_, husuf⟩ := mem_endpos_iff.mp hiE
    refine ⟨hlt, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, ha]
    exact append_singleton_isSuffix_iff.mpr ⟨husuf, rfl⟩
  · rintro ⟨hj_le, hsuf⟩
    have hj_pos : 0 < j := by
      have hlen := hsuf.length_le
      rw [List.length_take_of_le hj_le, List.length_append, List.length_singleton] at hlen
      omega
    have hlt : j - 1 < w.length := by omega
    have htake : w.take j = w.take (j - 1) ++ [w[j - 1]'hlt] := by
      conv_lhs => rw [← Nat.sub_add_cancel hj_pos]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    rw [htake, append_singleton_isSuffix_iff] at hsuf
    exact ⟨j - 1, mem_endpos_iff.mpr ⟨by omega, hsuf.1⟩, hlt, hsuf.2.symm,
      Nat.sub_add_cancel hj_pos⟩

/-! ## Active states, `suffixDFA`, and `factorDFA` -/

/-- The finite set of all nonempty `endpos` equivalence classes of `w`. -/
@[expose] def endposClasses (w : List α) : Finset (Finset ℕ) :=
  w.factors.image (endpos w)

theorem mem_endposClasses_iff {w : List α} {E : Finset ℕ} :
    E ∈ endposClasses w ↔ ∃ u, u <:+: w ∧ endpos w u = E := by
  simp only [endposClasses, Finset.mem_image, List.mem_factors]

theorem endpos_mem_endposClasses (w : List α) {u : List α} (hu : u <:+: w) :
    endpos w u ∈ endposClasses w :=
  mem_endposClasses_iff.mpr ⟨u, hu, rfl⟩

theorem nonempty_of_mem_endposClasses {w : List α} {E : Finset ℕ} (hE : E ∈ endposClasses w) :
    E.Nonempty := by
  obtain ⟨u, hu, rfl⟩ := mem_endposClasses_iff.mp hE
  exact endpos_nonempty_iff_isInfix.mpr hu

/-- Any two `endpos` classes in `endposClasses w` are either disjoint or nested (laminar family). -/
theorem endpos_laminar {w : List α} {E₁ E₂ : Finset ℕ}
    (h₁ : E₁ ∈ endposClasses w) (h₂ : E₂ ∈ endposClasses w) :
    Disjoint E₁ E₂ ∨ E₁ ⊆ E₂ ∨ E₂ ⊆ E₁ := by
  obtain ⟨u, _, rfl⟩ := mem_endposClasses_iff.mp h₁
  obtain ⟨v, _, rfl⟩ := mem_endposClasses_iff.mp h₂
  exact endpos_laminar_words w u v

/-- An active (trim) state of the suffix automaton / DAWG of `w`: a nonempty `endpos` class. -/
abbrev EndposState (w : List α) : Type :=
  {E : Finset ℕ // E ∈ endposClasses w}

/-- The initial (root) active state `endpos w [] = {0, …, |w|}`. -/
@[expose] def rootState (w : List α) : EndposState w :=
  ⟨endpos w [], endpos_mem_endposClasses w List.nil_infix⟩

theorem stepEndpos_mem_endposClasses {w : List α} {E : Finset ℕ} {a : α}
    (hE : E ∈ endposClasses w) (hne : (stepEndpos w E a).Nonempty) :
    stepEndpos w E a ∈ endposClasses w := by
  obtain ⟨u, _, rfl⟩ := mem_endposClasses_iff.mp hE
  rw [stepEndpos_endpos] at hne ⊢
  exact endpos_mem_endposClasses w (endpos_nonempty_iff_isInfix.mp hne)

/-- Partial deterministic transition on active DAWG states: returns `none` when no factor in `q`
can be extended by `a` within `w`. -/
@[expose] def stepState (w : List α) (q : EndposState w) (a : α) : Option (EndposState w) :=
  if h : (stepEndpos w q.val a).Nonempty then
    some ⟨stepEndpos w q.val a, stepEndpos_mem_endposClasses q.property h⟩
  else
    none

/-- The complete deterministic suffix automaton of `w` on `Option (EndposState w)` (`none` is the
dead/sink state for non-factors; `[CrochemoreHancart1997]`, §7). -/
@[expose] def suffixDFA (w : List α) : DFA α (Option (EndposState w)) where
  step q a := q.bind fun s => stepState w s a
  start := some (rootState w)
  accept := {q | ∃ s : EndposState w, q = some s ∧ w.length ∈ s.val}

/-- The factor (subword) automaton obtained from `suffixDFA w` by making every active state
accepting (`[CrochemoreHancart1997]`, §7; `[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`). -/
@[expose] def factorDFA (w : List α) : DFA α (Option (EndposState w)) where
  step := (suffixDFA w).step
  start := (suffixDFA w).start
  accept := {q | q.isSome}

/-- Evaluation invariant of `suffixDFA w`: a word `u` reaches `some ⟨endpos w u, _⟩` iff `u` is a
factor of `w`, and reaches the sink `none` otherwise. -/
theorem eval_suffixDFA (w u : List α) :
    (suffixDFA w).eval u =
      if h : u <:+: w then some ⟨endpos w u, endpos_mem_endposClasses w h⟩ else none := by
  induction u using List.reverseRecOn with
  | nil =>
    simp [DFA.eval, suffixDFA, rootState]
  | append_singleton t a ih =>
    rw [DFA.eval_append_singleton, ih]
    by_cases ht : t <:+: w
    · simp only [ht, ↓reduceDIte]
      change stepState w ⟨endpos w t, endpos_mem_endposClasses w ht⟩ a = _
      unfold stepState
      simp only [stepEndpos_endpos]
      by_cases hta : t ++ [a] <:+: w
      · have hne : (endpos w (t ++ [a])).Nonempty := endpos_nonempty_iff_isInfix.mpr hta
        simp only [hne, hta, ↓reduceDIte]
      · have hne : ¬ (endpos w (t ++ [a])).Nonempty := by
          rwa [endpos_nonempty_iff_isInfix]
        simp only [hne, hta, ↓reduceDIte]
    · have hta : ¬ (t ++ [a] <:+: w) := fun h => ht ((List.prefix_append t [a]).isInfix.trans h)
      simp only [ht, hta, ↓reduceDIte]
      rfl

theorem eval_factorDFA (w u : List α) :
    (factorDFA w).eval u = (suffixDFA w).eval u :=
  rfl

/-- Exact suffix recognition: `suffixDFA w` accepts `u` iff `u` is a suffix of `w`. -/
theorem mem_accepts_suffixDFA_iff (w u : List α) :
    u ∈ (suffixDFA w).accepts ↔ u <:+ w := by
  rw [DFA.mem_accepts, eval_suffixDFA]
  by_cases hu : u <:+: w
  · simp only [hu, ↓reduceDIte, suffixDFA, Set.mem_ofPred_eq, Option.some.injEq,
      exists_eq_left', length_mem_endpos_iff]
  · simp only [hu, ↓reduceDIte, suffixDFA, Set.mem_ofPred_eq, reduceCtorEq, false_and,
      exists_false, false_iff]
    exact fun hsuf => hu hsuf.isInfix

/-- Language of `suffixDFA w`: `(suffixDFA w).accepts = suffixLang w`. -/
theorem accepts_suffixDFA (w : List α) : (suffixDFA w).accepts = suffixLang w := by
  ext u
  exact mem_accepts_suffixDFA_iff w u

/-- Exact factor (substring) recognition: `factorDFA w` accepts `u` iff `u` is a contiguous
factor of `w`. -/
theorem mem_accepts_factorDFA_iff (w u : List α) :
    u ∈ (factorDFA w).accepts ↔ u <:+: w := by
  rw [DFA.mem_accepts, eval_factorDFA, eval_suffixDFA]
  by_cases hu : u <:+: w <;> simp [factorDFA, hu]

/-- Language of `factorDFA w`: `(factorDFA w).accepts = factorLang w`. -/
theorem accepts_factorDFA (w : List α) : (factorDFA w).accepts = factorLang w := by
  ext u
  exact mem_accepts_factorDFA_iff w u

/-- Zero unit-cost edit-distance pattern matching agrees with factor automaton acceptance. -/
theorem patternDist_eq_zero_iff_mem_accepts_factorDFA (u w : List α) :
    EditDistance.patternDist u w = 0 ↔ u ∈ (factorDFA w).accepts := by
  rw [EditDistance.patternDist_eq_zero_iff, mem_accepts_factorDFA_iff]

/-! ## Myhill–Nerode minimality and canonical uniqueness of `suffixDFA` -/

private theorem evalFrom_suffixDFA_none (w z : List α) :
    (suffixDFA w).evalFrom none z = none := by
  induction z with
  | nil => rfl
  | cons a z ih => exact ih

/-- `suffixDFA w` is unconditionally reduced: distinct states in `Option (EndposState w)` have
distinct residual suffix languages. -/
theorem isReduced_suffixDFA (w : List α) : (suffixDFA w).IsReduced := by
  have hnone_notMem (z : List α) : z ∉ (suffixDFA w).acceptsFrom none := by
    rw [DFA.mem_acceptsFrom, evalFrom_suffixDFA_none]
    simp [suffixDFA]
  have hsome_exists (s : EndposState w) : ∃ z, z ∈ (suffixDFA w).acceptsFrom (some s) := by
    obtain ⟨u, hu, hEu⟩ := mem_endposClasses_iff.mp s.property
    obtain ⟨i, hi⟩ := nonempty_of_mem_endposClasses s.property
    have hi_le : i ≤ w.length := (mem_endpos_iff.mp (hEu ▸ hi)).1
    refine ⟨w.drop i, ?_⟩
    have heval : (suffixDFA w).eval u = some s := by
      rw [eval_suffixDFA]
      simp only [hu, ↓reduceDIte]
      exact congrArg some (Subtype.ext hEu)
    rw [DFA.mem_acceptsFrom, ← heval, DFA.eval, ← DFA.evalFrom_of_append]
    exact (mem_accepts_suffixDFA_iff w _).mpr
      (append_isSuffix_iff_mem_endpos.mpr ⟨List.drop_suffix i w, by
        rw [List.length_drop, show w.length - (w.length - i) = i by omega, hEu]
        exact hi⟩)
  intro q₁ q₂ hEq
  cases q₁ with
  | none =>
    cases q₂ with
    | none => rfl
    | some s₂ =>
      obtain ⟨z, hz⟩ := hsome_exists s₂
      exact absurd (hEq ▸ hz) (hnone_notMem z)
  | some s₁ =>
    cases q₂ with
    | none =>
      obtain ⟨z, hz⟩ := hsome_exists s₁
      exact absurd (hEq ▸ hz) (hnone_notMem z)
    | some s₂ =>
      obtain ⟨u₁, hu₁, hE₁⟩ := mem_endposClasses_iff.mp s₁.property
      obtain ⟨u₂, hu₂, hE₂⟩ := mem_endposClasses_iff.mp s₂.property
      have hev₁ : (suffixDFA w).eval u₁ = some s₁ := by
        rw [eval_suffixDFA]; simp only [hu₁, ↓reduceDIte]; exact congrArg some (Subtype.ext hE₁)
      have hev₂ : (suffixDFA w).eval u₂ = some s₂ := by
        rw [eval_suffixDFA]; simp only [hu₂, ↓reduceDIte]; exact congrArg some (Subtype.ext hE₂)
      apply congrArg some (Subtype.ext ?_)
      rw [← hE₁, ← hE₂, endpos_eq_iff_suffix_rightCongruence]
      intro z
      have hz : z ∈ (suffixDFA w).acceptsFrom (some s₁) ↔
          z ∈ (suffixDFA w).acceptsFrom (some s₂) := by rw [hEq]
      have hacc (u : List α) :
          z ∈ (suffixDFA w).acceptsFrom ((suffixDFA w).eval u) ↔
            u ++ z ∈ (suffixDFA w).accepts := by
        rw [DFA.mem_acceptsFrom, DFA.eval, ← DFA.evalFrom_of_append]
        rfl
      rw [← hev₁, ← hev₂, hacc u₁, hacc u₂, mem_accepts_suffixDFA_iff,
        mem_accepts_suffixDFA_iff] at hz
      exact hz

/-- Over any nonempty alphabet, every state of `suffixDFA w` (including the sink `none`) is
reachable. -/
theorem isReachable_suffixDFA [Nonempty α] (w : List α) : (suffixDFA w).IsReachable := by
  intro q
  cases q with
  | some s =>
    obtain ⟨u, hu, hEu⟩ := mem_endposClasses_iff.mp s.property
    refine ⟨u, ?_⟩
    rw [eval_suffixDFA]
    simp only [hu, ↓reduceDIte]
    exact congrArg some (Subtype.ext hEu)
  | none =>
    obtain ⟨a⟩ := ‹Nonempty α›
    refine ⟨List.replicate (w.length + 1) a, ?_⟩
    have hnot : ¬ List.replicate (w.length + 1) a <:+: w := by
      intro hinf
      have := hinf.length_le
      rw [List.length_replicate] at this
      omega
    rw [eval_suffixDFA]
    simp only [hnot, ↓reduceDIte]

/-- **State-count minimality of `suffixDFA w`** (`[CrochemoreHancart1997]`, §7): over any nonempty
alphabet, every complete finite DFA recognizing `suffixLang w` has at least
`Fintype.card (EndposState w) + 1` states. -/
theorem card_le_of_accepts_suffixLang [Nonempty α] {Q : Type*} [Fintype Q] (w : List α)
    (D : DFA α Q) (hAcc : D.accepts = suffixLang w) :
    Fintype.card (EndposState w) + 1 ≤ Fintype.card Q := by
  simpa only [Fintype.card_option] using
    DFA.card_le_of_isReachable_isReduced (suffixDFA w) D
      (isReachable_suffixDFA w) (isReduced_suffixDFA w)
      ((accepts_suffixDFA w).trans hAcc.symm)

/-- **Canonical uniqueness of `suffixDFA w`**: over any nonempty alphabet, every reachable reduced
complete DFA recognizing `suffixLang w` admits a unique DFA isomorphism to `suffixDFA w`. -/
theorem existsUnique_iso_suffixDFA [Nonempty α] {Q : Type*} (w : List α) (D : DFA α Q)
    (hR : D.IsReachable) (hRed : D.IsReduced) (hAcc : D.accepts = suffixLang w) :
    ∃! _e : DFA.Iso D (suffixDFA w), True :=
  DFA.existsUnique_iso_of_accepts_eq D (suffixDFA w) hR hRed
    (isReachable_suffixDFA w) (isReduced_suffixDFA w)
    (hAcc.trans (accepts_suffixDFA w).symm)

/-! ## Active transitions and longest class representatives -/

/-- The finite set of active (non-sink) transitions `(p, a, q)` of the DAWG of `w`. -/
@[expose] def dawgTransitions (w : List α) : Finset (EndposState w × α × EndposState w) :=
  ((Finset.univ : Finset (EndposState w)) ×ˢ
    (w.toFinset ×ˢ (Finset.univ : Finset (EndposState w)))).filter fun ⟨p, a, q⟩ =>
      stepState w p a = some q

theorem mem_dawgTransitions_iff {w : List α} {p q : EndposState w} {a : α} :
    (p, a, q) ∈ dawgTransitions w ↔ stepState w p a = some q := by
  simp only [dawgTransitions, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    List.mem_toFinset, true_and, and_true]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  unfold stepState at h
  split_ifs at h with hne
  obtain ⟨j, hj⟩ := hne
  obtain ⟨i, _, hlt, ha, _⟩ := mem_stepEndpos_iff.mp hj
  exact ha ▸ List.getElem_mem hlt

/-- Words belonging to a given `endpos` equivalence class `q`. -/
private def classWordList (w : List α) (q : EndposState w) : List (List α) :=
  w.factorList.filter fun u => endpos w u = q.val

private theorem mem_classWordList_iff {w : List α} {q : EndposState w} {u : List α} :
    u ∈ classWordList w q ↔ endpos w u = q.val := by
  simp only [classWordList, List.mem_filter, List.mem_factorList, decide_eq_true_eq,
    and_iff_right_iff_imp]
  intro h
  exact endpos_nonempty_iff_isInfix.mp (h ▸ nonempty_of_mem_endposClasses q.property)

private theorem classWordList_ne_nil (w : List α) (q : EndposState w) :
    classWordList w q ≠ [] := by
  obtain ⟨u, _, hEu⟩ := mem_endposClasses_iff.mp q.property
  exact List.ne_nil_of_mem (mem_classWordList_iff.mpr hEu)

private def longestOfList (u₀ : List α) (rest : List (List α)) : List α :=
  rest.foldl (fun best u => if best.length < u.length then u else best) u₀

omit [DecidableEq α] in
private theorem longestOfList_spec (u₀ : List α) (rest : List (List α)) :
    longestOfList u₀ rest ∈ u₀ :: rest ∧
      ∀ u ∈ u₀ :: rest, u.length ≤ (longestOfList u₀ rest).length := by
  induction rest generalizing u₀ with
  | nil =>
    exact ⟨List.mem_cons_self, fun u hu => by rw [List.mem_singleton.mp hu]; rfl⟩
  | cons a rest ih =>
    unfold longestOfList
    rw [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hmem, hmax⟩ := ih a
      refine ⟨List.mem_cons_of_mem u₀ hmem, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hlt.le.trans (hmax a List.mem_cons_self)
      · exact hmax u hu'
    · obtain ⟨hmem, hmax⟩ := ih u₀
      refine ⟨?_, fun u hu => ?_⟩
      · rcases List.mem_cons.mp hmem with h | hmem'
        · change longestOfList u₀ rest ∈ _
          rw [h]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem u₀ (List.mem_cons_of_mem a hmem')
      · rcases List.mem_cons.mp hu with hu0 | hu'
        · rw [hu0]
          exact hmax u₀ List.mem_cons_self
        · rcases List.mem_cons.mp hu' with hua | hu''
          · rw [hua]
            exact (Nat.le_of_not_lt hlt).trans (hmax u₀ List.mem_cons_self)
          · exact hmax u (List.mem_cons_of_mem u₀ hu'')

/-- The unique longest factor of `w` in the `endpos` equivalence class `q` (computable). -/
def longestWord (w : List α) (q : EndposState w) : List α :=
  match classWordList w q with
  | [] => []
  | u₀ :: rest => longestOfList u₀ rest

/-- `longestWord w q` lies in class `q` and has maximum length among words with
`endpos w u = q.val`. -/
theorem longestWord_spec (w : List α) (q : EndposState w) :
    endpos w (longestWord w q) = q.val ∧
      ∀ u : List α, endpos w u = q.val → u.length ≤ (longestWord w q).length := by
  unfold longestWord
  generalize h : classWordList w q = L
  cases L with
  | nil => exact absurd h (classWordList_ne_nil w q)
  | cons u₀ rest =>
    obtain ⟨hmem, hmax⟩ := longestOfList_spec u₀ rest
    exact ⟨mem_classWordList_iff.mp (h.symm ▸ hmem),
      fun u hu => hmax u (h ▸ mem_classWordList_iff.mpr hu)⟩

theorem endpos_longestWord (w : List α) (q : EndposState w) :
    endpos w (longestWord w q) = q.val :=
  (longestWord_spec w q).1

theorem longestWord_isInfix (w : List α) (q : EndposState w) :
    longestWord w q <:+: w :=
  endpos_nonempty_iff_isInfix.mp (endpos_longestWord w q ▸ nonempty_of_mem_endposClasses q.property)

theorem length_le_longestWord {w : List α} {q : EndposState w} {u : List α}
    (hu : endpos w u = q.val) : u.length ≤ (longestWord w q).length :=
  (longestWord_spec w q).2 u hu

/-- Every word in class `q` is a suffix of `longestWord w q`. -/
theorem suffix_longestWord {w : List α} {q : EndposState w} {u : List α}
    (hu : endpos w u = q.val) : u <:+ longestWord w q := by
  obtain ⟨i, hi⟩ := nonempty_of_mem_endposClasses q.property
  exact suffix_of_mem_endpos_of_length_le (hu.symm ▸ hi)
    ((endpos_longestWord w q).symm ▸ hi) (length_le_longestWord hu)

/-- Uniqueness of the longest word in an `endpos` class. -/
theorem eq_longestWord_of_length_eq {w : List α} {q : EndposState w} {u : List α}
    (hu : endpos w u = q.val) (hlen : u.length = (longestWord w q).length) :
    u = longestWord w q :=
  (suffix_longestWord hu).eq_of_length hlen

@[simp]
theorem longestWord_rootState (w : List α) : longestWord w (rootState w) = [] := by
  have h0 : 0 ∈ endpos w (longestWord w (rootState w)) := by
    rw [endpos_longestWord]
    exact zero_mem_endpos_iff.mpr rfl
  exact zero_mem_endpos_iff.mp h0

theorem longestWord_ne_nil_of_ne_root {w : List α} {q : EndposState w} (hq : q ≠ rootState w) :
    longestWord w q ≠ [] := by
  intro hnil
  apply hq
  apply Subtype.ext
  rw [← endpos_longestWord w q, hnil]
  rfl

/-- Prefix closure of longest representatives: if `u ++ v = longestWord w q`, then `u` is the
longest word in its own `endpos` class. -/
theorem eq_longestWord_of_append_eq {w : List α} {q : EndposState w} {u v : List α}
    (huv : u ++ v = longestWord w q) :
    u = longestWord w ⟨endpos w u, endpos_mem_endposClasses w
      ((List.prefix_append u v).isInfix.trans (huv ▸ longestWord_isInfix w q))⟩ := by
  set pu : EndposState w :=
    ⟨endpos w u, endpos_mem_endposClasses w
      ((List.prefix_append u v).isInfix.trans (huv ▸ longestWord_isInfix w q))⟩
  have hlen_le : u.length ≤ (longestWord w pu).length := length_le_longestWord rfl
  have hsame : endpos w (longestWord w pu ++ v) = q.val := by
    have h1 : endpos w (longestWord w pu ++ v) = endpos w (u ++ v) := by
      rw [endpos_eq_iff_suffix_rightCongruence]
      intro z
      rw [List.append_assoc, List.append_assoc]
      exact (endpos_eq_iff_suffix_rightCongruence w (longestWord w pu) u).mp
        (endpos_longestWord w pu) (v ++ z)
    rw [h1, huv, endpos_longestWord]
  have hle_q := length_le_longestWord hsame
  rw [← huv, List.length_append, List.length_append] at hle_q
  exact eq_longestWord_of_length_eq rfl (by omega)

end Cslib.Algorithms.Lean.SuffixAutomaton
