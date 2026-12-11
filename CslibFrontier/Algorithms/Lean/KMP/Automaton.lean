/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.AhoCorasick.KMP
public import CslibFrontier.Algorithms.Lean.EditDistance.PatternMatching
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid

/-!
# The Minimal String-Matching Automaton

This module constructs the deterministic string-matching automaton `stringMatchingDFA p` for a
pattern `p : List α` over any alphabet with decidable equality (`[CrochemoreHancart1997]`, §6;
`[CLRS2009]`, Section 32.3), built directly on Mathlib's `DFA` and Frontier's KMP failure function
(`CslibFrontier.Algorithms.Lean.KMP.Basic`).

States are matched prefix lengths `Fin (p.length + 1)`. Transitions reuse `KMP.nextLen` and
`KMP.borderLen` (with full-match state `p.length` falling back through `borderLen p p.length`),
maintaining the exact suffix-function invariant
`((stringMatchingDFA p).eval w).val = maxPrefixSuffixUpTo p w p.length`.

## Main definitions

* `Cslib.Algorithms.Lean.KMP.suffixMatchLang`: the pattern-ending language `{w | p <:+ w}`
  ($\Sigma^* p$).
* `Cslib.Algorithms.Lean.KMP.stringMatchingStep`: single-character transition function on
  `Fin (p.length + 1)`.
* `Cslib.Algorithms.Lean.KMP.stringMatchingDFA`: the `(|p| + 1)`-state DFA recognizing
  `suffixMatchLang p`.

## Main results

* `Cslib.Algorithms.Lean.KMP.eval_stringMatchingDFA_val`: suffix-function invariant
  `((stringMatchingDFA p).eval w).val = maxPrefixSuffixUpTo p w p.length` (`[CLRS2009]`,
  Theorem 32.4).
* `Cslib.Algorithms.Lean.KMP.accepts_stringMatchingDFA` and
  `mem_accepts_stringMatchingDFA_iff`: `(stringMatchingDFA p).accepts = suffixMatchLang p`.
* `Cslib.Algorithms.Lean.KMP.isReachable_stringMatchingDFA` and
  `isReduced_stringMatchingDFA`: unconditional reachability and reducedness over any alphabet.
* `Cslib.Algorithms.Lean.KMP.card_le_of_accepts_suffixMatchLang` and
  `existsUnique_iso_stringMatchingDFA`: Myhill–Nerode state-count minimality (`|p| + 1` states)
  and canonical uniqueness up to unique DFA isomorphism (`[CrochemoreHancart1997]`, §6).
* `Cslib.Algorithms.Lean.KMP.accepts_take_iff_mem_kmpMatchesList`,
  `take_eval_stringMatchingDFA_eq_longestNodeSuffix`,
  `accepts_take_iff_mem_ahoCorasick_occurrences`, and
  `patternDist_eq_zero_iff_exists_take_accepts`: exact correspondence with KMP match shifts,
  single-keyword Aho–Corasick states/occurrences, and zero edit-distance pattern matching.

## References

* [M. Crochemore and C. Hancart, *Automata for Matching Patterns*][CrochemoreHancart1997], §6.
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  3rd ed., Section 32.3][CLRS2009].
* [D. E. Knuth, J. H. Morris, Jr., and V. R. Pratt, *Fast Pattern Matching in
  Strings*][KnuthMorrisPratt1977].
-/

public section

assert_not_exists Real

namespace Cslib.Algorithms.Lean.KMP

open Cslib.Algorithms.Lean

variable {α : Type*}

/-- The language $\Sigma^* p$ of all words ending with the pattern `p`. -/
@[expose] def suffixMatchLang (p : List α) : Language α :=
  {w | p <:+ w}

@[simp]
theorem mem_suffixMatchLang {p w : List α} : w ∈ suffixMatchLang p ↔ p <:+ w :=
  Iff.rfl

variable [DecidableEq α]

/-- Transition function of the string-matching automaton on states `Fin (p.length + 1)`.
At `q < p.length`, delegates directly to `nextLen p q c`; at the full-match state `p.length`
(when `p ≠ []`), falls back along `borderLen p p.length` before advancing. -/
@[expose] def stringMatchingStep (p : List α) (q : Fin (p.length + 1)) (c : α) :
    Fin (p.length + 1) :=
  if q.val < p.length then
    ⟨nextLen p q.val c, Nat.lt_succ_of_le (nextLen_le_length p q.val c)⟩
  else if p.length = 0 then
    ⟨0, Nat.zero_lt_succ _⟩
  else
    ⟨nextLen p (borderLen p p.length) c,
      Nat.lt_succ_of_le (nextLen_le_length p (borderLen p p.length) c)⟩

/-- The minimal `(|p| + 1)`-state deterministic string-matching automaton for `p`
(`[CrochemoreHancart1997]`, §6; `[CLRS2009]`, Section 32.3). -/
@[expose] def stringMatchingDFA (p : List α) : DFA α (Fin (p.length + 1)) where
  step := stringMatchingStep p
  start := ⟨0, Nat.zero_lt_succ _⟩
  accept := {⟨p.length, Nat.lt_succ_self _⟩}

/-- **Suffix-function invariant (`[CLRS2009]`, Theorem 32.4)**: after reading `w`,
`stringMatchingDFA p` is in state `maxPrefixSuffixUpTo p w p.length`, the length of the longest
prefix of `p` that is a suffix of `w`. -/
theorem eval_stringMatchingDFA_val (p w : List α) :
    ((stringMatchingDFA p).eval w).val = maxPrefixSuffixUpTo p w p.length := by
  induction w using List.reverseRecOn with
  | nil =>
    change 0 = maxPrefixSuffixUpTo p [] p.length
    rw [eq_maxPrefixSuffixUpTo_iff]
    refine ⟨Nat.zero_le _, Nat.zero_le _, List.nil_suffix, fun k hlt _ hkp hsuf => ?_⟩
    have := hsuf.length_le
    rw [List.length_take_of_le hkp, List.length_nil] at this
    omega
  | append_singleton t c ih =>
    rw [DFA.eval_append_singleton]
    change (stringMatchingStep p ((stringMatchingDFA p).eval t) c).val = _
    unfold stringMatchingStep
    by_cases hp0 : p.length = 0
    · simp only [hp0, Nat.not_lt_zero, ↓reduceIte]
      exact (Nat.eq_zero_of_le_zero (maxPrefixSuffixUpTo_le_bound p (t ++ [c]) 0)).symm
    · have hp : 0 < p.length := Nat.pos_of_ne_zero hp0
      have hstep := maxPrefixSuffixUpTo_append_singleton p t c (B := p.length - 1) (by omega)
      rw [Nat.sub_add_cancel hp] at hstep
      rw [hstep]
      by_cases hlt : ((stringMatchingDFA p).eval t).val < p.length
      · simp only [hlt, ↓reduceIte]
        rw [ih] at hlt ⊢
        rw [maxPrefixSuffixUpTo_pred_of_lt_length hlt]
      · simp only [hlt, hp0, ↓reduceIte]
        rw [ih] at hlt
        have heq : maxPrefixSuffixUpTo p t p.length = p.length :=
          le_antisymm (maxPrefixSuffixUpTo_le_length p t p.length) (not_lt.mp hlt)
        rw [maxPrefixSuffixUpTo_pred_of_eq_length hp heq]

/-- Reading the length-`q` prefix `p.take q` brings `stringMatchingDFA p` to state `q`. -/
theorem eval_stringMatchingDFA_take (p : List α) (q : Fin (p.length + 1)) :
    (stringMatchingDFA p).eval (p.take q.val) = q := by
  apply Fin.ext
  rw [eval_stringMatchingDFA_val]
  have hq : q.val ≤ p.length := Nat.le_of_lt_succ q.isLt
  symm
  exact eq_maxPrefixSuffixUpTo_iff.mpr ⟨hq, hq, List.suffix_rfl, fun k hlt _ hkp hsuf => by
    have := hsuf.length_le
    rw [List.length_take_of_le hkp, List.length_take_of_le hq] at this
    omega⟩

/-- Exact acceptance specification: `stringMatchingDFA p` accepts `w` iff `p` is a suffix of `w`. -/
theorem mem_accepts_stringMatchingDFA_iff (p w : List α) :
    w ∈ (stringMatchingDFA p).accepts ↔ p <:+ w := by
  rw [DFA.mem_accepts, stringMatchingDFA, Set.mem_singleton_iff, Fin.ext_iff]
  change ((stringMatchingDFA p).eval w).val = p.length ↔ p <:+ w
  rw [eval_stringMatchingDFA_val]
  constructor
  · intro h
    simpa only [h, List.take_length] using take_maxPrefixSuffixUpTo_isSuffix p w p.length
  · intro hsuf
    exact le_antisymm (maxPrefixSuffixUpTo_le_length p w p.length)
      (le_maxPrefixSuffixUpTo le_rfl le_rfl (by simpa only [List.take_length] using hsuf))

/-- Language recognition: `(stringMatchingDFA p).accepts = suffixMatchLang p`. -/
theorem accepts_stringMatchingDFA (p : List α) :
    (stringMatchingDFA p).accepts = suffixMatchLang p := by
  ext w
  exact mem_accepts_stringMatchingDFA_iff p w

/-- Every state `q : Fin (p.length + 1)` of `stringMatchingDFA p` is reachable (by `p.take q`). -/
theorem isReachable_stringMatchingDFA (p : List α) :
    (stringMatchingDFA p).IsReachable :=
  fun q => ⟨p.take q.val, eval_stringMatchingDFA_take p q⟩

/-- No two distinct states of `stringMatchingDFA p` share the same residual language,
unconditionally over any alphabet `α` (including unary or empty alphabets). -/
theorem isReduced_stringMatchingDFA (p : List α) :
    (stringMatchingDFA p).IsReduced := by
  intro q₁ q₂ hEq
  by_contra hne
  have dist {a b : Fin (p.length + 1)} (hlt : a.val < b.val)
      (h : (stringMatchingDFA p).acceptsFrom a = (stringMatchingDFA p).acceptsFrom b) : False := by
    have eval_concat (q : Fin (p.length + 1)) (z : List α) :
        (stringMatchingDFA p).evalFrom q z = (stringMatchingDFA p).eval (p.take q.val ++ z) := by
      rw [DFA.eval, DFA.evalFrom_of_append, ← DFA.eval, eval_stringMatchingDFA_take]
    have hb_mem : p.drop b.val ∈ (stringMatchingDFA p).acceptsFrom b := by
      rw [DFA.mem_acceptsFrom, eval_concat, List.take_append_drop, ← DFA.mem_accepts]
      exact (mem_accepts_stringMatchingDFA_iff p p).mpr List.suffix_rfl
    have ha_mem : p.drop b.val ∈ (stringMatchingDFA p).acceptsFrom a := h ▸ hb_mem
    rw [DFA.mem_acceptsFrom, eval_concat, ← DFA.mem_accepts] at ha_mem
    have hsuf := (mem_accepts_stringMatchingDFA_iff p _).mp ha_mem
    have hlen := hsuf.length_le
    simp only [List.length_append, List.length_take, List.length_drop] at hlen
    omega
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact dist hlt hEq
  · exact dist hgt hEq.symm

omit [DecidableEq α] in
/-- **State-count minimality (`[CrochemoreHancart1997]`, §6)**: any finite DFA recognizing
`suffixMatchLang p` ($\Sigma^* p$) has at least `p.length + 1` states. -/
theorem card_le_of_accepts_suffixMatchLang {Q : Type*} [Fintype Q] (p : List α) (D : DFA α Q)
    (hAcc : D.accepts = suffixMatchLang p) :
    p.length + 1 ≤ Fintype.card Q := by
  classical
  simpa only [Fintype.card_fin] using
    DFA.card_le_of_isReachable_isReduced (stringMatchingDFA p) D
      (isReachable_stringMatchingDFA p) (isReduced_stringMatchingDFA p)
      ((accepts_stringMatchingDFA p).trans hAcc.symm)

/-- **Canonical uniqueness (`[CrochemoreHancart1997]`, §6)**: every reachable reduced DFA
recognizing `suffixMatchLang p` admits a unique DFA isomorphism to `stringMatchingDFA p`. -/
theorem existsUnique_iso_stringMatchingDFA {Q : Type*} (p : List α) (D : DFA α Q)
    (hR : D.IsReachable) (hRed : D.IsReduced) (hAcc : D.accepts = suffixMatchLang p) :
    ∃! _e : DFA.Iso D (stringMatchingDFA p), True :=
  DFA.existsUnique_iso_of_accepts_eq D (stringMatchingDFA p) hR hRed
    (isReachable_stringMatchingDFA p) (isReduced_stringMatchingDFA p)
    (hAcc.trans (accepts_stringMatchingDFA p).symm)

/-! ## Connections with KMP, Aho–Corasick, and edit-distance pattern matching -/

/-- Prefix acceptance of `stringMatchingDFA p` on a text `t` agrees exactly with `kmpMatchesList`:
for `i ≤ t.length`, `t.take i` is accepted iff `p.length ≤ i` and `i - p.length` is a KMP shift. -/
theorem accepts_take_iff_mem_kmpMatchesList (p t : List α) {i : ℕ} (hi : i ≤ t.length) :
    t.take i ∈ (stringMatchingDFA p).accepts ↔
      p.length ≤ i ∧ i - p.length ∈ kmpMatchesList p t := by
  rw [mem_accepts_stringMatchingDFA_iff, mem_kmpMatchesList_iff]
  constructor
  · intro hsuf
    have hlen : p.length ≤ i := by
      have := hsuf.length_le
      rw [List.length_take_of_le hi] at this
      exact this
    have hdrop : p = (t.drop (i - p.length)).take p.length := by
      have h := List.suffix_iff_eq_drop.mp hsuf
      rw [List.length_take_of_le hi, List.drop_take, show i - (i - p.length) = p.length by omega]
        at h
      exact h
    exact ⟨hlen, by omega, List.prefix_iff_eq_take.mpr hdrop⟩
  · rintro ⟨hlen, _, hpref⟩
    have hsplit : t.take i = t.take (i - p.length) ++ (t.drop (i - p.length)).take p.length := by
      rw [← List.take_add, Nat.sub_add_cancel hlen]
    rw [hsplit, ← List.prefix_iff_eq_take.mp hpref]
    exact List.suffix_append _ _

/-- The prefix of `p` named by `(stringMatchingDFA p).eval w` is the single-keyword Aho–Corasick
state `AhoCorasick.longestNodeSuffix [p] w`. -/
theorem take_eval_stringMatchingDFA_eq_longestNodeSuffix (p w : List α) :
    p.take ((stringMatchingDFA p).eval w).val = AhoCorasick.longestNodeSuffix [p] w := by
  rw [eval_stringMatchingDFA_val]
  refine AhoCorasick.eq_longestNodeSuffix
    (take_maxPrefixSuffixUpTo_isSuffix p w p.length)
    (AhoCorasick.isNode_take List.mem_cons_self _) fun x hxw hxn => ?_
  have hxp : x <+: p := by
    rcases hxn with rfl | ⟨q, hq, hxq⟩
    · exact List.nil_prefix
    · exact List.mem_singleton.mp hq ▸ hxq
  have hlen : x.length ≤ p.length := hxp.length_le
  have htake : p.take x.length = x := (List.prefix_iff_eq_take.mp hxp).symm
  rw [List.length_take_of_le (maxPrefixSuffixUpTo_le_length p w p.length)]
  exact le_maxPrefixSuffixUpTo hlen hlen (htake.symm ▸ hxw)

/-- For a nonempty pattern `p`, `stringMatchingDFA p` accepts `t.take i` (`i ≤ t.length`) iff
`(i, p)` is reported by Aho–Corasick on `[p]` and `t`. -/
theorem accepts_take_iff_mem_ahoCorasick_occurrences {p t : List α} (hp : p ≠ []) {i : ℕ}
    (hi : i ≤ t.length) :
    t.take i ∈ (stringMatchingDFA p).accepts ↔ (i, p) ∈ AhoCorasick.occurrences [p] t := by
  rw [mem_accepts_stringMatchingDFA_iff, AhoCorasick.mem_occurrences_iff, AhoCorasick.IsOccurrence]
  simp only [hi, hp, ne_eq, not_false_eq_true, List.mem_singleton, true_and]

/-- Zero unit-cost edit-distance pattern matching (`EditDistance.patternDist p t = 0`) is
equivalent to acceptance of some prefix of `t` by `stringMatchingDFA p`. -/
theorem patternDist_eq_zero_iff_exists_take_accepts (p t : List α) :
    EditDistance.patternDist p t = 0 ↔
      ∃ i ≤ t.length, t.take i ∈ (stringMatchingDFA p).accepts := by
  rw [EditDistance.patternDist_eq_zero_iff]
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨(u ++ p).length, by simp, (mem_accepts_stringMatchingDFA_iff p _).mpr ?_⟩
    rw [List.take_left]
    exact List.suffix_append u p
  · rintro ⟨i, _, hacc⟩
    exact ((mem_accepts_stringMatchingDFA_iff p _).mp hacc).isInfix.trans
      (List.take_prefix i t).isInfix

/-! ## Concrete boundary witnesses -/

private example :
    ("abababa".toList.take 3 ∈ (stringMatchingDFA "aba".toList).accepts) ∧
    ("abababa".toList.take 5 ∈ (stringMatchingDFA "aba".toList).accepts) ∧
    ("abababa".toList.take 7 ∈ (stringMatchingDFA "aba".toList).accepts) ∧
    ("abababa".toList.take 4 ∉ (stringMatchingDFA "aba".toList).accepts) := by
  simp only [mem_accepts_stringMatchingDFA_iff]
  decide

private example :
    ([] ∈ (stringMatchingDFA ([] : List Unit)).accepts) ∧
    ([(), ()] ∈ (stringMatchingDFA [(), ()]).accepts) ∧
    ([()] ∉ (stringMatchingDFA [(), ()]).accepts) := by
  simp only [mem_accepts_stringMatchingDFA_iff]
  decide

end Cslib.Algorithms.Lean.KMP
