/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SuffixAutomaton.Basic
public import Mathlib.Data.Finset.Max

/-!
# Suffix-Link Tree, Trim Minimality, and Online State Splitting for Suffix Automata

This module layers the structural suffix-link tree (`§7.2.1`–`§7.2.2`), trim (co-accessible)
minimality without alphabet nonemptiness, and the online single-character state-splitting
recurrence (`§7.2.3`–`§7.2.4`) directly onto
`CslibFrontier.Algorithms.Lean.SuffixAutomaton.Basic`
(`[CrochemoreHancart1997]`, §7.2; `[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`).

Every definition is completely computable (`0 noncomputable`) and universe-polymorphic over an
arbitrary alphabet with `[DecidableEq α]`.

## Main definitions

* `Cslib.Algorithms.Lean.SuffixAutomaton.fullState`: the active state `endpos w w = {w.length}`
  of the full word `w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.maxLen`, `minLen`: maximum and minimum word lengths in
  an `endpos` equivalence class (`§7.2.1`).
* `Cslib.Algorithms.Lean.SuffixAutomaton.suffixLink`: partial suffix function on `EndposState w`,
  returning `none` precisely at `rootState w` (`§7.2.2`).
* `Cslib.Algorithms.Lean.SuffixAutomaton.suffixLinkChain`: chain of states obtained by iterating
  `suffixLink` from `q` to `rootState w` (`§7.2.2`).
* `Cslib.Algorithms.Lean.SuffixAutomaton.splitStates`: active `endpos` classes of `w` that split
  into two distinct classes upon appending a single symbol `a` (`§7.2.3`).

## Main results

* `Cslib.Algorithms.Lean.SuffixAutomaton.endpos_eq_iff_leftQuotient_eq`: exact bridge between
  `endpos` equivalence and Mathlib's `Language.leftQuotient` for `suffixLang w` (`§7.2.1`).
* `Cslib.Algorithms.Lean.SuffixAutomaton.endpos_eq_state_iff`: contiguous suffix-interval
  characterization of each `endpos` equivalence class (`§7.2.1`).
* `Cslib.Algorithms.Lean.SuffixAutomaton.eq_suffixLink_iff`, `maxLen_suffixLink_add_one`,
  `maxLen_suffixLink_lt`, `rootState_mem_suffixLinkChain`, `mem_suffixLinkChain_fullState_iff`:
  unique strict-inclusion cover characterization of suffix links, exact `maxLen + 1 = minLen`
  length drop, root reachability, and accepting-state chain characterization (`§7.2.2`).
* `Cslib.Algorithms.Lean.SuffixAutomaton.coaccessible_suffixDFA_iff`,
  `card_endposState_le_coaccessible`: co-accessible state characterization and universal trim
  lower bound valid over both empty and nonempty alphabets.
* `Cslib.Algorithms.Lean.SuffixAutomaton.card_splitStates_le_one`,
  `card_endposClasses_append_singleton`: at most one state splits on single-character extension,
  yielding the exact recurrence
  `|(endposClasses (w ++ [a]))| = |(endposClasses w)| + 1 + |(splitStates w a)|` (`§7.2.3`).

## References

* [A. Blumer, J. Blumer, D. Haussler, A. Ehrenfeucht, M.-T. Chen, and J. Seiferas, *The smallest
  automaton recognizing the subwords of a text*][BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985].
* [M. Crochemore and C. Hancart, *Automata for Matching Patterns*][CrochemoreHancart1997], §7.2.
-/

public section

assert_not_exists Real

namespace Cslib.Algorithms.Lean.SuffixAutomaton

variable {α : Type*} [DecidableEq α]

/-! ## Left-quotient bridge and contiguous suffix-interval characterization (§7.2.1) -/

/-- **Myhill–Nerode left-quotient characterization** (`[CrochemoreHancart1997]`, §7.2.1): two words
have equal `endpos` sets in `w` iff they have equal Mathlib left quotients for `suffixLang w`. -/
theorem endpos_eq_iff_leftQuotient_eq (w u v : List α) :
    endpos w u = endpos w v ↔
      (suffixLang w).leftQuotient u = (suffixLang w).leftQuotient v := by
  rw [endpos_eq_iff_suffix_rightCongruence]
  exact ⟨fun h => Set.ext h, fun h z => by
    have hz : z ∈ (suffixLang w).leftQuotient u ↔ z ∈ (suffixLang w).leftQuotient v := by rw [h]
    exact hz⟩

@[simp]
theorem endpos_self (w : List α) : endpos w w = {w.length} := by
  ext i
  simp only [mem_endpos_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, hsuf⟩
    have hlen := hsuf.length_le
    rw [List.length_take_of_le hi] at hlen
    omega
  · rintro rfl
    exact ⟨le_rfl, by rw [List.take_length]⟩

/-- The active state of the full word `w`, whose end-position set is `{w.length}`. -/
@[expose] def fullState (w : List α) : EndposState w :=
  ⟨endpos w w, endpos_mem_endposClasses w List.infix_rfl⟩

/-- Maximum length of a factor in the `endpos` equivalence class `q`
(`[CrochemoreHancart1997]`, §7.2.1). -/
@[expose] def maxLen (w : List α) (q : EndposState w) : ℕ :=
  (longestWord w q).length

/-- Minimum length of a factor in the `endpos` equivalence class `q`
(`[CrochemoreHancart1997]`, §7.2.1). -/
@[expose] def minLen (w : List α) (q : EndposState w) : ℕ :=
  ((w.factors.filter fun u => endpos w u = q.val).image List.length).min'
    ⟨(longestWord w q).length, Finset.mem_image.mpr
      ⟨longestWord w q, Finset.mem_filter.mpr
        ⟨List.mem_factors.mpr (longestWord_isInfix w q), endpos_longestWord w q⟩, rfl⟩⟩

private theorem minLen_le_length {w : List α} {q : EndposState w} {u : List α}
    (hu : endpos w u = q.val) : minLen w q ≤ u.length :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
    ⟨List.mem_factors.mpr (endpos_nonempty_iff_isInfix.mp
      (hu.symm ▸ nonempty_of_mem_endposClasses q.property)), hu⟩, rfl⟩)

theorem minLen_le_maxLen (w : List α) (q : EndposState w) : minLen w q ≤ maxLen w q :=
  minLen_le_length (endpos_longestWord w q)

@[simp]
theorem maxLen_rootState (w : List α) : maxLen w (rootState w) = 0 := by
  simp only [maxLen, longestWord_rootState, List.length_nil]

@[simp]
theorem minLen_rootState (w : List α) : minLen w (rootState w) = 0 :=
  Nat.eq_zero_of_le_zero ((minLen_le_maxLen w (rootState w)).trans_eq (maxLen_rootState w))

/-- Canonical shortest factor in class `q`, obtained by slicing `w` at the minimum end position
of `q`. -/
private def shortestWord (w : List α) (q : EndposState w) : List α :=
  let i := q.val.min' (nonempty_of_mem_endposClasses q.property)
  (w.take i).drop (i - minLen w q)

private theorem shortestWord_spec (w : List α) (q : EndposState w) :
    endpos w (shortestWord w q) = q.val ∧ (shortestWord w q).length = minLen w q := by
  have hmem := Finset.min'_mem
    ((w.factors.filter fun u => endpos w u = q.val).image List.length)
    ⟨(longestWord w q).length, Finset.mem_image.mpr
      ⟨longestWord w q, Finset.mem_filter.mpr
        ⟨List.mem_factors.mpr (longestWord_isInfix w q), endpos_longestWord w q⟩, rfl⟩⟩
  obtain ⟨u, hu_mem, hu_len⟩ := Finset.mem_image.mp hmem
  change u.length = minLen w q at hu_len
  have hu : endpos w u = q.val := (Finset.mem_filter.mp hu_mem).2
  set i := q.val.min' (nonempty_of_mem_endposClasses q.property)
  have hi : i ∈ endpos w u := hu.symm ▸ Finset.min'_mem q.val _
  obtain ⟨hle, hsuf⟩ := mem_endpos_iff.mp hi
  rw [List.suffix_iff_eq_drop, List.length_take_of_le hle, hu_len] at hsuf
  change endpos w ((w.take i).drop (i - minLen w q)) = q.val ∧
    ((w.take i).drop (i - minLen w q)).length = minLen w q
  rw [← hsuf]
  exact ⟨hu, hu_len⟩

private theorem shortestWord_ne_nil {w : List α} {q : EndposState w} (hq : q ≠ rootState w) :
    shortestWord w q ≠ [] := by
  intro hnil
  apply hq
  apply Subtype.ext
  rw [← (shortestWord_spec w q).1, hnil]
  rfl

private theorem minLen_pos {w : List α} {q : EndposState w} (hq : q ≠ rootState w) :
    0 < minLen w q := by
  rw [← (shortestWord_spec w q).2]
  exact List.length_pos_iff.mpr (shortestWord_ne_nil hq)

/-- **Contiguous suffix-interval characterization** (`[CrochemoreHancart1997]`, §7.2.1): a word `u`
belongs to the `endpos` equivalence class `q` iff `u` is a suffix of `longestWord w q` of length
at least `minLen w q`. -/
theorem endpos_eq_state_iff {w : List α} {q : EndposState w} {u : List α} :
    endpos w u = q.val ↔ u <:+ longestWord w q ∧ minLen w q ≤ u.length := by
  refine ⟨fun hu => ⟨suffix_longestWord hu, minLen_le_length hu⟩, fun ⟨hsuf, hmin⟩ => ?_⟩
  obtain ⟨hs_end, hs_len⟩ := shortestWord_spec w q
  have hs_suf : shortestWord w q <:+ u :=
    List.suffix_of_suffix_length_le (suffix_longestWord hs_end) hsuf (hs_len.trans_le hmin)
  exact Finset.Subset.antisymm
    (hs_end ▸ endpos_subset_of_suffix hs_suf)
    (endpos_longestWord w q ▸ endpos_subset_of_suffix hsuf)

/-! ## Suffix links and accepting-state chain (§7.2.2) -/

private theorem endposState_subset_rootState {w : List α} (q : EndposState w) :
    q.val ⊆ (rootState w).val := by
  intro i hi
  obtain ⟨u, _, hEu⟩ := mem_endposClasses_iff.mp q.property
  change i ∈ endpos w []
  rw [endpos_nil]
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_endpos_iff.mp (hEu ▸ hi)).1)

/-- Strict containment on `endpos` classes strictly reverses word lengths. -/
private theorem length_lt_of_ssubset {w : List α} {q r : EndposState w} (hqr : q.val ⊂ r.val)
    {u v : List α} (hu : endpos w u = q.val) (hv : endpos w v = r.val) :
    v.length < u.length := by
  by_contra hge
  push Not at hge
  obtain ⟨i, hiq⟩ := nonempty_of_mem_endposClasses q.property
  have hsuf : u <:+ v := List.suffix_of_suffix_length_le
    (mem_endpos_iff.mp (hu.symm ▸ hiq)).2
    (mem_endpos_iff.mp (hv.symm ▸ hqr.subset hiq)).2 hge
  exact hqr.not_subset (hu ▸ hv ▸ endpos_subset_of_suffix hsuf)

/-- The partial suffix function (suffix link) on active DAWG states (`[CrochemoreHancart1997]`,
§7.2.2): returns `none` at `rootState w` and otherwise maps `q` to the class of the longest proper
suffix of its shortest factor. -/
@[expose] def suffixLink (w : List α) (q : EndposState w) : Option (EndposState w) :=
  if q = rootState w then none
  else
    let i := q.val.min' (nonempty_of_mem_endposClasses q.property)
    let short := (w.take i).drop (i - minLen w q)
    some ⟨endpos w short.tail, endpos_mem_endposClasses w <|
      (List.tail_suffix short).isInfix.trans <|
        (List.drop_suffix _ _).isInfix.trans (List.take_prefix i w).isInfix⟩

@[simp]
theorem suffixLink_rootState (w : List α) : suffixLink w (rootState w) = none := by
  simp only [suffixLink, ite_true]

@[simp]
theorem suffixLink_eq_none_iff {w : List α} {q : EndposState w} :
    suffixLink w q = none ↔ q = rootState w := by
  unfold suffixLink
  split_ifs with h <;> simp [h]

private theorem suffixLink_eq_some_iff {w : List α} {q r : EndposState w} :
    suffixLink w q = some r ↔ q ≠ rootState w ∧ endpos w (shortestWord w q).tail = r.val := by
  unfold suffixLink
  split_ifs with h
  · simp [h]
  · simp only [Option.some.injEq, h, ne_eq, not_false_eq_true, true_and]
    exact ⟨fun hr => congrArg Subtype.val hr, fun hv => Subtype.ext hv⟩

/-- Every suffix link strictly enlarges the `endpos` set. -/
theorem suffixLink_ssubset {w : List α} {q r : EndposState w} (hr : suffixLink w q = some r) :
    q.val ⊂ r.val := by
  obtain ⟨hq, hrv⟩ := suffixLink_eq_some_iff.mp hr
  obtain ⟨hs_end, hs_len⟩ := shortestWord_spec w q
  have hsub : q.val ⊆ r.val := hrv ▸ hs_end ▸ endpos_subset_of_suffix (List.tail_suffix _)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
  have hmin := minLen_le_length (hrv.trans heq.symm)
  have hpos := minLen_pos hq
  rw [List.length_tail, hs_len] at hmin
  omega

private theorem suffixLink_subset_of_ssubset {w : List α} {q r s : EndposState w}
    (hr : suffixLink w q = some r) (hqs : q.val ⊂ s.val) : r.val ⊆ s.val := by
  obtain ⟨hq, hrv⟩ := suffixLink_eq_some_iff.mp hr
  obtain ⟨hs_end, _⟩ := shortestWord_spec w q
  have hlt : (longestWord w s).length < (shortestWord w q).length :=
    length_lt_of_ssubset hqs hs_end (endpos_longestWord w s)
  obtain ⟨i, hiq⟩ := nonempty_of_mem_endposClasses q.property
  have hsuf : longestWord w s <:+ shortestWord w q := List.suffix_of_suffix_length_le
    (mem_endpos_iff.mp ((endpos_longestWord w s).symm ▸ hqs.subset hiq)).2
    (mem_endpos_iff.mp (hs_end.symm ▸ hiq)).2 hlt.le
  obtain ⟨b, t, hcons⟩ := List.exists_cons_of_ne_nil (shortestWord_ne_nil hq)
  have htail : longestWord w s <:+ (shortestWord w q).tail := by
    rw [hcons] at hsuf hlt ⊢
    exact (List.suffix_cons_iff.mp hsuf).resolve_left fun heq => lt_irrefl _ (heq ▸ hlt)
  exact hrv ▸ endpos_longestWord w s ▸ endpos_subset_of_suffix htail

/-- **Order-theoretic characterization of suffix links** (`[CrochemoreHancart1997]`, §7.2.2):
`suffixLink w q = some r` iff `r` is the unique inclusion-smallest active state strictly
containing `q`. -/
theorem eq_suffixLink_iff {w : List α} {q r : EndposState w} :
    suffixLink w q = some r ↔
      q.val ⊂ r.val ∧ ∀ s : EndposState w, q.val ⊂ s.val → r.val ⊆ s.val := by
  refine ⟨fun hr => ⟨suffixLink_ssubset hr, fun s hs => suffixLink_subset_of_ssubset hr hs⟩,
    fun ⟨hqr, hmin⟩ => ?_⟩
  have hq : q ≠ rootState w := fun h => hqr.not_subset (h ▸ endposState_subset_rootState r)
  obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.mp (suffixLink_eq_none_iff.not.mpr hq)
  have hrr' : r = r' := Subtype.ext (Finset.Subset.antisymm
    (hmin r' (suffixLink_ssubset hr')) (suffixLink_subset_of_ssubset hr' hqr))
  exact hrr' ▸ hr'

/-- **Exact length drop across suffix links** (`[CrochemoreHancart1997]`, §7.2.2): whenever
`suffixLink w q = some r`, the maximum word length of `r` is `minLen w q - 1`. -/
theorem maxLen_suffixLink_add_one {w : List α} {q r : EndposState w}
    (hr : suffixLink w q = some r) : maxLen w r + 1 = minLen w q := by
  obtain ⟨hq, hrv⟩ := suffixLink_eq_some_iff.mp hr
  obtain ⟨hs_end, hs_len⟩ := shortestWord_spec w q
  have hle : (shortestWord w q).tail.length ≤ maxLen w r := length_le_longestWord hrv
  have hlt : maxLen w r < minLen w q := hs_len ▸
    length_lt_of_ssubset (suffixLink_ssubset hr) hs_end (endpos_longestWord w r)
  have hpos := minLen_pos hq
  rw [List.length_tail, hs_len] at hle
  omega

/-- Every suffix link strictly decreases `maxLen`. -/
theorem maxLen_suffixLink_lt {w : List α} {q r : EndposState w}
    (hr : suffixLink w q = some r) : maxLen w r < maxLen w q := by
  have h1 := maxLen_suffixLink_add_one hr
  have h2 := minLen_le_maxLen w q
  omega

/-- The chain of active states obtained by iterating `suffixLink` from `q` up to `rootState w`
(`[CrochemoreHancart1997]`, §7.2.2). -/
def suffixLinkChain (w : List α) (q : EndposState w) : List (EndposState w) :=
  match _h : suffixLink w q with
  | none => [q]
  | some r => q :: suffixLinkChain w r
termination_by maxLen w q
decreasing_by
  exact maxLen_suffixLink_lt _h

@[simp]
theorem suffixLinkChain_rootState (w : List α) :
    suffixLinkChain w (rootState w) = [rootState w] := by
  rw [suffixLinkChain]
  split <;> simp_all

theorem suffixLinkChain_of_suffixLink_eq_some {w : List α} {q r : EndposState w}
    (hr : suffixLink w q = some r) :
    suffixLinkChain w q = q :: suffixLinkChain w r := by
  conv_lhs => rw [suffixLinkChain]
  split <;> simp_all

/-- The suffix-link chain from `q` consists precisely of the active states containing `q`. -/
theorem mem_suffixLinkChain_iff {w : List α} {q r : EndposState w} :
    r ∈ suffixLinkChain w q ↔ q.val ⊆ r.val := by
  fun_induction suffixLinkChain w q with
  | case1 q hnone =>
    obtain rfl : q = rootState w := suffixLink_eq_none_iff.mp hnone
    simp only [List.mem_singleton]
    exact ⟨fun h => h ▸ Finset.Subset.rfl, fun hsub =>
      Subtype.ext (Finset.Subset.antisymm (endposState_subset_rootState r) hsub)⟩
  | case2 q s hs ih =>
    simp only [List.mem_cons, ih]
    refine ⟨fun h => h.elim (fun h => h ▸ Finset.Subset.rfl)
      ((suffixLink_ssubset hs).subset.trans), fun hsub => ?_⟩
    rcases eq_or_ne q r with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (suffixLink_subset_of_ssubset hs
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hne (Subtype.ext h)⟩))

/-- Every active state reaches `rootState w` along its suffix-link chain. -/
theorem rootState_mem_suffixLinkChain (w : List α) (q : EndposState w) :
    rootState w ∈ suffixLinkChain w q :=
  mem_suffixLinkChain_iff.mpr (endposState_subset_rootState q)

/-- **Accepting-state characterization** (`[CrochemoreHancart1997]`, §7.2.2): an active state `r`
is accepting in `suffixDFA w` iff it lies on the suffix-link chain from `fullState w` to
`rootState w`. -/
theorem mem_suffixLinkChain_fullState_iff {w : List α} {r : EndposState w} :
    r ∈ suffixLinkChain w (fullState w) ↔ some r ∈ (suffixDFA w).accept := by
  rw [mem_suffixLinkChain_iff]
  simp only [fullState, endpos_self, Finset.singleton_subset_iff, suffixDFA, Set.mem_ofPred_eq,
    Option.some.injEq, exists_eq_left']

/-! ## Co-accessibility and trim state minimality (empty and nonempty alphabets) -/

private theorem eval_suffixDFA_longestWord (w : List α) (s : EndposState w) :
    (suffixDFA w).eval (longestWord w s) = some s := by
  rw [eval_suffixDFA]
  simp only [longestWord_isInfix w s, ↓reduceDIte]
  exact congrArg some (Subtype.ext (endpos_longestWord w s))

/-- **Co-accessible state characterization**: a state `q` of `suffixDFA w` admits an accepting
continuation iff `q` is an active (`some`) state. Holds over both empty and nonempty alphabets. -/
theorem coaccessible_suffixDFA_iff (w : List α) (q : Option (EndposState w)) :
    ((suffixDFA w).acceptsFrom q).Nonempty ↔ q.isSome := by
  cases q with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
    rintro ⟨z, hz⟩
    have hnone : ∀ l : List α, (suffixDFA w).evalFrom none l = none := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => exact ih
    change (suffixDFA w).evalFrom none z ∈ (suffixDFA w).accept at hz
    rw [hnone z] at hz
    simp [suffixDFA] at hz
  | some s =>
    simp only [Option.isSome_some, iff_true]
    obtain ⟨i, hi⟩ := nonempty_of_mem_endposClasses s.property
    have hi_le : i ≤ w.length := (mem_endpos_iff.mp ((endpos_longestWord w s).symm ▸ hi)).1
    rw [← eval_suffixDFA_longestWord w s, ← Language.leftQuotient_accepts_apply, accepts_suffixDFA]
    exact ⟨w.drop i, append_isSuffix_iff_mem_endpos.mpr ⟨List.drop_suffix i w, by
      rw [List.length_drop, show w.length - (w.length - i) = i by omega, endpos_longestWord]
      exact hi⟩⟩

/-- **Universal trim state minimality** (`[CrochemoreHancart1997]`, §7.2.1): over any alphabet
(empty or nonempty), every finite DFA recognizing `suffixLang w` has at least
`Fintype.card (EndposState w)` co-accessible states. Complements `card_le_of_accepts_suffixLang`
(which counts the reachable sink state under `[Nonempty α]`). -/
theorem card_endposState_le_coaccessible {Q : Type*} [Fintype Q] (w : List α) (D : DFA α Q)
    (hAcc : D.accepts = suffixLang w)
    [DecidablePred fun q : Q => (D.acceptsFrom q).Nonempty] :
    Fintype.card (EndposState w) ≤ Fintype.card { q : Q // (D.acceptsFrom q).Nonempty } := by
  let f : EndposState w → { q : Q // (D.acceptsFrom q).Nonempty } := fun t =>
    ⟨D.eval (longestWord w t), by
      rw [← Language.leftQuotient_accepts_apply, hAcc, ← accepts_suffixDFA w,
        Language.leftQuotient_accepts_apply, eval_suffixDFA_longestWord w t]
      exact (coaccessible_suffixDFA_iff w (some t)).mpr rfl⟩
  refine Fintype.card_le_of_injective f fun t₁ t₂ h => ?_
  have heval : D.eval (longestWord w t₁) = D.eval (longestWord w t₂) := congrArg Subtype.val h
  have hq : (suffixLang w).leftQuotient (longestWord w t₁) =
      (suffixLang w).leftQuotient (longestWord w t₂) := by
    rw [← hAcc, Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, heval]
  exact Subtype.ext ((endpos_longestWord w t₁).symm.trans
    (((endpos_eq_iff_leftQuotient_eq w _ _).mpr hq).trans (endpos_longestWord w t₂)))

/-! ## Online single-character extension and state-splitting recurrence (§7.2.3–§7.2.4) -/

/-- Extending `w` by a single symbol `a` inserts `w.length + 1` into `endpos w u` iff
`u <:+ w ++ [a]`. -/
theorem endpos_append_singleton_right (w u : List α) (a : α) :
    endpos (w ++ [a]) u =
      if u <:+ w ++ [a] then insert (w.length + 1) (endpos w u) else endpos w u := by
  ext i
  have hlt (hi : i ≤ w.length) : (w ++ [a]).take i = w.take i := List.take_append_of_le_length hi
  have heq : (w ++ [a]).take (w.length + 1) = w ++ [a] := by
    rw [show w.length + 1 = (w ++ [a]).length by simp, List.take_length]
  split_ifs with hsuf <;>
    simp only [mem_endpos_iff, Finset.mem_insert, List.length_append, List.length_singleton]
  · constructor
    · rintro ⟨hle, ht⟩
      rcases eq_or_lt_of_le hle with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨Nat.le_of_lt_succ h, hlt (Nat.le_of_lt_succ h) ▸ ht⟩
    · rintro (rfl | ⟨hle, ht⟩)
      · exact ⟨le_rfl, by rwa [heq]⟩
      · exact ⟨Nat.le_succ_of_le hle, hlt hle ▸ ht⟩
  · constructor
    · rintro ⟨hle, ht⟩
      rcases eq_or_lt_of_le hle with rfl | h
      · exact absurd (heq ▸ ht) hsuf
      · exact ⟨Nat.le_of_lt_succ h, hlt (Nat.le_of_lt_succ h) ▸ ht⟩
    · rintro ⟨hle, ht⟩
      exact ⟨Nat.le_succ_of_le hle, hlt hle ▸ ht⟩

private theorem erase_endpos_append_singleton_right (w u : List α) (a : α) :
    (endpos (w ++ [a]) u).erase (w.length + 1) = endpos w u := by
  have hnotmem : w.length + 1 ∉ endpos w u := fun h => by
    have := (mem_endpos_iff.mp h).1
    omega
  rw [endpos_append_singleton_right]
  split_ifs
  · exact Finset.erase_insert hnotmem
  · exact Finset.erase_eq_of_notMem hnotmem

/-- The active `endpos` classes of `w` that split into two distinct classes (`E` and
`insert (w.length + 1) E`) upon extending `w` to `w ++ [a]` (`[CrochemoreHancart1997]`, §7.2.3). -/
@[expose] def splitStates (w : List α) (a : α) : Finset (Finset ℕ) :=
  (endposClasses w).filter fun E =>
    E ∈ endposClasses (w ++ [a]) ∧ insert (w.length + 1) E ∈ endposClasses (w ++ [a])

/-- **State-splitting characterization** (`[CrochemoreHancart1997]`, §7.2.3): a set `E` splits upon
appending `a` to `w` iff `E` is a nonempty `endpos` class of `w` containing both a suffix and a
non-suffix of `w ++ [a]`. -/
theorem mem_splitStates_iff {w : List α} {a : α} {E : Finset ℕ} :
    E ∈ splitStates w a ↔
      E.Nonempty ∧ ∃ u v : List α,
        endpos w u = E ∧ endpos w v = E ∧ u <:+ w ++ [a] ∧ ¬ v <:+ w ++ [a] := by
  simp only [splitStates, Finset.mem_filter]
  constructor
  · rintro ⟨hEw, hE_in, hE_ins⟩
    obtain ⟨x, _, hx⟩ := mem_endposClasses_iff.mp hEw
    have hnotm : w.length + 1 ∉ E := fun hm => by
      have := (mem_endpos_iff.mp (hx.symm ▸ hm)).1
      omega
    obtain ⟨v, _, hv⟩ := mem_endposClasses_iff.mp hE_in
    obtain ⟨u, _, hu⟩ := mem_endposClasses_iff.mp hE_ins
    have hv_not : ¬ v <:+ w ++ [a] := fun hsuf => hnotm <| by
      rw [← hv, endpos_append_singleton_right, ite_eq_left hsuf]
      exact Finset.mem_insert_self _ _
    have hu_suf : u <:+ w ++ [a] := by
      by_contra hnsuf
      have hm : w.length + 1 ∈ endpos w u := by
        have hmem : w.length + 1 ∈ insert (w.length + 1) E := Finset.mem_insert_self _ _
        rwa [← hu, endpos_append_singleton_right, ite_eq_right hnsuf] at hmem
      have := (mem_endpos_iff.mp hm).1
      omega
    refine ⟨nonempty_of_mem_endposClasses hEw, u, v, ?_, ?_, hu_suf, hv_not⟩
    · rw [← erase_endpos_append_singleton_right w u a, hu, Finset.erase_insert hnotm]
    · rw [← erase_endpos_append_singleton_right w v a, hv, Finset.erase_eq_of_notMem hnotm]
  · rintro ⟨hEne, u, v, huE, hvE, hu_suf, hv_not⟩
    have hv_inf : v <:+: w := endpos_nonempty_iff_isInfix.mp (hvE.symm ▸ hEne)
    refine ⟨hvE ▸ endpos_mem_endposClasses w hv_inf, ?_, ?_⟩
    · have h := endpos_mem_endposClasses (w ++ [a])
        (hv_inf.trans (List.prefix_append w [a]).isInfix)
      rwa [endpos_append_singleton_right, ite_eq_right hv_not, hvE] at h
    · have h := endpos_mem_endposClasses (w ++ [a]) hu_suf.isInfix
      rwa [endpos_append_singleton_right, ite_eq_left hu_suf, huE] at h

/-- **Unique state-splitting theorem** (`[CrochemoreHancart1997]`, §7.2.3): extending `w` to
`w ++ [a]` splits at most one `endpos` equivalence class of `w`. -/
theorem card_splitStates_le_one (w : List α) (a : α) : (splitStates w a).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun F₁ hF₁ F₂ hF₂ => ?_
  obtain ⟨hne₁, u₁, v₁, hu₁, hv₁, hsuf₁, hnsuf₁⟩ := mem_splitStates_iff.mp hF₁
  obtain ⟨hne₂, u₂, v₂, hu₂, hv₂, hsuf₂, hnsuf₂⟩ := mem_splitStates_iff.mp hF₂
  have hEq : ∀ {F G : Finset ℕ} {u v u' : List α},
      G.Nonempty → endpos w u = F → endpos w v = F → endpos w u' = G →
      u <:+ w ++ [a] → ¬ v <:+ w ++ [a] → u' <:+ w ++ [a] → u.length ≤ u'.length → F = G := by
    intro F G u v u' hG hu hv hu' hsu hnv hsu' hlen
    have hGF : G ⊆ F := hu ▸ hu' ▸ endpos_subset_of_suffix
      (List.suffix_of_suffix_length_le hsu hsu' hlen)
    obtain ⟨i, hiG⟩ := hG
    have hiv : i ∈ endpos w v := hv.symm ▸ hGF hiG
    have hiu' : i ∈ endpos w u' := hu'.symm ▸ hiG
    rcases le_total v.length u'.length with hvu' | hu'v
    · exact absurd ((List.suffix_of_suffix_length_le (mem_endpos_iff.mp hiv).2
        (mem_endpos_iff.mp hiu').2 hvu').trans hsu') hnv
    · exact Finset.Subset.antisymm (hv ▸ hu' ▸ endpos_subset_of_suffix
        (List.suffix_of_suffix_length_le (mem_endpos_iff.mp hiu').2
          (mem_endpos_iff.mp hiv).2 hu'v)) hGF
  rcases le_total u₁.length u₂.length with hle | hle
  · exact hEq hne₂ hu₁ hv₁ hu₂ hsuf₁ hnsuf₁ hsuf₂ hle
  · exact (hEq hne₁ hu₂ hv₂ hu₁ hsuf₂ hnsuf₂ hsuf₁ hle).symm

/-- **Exact online state-count recurrence** (`[CrochemoreHancart1997]`, §7.2.3–§7.2.4): appending
a single symbol `a` to `w` adds the new full-word class `{w.length + 1}` plus one class for each
split class in `splitStates w a`. -/
theorem card_endposClasses_append_singleton (w : List α) (a : α) :
    (endposClasses (w ++ [a])).card = (endposClasses w).card + 1 + (splitStates w a).card := by
  set m := w.length + 1
  set S := endposClasses w
  set S' := endposClasses (w ++ [a])
  have hsing : ({m} : Finset ℕ) ∈ S' := by
    simpa only [S', m, endpos_self, List.length_append, List.length_singleton] using
      endpos_mem_endposClasses (w ++ [a]) List.infix_rfl
  let S'_rest := S'.erase {m}
  have herase_maps : ∀ E ∈ S'_rest, E.erase m ∈ S := fun E hE => by
    obtain ⟨hne_sing, hE_in⟩ := Finset.mem_erase.mp hE
    obtain ⟨u, _, rfl⟩ := mem_endposClasses_iff.mp hE_in
    have hne : (endpos w u).Nonempty := by
      rw [← erase_endpos_append_singleton_right w u a, ← Finset.ne_empty_iff_nonempty, ne_eq,
        Finset.erase_eq_empty_iff]
      exact not_or.mpr ⟨(nonempty_of_mem_endposClasses hE_in).ne_empty, hne_sing⟩
    rw [erase_endpos_append_singleton_right]
    exact endpos_mem_endposClasses w (endpos_nonempty_iff_isInfix.mp hne)
  have hfiber : ∀ F ∈ S,
      (S'_rest.filter fun E => E.erase m = F).card = if F ∈ splitStates w a then 2 else 1 := by
    intro F hF
    obtain ⟨u, hu, hEu⟩ := mem_endposClasses_iff.mp hF
    have hnotm : m ∉ F := fun hm =>
      Nat.not_lt.mpr (mem_endpos_iff.mp (hEu.symm ▸ hm)).1 (Nat.lt_succ_self _)
    have hpair : (S'_rest.filter fun E => E.erase m = F) =
        ({F, insert m F} : Finset (Finset ℕ)).filter (· ∈ S') := by
      ext E
      simp only [Finset.mem_filter, S'_rest, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, hES'⟩, hEq⟩ => ⟨?_, hES'⟩, fun ⟨hE, hES'⟩ => ?_⟩
      · exact if hmE : m ∈ E then Or.inr (hEq ▸ (Finset.insert_erase hmE).symm)
          else Or.inl (hEq ▸ (Finset.erase_eq_of_notMem hmE).symm)
      · have hEq : E.erase m = F :=
          hE.elim (fun h => h.symm ▸ Finset.erase_eq_of_notMem hnotm)
            (fun h => h.symm ▸ Finset.erase_insert hnotm)
        exact ⟨⟨fun h => (nonempty_of_mem_endposClasses hF).ne_empty
          (hEq ▸ h ▸ Finset.erase_singleton m), hES'⟩, hEq⟩
    have hex : F ∈ S' ∨ insert m F ∈ S' := by
      have hmem := endpos_mem_endposClasses (w ++ [a]) (hu.trans (List.prefix_append w [a]).isInfix)
      rw [endpos_append_singleton_right, hEu] at hmem
      split_ifs at hmem <;> [exact Or.inr hmem; exact Or.inl hmem]
    have hne_pair : F ≠ insert m F := fun h => hnotm (h ▸ Finset.mem_insert_self m F)
    have hsp_iff : F ∈ splitStates w a ↔ F ∈ S' ∧ insert m F ∈ S' := by
      simp only [splitStates, Finset.mem_filter, hF, true_and, S, S', m]
    rw [hpair, Finset.filter_insert, Finset.filter_singleton]
    simp only [hsp_iff]
    by_cases h1 : F ∈ S' <;> by_cases h2 : insert m F ∈ S'
    · simp only [h1, h2, ↓reduceIte, and_self, Finset.card_pair hne_pair]
    · simp only [h1, h2, ↓reduceIte, and_false,
        Finset.card_insert_of_notMem (Finset.notMem_empty F), Finset.card_empty]
    · simp only [h1, h2, ↓reduceIte, false_and, Finset.card_singleton]
    · exact absurd (hex.resolve_left h1) h2
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun E : Finset ℕ => E.erase m) herase_maps
  rw [Finset.sum_congr rfl hfiber, Finset.sum_ite, Finset.sum_const_nat (fun _ _ => rfl),
    Finset.sum_const_nat (fun _ _ => rfl), mul_one] at hsum
  have hsp : S.filter (· ∈ splitStates w a) = splitStates w a :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (· ∈ splitStates w a)
  have hrest : S'_rest.card + 1 = S'.card := Finset.card_erase_add_one hsing
  rw [hsp] at hsum hpart
  omega

/-! ## Concrete ground evaluations -/

private example :
    (endposClasses ([0, 1] : List ℕ)).card = 3 ∧
    (splitStates ([0, 1] : List ℕ) 1).card = 1 ∧
    (endposClasses ([0, 1, 1] : List ℕ)).card = 5 := by
  decide

private example :
    suffixLink ([0, 1, 1] : List ℕ) (rootState [0, 1, 1]) = none ∧
    minLen ([0, 1, 1] : List ℕ) (fullState [0, 1, 1]) = 2 ∧
    suffixLink ([0, 1, 1] : List ℕ) (fullState [0, 1, 1]) =
      some ⟨endpos [0, 1, 1] [1], endpos_mem_endposClasses [0, 1, 1] ⟨[0], [1], rfl⟩⟩ := by
  decide

end Cslib.Algorithms.Lean.SuffixAutomaton
