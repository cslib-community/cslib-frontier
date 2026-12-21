/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.KMP.Search
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Sort

/-!
# Simon's Sparse String-Matching Automaton

This module formalizes Imre Simon's sparse representation of the deterministic string-matching
automaton (`[Simon1994]`; `[CrochemoreHancart1997]`, §6.2–§6.3, pp. 424–428) over an arbitrary
alphabet with decidable equality, building directly on the Knuth–Morris–Pratt prefix function in
`CslibFrontier.Algorithms.Lean.KMP.Basic` and `CslibFrontier.Algorithms.Lean.KMP.Search`.

For a pattern `p` of length `m`, the deterministic string-matching automaton recognizing `Σ* p`
has `m + 1` states `0, 1, …, m` and transition function
`KMP.dfaStep p q a = maxPrefixSuffixUpTo p (p.take q ++ [a]) m`. Rather than tabulating all
`(m + 1) · |Σ|` transitions, Simon's automaton (`Automaton`) reads each of the `m` forward
(spine) transitions `(q, p[q]) ↦ q + 1` directly from `p` and stores for each state `q` only its
sparse list `backEdges[q]` of *non-trivial backward transitions* `(a, r)` with `r > 0` (and
`a ≠ p[q]` when `q < m`), matching the *significant backward edges* of
`[CrochemoreHancart1997]`, §6.3, p. 426. The backward-edge list of state `q ≥ 1` is constructed
directly from that of its KMP border state `ℓ = borderLen p q` (`[CrochemoreHancart1997]`, §6.2,
Lemma 6.1, p. 424): prepend `(p[ℓ], ℓ + 1)` to `backEdges[ℓ]` and, when `q < m`, drop key `p[q]`.

The central structural theorem (`totalBackEdges_le`, `totalNonAcceptingBackEdges_le`,
`totalNonzeroTransitions_le`; `[CrochemoreHancart1997]`, §6.3, Proposition 6.1 and Lemma 6.2,
p. 426) proves Simon's linear transition bound completely independent of the alphabet size
(including infinite alphabets): the shift map `(q, (a, r)) ↦ q + 1 - r` injects all non-trivial
backward transitions into `{1, …, m}` (and into `{1, …, m - 1}` for non-accepting states `q < m`),
so the automaton has at most `m` backward transitions and at most `2m` total non-zero
(significant) transitions. Both bounds are sharp for every pattern `a :: rest` whose first letter
does not recur in `rest` (`a ∉ rest`; `totalBackEdges_extremal`,
`totalNonzeroTransitions_extremal`), matching the exact extremal condition of
`[CrochemoreHancart1997]`, §6.3, Proposition 6.1, p. 426.

The size bounds proved here are structural automaton transition-count bounds, not machine-level
running-time or extra-space bounds (the `O(|p|)` construction time / constant extra-space claims
of `[CrochemoreHancart1997]`, §6.3, Theorem 6.4, p. 427 and §6.5 search bounds are not claimed
here); the library's certified linear-time Word-RAM string matchers live in
`CslibFrontier.Algorithms.WordRAM.KMP` and `CslibFrontier.Algorithms.WordRAM.AhoCorasick`.

## Main definitions

* `Cslib.Algorithms.Lean.SimonAutomaton.Edge`: a single sparse transition `(char, target)`.
* `Cslib.Algorithms.Lean.SimonAutomaton.Automaton`: pattern plus per-state sparse backward
  transition lists.
* `Cslib.Algorithms.Lean.SimonAutomaton.build`: computable construction of Simon's sparse automaton
  from `KMP.computePrefix`.
* `Cslib.Algorithms.Lean.SimonAutomaton.Automaton.step`, `Automaton.run`,
  `Automaton.findMatchesWith`, `findMatches`: transition, run, and exact pattern matcher returning
  all `0`-indexed match shifts in strictly increasing order.
* `Cslib.Algorithms.Lean.SimonAutomaton.Automaton.totalBackEdges`,
  `Automaton.totalNonAcceptingBackEdges`, `Automaton.totalNonzeroTransitions`: structural
  transition counts of an `Automaton`.

## Main results

* `Cslib.Algorithms.Lean.SimonAutomaton.step_build_eq_dfaStep`: sparse lookup in `build p` agrees
  identically with `KMP.dfaStep p` on every state `q ≤ p.length` and every character `a`
  (`[CrochemoreHancart1997]`, §6.3, Theorem 6.4, p. 427, correctness part).
* `Cslib.Algorithms.Lean.SimonAutomaton.run_build_eq_maxPrefixSuffixUpTo` and
  `run_build_eq_length_iff`: running `build p` on `w` reaches `maxPrefixSuffixUpTo p w p.length`,
  reaching `p.length` iff `p <:+ w`.
* `Cslib.Algorithms.Lean.SimonAutomaton.mem_findMatches_iff`, `pairwise_lt_findMatches`,
  `nodup_findMatches`, `findMatches_eq_kmpMatchesList`: exact match specification and equality with
  `KMP.kmpMatchesList`.
* `Cslib.Algorithms.Lean.SimonAutomaton.totalNonAcceptingBackEdges_le`, `totalBackEdges_le`,
  `totalNonzeroTransitions_le`: Simon's transition-sparsity bounds (`≤ m - 1`, `≤ m`, and `≤ 2m`;
  `[CrochemoreHancart1997]`, §6.3, Proposition 6.1, p. 426).
* `Cslib.Algorithms.Lean.SimonAutomaton.totalBackEdges_extremal`,
  `totalNonzeroTransitions_extremal`: tightness of the bounds whenever `a ∉ rest` for `a :: rest`
  (`[CrochemoreHancart1997]`, §6.3, Proposition 6.1, p. 426).

## References

* [I. Simon, *String Matching Algorithms and Automata*][Simon1994]
* [M. Crochemore and C. Hancart, *Automata for Matching Patterns*][CrochemoreHancart1997],
  §6.2–§6.3, pp. 424–428
* [D. E. Knuth, J. H. Morris, Jr., and V. R. Pratt, *Fast Pattern Matching in
  Strings*][KnuthMorrisPratt1977]
-/

public section

namespace Cslib.Algorithms.Lean.SimonAutomaton

open Cslib.Algorithms.Lean.KMP

/-! ## Simon's sparse automaton data structure and construction -/

/-- A single sparse backward transition `(char, target)` stored at a state of Simon's automaton. -/
structure Edge (α : Type*) where
  /-- Input character labeling the transition. -/
  char : α
  /-- Nonzero target state (`1 ≤ target ≤ pattern.length`). -/
  target : ℕ
  deriving DecidableEq

/-- Simon's sparse string-matching automaton (`[Simon1994]`; `[CrochemoreHancart1997]`, §6.3,
pp. 426–428): stores the pattern `pattern` (encoding all forward spine edges
`(q, pattern[q]) ↦ q + 1`) together with, for each state `q ∈ {0, …, pattern.length}`, the sparse
list `backEdges[q]` of non-trivial backward transitions. -/
structure Automaton (α : Type*) where
  /-- The pattern `p` matched by the automaton. -/
  pattern : List α
  /-- Sparse backward-edge lists for states `0, …, pattern.length`. -/
  backEdges : Array (List (Edge α))

section Construction

variable {α : Type*} [DecidableEq α]

/-- Look up character `a` in a sparse edge list, defaulting to state `0`. -/
@[expose] def lookupEdge (edges : List (Edge α)) (a : α) : ℕ :=
  match edges.find? fun e => decide (e.char = a) with
  | some e => e.target
  | none => 0

/-- Build sparse backward-edge lists iteratively for states `q = acc.size, …, p.length` using the
precomputed KMP failure table `pi`. -/
@[expose] def buildLoop (p : List α) (pi : Array ℕ) :
    ℕ → Array (List (Edge α)) → Array (List (Edge α))
  | 0, acc => acc
  | rem + 1, acc =>
    let q := acc.size
    let ell := pi.getD (q - 1) 0
    let ellEdges := acc.getD ell []
    let base :=
      match p[ell]? with
      | some c => ⟨c, ell + 1⟩ :: ellEdges
      | none => ellEdges
    let qEdges :=
      match p[q]? with
      | some cq => base.filter fun e => decide (e.char ≠ cq)
      | none => base
    buildLoop p pi rem (acc.push qEdges)

/-- Construct Simon's sparse string-matching automaton for `p` (`[Simon1994]`;
`[CrochemoreHancart1997]`, §6.3, Fig. 6.4, p. 428).

Unlike `LINEARSTRINGMATCHINGAUTOMATON` in Fig. 6.4—which constructs one adjacency list `G[q]` of
all significant (forward and backward) edges online in a single pass via `r ← δ(t, a)`—`build`
precomputes `KMP.computePrefix` and stores forward spine edges implicitly in `pattern` with only
significant backward edges in `backEdges[q]`, realizing the same transition function
(`step_build_eq_dfaStep`). -/
@[expose] def build (p : List α) : Automaton α :=
  let pi := computePrefix p.toArray
  ⟨p, buildLoop p pi p.length #[[]]⟩

@[simp]
theorem pattern_build (p : List α) : (build p).pattern = p := rfl

/-- Kernel-reducible characterization of `build p` via `KMP.computePrefix_eq_ofFn`, allowing
external `module` clients to evaluate `build` by `decide` without unfolding `KMP.computePrefix`. -/
theorem build_eq (p : List α) :
    build p =
      ⟨p, buildLoop p (Array.ofFn (n := p.length) fun q => borderLen p (q.val + 1))
        p.length #[[]]⟩ := by
  simp only [build, computePrefix_eq_ofFn]
  rfl

namespace Automaton

/-- One transition step of Simon's automaton from state `q` on character `a`. -/
@[expose] def step (A : Automaton α) (q : ℕ) (a : α) : ℕ :=
  match A.pattern[q]? with
  | some c => if c = a then q + 1 else lookupEdge (A.backEdges.getD q []) a
  | none => lookupEdge (A.backEdges.getD q []) a

/-- Run Simon's automaton on word `w` from initial state `0`. -/
@[expose] def run (A : Automaton α) (w : List α) : ℕ :=
  w.foldl A.step 0

/-- Text-scanning loop emitting every `0`-indexed match shift in strictly increasing order. -/
@[expose] def scanLoop (A : Automaton α) : List α → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | c :: cs, i, q =>
    let q' := A.step q c
    if q' = A.pattern.length then
      (i + 1 - A.pattern.length) :: A.scanLoop cs (i + 1) q'
    else
      A.scanLoop cs (i + 1) q'

/-- Find all `0`-indexed match shifts of `A.pattern` in `t` using Simon's automaton (returning
`List.range (t.length + 1)` when `A.pattern = []`, matching `KMP.kmpMatchesList`). -/
@[expose] def findMatchesWith (A : Automaton α) (t : List α) : List ℕ :=
  if A.pattern = [] then List.range (t.length + 1) else A.scanLoop t 0 0

/-- Total number of stored backward transitions across non-accepting states `0, …, |p| - 1`. -/
@[expose] def totalNonAcceptingBackEdges (A : Automaton α) : ℕ :=
  ((List.range A.pattern.length).map fun q => (A.backEdges.getD q []).length).sum

/-- Total number of stored backward transitions across all states `0, …, |p|`. -/
@[expose] def totalBackEdges (A : Automaton α) : ℕ :=
  ((List.range (A.pattern.length + 1)).map fun q => (A.backEdges.getD q []).length).sum

/-- Total number of non-zero transitions (forward spine edges plus stored backward edges). -/
@[expose] def totalNonzeroTransitions (A : Automaton α) : ℕ :=
  A.pattern.length + A.totalBackEdges

end Automaton

/-- Build Simon's sparse string-matching automaton for `p` and return all `0`-indexed match shifts
of `p` in `t` in strictly increasing order. -/
@[expose] def findMatches (p t : List α) : List ℕ :=
  (build p).findMatchesWith t

end Construction

/-! ## Correctness of the sparse automaton construction -/

section Correctness

variable {α : Type*} [DecidableEq α]

/-- Specification of the sparse backward-edge list at state `q` of `p`: distinct character keys,
containing exactly the non-spine characters with nonzero `dfaStep`. -/
private def EdgeListSpec (p : List α) (q : ℕ) (edges : List (Edge α)) : Prop :=
  (edges.map Edge.char).Nodup ∧
    ∀ e : Edge α, e ∈ edges ↔ p[q]? ≠ some e.char ∧ 0 < e.target ∧ dfaStep p q e.char = e.target

private theorem edgeListSpec_step {p : List α} {q : ℕ} (hq1 : 1 ≤ q) (hqp : q ≤ p.length)
    {ellEdges : List (Edge α)} (hell : EdgeListSpec p (borderLen p q) ellEdges) :
    let ell := borderLen p q
    let base := match p[ell]? with | some c => ⟨c, ell + 1⟩ :: ellEdges | none => ellEdges
    let qEdges := match p[q]? with
      | some cq => base.filter fun e => decide (e.char ≠ cq)
      | none => base
    EdgeListSpec p q qEdges := by
  have hblt_p : borderLen p q < p.length :=
    (borderLen_lt hq1 (List.ne_nil_of_length_pos (by omega))).trans_le hqp
  set ell := borderLen p q
  have hget_ell : p[ell]? = some (p[ell]'hblt_p) := List.getElem?_eq_getElem hblt_p
  set base : List (Edge α) := ⟨p[ell]'hblt_p, ell + 1⟩ :: ellEdges
  have hbase_nd : (base.map Edge.char).Nodup := by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, hell.1⟩
    obtain ⟨e, he, hchar⟩ := List.mem_map.mp hmem
    exact ((hell.2 e).mp he).1 (hget_ell.trans (congrArg some hchar.symm))
  have hbase_mem : ∀ e : Edge α, e ∈ base ↔ 0 < e.target ∧ dfaStep p ell e.char = e.target := by
    intro e
    simp only [base, List.mem_cons, hell.2]
    refine ⟨?_, fun ⟨hpos, hstep⟩ => ?_⟩
    · rintro (rfl | ⟨_, hpos, hstep⟩)
      · exact ⟨Nat.succ_pos _, dfaStep_spine hblt_p⟩
      · exact ⟨hpos, hstep⟩
    · by_cases hc : p[ell]'hblt_p = e.char
      · exact Or.inl (by cases e; have := hstep.symm.trans (hc ▸ dfaStep_spine hblt_p); simp_all)
      · exact Or.inr ⟨by rw [hget_ell]; exact fun h => hc (Option.some.inj h), hpos, hstep⟩
  dsimp only
  rw [hget_ell]
  cases hget_q : p[q]? with
  | none =>
    refine ⟨hbase_nd, fun e => ?_⟩
    have hne : p[q]? ≠ some e.char := by simp [hget_q]
    simpa only [dfaStep_eq_borderLen hne, hne, ne_eq, not_false_eq_true, true_and] using
      hbase_mem e
  | some cq =>
    refine ⟨hbase_nd.sublist (List.filter_sublist.map Edge.char), fun e => ?_⟩
    rw [List.mem_filter, decide_eq_true_eq, hbase_mem e]
    by_cases hne : e.char = cq
    · subst hne
      simp [hget_q]
    · have hne' : p[q]? ≠ some e.char := by simp [hget_q, Ne.symm hne]
      rw [dfaStep_eq_borderLen hne']
      simp only [hne, ne_eq, not_false_eq_true, and_true, hne', true_and]
      rfl

private theorem buildLoop_spec (p : List α) :
    ∀ rem (acc : Array (List (Edge α))),
      0 < acc.size → acc.size + rem = p.length + 1 →
      (∀ q < acc.size, EdgeListSpec p q (acc.getD q [])) →
      (buildLoop p (computePrefix p.toArray) rem acc).size = p.length + 1 ∧
        ∀ q ≤ p.length, EdgeListSpec p q ((buildLoop p (computePrefix p.toArray) rem acc).getD q [])
  | 0, acc, _, hsz, hinv => ⟨by simpa [buildLoop] using hsz, fun q hq => hinv q (by omega)⟩
  | rem + 1, acc, hpos, hsz, hinv => by
    dsimp only [buildLoop]
    set q := acc.size
    have hpi_lt : q - 1 < (computePrefix p.toArray).size := by
      rw [computePrefix_size, List.size_toArray]; omega
    have hell_eq : (computePrefix p.toArray).getD (q - 1) 0 = borderLen p q := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpi_lt, Option.getD_some,
        getElem_computePrefix p.toArray (q - 1) hpi_lt, Nat.sub_add_cancel hpos]
    have hblt : borderLen p q < q := borderLen_lt hpos (List.ne_nil_of_length_pos (by omega))
    have hqSpec := edgeListSpec_step hpos (by omega) (hinv (borderLen p q) hblt)
    rw [hell_eq]
    refine buildLoop_spec p rem (acc.push _) (by simp) (by simp; omega) fun k hk => ?_
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hk)) with hlt | rfl
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hlt),
        ← Array.getD_eq_getD_getElem?]
      exact hinv k hlt
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
      exact hqSpec

private theorem backEdges_spec (p : List α) :
    (build p).backEdges.size = p.length + 1 ∧
      ∀ q ≤ p.length, EdgeListSpec p q ((build p).backEdges.getD q []) := by
  refine buildLoop_spec p p.length #[[]] (by simp) (by simp [Nat.add_comm]) fun q hq => ?_
  obtain rfl : q = 0 := by simpa using hq
  refine ⟨List.nodup_nil, fun e => ?_⟩
  change e ∈ ([] : List (Edge α)) ↔ _
  simp only [List.not_mem_nil, false_iff]
  rintro ⟨hne, hpos, hstep⟩
  rw [dfaStep_zero_of_ne hne] at hstep
  omega

/-- Every state's backward-edge list in `build p` has distinct character keys. -/
theorem nodup_backEdges_keys (p : List α) (q : ℕ) :
    (((build p).backEdges.getD q []).map Edge.char).Nodup := by
  by_cases hq : q ≤ p.length
  · exact ((backEdges_spec p).2 q hq).1
  · have hge : (build p).backEdges.size ≤ q := by rw [(backEdges_spec p).1]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge]
    exact List.nodup_nil

/-- Membership characterization of the sparse backward-edge lists in `build p`. -/
theorem mem_backEdges_iff (p : List α) {q : ℕ} (hq : q ≤ p.length) (e : Edge α) :
    e ∈ (build p).backEdges.getD q [] ↔
      p[q]? ≠ some e.char ∧ 0 < e.target ∧ dfaStep p q e.char = e.target :=
  ((backEdges_spec p).2 q hq).2 e

/-- **Exact transition correctness** (`[CrochemoreHancart1997]`, §6.3, Theorem 6.4, p. 427,
correctness part): sparse transition lookup in `build p` agrees identically with `KMP.dfaStep p`
on every state `q ≤ p.length` and every character `a`. -/
theorem step_build_eq_dfaStep (p : List α) {q : ℕ} (hq : q ≤ p.length) (a : α) :
    (build p).step q a = dfaStep p q a := by
  have hlookup (hne : p[q]? ≠ some a) :
      lookupEdge ((build p).backEdges.getD q []) a = dfaStep p q a := by
    unfold lookupEdge
    cases hfind : ((build p).backEdges.getD q []).find? (fun e => decide (e.char = a)) with
    | some e =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hchar : e.char = a := by simpa using List.find?_some hfind
      have hstep := ((mem_backEdges_iff p hq e).mp hmem).2.2
      rw [hchar] at hstep
      exact hstep.symm
    | none =>
      by_contra hnz
      have hpos : 0 < dfaStep p q a := Nat.pos_of_ne_zero (Ne.symm hnz)
      have hmem : ⟨a, dfaStep p q a⟩ ∈ (build p).backEdges.getD q [] :=
        (mem_backEdges_iff p hq ⟨a, dfaStep p q a⟩).mpr ⟨hne, hpos, rfl⟩
      have := (List.find?_eq_none.mp hfind) ⟨a, dfaStep p q a⟩ hmem
      simp at this
  unfold Automaton.step
  rw [pattern_build]
  cases hq_get : p[q]? with
  | none => exact hlookup (by simp [hq_get])
  | some c =>
    dsimp only
    split_ifs with hca
    · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hq_get
      rw [← hca, dfaStep_spine hlt]
    · exact hlookup (by simp [hq_get, hca])

private theorem foldl_step_build_eq (p u w : List α) :
    w.foldl (build p).step (maxPrefixSuffixUpTo p u p.length) =
      maxPrefixSuffixUpTo p (u ++ w) p.length := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons, step_build_eq_dfaStep p (maxPrefixSuffixUpTo_le_length p u p.length) a,
      dfaStep_maxPrefixSuffixUpTo, ih (u ++ [a]), List.append_assoc, List.singleton_append]

/-- **Run invariant**: running `build p` on `w` from state `0` reaches
`maxPrefixSuffixUpTo p w p.length`. -/
theorem run_build_eq_maxPrefixSuffixUpTo (p w : List α) :
    (build p).run w = maxPrefixSuffixUpTo p w p.length := by
  simpa only [Automaton.run, maxPrefixSuffixUpTo_nil, List.nil_append] using
    foldl_step_build_eq p [] w

/-- Language recognition: running `build p` on `w` reaches the accepting state `p.length` iff
`p` is a suffix of `w`. -/
theorem run_build_eq_length_iff (p w : List α) :
    (build p).run w = p.length ↔ p <:+ w := by
  rw [run_build_eq_maxPrefixSuffixUpTo, maxPrefixSuffixUpTo_eq_length_iff]

private theorem scanLoop_spec (p : List α) (hp : p ≠ []) :
    ∀ (rest pref : List α),
      (∀ s, s ∈ (build p).scanLoop rest pref.length (maxPrefixSuffixUpTo p pref p.length) ↔
        pref.length + 1 ≤ s + p.length ∧ s + p.length ≤ (pref ++ rest).length ∧
          p <+: (pref ++ rest).drop s) ∧
      ((build p).scanLoop rest pref.length (maxPrefixSuffixUpTo p pref p.length)).Pairwise (· < ·)
  | [], pref =>
    ⟨fun _ => iff_of_false List.not_mem_nil fun ⟨h1, h2, _⟩ => by simp at h2; omega, .nil⟩
  | c :: rest, pref => by
    have hp_pos : 0 < p.length := List.length_pos_iff.mpr hp
    simp only [Automaton.scanLoop, pattern_build,
      step_build_eq_dfaStep p (maxPrefixSuffixUpTo_le_length p pref p.length) c,
      dfaStep_maxPrefixSuffixUpTo]
    have hstep_len : (pref ++ [c]).length = pref.length + 1 := by simp
    have hconcat : pref ++ c :: rest = (pref ++ [c]) ++ rest := by simp
    obtain ⟨hmem_r, hpw_r⟩ := scanLoop_spec p hp rest (pref ++ [c])
    rw [hstep_len, ← hconcat] at hmem_r
    rw [hstep_len] at hpw_r
    have hfull_iff : maxPrefixSuffixUpTo p (pref ++ [c]) p.length = p.length ↔
        p <+: (pref ++ c :: rest).drop (pref.length + 1 - p.length) ∧
          p.length ≤ pref.length + 1 := by
      rw [maxPrefixSuffixUpTo_eq_length_iff]
      constructor
      · intro hsuf
        have hle : p.length ≤ pref.length + 1 := by simpa using hsuf.length_le
        refine ⟨?_, hle⟩
        have hdrop := List.suffix_iff_eq_drop.mp hsuf
        rw [hstep_len] at hdrop
        rw [hconcat, List.drop_append_of_le_length (by omega), ← hdrop]
        exact List.prefix_append _ _
      · rintro ⟨hpref, hle⟩
        have h1 : p = ((pref ++ c :: rest).drop (pref.length + 1 - p.length)).take p.length :=
          List.prefix_iff_eq_take.mp hpref
        rw [hconcat, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp; omega),
          List.take_of_length_le (by simp; omega)] at h1
        exact List.suffix_iff_eq_drop.mpr (by simpa [hstep_len] using h1)
    split_ifs with hfull
    · obtain ⟨hmatch, hle⟩ := hfull_iff.mp hfull
      refine ⟨fun s => ?_, List.Pairwise.cons (fun s hs => by
        have := ((hmem_r s).mp hs).1; omega) hpw_r⟩
      rcases eq_or_ne s (pref.length + 1 - p.length) with rfl | hne
      · simp only [List.mem_cons, true_or, true_iff]
        exact ⟨by omega, by simp; omega, hmatch⟩
      · simp only [List.mem_cons, hne, false_or, hmem_r]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, h2, h3⟩,
          fun ⟨h1, h2, h3⟩ => ⟨by omega, h2, h3⟩⟩
    · refine ⟨fun s => (hmem_r s).trans ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨?_, h2, h3⟩⟩, hpw_r⟩
      by_contra hlt
      obtain rfl : s = pref.length + 1 - p.length := by omega
      exact hfull (hfull_iff.mpr ⟨h3, by omega⟩)

/-- **Match soundness and completeness** (`[Simon1994]`; `[CrochemoreHancart1997]`, §6.3,
pp. 426–428): `s ∈ findMatches p t` iff `s ≤ t.length` and `p <+: t.drop s`. -/
theorem mem_findMatches_iff (p t : List α) (s : ℕ) :
    s ∈ findMatches p t ↔ s ≤ t.length ∧ p <+: t.drop s := by
  unfold findMatches Automaton.findMatchesWith
  split_ifs with hp
  · subst hp
    simp [Nat.lt_succ_iff]
  · have hspec := (scanLoop_spec p hp t []).1 s
    rw [maxPrefixSuffixUpTo_nil, List.length_nil, List.nil_append] at hspec
    rw [hspec]
    have hpos : 0 < p.length := List.length_pos_iff.mpr hp
    refine ⟨fun ⟨_, hle, hpref⟩ => ⟨by omega, hpref⟩, fun ⟨hs, hpref⟩ => ?_⟩
    have hlen := hpref.length_le
    rw [List.length_drop] at hlen
    exact ⟨by omega, by omega, hpref⟩

/-- `findMatches p t` lists all match shifts in strictly increasing order. -/
theorem pairwise_lt_findMatches (p t : List α) : (findMatches p t).Pairwise (· < ·) := by
  unfold findMatches Automaton.findMatchesWith
  split_ifs with hp
  · exact List.pairwise_lt_range
  · simpa only [maxPrefixSuffixUpTo_nil, List.length_nil] using (scanLoop_spec p hp t []).2

/-- `findMatches p t` contains no duplicate shifts. -/
theorem nodup_findMatches (p t : List α) : (findMatches p t).Nodup :=
  (pairwise_lt_findMatches p t).imp fun h => Nat.ne_of_lt h

/-- Exact agreement between Simon's sparse automaton matcher and `KMP.kmpMatchesList`. -/
theorem findMatches_eq_kmpMatchesList (p t : List α) : findMatches p t = kmpMatchesList p t :=
  (pairwise_lt_findMatches p t).eq_of_mem_iff (pairwise_lt_kmpMatchesList p t) fun s => by
    rw [mem_findMatches_iff, mem_kmpMatchesList_iff]

end Correctness

/-! ## Simon's linear transition-sparsity theorem and sharpness -/

section SizeBounds

variable {α : Type*} [DecidableEq α]

/-- A backward transition tagged with its source state `state`. -/
private structure TaggedEdge (α : Type*) where
  state : ℕ
  char : α
  target : ℕ
  deriving DecidableEq

/-- The list of all backward transitions of `build p` with source state `< N`. -/
private def taggedBackEdges (p : List α) (N : ℕ) : List (TaggedEdge α) :=
  (List.range N).flatMap fun q =>
    ((build p).backEdges.getD q []).map fun e => ⟨q, e.char, e.target⟩

private theorem length_taggedBackEdges (p : List α) (N : ℕ) :
    (taggedBackEdges p N).length =
      ((List.range N).map fun q => ((build p).backEdges.getD q []).length).sum := by
  simp [taggedBackEdges, List.length_flatMap]

private theorem nodup_taggedBackEdges (p : List α) (N : ℕ) :
    (taggedBackEdges p N).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun q _ => ?_, List.nodup_range.pairwise_of_forall_ne
    fun q₁ _ q₂ _ hne te h₁ h₂ => ?_⟩
  · have hnd_e : ((build p).backEdges.getD q []).Nodup :=
      (nodup_backEdges_keys p q).of_map Edge.char
    exact hnd_e.map fun e₁ e₂ h => by
      cases e₁; cases e₂; cases h; rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨_, _, h⟩ := List.mem_map.mp h₂
    exact hne (congrArg TaggedEdge.state h).symm

private theorem taggedEdge_props {p : List α} {N : ℕ} (hN : N ≤ p.length + 1)
    {te : TaggedEdge α} (hte : te ∈ taggedBackEdges p N) :
    te.state < N ∧ te.state ≤ p.length ∧ p[te.state]? ≠ some te.char ∧
      1 ≤ te.target ∧ te.target ≤ te.state ∧
      p[te.target - 1]? = some te.char ∧
      ∀ j, te.state + 1 - te.target ≤ j → j < te.state →
        p[j]? = p[j - (te.state + 1 - te.target)]? := by
  simp only [taggedBackEdges, List.mem_flatMap, List.mem_range, List.mem_map] at hte
  obtain ⟨q, hq, e, he, rfl⟩ := hte
  have hqp : q ≤ p.length := by omega
  obtain ⟨hne, hpos, hstep⟩ := (mem_backEdges_iff p hqp e).mp he
  have hle : e.target ≤ q := hstep ▸ dfaStep_le_of_nonSpine hne
  have hsuf : p.take e.target <:+ p.take q ++ [e.char] := by
    rw [← hstep, dfaStep_eq_maxPrefixSuffixUpTo p q e.char]
    exact take_maxPrefixSuffixUpTo_isSuffix p (p.take q ++ [e.char]) p.length
  have hdrop : p.take e.target = (p.take q ++ [e.char]).drop (q + 1 - e.target) := by
    have h := List.suffix_iff_eq_drop.mp hsuf
    rw [List.length_append, List.length_take_of_le hqp, List.length_singleton,
      List.length_take_of_le (hle.trans hqp)] at h
    exact h
  have hget (i : ℕ) (hi : i < e.target) :
      p[i]? = (p.take q ++ [e.char])[q + 1 - e.target + i]? := by
    have h1 := congrArg (fun l => l[i]?) hdrop
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop] at h1
    exact h1
  refine ⟨hq, hqp, hne, hpos, hle, ?_, fun j hdj hjq => ?_⟩
  · have h1 := hget (e.target - 1) (by omega)
    have hidx : q + 1 - e.target + (e.target - 1) = q := by omega
    rw [hidx, List.getElem?_append_right (by rw [List.length_take_of_le hqp]),
      List.length_take_of_le hqp, Nat.sub_self] at h1
    exact h1
  · dsimp only at hdj hjq
    have h1 := hget (j - (q + 1 - e.target)) (by omega)
    have hidx : q + 1 - e.target + (j - (q + 1 - e.target)) = j := by omega
    rw [hidx, List.getElem?_append_left (by rw [List.length_take_of_le hqp]; omega),
      List.getElem?_take_of_lt hjq] at h1
    exact h1.symm

/-- **Simon's shift-injection lemma** (`[CrochemoreHancart1997]`, §6.3, Lemma 6.2, p. 426):
the shift `state + 1 - target` is injective on all non-trivial backward transitions of `build p`. -/
private theorem shift_inj_taggedBackEdges {p : List α} {N : ℕ} (hN : N ≤ p.length + 1)
    {e₁ e₂ : TaggedEdge α} (h₁ : e₁ ∈ taggedBackEdges p N) (h₂ : e₂ ∈ taggedBackEdges p N)
    (heq : e₁.state + 1 - e₁.target = e₂.state + 1 - e₂.target) :
    e₁ = e₂ := by
  have aux {x y : TaggedEdge α} (hx : x ∈ taggedBackEdges p N) (hy : y ∈ taggedBackEdges p N)
      (hxy : x.state + 1 - x.target = y.state + 1 - y.target) (hlt : x.state < y.state) :
      False := by
    obtain ⟨_, _, hxne, hx1, hxle, hxchar, _⟩ := taggedEdge_props hN hx
    obtain ⟨_, _, _, _, _, _, hyper⟩ := taggedEdge_props hN hy
    have hsub : y.state + 1 - y.target ≤ x.state := by omega
    have hp := hyper x.state hsub hlt
    have hidx : x.state - (y.state + 1 - y.target) = x.target - 1 := by omega
    rw [hidx, hxchar] at hp
    exact hxne hp
  rcases lt_trichotomy e₁.state e₂.state with hlt | hst | hgt
  · exact absurd (aux h₁ h₂ heq hlt) id
  · obtain ⟨_, _, _, h1pos, h1le, h1char, _⟩ := taggedEdge_props hN h₁
    obtain ⟨_, _, _, h2pos, h2le, h2char, _⟩ := taggedEdge_props hN h₂
    have htgt : e₁.target = e₂.target := by omega
    have hch : e₁.char = e₂.char := Option.some.inj (h1char.symm.trans (htgt ▸ h2char))
    cases e₁; cases e₂; simp_all
  · exact absurd (aux h₂ h₁ heq.symm hgt) id

private theorem length_taggedBackEdges_le (p : List α) {N : ℕ} (hN : N ≤ p.length + 1) :
    (taggedBackEdges p N).length ≤ N - 1 := by
  have hnd : ((taggedBackEdges p N).map fun e => e.state + 1 - e.target).Nodup :=
    (nodup_taggedBackEdges p N).map_on fun e₁ h₁ e₂ h₂ h =>
      shift_inj_taggedBackEdges hN h₁ h₂ h
  have hsub : ((taggedBackEdges p N).map fun e => e.state + 1 - e.target) ⊆
      List.range' 1 (N - 1) := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hNlt, _, _, hpos, hle, _, _⟩ := taggedEdge_props hN he
    exact List.mem_range'.mpr ⟨e.state - e.target, by omega, by omega⟩
  have hle := (List.subperm_of_subset hnd hsub).length_le
  simpa only [List.length_map, List.length_range'] using hle

/-- **Simon's bound on non-accepting backward transitions** (`[Simon1994]`;
`[CrochemoreHancart1997]`, §6.3, Lemma 6.2 and Proposition 6.1, p. 426): states `0, …, |p| - 1`
have at most `|p| - 1` non-trivial backward transitions in total, independent of alphabet size. -/
theorem totalNonAcceptingBackEdges_le (p : List α) :
    (build p).totalNonAcceptingBackEdges ≤ p.length - 1 := by
  rw [Automaton.totalNonAcceptingBackEdges, pattern_build, ← length_taggedBackEdges p p.length]
  exact length_taggedBackEdges_le p (Nat.le_succ _)

/-- **Simon's bound on all backward transitions** (`[Simon1994]`; `[CrochemoreHancart1997]`, §6.3,
Proposition 6.1, p. 426): states `0, …, |p|` have at most `|p|` non-trivial backward transitions
in total, independent of alphabet size. -/
theorem totalBackEdges_le (p : List α) :
    (build p).totalBackEdges ≤ p.length := by
  rw [Automaton.totalBackEdges, pattern_build, ← length_taggedBackEdges p (p.length + 1)]
  simpa using length_taggedBackEdges_le p le_rfl

/-- **Simon's `2|p|` transition-sparsity theorem** (`[Simon1994]`; `[CrochemoreHancart1997]`, §6.3,
Proposition 6.1, p. 426): Simon's string-matching automaton has at most `2 * |p|` non-zero
(significant) transitions in total (`|p|` forward spine transitions plus at most `|p|` backward
transitions), independent of alphabet size. -/
theorem totalNonzeroTransitions_le (p : List α) :
    (build p).totalNonzeroTransitions ≤ 2 * p.length := by
  have := totalBackEdges_le p
  rw [Automaton.totalNonzeroTransitions, pattern_build]
  omega

private theorem mem_backEdges_extremal {a : α} {rest : List α} (ha : a ∉ rest)
    {q : ℕ} (hq1 : 1 ≤ q) (hqp : q ≤ rest.length + 1) :
    ⟨a, 1⟩ ∈ (build (a :: rest)).backEdges.getD q [] := by
  set p := a :: rest
  have hplen : p.length = rest.length + 1 := rfl
  have hne : p[q]? ≠ some a := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    intro h
    exact ha (List.mem_of_getElem? (by simpa [p] using h))
  refine (mem_backEdges_iff p (hplen ▸ hqp) ⟨a, 1⟩).mpr ⟨hne, Nat.one_pos, ?_⟩
  dsimp only
  rw [dfaStep_eq_maxPrefixSuffixUpTo p q a]
  symm
  refine eq_maxPrefixSuffixUpTo_iff.mpr ⟨by omega, by omega, ⟨p.take q, by simp [p]⟩,
    fun k hgt _ hkp hsuf => ?_⟩
  have hdrop := List.suffix_iff_eq_drop.mp hsuf
  have h1 := congrArg (fun l => l[k - 1]?) hdrop
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at h1
  have hlen_rhs : (p.take q ++ [a]).length = q + 1 := by
    rw [List.length_append, List.length_take_of_le (hplen ▸ hqp), List.length_singleton]
  have hlen_lhs : (p.take k).length = k := List.length_take_of_le hkp
  have hk_le : k ≤ q + 1 := by have := hsuf.length_le; omega
  have hidx : (p.take q ++ [a]).length - (p.take k).length + (k - 1) = q := by omega
  rw [hidx, List.getElem?_append_right (by rw [List.length_take_of_le (hplen ▸ hqp)]),
    List.length_take_of_le (hplen ▸ hqp), Nat.sub_self] at h1
  obtain ⟨r, hr⟩ : ∃ r, k - 1 = r + 1 := ⟨k - 2, by omega⟩
  rw [hr] at h1
  exact ha (List.mem_of_getElem? (by simpa [p] using h1))

/-- Sharpness characterization (`[CrochemoreHancart1997]`, §6.3, Proposition 6.1, p. 426):
whenever the first letter `a` of `a :: rest` does not recur in `rest` (`a ∉ rest`), the automaton
attains the maximum `rest.length + 1` backward transitions (`totalBackEdges = |a :: rest|`). -/
theorem totalBackEdges_extremal {a : α} {rest : List α} (ha : a ∉ rest) :
    (build (a :: rest)).totalBackEdges = rest.length + 1 := by
  set p := a :: rest
  refine le_antisymm (totalBackEdges_le p) ?_
  have hge : ∀ q ∈ List.range' 1 (rest.length + 1), 1 ≤ ((build p).backEdges.getD q []).length := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hq
    exact List.length_pos_of_mem (mem_backEdges_extremal ha (by omega) (by omega))
  have hsum := List.sum_le_sum (l := List.range' 1 (rest.length + 1)) (f := fun _ => 1)
    (g := fun q => ((build p).backEdges.getD q []).length) hge
  simp only [List.map_const', List.sum_replicate_nat, mul_one, List.length_range'] at hsum
  rw [Automaton.totalBackEdges, pattern_build, List.range_eq_range', List.range'_succ,
    Nat.zero_add, List.map_cons, List.sum_cons]
  exact hsum.trans (Nat.le_add_left _ _)

/-- Sharpness of the `2|p|` total transition bound whenever `a ∉ rest` (`[CrochemoreHancart1997]`,
§6.3, Proposition 6.1, p. 426). -/
theorem totalNonzeroTransitions_extremal {a : α} {rest : List α} (ha : a ∉ rest) :
    (build (a :: rest)).totalNonzeroTransitions = 2 * (rest.length + 1) := by
  rw [Automaton.totalNonzeroTransitions, pattern_build, totalBackEdges_extremal ha]
  simp only [List.length_cons]
  omega

end SizeBounds

/-! ## Checked boundary witnesses -/

section Examples

-- Empty pattern boundary.
private example : findMatches ([] : List Nat) [0, 1, 2] = [0, 1, 2, 3] := by
  rw [findMatches, build_eq]
  decide

private example : (build ([] : List Nat)).totalNonzeroTransitions = 0 := by
  rw [build_eq]
  decide

-- Overlapping matches (`[0, 1, 0]` in `[0, 1, 0, 1, 0]`) and periodic pattern (`[0, 1, 0, 1]`).
private example : findMatches [0, 1, 0] [0, 1, 0, 1, 0] = [0, 2] := by
  rw [findMatches, build_eq]
  decide

private example : findMatches [0, 1, 0, 1] [0, 1, 0, 1, 0, 1] = [0, 2] := by
  rw [findMatches, build_eq]
  decide

private example : (build [0, 1, 0]).totalBackEdges = 3 := by
  rw [build_eq]
  decide

private example : (build [0, 1, 0, 1]).totalBackEdges = 3 := by
  rw [build_eq]
  decide

-- Unary pattern `[7, 7, 7]` has `0` non-accepting backward edges and `1` accepting self-loop.
private example : (build [7, 7, 7]).totalNonAcceptingBackEdges = 0 := by
  rw [build_eq]
  decide

private example : (build [7, 7, 7]).totalBackEdges = 1 := by
  rw [build_eq]
  decide

private example : findMatches [7, 7] [7, 7, 7, 7] = [0, 1, 2] := by
  rw [findMatches, build_eq]
  decide

-- Extremal pattern `[0, 1, 1, 1]` attains `totalBackEdges = 4` and `totalNonzeroTransitions = 8`.
private example : (build [0, 1, 1, 1]).totalBackEdges = 4 := by
  rw [build_eq]
  decide

private example : (build [0, 1, 1, 1]).totalNonzeroTransitions = 8 := by
  rw [build_eq]
  decide

-- Length-1 pattern over a unary alphabet `Unit` instantiates `totalBackEdges_extremal` (`() ∉ []`).
private example : (build [()]).totalBackEdges = 1 :=
  totalBackEdges_extremal List.not_mem_nil

private example : (build [()]).totalNonzeroTransitions = 2 := by
  rw [build_eq]
  decide

end Examples

end Cslib.Algorithms.Lean.SimonAutomaton
