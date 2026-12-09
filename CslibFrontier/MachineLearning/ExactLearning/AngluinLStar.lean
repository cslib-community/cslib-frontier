/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import Mathlib.Data.Set.Card

/-!
# Angluin's `L*` Exact Active Learning Algorithm for Regular Languages

This module formalizes Angluin's `L*` algorithm (*Learning Regular Sets from Queries and
Counterexamples*, Information and Computation 75(2):87–106, 1987) for exact active learning of
minimal deterministic finite automata from membership and equivalence queries,
building directly on Mathlib's `DFA` / `Language.leftQuotient` / `Language.toDFA` and the canonical
`DFA.IsReachable`, `DFA.IsReduced`, and `DFA.Iso` interfaces:

1. **Observation tables, domain bounds, and oracle locality**: prefix-closed `prefixes` (`S`) and
   suffix-closed `suffixes` (`E`), rows `row u = E.filter (fun e => T (u ++ e))`, row sets
   `rowSet`, extended domain `tableDomain = (S ∪ S·Σ)·E`, exact size ceiling
   `|tableDomain| ≤ (1 + |Σ|) · |S| · |E|`, extension monotonicity, and oracle locality showing
   rows and hypothesis languages depend only on entries inside `tableDomain`.
2. **Angluin's Theorem 1 (hypothesis DFA, consistency, minimality, and unique isomorphism)**:
   for any closed, consistent observation table `t`, `hypothesisDFA` evaluates every prefix `s ∈ S`
   to `row s`, is consistent with `t` on `(S ∪ S·Σ)·E`, is reachable and reduced, has state count
   at most that of any DFA consistent with `t`, and admits a unique `DFA.Iso` to any consistent DFA
   with at most `|rowSet|` states.
3. **Myhill–Nerode row cap and strict progress of table updates**: `myhillNerodeIndex L` bounds
   `|rowSet| ≤ n` for every table agreeing with a regular language `L`, while `closeWith`,
   `refineWith`, and `addCounterexample` preserve prefix/suffix closure, satisfy exact table-size
   bounds, and strictly increase `|rowSet|` across every repair step and every counterexample
   followed by repair (Angluin's Lemma 5).
4. **Full `L*` learner, correctness, and exact query complexity**: for any regular language `L`
   with Myhill–Nerode index `n` and any minimally adequate teacher `Teacher L`, `lstarRun`
   terminates and outputs a minimal hypothesis DFA `M = lstarHypothesis` satisfying
   `M.accepts = L`, `M.IsReachable`, `M.IsReduced`, a unique isomorphism `M.Iso L.toDFA`,
   `1 ≤ eqCount ≤ n`, `closeSteps + consSteps ≤ n - 1`, `|E| ≤ n`, `|S| ≤ n + (n - 1) * m`, and
   `|tableDomain| ≤ (1 + |Σ|) * (n + (n - 1) * m) * n`, where `m` is the maximum counterexample
   length returned by the teacher.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine true

namespace Cslib.MachineLearning.ExactLearning

universe u

/-! ## Section 1: Observation Tables, Domain Bounds, and Oracle Locality -/

/-- An observation table `(S, E, T)` over an alphabet `α`, with nonempty finite prefix-closed
prefix set `prefixes` (`S`), nonempty finite suffix-closed suffix set `suffixes` (`E`), and
Boolean entry function `table` (`T`). -/
public structure ObsTable (α : Type*) [DecidableEq α] where
  /-- Nonempty finite prefix-closed set of prefix words `S`. -/
  prefixes : Finset (List α)
  /-- Nonempty finite suffix-closed set of distinguishing suffix words `E`. -/
  suffixes : Finset (List α)
  /-- Boolean membership oracle / table entry function `T : List α → Bool`. -/
  table : List α → Bool
  nil_mem_prefixes : [] ∈ prefixes
  prefix_closed : ∀ u ∈ prefixes, ∀ p : List α, p <+: u → p ∈ prefixes
  nil_mem_suffixes : [] ∈ suffixes
  suffix_closed : ∀ e ∈ suffixes, ∀ s : List α, s <:+ e → s ∈ suffixes

namespace ObsTable

variable {α : Type*} [DecidableEq α]

/-- The row of a word `u` in an observation table `t`, represented as the finite set of
distinguishing suffixes `e ∈ t.suffixes` for which `t.table (u ++ e) = true`. -/
@[expose] public def row (t : ObsTable α) (u : List α) : Finset (List α) :=
  t.suffixes.filter (fun e => t.table (u ++ e))

/-- The finite set of distinct rows indexed by `t.prefixes`. -/
@[expose] public def rowSet (t : ObsTable α) : Finset (Finset (List α)) :=
  t.prefixes.image t.row

/-- The one-symbol extensions `S · Σ` of `t.prefixes`. -/
@[expose] public def extPrefixes [Fintype α] (t : ObsTable α) : Finset (List α) :=
  (t.prefixes ×ˢ (Finset.univ : Finset α)).image (fun p => p.fst ++ [p.snd])

/-- The full table entry domain `(S ∪ S · Σ) · E` accessed by `t`. -/
@[expose] public def tableDomain [Fintype α] (t : ObsTable α) : Finset (List α) :=
  ((t.prefixes ∪ t.extPrefixes) ×ˢ t.suffixes).image (fun p => p.fst ++ p.snd)

/-- An observation table `t` is closed if every one-symbol extension `s ++ [a]` of a prefix
`s ∈ t.prefixes` has its row already represented in `t.rowSet`. -/
@[expose] public def IsClosed (t : ObsTable α) : Prop :=
  ∀ s ∈ t.prefixes, ∀ a : α, t.row (s ++ [a]) ∈ t.rowSet

/-- An observation table `t` is consistent if any two prefixes in `t.prefixes` with equal rows
also have equal rows after appending any single alphabet symbol `a`. -/
@[expose] public def IsConsistent (t : ObsTable α) : Prop :=
  ∀ s₁ ∈ t.prefixes, ∀ s₂ ∈ t.prefixes,
    t.row s₁ = t.row s₂ → ∀ a : α, t.row (s₁ ++ [a]) = t.row (s₂ ++ [a])

/-- An observation table agrees with a language `L` if its entry function decides membership
in `L`. -/
@[expose] public def AgreesWith (t : ObsTable α) (L : Language α) : Prop :=
  ∀ w : List α, t.table w = true ↔ w ∈ L

/-- A DFA `M` is consistent with an observation table `t` if `M` agrees with `t.table` on every
word in `(S ∪ S · Σ) · E`. -/
public structure DFAConsistentWith {Q : Type*} (t : ObsTable α) (M : DFA α Q) : Prop where
  on_prefixes : ∀ s ∈ t.prefixes, ∀ e ∈ t.suffixes,
    s ++ e ∈ M.accepts ↔ t.table (s ++ e) = true
  on_extPrefixes : ∀ s ∈ t.prefixes, ∀ a : α, ∀ e ∈ t.suffixes,
    (s ++ [a]) ++ e ∈ M.accepts ↔ t.table ((s ++ [a]) ++ e) = true

/-- One observation table extends another if it has the same entry function and supersets of
prefixes and suffixes. -/
public structure Extends (t₁ t₂ : ObsTable α) : Prop where
  prefixes_subset : t₁.prefixes ⊆ t₂.prefixes
  suffixes_subset : t₁.suffixes ⊆ t₂.suffixes
  table_eq : t₁.table = t₂.table

/-- Table extension is reflexive. -/
public theorem extends_refl (t : ObsTable α) : t.Extends t :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl, rfl⟩

/-- Table extension is transitive. -/
public theorem extends_trans {t₁ t₂ t₃ : ObsTable α}
    (h₁₂ : t₁.Extends t₂) (h₂₃ : t₂.Extends t₃) : t₁.Extends t₃ :=
  ⟨h₁₂.prefixes_subset.trans h₂₃.prefixes_subset,
   h₁₂.suffixes_subset.trans h₂₃.suffixes_subset,
   h₁₂.table_eq.trans h₂₃.table_eq⟩

/-- Two words have identical rows in `t` if and only if `t.table` agrees on all their
concatenations with suffixes in `t.suffixes`. -/
public theorem row_eq_iff (t : ObsTable α) (u v : List α) :
    t.row u = t.row v ↔ ∀ e ∈ t.suffixes, t.table (u ++ e) = t.table (v ++ e) := by
  constructor
  · intro h e he
    have hmem : e ∈ t.row u ↔ e ∈ t.row v := by rw [h]
    simp only [row, Finset.mem_filter, he, true_and] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  · intro h
    ext e
    simp only [row, Finset.mem_filter]
    constructor
    · rintro ⟨he, ht⟩
      exact ⟨he, by rw [← h e he]; exact ht⟩
    · rintro ⟨he, ht⟩
      exact ⟨he, by rw [h e he]; exact ht⟩

/-- The empty suffix belongs to `t.row u` if and only if `t.table u = true`. -/
public theorem mem_row_nil_iff (t : ObsTable α) (u : List α) :
    [] ∈ t.row u ↔ t.table u = true := by
  simp only [row, Finset.mem_filter, t.nil_mem_suffixes, true_and, List.append_nil]

/-- The row set of any observation table is nonempty (it contains `t.row []`). -/
public theorem rowSet_nonempty (t : ObsTable α) : t.rowSet.Nonempty :=
  ⟨t.row [], Finset.mem_image_of_mem t.row t.nil_mem_prefixes⟩

/-- Every observation table has at least one distinct row. -/
public theorem one_le_card_rowSet (t : ObsTable α) : 1 ≤ t.rowSet.card :=
  Finset.card_pos.mpr t.rowSet_nonempty

/-- The number of distinct rows never exceeds the number of prefixes. -/
public theorem card_rowSet_le_card_prefixes (t : ObsTable α) :
    t.rowSet.card ≤ t.prefixes.card :=
  Finset.card_image_le

/-- The number of entries in `t.tableDomain = (S ∪ S · Σ) · E` is at most
`(1 + |Σ|) · |S| · |E|`. -/
public theorem card_tableDomain_le [Fintype α] (t : ObsTable α) :
    t.tableDomain.card ≤ (1 + Fintype.card α) * t.prefixes.card * t.suffixes.card := by
  have hExt : t.extPrefixes.card ≤ t.prefixes.card * Fintype.card α := by
    calc t.extPrefixes.card
        ≤ (t.prefixes ×ˢ (Finset.univ : Finset α)).card := Finset.card_image_le
      _ = t.prefixes.card * Fintype.card α := by
          rw [Finset.card_product, Finset.card_univ]
  have hUnion : (t.prefixes ∪ t.extPrefixes).card ≤ (1 + Fintype.card α) * t.prefixes.card := by
    calc (t.prefixes ∪ t.extPrefixes).card
        ≤ t.prefixes.card + t.extPrefixes.card := Finset.card_union_le _ _
      _ ≤ t.prefixes.card + t.prefixes.card * Fintype.card α := Nat.add_le_add_left hExt _
      _ = (1 + Fintype.card α) * t.prefixes.card := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  calc t.tableDomain.card
      ≤ ((t.prefixes ∪ t.extPrefixes) ×ˢ t.suffixes).card := Finset.card_image_le
    _ = (t.prefixes ∪ t.extPrefixes).card * t.suffixes.card := Finset.card_product _ _
    _ ≤ (1 + Fintype.card α) * t.prefixes.card * t.suffixes.card :=
        Nat.mul_le_mul_right _ hUnion

/-- Oracle locality for rows: if two tables share `suffixes` and their entry functions agree on
`t₁.tableDomain`, then every prefix or one-symbol extension in `t₁.prefixes ∪ t₁.extPrefixes` has
the exact same row in both tables. -/
public theorem row_congr_of_eqOn [Fintype α] {t₁ t₂ : ObsTable α}
    (hS : t₁.suffixes = t₂.suffixes)
    (hEq : ∀ w ∈ t₁.tableDomain, t₁.table w = t₂.table w)
    {u : List α} (hu : u ∈ t₁.prefixes ∪ t₁.extPrefixes) :
    t₁.row u = t₂.row u := by
  ext e
  simp only [row, Finset.mem_filter, ← hS]
  constructor
  · rintro ⟨he, ht⟩
    have hw : u ++ e ∈ t₁.tableDomain :=
      Finset.mem_image.mpr ⟨(u, e), Finset.mem_product.mpr ⟨hu, he⟩, rfl⟩
    exact ⟨he, by rw [← hEq (u ++ e) hw]; exact ht⟩
  · rintro ⟨he, ht⟩
    have hw : u ++ e ∈ t₁.tableDomain :=
      Finset.mem_image.mpr ⟨(u, e), Finset.mem_product.mpr ⟨hu, he⟩, rfl⟩
    exact ⟨he, by rw [hEq (u ++ e) hw]; exact ht⟩

private lemma inter_row_eq_of_extends {t₁ t₂ : ObsTable α} (h : t₁.Extends t₂) (u : List α) :
    t₂.row u ∩ t₁.suffixes = t₁.row u := by
  rcases h with ⟨_, hS, hT⟩
  ext e
  simp only [Finset.mem_inter, row, Finset.mem_filter, hT]
  constructor
  · rintro ⟨⟨_, ht⟩, he⟩
    exact ⟨he, ht⟩
  · rintro ⟨he, ht⟩
    exact ⟨⟨hS he, ht⟩, he⟩

/-- Extending an observation table never decreases its number of distinct rows. -/
public theorem card_rowSet_le_of_extends {t₁ t₂ : ObsTable α} (h : t₁.Extends t₂) :
    t₁.rowSet.card ≤ t₂.rowSet.card := by
  have hSub : t₁.rowSet ⊆ t₂.rowSet.image (fun r => r ∩ t₁.suffixes) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
    refine Finset.mem_image.mpr ⟨t₂.row s, ?_, inter_row_eq_of_extends h s⟩
    exact Finset.mem_image_of_mem t₂.row (h.prefixes_subset hs)
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

/-- Extending an observation table monotonically enlarges `tableDomain`. -/
public theorem tableDomain_subset_of_extends [Fintype α] {t₁ t₂ : ObsTable α}
    (h : t₁.Extends t₂) : t₁.tableDomain ⊆ t₂.tableDomain := by
  rcases h with ⟨hP, hS, _⟩
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨⟨u, e⟩, hue, rfl⟩
  rcases Finset.mem_product.mp hue with ⟨hu, he⟩
  refine Finset.mem_image.mpr ⟨(u, e), Finset.mem_product.mpr ⟨?_, hS he⟩, rfl⟩
  rcases Finset.mem_union.mp hu with hup | hue'
  · exact Finset.mem_union_left _ (hP hup)
  · rcases Finset.mem_image.mp hue' with ⟨⟨s, a⟩, hsa, rfl⟩
    rcases Finset.mem_product.mp hsa with ⟨hs, ha⟩
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.mpr ⟨(s, a), Finset.mem_product.mpr ⟨hP hs, ha⟩, rfl⟩

/-- Any DFA consistent with an extension `t₂` of `t₁` is also consistent with `t₁`. -/
public theorem dfaConsistentWith_of_extends {Q : Type*} {t₁ t₂ : ObsTable α} {M : DFA α Q}
    (h : t₁.Extends t₂) (hM : t₂.DFAConsistentWith M) : t₁.DFAConsistentWith M := by
  rcases h with ⟨hP, hS, hT⟩
  constructor
  · intro s hs e he
    rw [hT]
    exact hM.on_prefixes s (hP hs) e (hS he)
  · intro s hs a e he
    rw [hT]
    exact hM.on_extPrefixes s (hP hs) a e (hS he)

/-! ## Section 2: Angluin's Theorem 1 — Hypothesis DFA, Minimality, and Unique Isomorphism -/

/-- The hypothesis DFA `M(S, E, T)` constructed from a closed observation table `t`
(well-definedness of transitions across equal-row representatives requires `t.IsConsistent`),
with state set `↥t.rowSet`, start state `t.row []`, transitions `row s ↦ row (s ++ [a])`, and
accepting states `{ q | [] ∈ q }`. -/
@[expose] public noncomputable def hypothesisDFA (t : ObsTable α)
    (hClosed : t.IsClosed) : DFA α ↥t.rowSet where
  start := ⟨t.row [], Finset.mem_image_of_mem t.row t.nil_mem_prefixes⟩
  step := fun q a =>
    let hEx := Finset.mem_image.mp q.property
    let s := Classical.choose hEx
    ⟨t.row (s ++ [a]), hClosed s (Classical.choose_spec hEx).left a⟩
  accept := { q : ↥t.rowSet | [] ∈ q.val }

/-- The transition function of `hypothesisDFA` sends the row of any prefix `s ∈ t.prefixes` on
input symbol `a` to the row of `s ++ [a]`. -/
public theorem hypothesisDFA_step_eq (t : ObsTable α)
    (hClosed : t.IsClosed) (hCons : t.IsConsistent)
    {s : List α} (hs : s ∈ t.prefixes) (a : α) :
    ((t.hypothesisDFA hClosed).step
      ⟨t.row s, Finset.mem_image_of_mem t.row hs⟩ a).val = t.row (s ++ [a]) := by
  change t.row (Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem t.row hs)) ++ [a]) =
    t.row (s ++ [a])
  have hSpec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem t.row hs))
  exact hCons _ hSpec.left s hs hSpec.right a

/-- Angluin (1987), Lemma 1: for every prefix `s ∈ t.prefixes`, running `hypothesisDFA` on `s`
reaches the state `t.row s`. -/
public theorem hypothesisDFA_eval_prefix (t : ObsTable α)
    (hClosed : t.IsClosed) (hCons : t.IsConsistent)
    {s : List α} (hs : s ∈ t.prefixes) :
    ((t.hypothesisDFA hClosed).eval s).val = t.row s := by
  induction s using List.reverseRecOn with
  | nil =>
    rw [DFA.eval_nil]
    rfl
  | append_singleton u a ih =>
    have hu : u ∈ t.prefixes := t.prefix_closed (u ++ [a]) hs u (List.prefix_append u [a])
    have hEvalU : (t.hypothesisDFA hClosed).eval u =
        ⟨t.row u, Finset.mem_image_of_mem t.row hu⟩ := Subtype.ext (ih hu)
    rw [DFA.eval_append_singleton, hEvalU]
    exact t.hypothesisDFA_step_eq hClosed hCons hu a

/-- For every prefix `s ∈ t.prefixes` and symbol `a : α`, running `hypothesisDFA` on `s ++ [a]`
reaches the state `t.row (s ++ [a])`. -/
public theorem hypothesisDFA_eval_extPrefix (t : ObsTable α)
    (hClosed : t.IsClosed) (hCons : t.IsConsistent)
    {s : List α} (hs : s ∈ t.prefixes) (a : α) :
    ((t.hypothesisDFA hClosed).eval (s ++ [a])).val = t.row (s ++ [a]) := by
  have hEvalS : (t.hypothesisDFA hClosed).eval s =
      ⟨t.row s, Finset.mem_image_of_mem t.row hs⟩ :=
    Subtype.ext (t.hypothesisDFA_eval_prefix hClosed hCons hs)
  rw [DFA.eval_append_singleton, hEvalS]
  exact t.hypothesisDFA_step_eq hClosed hCons hs a

/-- Starting `hypothesisDFA` from any prefix state `t.row s` (`s ∈ t.prefixes`) and reading any
suffix `e ∈ t.suffixes` accepts if and only if `t.table (s ++ e) = true`. -/
public theorem hypothesisDFA_evalFrom_mem_accept_iff (t : ObsTable α)
    (hClosed : t.IsClosed) (hCons : t.IsConsistent)
    {e : List α} (he : e ∈ t.suffixes) :
    ∀ {s : List α} (hs : s ∈ t.prefixes),
      (t.hypothesisDFA hClosed).evalFrom
        ⟨t.row s, Finset.mem_image_of_mem t.row hs⟩ e ∈ (t.hypothesisDFA hClosed).accept ↔
        t.table (s ++ e) = true := by
  induction e with
  | nil =>
    intro s _
    rw [DFA.evalFrom_nil, List.append_nil]
    exact t.mem_row_nil_iff s
  | cons a e' ih =>
    intro s hs
    have he' : e' ∈ t.suffixes := t.suffix_closed (a :: e') he e' (List.suffix_cons a e')
    have hMem : t.row (s ++ [a]) ∈ t.rowSet := hClosed s hs a
    rcases Finset.mem_image.mp hMem with ⟨s', hs', hRowEq⟩
    have hStep : (t.hypothesisDFA hClosed).step
        ⟨t.row s, Finset.mem_image_of_mem t.row hs⟩ a =
        ⟨t.row s', Finset.mem_image_of_mem t.row hs'⟩ :=
      Subtype.ext ((t.hypothesisDFA_step_eq hClosed hCons hs a).trans hRowEq.symm)
    rw [DFA.evalFrom_cons, hStep, ih he' hs']
    have hEq := (t.row_eq_iff s' (s ++ [a])).mp hRowEq e' he'
    rw [hEq, List.append_assoc, List.singleton_append]

/-- Angluin (1987), Theorem 1 (Consistency): `hypothesisDFA` is consistent with the observation
table `t` on the entire domain `(S ∪ S · Σ) · E`. -/
public theorem hypothesisDFA_consistent (t : ObsTable α)
    (hClosed : t.IsClosed) (hCons : t.IsConsistent) :
    t.DFAConsistentWith (t.hypothesisDFA hClosed) := by
  constructor
  · intro s hs e he
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    have hEvalS : (t.hypothesisDFA hClosed).eval s =
        ⟨t.row s, Finset.mem_image_of_mem t.row hs⟩ :=
      Subtype.ext (t.hypothesisDFA_eval_prefix hClosed hCons hs)
    change (t.hypothesisDFA hClosed).evalFrom
      ((t.hypothesisDFA hClosed).eval s) e ∈ (t.hypothesisDFA hClosed).accept ↔ _
    rw [hEvalS]
    exact t.hypothesisDFA_evalFrom_mem_accept_iff hClosed hCons he hs
  · intro s hs a e he
    rcases Finset.mem_image.mp (hClosed s hs a) with ⟨s', hs', hRowEq⟩
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    have hEvalSA : (t.hypothesisDFA hClosed).eval (s ++ [a]) =
        ⟨t.row s', Finset.mem_image_of_mem t.row hs'⟩ :=
      Subtype.ext ((t.hypothesisDFA_eval_extPrefix hClosed hCons hs a).trans hRowEq.symm)
    change (t.hypothesisDFA hClosed).evalFrom
      ((t.hypothesisDFA hClosed).eval (s ++ [a])) e ∈
        (t.hypothesisDFA hClosed).accept ↔ _
    rw [hEvalSA, t.hypothesisDFA_evalFrom_mem_accept_iff hClosed hCons he hs']
    have hEq := (t.row_eq_iff s' (s ++ [a])).mp hRowEq e he
    rw [hEq]

/-- Every state of `hypothesisDFA` is reachable from its start state. -/
public theorem hypothesisDFA_isReachable (t : ObsTable α)
    (hClosed : t.IsClosed) (hCons : t.IsConsistent) :
    (t.hypothesisDFA hClosed).IsReachable := by
  intro q
  rcases Finset.mem_image.mp q.property with ⟨s, hs, hRow⟩
  refine ⟨s, Subtype.ext ?_⟩
  rw [t.hypothesisDFA_eval_prefix hClosed hCons hs, hRow]

/-- Distinct states of `hypothesisDFA` accept distinct suffix languages (`DFA.IsReduced`). -/
public theorem hypothesisDFA_isReduced (t : ObsTable α)
    (hClosed : t.IsClosed) (hCons : t.IsConsistent) :
    (t.hypothesisDFA hClosed).IsReduced := by
  intro q₁ q₂ hAcc
  rcases Finset.mem_image.mp q₁.property with ⟨s₁, hs₁, hRow₁⟩
  rcases Finset.mem_image.mp q₂.property with ⟨s₂, hs₂, hRow₂⟩
  have hq₁ : q₁ = ⟨t.row s₁, Finset.mem_image_of_mem t.row hs₁⟩ := Subtype.ext hRow₁.symm
  have hq₂ : q₂ = ⟨t.row s₂, Finset.mem_image_of_mem t.row hs₂⟩ := Subtype.ext hRow₂.symm
  apply Subtype.ext
  rw [← hRow₁, ← hRow₂, t.row_eq_iff]
  intro e he
  have hmem : e ∈ (t.hypothesisDFA hClosed).acceptsFrom q₁ ↔
      e ∈ (t.hypothesisDFA hClosed).acceptsFrom q₂ := by rw [hAcc]
  rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, hq₁, hq₂,
    t.hypothesisDFA_evalFrom_mem_accept_iff hClosed hCons he hs₁,
    t.hypothesisDFA_evalFrom_mem_accept_iff hClosed hCons he hs₂] at hmem
  exact Bool.eq_iff_iff.mpr hmem

private noncomputable def stateMap {Q : Type*} (t : ObsTable α) (M : DFA α Q)
    (q : ↥t.rowSet) : Q :=
  M.eval (Classical.choose (Finset.mem_image.mp q.property))

private lemma stateMap_injective {Q : Type*} {t : ObsTable α} {M : DFA α Q}
    (hM : t.DFAConsistentWith M) : Function.Injective (stateMap t M) := by
  intro q₁ q₂ hEq
  have h₁ := Classical.choose_spec (Finset.mem_image.mp q₁.property)
  have h₂ := Classical.choose_spec (Finset.mem_image.mp q₂.property)
  apply Subtype.ext
  rw [← h₁.right, ← h₂.right, t.row_eq_iff]
  intro e he
  have hAcc : Classical.choose (Finset.mem_image.mp q₁.property) ++ e ∈ M.accepts ↔
      Classical.choose (Finset.mem_image.mp q₂.property) ++ e ∈ M.accepts := by
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    change M.evalFrom (stateMap t M q₁) e ∈ M.accept ↔ M.evalFrom (stateMap t M q₂) e ∈ M.accept
    rw [hEq]
  rw [hM.on_prefixes _ h₁.left e he, hM.on_prefixes _ h₂.left e he] at hAcc
  exact Bool.eq_iff_iff.mpr hAcc

/-- Angluin (1987), Theorem 1 (Minimality): every finite DFA consistent with an observation table
`t` has at least `t.rowSet.card` states. -/
public theorem card_rowSet_le_of_consistent {Q : Type*} [Fintype Q]
    (t : ObsTable α) (M : DFA α Q) (hM : t.DFAConsistentWith M) :
    t.rowSet.card ≤ Fintype.card Q := by
  simpa only [Fintype.card_coe] using
    Fintype.card_le_of_injective (stateMap t M) (stateMap_injective hM)

private lemma row_eq_of_eval_eq_stateMap {Q : Type*} {t : ObsTable α} {M : DFA α Q}
    (hM : t.DFAConsistentWith M) {u : List α}
    (hu : ∀ e ∈ t.suffixes, u ++ e ∈ M.accepts ↔ t.table (u ++ e) = true)
    {q : ↥t.rowSet} (hEq : stateMap t M q = M.eval u) :
    q.val = t.row u := by
  have hq := Classical.choose_spec (Finset.mem_image.mp q.property)
  rw [← hq.right, t.row_eq_iff]
  intro e he
  have hAcc : Classical.choose (Finset.mem_image.mp q.property) ++ e ∈ M.accepts ↔
      u ++ e ∈ M.accepts := by
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    change M.evalFrom (stateMap t M q) e ∈ M.accept ↔ M.evalFrom (M.eval u) e ∈ M.accept
    rw [hEq]
  rw [hM.on_prefixes _ hq.left e he, hu e he] at hAcc
  exact Bool.eq_iff_iff.mpr hAcc

private noncomputable def isoOfCardLe {Q : Type*} [Fintype Q]
    (t : ObsTable α) (hClosed : t.IsClosed)
    (M : DFA α Q) (hM : t.DFAConsistentWith M) (hCard : Fintype.card Q ≤ t.rowSet.card) :
    (t.hypothesisDFA hClosed).Iso M := by
  have hInj : Function.Injective (stateMap t M) := stateMap_injective hM
  have hCardEq : Fintype.card ↥t.rowSet = Fintype.card Q := by
    rw [Fintype.card_coe]
    exact le_antisymm (t.card_rowSet_le_of_consistent M hM) hCard
  have hBij : Function.Bijective (stateMap t M) :=
    (Fintype.bijective_iff_injective_and_card (stateMap t M)).mpr ⟨hInj, hCardEq⟩
  let e : ↥t.rowSet ≃ Q := Equiv.ofBijective (stateMap t M) hBij
  refine ⟨e, ?_, ?_, ?_⟩
  · rcases hBij.right M.start with ⟨q₀, hq₀⟩
    have hRow : q₀.val = t.row [] :=
      row_eq_of_eval_eq_stateMap hM (hM.on_prefixes [] t.nil_mem_prefixes)
        (by rw [DFA.eval_nil]; exact hq₀)
    have hEqQ : q₀ = (t.hypothesisDFA hClosed).start := Subtype.ext hRow
    rw [← hEqQ]
    exact hq₀
  · intro q a
    have hq := Classical.choose_spec (Finset.mem_image.mp q.property)
    let s := Classical.choose (Finset.mem_image.mp q.property)
    rcases hBij.right (M.step (stateMap t M q) a) with ⟨q', hq'⟩
    have hEval : M.eval (s ++ [a]) = M.step (stateMap t M q) a :=
      DFA.eval_append_singleton M s a
    have hRow : q'.val = t.row (s ++ [a]) :=
      row_eq_of_eval_eq_stateMap hM (hM.on_extPrefixes s hq.left a) (hq'.trans hEval.symm)
    have hEqQ : q' = (t.hypothesisDFA hClosed).step q a := Subtype.ext hRow
    rw [← hEqQ]
    exact hq'
  · intro q
    have hq := Classical.choose_spec (Finset.mem_image.mp q.property)
    have hAcc := hM.on_prefixes _ hq.left [] t.nil_mem_suffixes
    rw [List.append_nil, DFA.mem_accepts] at hAcc
    change stateMap t M q ∈ M.accept ↔ [] ∈ q.val
    rw [← hq.right, t.mem_row_nil_iff]
    exact hAcc

/-- Angluin (1987), Theorem 1 (Unique Isomorphism): any finite DFA consistent with a closed,
consistent observation table `t` and having at most `t.rowSet.card` states is uniquely isomorphic
to `t.hypothesisDFA`. -/
public theorem existsUnique_iso_hypothesisDFA_of_card_le {Q : Type*} [Fintype Q]
    (t : ObsTable α) (hClosed : t.IsClosed) (hCons : t.IsConsistent)
    (M : DFA α Q) (hM : t.DFAConsistentWith M) (hCard : Fintype.card Q ≤ t.rowSet.card) :
    ∃! _e : (t.hypothesisDFA hClosed).Iso M, True := by
  refine ⟨isoOfCardLe t hClosed M hM hCard, trivial, ?_⟩
  intro iso _
  apply DFA.Iso.ext
  ext q
  rcases t.hypothesisDFA_isReachable hClosed hCons q with ⟨w, rfl⟩
  rw [DFA.eval, iso.map_evalFrom, iso.map_start,
    (isoOfCardLe t hClosed M hM hCard).map_evalFrom,
    (isoOfCardLe t hClosed M hM hCard).map_start]

/-- Oracle locality for `hypothesisDFA`: two closed tables with identical `prefixes` and `suffixes`
whose entry functions agree on `t₁.tableDomain`, with `t₁` consistent, yield hypothesis DFAs
accepting the exact same language. -/
public theorem hypothesisDFA_accepts_congr_of_eqOn [Fintype α] {t₁ t₂ : ObsTable α}
    (hP : t₁.prefixes = t₂.prefixes) (hS : t₁.suffixes = t₂.suffixes)
    (hEq : ∀ w ∈ t₁.tableDomain, t₁.table w = t₂.table w)
    (hC₁ : t₁.IsClosed) (hK₁ : t₁.IsConsistent) (hC₂ : t₂.IsClosed) :
    (t₁.hypothesisDFA hC₁).accepts = (t₂.hypothesisDFA hC₂).accepts := by
  have hK₂ : t₂.IsConsistent := by
    intro s₁ hs₁ s₂ hs₂ hRow a
    have hs₁' : s₁ ∈ t₁.prefixes := hP ▸ hs₁
    have hs₂' : s₂ ∈ t₁.prefixes := hP ▸ hs₂
    have hRow₁ : t₁.row s₁ = t₁.row s₂ := by
      rw [row_congr_of_eqOn hS hEq (Finset.mem_union_left _ hs₁'),
        row_congr_of_eqOn hS hEq (Finset.mem_union_left _ hs₂')]
      exact hRow
    have hE : ∀ s ∈ t₁.prefixes, s ++ [a] ∈ t₁.extPrefixes := fun s hs =>
      Finset.mem_image.mpr ⟨(s, a), Finset.mem_product.mpr ⟨hs, Finset.mem_univ a⟩, rfl⟩
    rw [← row_congr_of_eqOn hS hEq (Finset.mem_union_right _ (hE s₁ hs₁')),
      ← row_congr_of_eqOn hS hEq (Finset.mem_union_right _ (hE s₂ hs₂'))]
    exact hK₁ s₁ hs₁' s₂ hs₂' hRow₁ a
  have hRowSet : t₁.rowSet = t₂.rowSet := by
    ext r
    simp only [rowSet, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s, hP ▸ hs, (row_congr_of_eqOn hS hEq (Finset.mem_union_left _ hs)).symm⟩
    · rintro ⟨s, hs, rfl⟩
      have hs₁ : s ∈ t₁.prefixes := hP ▸ hs
      exact ⟨s, hs₁, row_congr_of_eqOn hS hEq (Finset.mem_union_left _ hs₁)⟩
  have hCons₁₂ : t₁.DFAConsistentWith (t₂.hypothesisDFA hC₂) := by
    have hM₂ := t₂.hypothesisDFA_consistent hC₂ hK₂
    constructor
    · intro s hs e he
      have hw : s ++ e ∈ t₁.tableDomain :=
        Finset.mem_image.mpr ⟨(s, e),
          Finset.mem_product.mpr ⟨Finset.mem_union_left _ hs, he⟩, rfl⟩
      rw [hEq (s ++ e) hw]
      exact hM₂.on_prefixes s (hP ▸ hs) e (hS ▸ he)
    · intro s hs a e he
      have hsa : s ++ [a] ∈ t₁.extPrefixes :=
        Finset.mem_image.mpr ⟨(s, a), Finset.mem_product.mpr ⟨hs, Finset.mem_univ a⟩, rfl⟩
      have hw : (s ++ [a]) ++ e ∈ t₁.tableDomain :=
        Finset.mem_image.mpr ⟨(s ++ [a], e),
          Finset.mem_product.mpr ⟨Finset.mem_union_right _ hsa, he⟩, rfl⟩
      rw [hEq ((s ++ [a]) ++ e) hw]
      exact hM₂.on_extPrefixes s (hP ▸ hs) a e (hS ▸ he)
  have hCard : Fintype.card ↥t₂.rowSet ≤ t₁.rowSet.card := by
    rw [Fintype.card_coe, hRowSet]
  rcases t₁.existsUnique_iso_hypothesisDFA_of_card_le hC₁ hK₁
      (t₂.hypothesisDFA hC₂) hCons₁₂ hCard with ⟨iso, _, _⟩
  exact iso.accepts_eq

end ObsTable

/-! ## Section 3: Myhill–Nerode Row Cap and Strict Progress of Table Updates -/

/-- The Myhill–Nerode index of a language `L`: the cardinality of its set of left quotients
`{ L.leftQuotient u | u : List α }`, equal to the state count of the unique minimal DFA for `L`
when `L` is regular. -/
@[expose] public noncomputable def myhillNerodeIndex {α : Type*} (L : Language α) : ℕ :=
  (Set.range L.leftQuotient).ncard

/-- Every regular language has positive Myhill–Nerode index (`≥ 1`). -/
public theorem myhillNerodeIndex_pos {α : Type*} {L : Language α} (hReg : L.IsRegular) :
    0 < myhillNerodeIndex L := by
  have hFin : (Set.range L.leftQuotient).Finite :=
    Language.isRegular_iff_finite_range_leftQuotient.mp hReg
  exact (Set.ncard_pos hFin).mpr ⟨L.leftQuotient [], Set.mem_range_self []⟩

private lemma isRegular_accepts_of_fintype {α Q : Type*} [Finite Q] (M : DFA α Q) :
    M.accepts.IsRegular := by
  have := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let M' : DFA α (Fin (Fintype.card Q)) :=
    { start := e M.start
      step := fun q a => e (M.step (e.symm q) a)
      accept := e.symm ⁻¹' M.accept }
  have hIso : M.Iso M' :=
    ⟨e, rfl, fun q a => by simp only [M', Equiv.symm_apply_apply],
     fun q => by simp only [M', Set.mem_preimage, Equiv.symm_apply_apply]⟩
  exact ⟨Fin (Fintype.card Q), inferInstance, M', hIso.accepts_eq.symm⟩

private lemma fintype_card_range_leftQuotient {α : Type*} {L : Language α}
    (hFin : (Set.range L.leftQuotient).Finite) [Fintype ↥(Set.range L.leftQuotient)] :
    Fintype.card ↥(Set.range L.leftQuotient) = myhillNerodeIndex L := by
  rw [myhillNerodeIndex, Set.ncard_eq_toFinset_card _ hFin, ← Fintype.card_coe hFin.toFinset]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => hFin.mem_toFinset.symm)

/-- The Myhill–Nerode index of `M.accepts` never exceeds the state count of `M`. -/
public theorem myhillNerodeIndex_le_card {α Q : Type*} [Fintype Q] (M : DFA α Q) :
    myhillNerodeIndex M.accepts ≤ Fintype.card Q := by
  have hFin : (Set.range M.accepts.leftQuotient).Finite :=
    Language.isRegular_iff_finite_range_leftQuotient.mp (isRegular_accepts_of_fintype M)
  let _ : Fintype ↥(Set.range M.accepts.leftQuotient) := hFin.fintype
  rw [← fintype_card_range_leftQuotient hFin]
  exact DFA.card_le_of_isReachable_isReduced M.accepts.toDFA M
    (Language.isReachable_toDFA _) (Language.isReduced_toDFA _) (Language.accepts_toDFA _)

/-- Any reachable, reduced finite DFA accepting `L` has state count equal to
`myhillNerodeIndex L`. -/
public theorem myhillNerodeIndex_eq_card_of_isReachable_isReduced {α Q : Type*} [Fintype Q]
    (M : DFA α Q) (hReach : M.IsReachable) (hRed : M.IsReduced) :
    Fintype.card Q = myhillNerodeIndex M.accepts := by
  have hFin : (Set.range M.accepts.leftQuotient).Finite :=
    Language.isRegular_iff_finite_range_leftQuotient.mp (isRegular_accepts_of_fintype M)
  let _ : Fintype ↥(Set.range M.accepts.leftQuotient) := hFin.fintype
  rcases DFA.existsUnique_iso_toDFA hReach hRed rfl with ⟨iso, _, _⟩
  rw [Fintype.card_congr iso.toEquiv]
  exact fintype_card_range_leftQuotient hFin

namespace ObsTable

variable {α : Type*} [DecidableEq α]

/-- Myhill–Nerode row cap: for any observation table `t` agreeing with a regular language `L`,
the number of distinct rows in `t` is at most `myhillNerodeIndex L`. -/
public theorem card_rowSet_le_myhillNerodeIndex {L : Language α}
    (hReg : L.IsRegular) (t : ObsTable α) (hAgr : t.AgreesWith L) :
    t.rowSet.card ≤ myhillNerodeIndex L := by
  have hFin : (Set.range L.leftQuotient).Finite :=
    Language.isRegular_iff_finite_range_leftQuotient.mp hReg
  let _ : Fintype ↥(Set.range L.leftQuotient) := hFin.fintype
  have hCons : t.DFAConsistentWith L.toDFA := by
    constructor
    · intro s _ e _
      rw [Language.accepts_toDFA]
      exact (hAgr (s ++ e)).symm
    · intro s _ a e _
      rw [Language.accepts_toDFA]
      exact (hAgr ((s ++ [a]) ++ e)).symm
  rw [← fintype_card_range_leftQuotient hFin]
  exact t.card_rowSet_le_of_consistent L.toDFA hCons

/-- The initial observation table `({[]}, {[]}, mq)` for `L*`. -/
@[expose] public def init (mq : List α → Bool) : ObsTable α where
  prefixes := {[]}
  suffixes := {[]}
  table := mq
  nil_mem_prefixes := Finset.mem_singleton_self []
  prefix_closed := by
    intro u hu p hp
    rw [Finset.mem_singleton.mp hu] at hp
    exact Finset.mem_singleton.mpr (List.prefix_nil.mp hp)
  nil_mem_suffixes := Finset.mem_singleton_self []
  suffix_closed := by
    intro e he s hs
    rw [Finset.mem_singleton.mp he] at hs
    exact Finset.mem_singleton.mpr (List.suffix_nil.mp hs)

omit [DecidableEq α] in
private lemma prefix_append_singleton_cases {s p : List α} {a : α} (hp : p <+: s ++ [a]) :
    p = s ++ [a] ∨ p <+: s := by
  rcases hp with ⟨r, hr⟩
  cases r using List.reverseRecOn with
  | nil =>
    left
    simpa only [List.append_nil] using hr
  | append_singleton r' b =>
    right
    refine ⟨r', ?_⟩
    have hRev : ((p ++ r') ++ [b]).reverse = (s ++ [a]).reverse := by
      rw [List.append_assoc, hr]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append] at hRev
    exact List.reverse_injective (by rw [List.reverse_append]; exact (List.cons.inj hRev).right)

/-- Closure update: insert `s ++ [a]` into `t.prefixes` (for `s ∈ t.prefixes`). -/
@[expose] public def closeWith (t : ObsTable α) (s : List α) (a : α) (hs : s ∈ t.prefixes) :
    ObsTable α where
  prefixes := insert (s ++ [a]) t.prefixes
  suffixes := t.suffixes
  table := t.table
  nil_mem_prefixes := Finset.mem_insert_of_mem t.nil_mem_prefixes
  prefix_closed := by
    intro u hu p hp
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · rcases prefix_append_singleton_cases hp with rfl | hps
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (t.prefix_closed s hs p hps)
    · exact Finset.mem_insert_of_mem (t.prefix_closed u hu' p hp)
  nil_mem_suffixes := t.nil_mem_suffixes
  suffix_closed := t.suffix_closed

/-- `closeWith` extends the table `t`. -/
public theorem closeWith_extends (t : ObsTable α) (s : List α) (a : α) (hs : s ∈ t.prefixes) :
    t.Extends (t.closeWith s a hs) :=
  ⟨Finset.subset_insert _ _, Finset.Subset.rfl, rfl⟩

/-- Adding an unclosed extension `s ++ [a]` increases `prefixes.card` by exactly `1`. -/
public theorem closeWith_card_prefixes (t : ObsTable α) {s : List α} (hs : s ∈ t.prefixes)
    {a : α} (hNot : t.row (s ++ [a]) ∉ t.rowSet) :
    (t.closeWith s a hs).prefixes.card = t.prefixes.card + 1 := by
  have hNotMem : s ++ [a] ∉ t.prefixes := fun hMem =>
    hNot (Finset.mem_image_of_mem t.row hMem)
  exact Finset.card_insert_of_notMem hNotMem

/-- Adding an unclosed extension `s ++ [a]` increases `rowSet.card` by exactly `1`. -/
public theorem closeWith_card_rowSet (t : ObsTable α) {s : List α} (hs : s ∈ t.prefixes)
    {a : α} (hNot : t.row (s ++ [a]) ∉ t.rowSet) :
    (t.closeWith s a hs).rowSet.card = t.rowSet.card + 1 := by
  have hEq : (t.closeWith s a hs).rowSet = insert (t.row (s ++ [a])) t.rowSet := by
    change (insert (s ++ [a]) t.prefixes).image t.row = insert (t.row (s ++ [a])) t.rowSet
    exact Finset.image_insert t.row (s ++ [a]) t.prefixes
  rw [hEq]
  exact Finset.card_insert_of_notMem hNot

omit [DecidableEq α] in
private lemma suffix_cons_cases {a : α} {e s : List α} (hs : s <:+ a :: e) :
    s = a :: e ∨ s <:+ e := by
  rcases hs with ⟨r, hr⟩
  cases r with
  | nil =>
    left
    simpa only [List.nil_append] using hr
  | cons b r' =>
    right
    exact ⟨r', (List.cons.inj hr).right⟩

/-- Consistency update: insert `a :: e` into `t.suffixes` (for `e ∈ t.suffixes`). -/
@[expose] public def refineWith (t : ObsTable α) (a : α) (e : List α) (he : e ∈ t.suffixes) :
    ObsTable α where
  prefixes := t.prefixes
  suffixes := insert (a :: e) t.suffixes
  table := t.table
  nil_mem_prefixes := t.nil_mem_prefixes
  prefix_closed := t.prefix_closed
  nil_mem_suffixes := Finset.mem_insert_of_mem t.nil_mem_suffixes
  suffix_closed := by
    intro u hu s hs
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · rcases suffix_cons_cases hs with rfl | hse
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (t.suffix_closed e he s hse)
    · exact Finset.mem_insert_of_mem (t.suffix_closed u hu' s hs)

/-- `refineWith` extends the table `t`. -/
public theorem refineWith_extends (t : ObsTable α) (a : α) (e : List α) (he : e ∈ t.suffixes) :
    t.Extends (t.refineWith a e he) :=
  ⟨Finset.Subset.rfl, Finset.subset_insert _ _, rfl⟩

/-- Adding an inconsistency-witnessing suffix `a :: e` increases `suffixes.card` by exactly `1`. -/
public theorem refineWith_card_suffixes (t : ObsTable α)
    {s₁ s₂ : List α} (hRow : t.row s₁ = t.row s₂)
    {a : α} {e : List α} (he : e ∈ t.suffixes)
    (hDiff : t.table ((s₁ ++ [a]) ++ e) ≠ t.table ((s₂ ++ [a]) ++ e)) :
    (t.refineWith a e he).suffixes.card = t.suffixes.card + 1 := by
  have hNotMem : a :: e ∉ t.suffixes := by
    intro hMem
    have hEq := (t.row_eq_iff s₁ s₂).mp hRow (a :: e) hMem
    rw [← List.singleton_append, ← List.append_assoc, ← List.append_assoc] at hEq
    exact hDiff hEq
  exact Finset.card_insert_of_notMem hNotMem

/-- Adding an inconsistency-witnessing suffix `a :: e` strictly increases `rowSet.card`. -/
public theorem refineWith_card_rowSet_gt (t : ObsTable α)
    {s₁ s₂ : List α} (hs₁ : s₁ ∈ t.prefixes) (hs₂ : s₂ ∈ t.prefixes)
    (hRow : t.row s₁ = t.row s₂) {a : α} {e : List α} (he : e ∈ t.suffixes)
    (hDiff : t.table ((s₁ ++ [a]) ++ e) ≠ t.table ((s₂ ++ [a]) ++ e)) :
    t.rowSet.card < (t.refineWith a e he).rowSet.card := by
  let t' := t.refineWith a e he
  have hExt : t.Extends t' := t.refineWith_extends a e he
  have hNewDiff : t'.row s₁ ≠ t'.row s₂ := by
    intro hEq
    have hAE : a :: e ∈ t'.suffixes := Finset.mem_insert_self (a :: e) t.suffixes
    have hVal := (t'.row_eq_iff s₁ s₂).mp hEq (a :: e) hAE
    change t.table (s₁ ++ a :: e) = t.table (s₂ ++ a :: e) at hVal
    rw [← List.singleton_append, ← List.append_assoc, ← List.append_assoc] at hVal
    exact hDiff hVal
  have hMem₂ : t'.row s₂ ∈ t'.rowSet := Finset.mem_image_of_mem t'.row hs₂
  have hSub : t.rowSet ⊆ (t'.rowSet.erase (t'.row s₂)).image (fun r => r ∩ t.suffixes) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
    by_cases hEq₂ : t'.row s = t'.row s₂
    · refine Finset.mem_image.mpr ⟨t'.row s₁, ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨hNewDiff, Finset.mem_image_of_mem t'.row hs₁⟩
      · calc t'.row s₁ ∩ t.suffixes
            = t.row s₁ := inter_row_eq_of_extends hExt s₁
          _ = t.row s₂ := hRow
          _ = t'.row s₂ ∩ t.suffixes := (inter_row_eq_of_extends hExt s₂).symm
          _ = t'.row s ∩ t.suffixes := by rw [hEq₂]
          _ = t.row s := inter_row_eq_of_extends hExt s
    · refine Finset.mem_image.mpr ⟨t'.row s, ?_, inter_row_eq_of_extends hExt s⟩
      exact Finset.mem_erase.mpr ⟨hEq₂, Finset.mem_image_of_mem t'.row hs⟩
  have hEraseCard : (t'.rowSet.erase (t'.row s₂)).card + 1 = t'.rowSet.card :=
    Finset.card_erase_add_one hMem₂
  have hLe : t.rowSet.card ≤ (t'.rowSet.erase (t'.row s₂)).card :=
    (Finset.card_le_card hSub).trans Finset.card_image_le
  change t.rowSet.card < t'.rowSet.card
  omega

/-- Counterexample update: add `c` and all its prefixes (`c.inits`) to `t.prefixes`. -/
@[expose] public def addCounterexample (t : ObsTable α) (c : List α) : ObsTable α where
  prefixes := t.prefixes ∪ c.inits.toFinset
  suffixes := t.suffixes
  table := t.table
  nil_mem_prefixes := Finset.mem_union_left _ t.nil_mem_prefixes
  prefix_closed := by
    intro u hu p hp
    rcases Finset.mem_union.mp hu with hup | huc
    · exact Finset.mem_union_left _ (t.prefix_closed u hup p hp)
    · have huc' : u <+: c := (List.mem_inits u c).mp (List.mem_toFinset.mp huc)
      have hpc : p ∈ c.inits.toFinset :=
        List.mem_toFinset.mpr ((List.mem_inits p c).mpr (hp.trans huc'))
      exact Finset.mem_union_right _ hpc
  nil_mem_suffixes := t.nil_mem_suffixes
  suffix_closed := t.suffix_closed

/-- `addCounterexample` extends the table `t`. -/
public theorem addCounterexample_extends (t : ObsTable α) (c : List α) :
    t.Extends (t.addCounterexample c) :=
  ⟨Finset.subset_union_left, Finset.Subset.rfl, rfl⟩

/-- After adding counterexample `c`, `c` itself belongs to the prefix set. -/
public theorem mem_prefixes_addCounterexample (t : ObsTable α) (c : List α) :
    c ∈ (t.addCounterexample c).prefixes :=
  Finset.mem_union_right _ (List.mem_toFinset.mpr ((List.mem_inits c c).mpr (List.prefix_refl c)))

/-- Adding a counterexample `c` and all its prefixes adds at most `c.length` new prefixes
(because `[]` is already in `t.prefixes`). -/
public theorem addCounterexample_card_prefixes_le (t : ObsTable α) (c : List α) :
    (t.addCounterexample c).prefixes.card ≤ t.prefixes.card + c.length := by
  let P := c.inits.toFinset
  have hNilP : [] ∈ P :=
    List.mem_toFinset.mpr ((List.mem_inits [] c).mpr (List.nil_prefix))
  have hUnion : t.prefixes ∪ P = t.prefixes ∪ P.erase [] := by
    ext w
    simp only [Finset.mem_union, Finset.mem_erase]
    by_cases hw : w = []
    · subst hw
      simp only [t.nil_mem_prefixes, true_or]
    · exact ⟨fun h => h.elim Or.inl (fun hp => Or.inr ⟨hw, hp⟩),
        fun h => h.elim Or.inl (fun hp => Or.inr hp.right)⟩
  have hEraseCard : (P.erase []).card + 1 = P.card := Finset.card_erase_add_one hNilP
  have hPCard : P.card ≤ c.length + 1 := by
    calc P.card ≤ c.inits.length := List.toFinset_card_le c.inits
      _ = c.length + 1 := List.length_inits c
  have hLe : (t.prefixes ∪ P).card ≤ t.prefixes.card + (P.erase []).card := by
    rw [hUnion]
    exact Finset.card_union_le t.prefixes (P.erase [])
  change (t.prefixes ∪ P).card ≤ t.prefixes.card + c.length
  omega

/-- Angluin (1987), Lemma 5 (Counterexample Progress): if `t` is closed, consistent, and agrees
with `L`, `c` is a counterexample distinguishing `(t.hypothesisDFA hC).accepts` from `L`, and
`t'` is any closed, consistent extension of `t.addCounterexample c`, then `t'` has strictly more
distinct rows than `t`. -/
public theorem rowSet_card_lt_of_counterexample {L : Language α}
    (t t' : ObsTable α) (hAgr : t.AgreesWith L)
    (hC : t.IsClosed) (hK : t.IsConsistent)
    (hC' : t'.IsClosed) (hK' : t'.IsConsistent)
    {c : List α} (hCE : c ∈ (t.hypothesisDFA hC).accepts ↔ c ∉ L)
    (hExt : (t.addCounterexample c).Extends t') :
    t.rowSet.card < t'.rowSet.card := by
  have hExtBase : t.Extends t' := ObsTable.extends_trans (t.addCounterexample_extends c) hExt
  by_contra hNotLt
  have hCardLe : Fintype.card ↥t'.rowSet ≤ t.rowSet.card := by
    rw [Fintype.card_coe]
    omega
  have hConsBase : t.DFAConsistentWith (t'.hypothesisDFA hC') :=
    t.dfaConsistentWith_of_extends hExtBase (t'.hypothesisDFA_consistent hC' hK')
  rcases t.existsUnique_iso_hypothesisDFA_of_card_le hC hK
      (t'.hypothesisDFA hC') hConsBase hCardLe with ⟨iso, _, _⟩
  have hAccEq : (t.hypothesisDFA hC).accepts = (t'.hypothesisDFA hC').accepts :=
    iso.accepts_eq
  have hcMem : c ∈ t'.prefixes := hExt.prefixes_subset (t.mem_prefixes_addCounterexample c)
  have hcAcc' : c ∈ (t'.hypothesisDFA hC').accepts ↔ c ∈ L := by
    have h1 := (t'.hypothesisDFA_consistent hC' hK').on_prefixes c hcMem [] t'.nil_mem_suffixes
    rw [List.append_nil, ← hExtBase.table_eq] at h1
    exact h1.trans (hAgr c)
  rw [hAccEq] at hCE
  exact iff_not_self (hcAcc'.symm.trans hCE)

end ObsTable

/-! ## Section 4: Minimally Adequate Teacher, `L*` Learner, Correctness, and Query Bounds -/

/-- A Minimally Adequate Teacher (MAT) for a language `L : Language α`, answering membership
queries (`mq`) and equivalence queries (`eq`) on arbitrary finite-state DFAs over `α`. -/
public structure Teacher {α : Type u} (L : Language α) where
  /-- Membership query oracle returning `true` iff the queried word belongs to `L`. -/
  mq : List α → Bool
  mq_spec : ∀ w : List α, mq w = true ↔ w ∈ L
  /-- Equivalence query oracle returning `none` if `M.accepts = L`, or `some c` for a
  counterexample `c`. -/
  eq : ∀ {Q : Type u} [Fintype Q], DFA α Q → Option (List α)
  eq_none : ∀ {Q : Type u} [Fintype Q] (M : DFA α Q), eq M = none → M.accepts = L
  eq_some : ∀ {Q : Type u} [Fintype Q] (M : DFA α Q) (c : List α),
    eq M = some c → (c ∈ M.accepts ↔ c ∉ L)

private lemma exists_mem_xor_of_ne {α : Type*} {A B : Set α} (h : A ≠ B) :
    ∃ w, (w ∈ A ∧ w ∉ B) ∨ (w ∈ B ∧ w ∉ A) := by
  by_contra hAll
  apply h
  ext w
  constructor
  · intro hw
    by_contra hwB
    exact hAll ⟨w, Or.inl ⟨hw, hwB⟩⟩
  · intro hw
    by_contra hwA
    exact hAll ⟨w, Or.inr ⟨hw, hwA⟩⟩

/-- Every language admits a Minimally Adequate Teacher. -/
public theorem Teacher.nonempty {α : Type u} (L : Language α) :
    Nonempty (Teacher L) := by
  classical
  refine ⟨⟨fun w => decide (w ∈ L), fun w => decide_eq_true_iff,
    fun M => if h : M.accepts = L then none
      else some (Classical.choose (exists_mem_xor_of_ne h)), ?_, ?_⟩⟩
  · intro Q _ M hEq
    by_cases h : M.accepts = L
    · exact h
    · simp only [dite_eq_right h, reduceCtorEq] at hEq
  · intro Q _ M c hEq
    by_cases h : M.accepts = L
    · simp only [dite_eq_left h, reduceCtorEq] at hEq
    · simp only [dite_eq_right h, Option.some.injEq] at hEq
      subst hEq
      have hXor := Classical.choose_spec (exists_mem_xor_of_ne h)
      rcases hXor with ⟨hM, hL⟩ | ⟨hL, hM⟩
      · exact ⟨fun _ => hL, fun _ => hM⟩
      · exact ⟨fun hm => absurd hm hM, fun hl => absurd hL hl⟩

/-- Execution state of Angluin's `L*` learner, recording the current observation table, counts of
closure and consistency repairs, and the list of counterexamples returned by the teacher. -/
public structure LStarState (α : Type*) [DecidableEq α] where
  /-- Current observation table `(S, E, T)`. -/
  table : ObsTable α
  /-- Cumulative number of closure repair steps performed. -/
  closeSteps : ℕ
  /-- Cumulative number of consistency repair steps performed. -/
  consSteps : ℕ
  /-- List of counterexamples returned by the teacher so far. -/
  counterexamples : List (List α)

/-- Maximum word length in a list of words (`0` if the list is empty). -/
@[expose] public def maxWordLen {α : Type*} (ws : List (List α)) : ℕ :=
  ws.foldr (fun w acc => max w.length acc) 0

/-- The total number of equivalence queries issued in a completed `L*` run: one per
counterexample plus the final accepting equivalence query. -/
@[expose] public def LStarState.eqCount {α : Type*} [DecidableEq α] (st : LStarState α) : ℕ :=
  st.counterexamples.length + 1

private lemma sum_length_le_mul_maxWordLen {α : Type*} (ws : List (List α)) :
    (ws.map List.length).sum ≤ ws.length * maxWordLen ws := by
  induction ws with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, le_rfl]
  | cons w rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, maxWordLen, List.foldr_cons]
    have h1 : w.length ≤ max w.length (maxWordLen rest) := le_max_left _ _
    have h2 : maxWordLen rest ≤ max w.length (maxWordLen rest) := le_max_right _ _
    have h3 : rest.length * maxWordLen rest ≤
        rest.length * max w.length (maxWordLen rest) := Nat.mul_le_mul_left _ h2
    calc w.length + (rest.map List.length).sum
        ≤ max w.length (maxWordLen rest) + rest.length * maxWordLen rest :=
          Nat.add_le_add h1 ih
      _ ≤ max w.length (maxWordLen rest) + rest.length * max w.length (maxWordLen rest) :=
          Nat.add_le_add_left h3 _
      _ = (rest.length + 1) * max w.length (maxWordLen rest) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private structure LStarTableInv {α : Type*} [DecidableEq α] (L : Language α)
    (st : LStarState α) : Prop where
  agrees : st.table.AgreesWith L
  prefixes_card : st.table.prefixes.card ≤
    1 + st.closeSteps + (st.counterexamples.map List.length).sum
  suffixes_card : st.table.suffixes.card = 1 + st.consSteps
  row_progress : 1 + st.closeSteps + st.consSteps ≤ st.table.rowSet.card

private structure LStarRepairSpec {α : Type*} [DecidableEq α] (L : Language α)
    (st res : LStarState α) : Prop where
  isClosed : res.table.IsClosed
  isConsistent : res.table.IsConsistent
  agrees : res.table.AgreesWith L
  extends_table : st.table.Extends res.table
  counterexamples_eq : res.counterexamples = st.counterexamples

private structure LStarRunSpec {α : Type*} [DecidableEq α] (L : Language α)
    (res : LStarState α) : Prop where
  isClosed : res.table.IsClosed
  isConsistent : res.table.IsConsistent
  inv : LStarTableInv L res
  ce_lt_rows : res.counterexamples.length < res.table.rowSet.card
  accepts_eq : (res.table.hypothesisDFA isClosed).accepts = L

/-- Inner repair loop of `L*`: repeatedly closes unclosed one-symbol extensions and resolves
consistency violations until the observation table is both closed and consistent. -/
@[expose] public noncomputable def lstarRepair {α : Type*} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (st : LStarState α)
    (hAgr : st.table.AgreesWith L) : LStarState α :=
  @dite _ st.table.IsClosed (Classical.propDecidable _) (fun _hClosed =>
    @dite _ st.table.IsConsistent (Classical.propDecidable _) (fun _ => st) (fun hCons =>
      have hEx : ∃ s₁, s₁ ∈ st.table.prefixes ∧ ∃ s₂, s₂ ∈ st.table.prefixes ∧
          st.table.row s₁ = st.table.row s₂ ∧ ∃ a : α, ∃ e, e ∈ st.table.suffixes ∧
            st.table.table ((s₁ ++ [a]) ++ e) ≠ st.table.table ((s₂ ++ [a]) ++ e) := by
        by_contra hAll
        exact hCons fun s₁ hs₁ s₂ hs₂ hEq a => (st.table.row_eq_iff _ _).mpr fun e he => by
          by_contra hNe
          exact hAll ⟨s₁, hs₁, s₂, hs₂, hEq, a, e, he, hNe⟩
      let s₁ := Classical.choose hEx
      let h1 := Classical.choose_spec hEx
      let s₂ := Classical.choose h1.right
      let h2 := Classical.choose_spec h1.right
      let h3 := h2.right
      let a := Classical.choose h3.right
      let h4 := Classical.choose_spec h3.right
      let e := Classical.choose h4
      let h5 := Classical.choose_spec h4
      let st' : LStarState α :=
        { table := st.table.refineWith a e h5.left
          closeSteps := st.closeSteps
          consSteps := st.consSteps + 1
          counterexamples := st.counterexamples }
      lstarRepair hReg st' hAgr)) (fun hClosed =>
    have hEx : ∃ s, s ∈ st.table.prefixes ∧
        ∃ a : α, st.table.row (s ++ [a]) ∉ st.table.rowSet := by
      by_contra hAll
      exact hClosed fun s hs a => by
        by_contra hNot
        exact hAll ⟨s, hs, a, hNot⟩
    let s := Classical.choose hEx
    let h1 := Classical.choose_spec hEx
    let a := Classical.choose h1.right
    let st' : LStarState α :=
      { table := st.table.closeWith s a h1.left
        closeSteps := st.closeSteps + 1
        consSteps := st.consSteps
        counterexamples := st.counterexamples }
    lstarRepair hReg st' hAgr)
termination_by myhillNerodeIndex L - st.table.rowSet.card
decreasing_by
  · have hGt : st.table.rowSet.card < (st.table.refineWith a e h5.left).rowSet.card :=
      st.table.refineWith_card_rowSet_gt h1.left h2.left h3.left h5.left h5.right
    have hCap : (st.table.refineWith a e h5.left).rowSet.card ≤ myhillNerodeIndex L :=
      (st.table.refineWith a e h5.left).card_rowSet_le_myhillNerodeIndex hReg hAgr
    exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hGt hCap) hGt
  · have hNot : st.table.row (s ++ [a]) ∉ st.table.rowSet := Classical.choose_spec h1.right
    have hGt : st.table.rowSet.card < (st.table.closeWith s a h1.left).rowSet.card := by
      rw [st.table.closeWith_card_rowSet h1.left hNot]
      exact Nat.lt_succ_self _
    have hCap : (st.table.closeWith s a h1.left).rowSet.card ≤ myhillNerodeIndex L :=
      (st.table.closeWith s a h1.left).card_rowSet_le_myhillNerodeIndex hReg hAgr
    exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hGt hCap) hGt

private lemma lstarRepair_spec {α : Type*} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (st : LStarState α) (hAgr : st.table.AgreesWith L) :
    LStarRepairSpec L st (lstarRepair hReg st hAgr) := by
  induction st, hAgr using lstarRepair.induct (hReg := hReg) with
  | case1 st hAgr hClosed hCons =>
    rw [lstarRepair]
    simp only [dite_eq_left hClosed, dite_eq_left hCons]
    exact ⟨hClosed, hCons, hAgr, ObsTable.extends_refl _, rfl⟩
  | case2 st hAgr hClosed hCons hEx h1 h2 h3 a h4 e h5 st' ih =>
    rw [lstarRepair]
    simp only [dite_eq_left hClosed, dite_eq_right hCons]
    exact ⟨ih.isClosed, ih.isConsistent, ih.agrees,
      ObsTable.extends_trans (st.table.refineWith_extends a e h5.left) ih.extends_table,
      ih.counterexamples_eq⟩
  | case3 st hAgr hClosed hEx s h1 a st' ih =>
    rw [lstarRepair]
    simp only [dite_eq_right hClosed]
    exact ⟨ih.isClosed, ih.isConsistent, ih.agrees,
      ObsTable.extends_trans (st.table.closeWith_extends s a h1.left) ih.extends_table,
      ih.counterexamples_eq⟩

/-- The table output by `lstarRepair` is closed. -/
public theorem lstarRepair_isClosed {α : Type*} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (st : LStarState α) (hAgr : st.table.AgreesWith L) :
    (lstarRepair hReg st hAgr).table.IsClosed :=
  (lstarRepair_spec hReg st hAgr).isClosed

/-- The table output by `lstarRepair` is consistent. -/
public theorem lstarRepair_isConsistent {α : Type*} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (st : LStarState α) (hAgr : st.table.AgreesWith L) :
    (lstarRepair hReg st hAgr).table.IsConsistent :=
  (lstarRepair_spec hReg st hAgr).isConsistent

/-- The table output by `lstarRepair` still agrees with `L`. -/
public theorem lstarRepair_agreesWith {α : Type*} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (st : LStarState α) (hAgr : st.table.AgreesWith L) :
    (lstarRepair hReg st hAgr).table.AgreesWith L :=
  (lstarRepair_spec hReg st hAgr).agrees

/-- The table output by `lstarRepair` extends the input table. -/
public theorem lstarRepair_extends {α : Type*} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (st : LStarState α) (hAgr : st.table.AgreesWith L) :
    st.table.Extends (lstarRepair hReg st hAgr).table :=
  (lstarRepair_spec hReg st hAgr).extends_table

private lemma lstarRepair_inv {α : Type*} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (st : LStarState α) (hAgr : st.table.AgreesWith L)
    (hInv : LStarTableInv L st) :
    LStarTableInv L (lstarRepair hReg st hAgr) := by
  induction st, hAgr using lstarRepair.induct (hReg := hReg) with
  | case1 st hAgr hClosed hCons =>
    rw [lstarRepair]
    simp only [dite_eq_left hClosed, dite_eq_left hCons]
    exact hInv
  | case2 st hAgr hClosed hCons hEx h1 h2 h3 a h4 e h5 st' ih =>
    rw [lstarRepair]
    simp only [dite_eq_left hClosed, dite_eq_right hCons]
    apply ih
    refine ⟨hInv.agrees, hInv.prefixes_card, ?_, ?_⟩
    · simp only [st']
      rw [st.table.refineWith_card_suffixes h3.left h5.left h5.right, hInv.suffixes_card]
      omega
    · have hGt : st.table.rowSet.card < (st.table.refineWith a e h5.left).rowSet.card :=
        st.table.refineWith_card_rowSet_gt h1.left h2.left h3.left h5.left h5.right
      have hProg := hInv.row_progress
      simp only [st']
      omega
  | case3 st hAgr hClosed hEx s h1 a st' ih =>
    rw [lstarRepair]
    simp only [dite_eq_right hClosed]
    apply ih
    have hNot : st.table.row (s ++ [a]) ∉ st.table.rowSet := Classical.choose_spec h1.right
    refine ⟨hInv.agrees, ?_, hInv.suffixes_card, ?_⟩
    · simp only [st']
      rw [st.table.closeWith_card_prefixes h1.left hNot]
      have hP := hInv.prefixes_card
      omega
    · simp only [st']
      rw [st.table.closeWith_card_rowSet h1.left hNot]
      have hProg := hInv.row_progress
      omega

/-- Outer equivalence-query loop of `L*`: queries `teacher.eq` on the current hypothesis DFA,
terminating on `none` and otherwise adding all prefixes of the counterexample and repairing the
observation table. -/
@[expose] public noncomputable def lstarLoop {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L)
    (st : LStarState α) (hAgr : st.table.AgreesWith L)
    (hClosed : st.table.IsClosed) (_hCons : st.table.IsConsistent) : LStarState α :=
  match _hEq : teacher.eq (st.table.hypothesisDFA hClosed) with
  | none => st
  | some c =>
    let st₁ : LStarState α :=
      { table := st.table.addCounterexample c
        closeSteps := st.closeSteps
        consSteps := st.consSteps
        counterexamples := c :: st.counterexamples }
    let st₂ := lstarRepair hReg st₁ hAgr
    lstarLoop hReg teacher st₂
      (lstarRepair_agreesWith hReg st₁ hAgr)
      (lstarRepair_isClosed hReg st₁ hAgr)
      (lstarRepair_isConsistent hReg st₁ hAgr)
termination_by myhillNerodeIndex L - st.table.rowSet.card
decreasing_by
  have hCE : c ∈ (st.table.hypothesisDFA hClosed).accepts ↔ c ∉ L :=
    teacher.eq_some _ c _hEq
  have hGt : st.table.rowSet.card < st₂.table.rowSet.card :=
    ObsTable.rowSet_card_lt_of_counterexample st.table st₂.table hAgr hClosed _hCons
      (lstarRepair_isClosed hReg st₁ hAgr) (lstarRepair_isConsistent hReg st₁ hAgr)
      hCE (lstarRepair_extends hReg st₁ hAgr)
  have hCap : st₂.table.rowSet.card ≤ myhillNerodeIndex L :=
    st₂.table.card_rowSet_le_myhillNerodeIndex hReg (lstarRepair_agreesWith hReg st₁ hAgr)
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hGt hCap) hGt

/-- Full execution of Angluin's `L*` algorithm starting from `({[]}, {[]}, teacher.mq)`. -/
@[expose] public noncomputable def lstarRun {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) : LStarState α :=
  let stInit : LStarState α :=
    { table := ObsTable.init teacher.mq
      closeSteps := 0
      consSteps := 0
      counterexamples := [] }
  let st₀ := lstarRepair hReg stInit teacher.mq_spec
  lstarLoop hReg teacher st₀
    (lstarRepair_agreesWith hReg stInit teacher.mq_spec)
    (lstarRepair_isClosed hReg stInit teacher.mq_spec)
    (lstarRepair_isConsistent hReg stInit teacher.mq_spec)

private lemma lstarLoop_spec {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L)
    (st : LStarState α) (hAgr : st.table.AgreesWith L)
    (hClosed : st.table.IsClosed) (hCons : st.table.IsConsistent)
    (hInv : LStarTableInv L st) (hCEBound : st.counterexamples.length < st.table.rowSet.card) :
    LStarRunSpec L (lstarLoop hReg teacher st hAgr hClosed hCons) := by
  induction st, hAgr, hClosed, hCons using lstarLoop.induct (hReg := hReg) (teacher := teacher) with
  | case1 st hAgr hClosed hCons hEq =>
    rw [lstarLoop]
    split
    · exact ⟨hClosed, hCons, hInv, hCEBound, teacher.eq_none _ hEq⟩
    · rename_i c hEq'
      rw [hEq] at hEq'
      cases hEq'
  | case2 st hAgr hClosed hCons c hEq st₁ st₂ ih =>
    rw [lstarLoop]
    split
    · rename_i hEq'
      rw [hEq] at hEq'
      cases hEq'
    · rename_i c' hEq'
      have hc : c' = c := Option.some.inj (hEq'.symm.trans hEq)
      subst c'
      have hSpec := lstarRepair_spec hReg st₁ hAgr
      have hInv₁ : LStarTableInv L st₁ := by
        refine ⟨hInv.agrees, ?_, hInv.suffixes_card, ?_⟩
        · have hAdd := st.table.addCounterexample_card_prefixes_le c
          have hP := hInv.prefixes_card
          simp only [st₁, List.map_cons, List.sum_cons]
          omega
        · exact hInv.row_progress.trans
            (ObsTable.card_rowSet_le_of_extends (st.table.addCounterexample_extends c))
      have hInv₂ : LStarTableInv L st₂ := lstarRepair_inv hReg st₁ hAgr hInv₁
      have hCE : c ∈ (st.table.hypothesisDFA hClosed).accepts ↔ c ∉ L :=
        teacher.eq_some _ c hEq
      have hGt : st.table.rowSet.card < st₂.table.rowSet.card :=
        ObsTable.rowSet_card_lt_of_counterexample st.table st₂.table hAgr hClosed hCons
          hSpec.isClosed hSpec.isConsistent hCE hSpec.extends_table
      have hCEBound₂ : st₂.counterexamples.length < st₂.table.rowSet.card := by
        rw [hSpec.counterexamples_eq]
        simp only [st₁, List.length_cons]
        omega
      exact ih hInv₂ hCEBound₂

private lemma lstarRun_spec {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    LStarRunSpec L (lstarRun hReg teacher) := by
  let stInit : LStarState α :=
    { table := ObsTable.init teacher.mq
      closeSteps := 0
      consSteps := 0
      counterexamples := [] }
  have hInvInit : LStarTableInv L stInit := by
    refine ⟨teacher.mq_spec, ?_, ?_, ?_⟩
    · simp only [stInit, ObsTable.init, Finset.card_singleton, List.map_nil, List.sum_nil,
        Nat.add_zero, le_rfl]
    · simp only [stInit, ObsTable.init, Finset.card_singleton, Nat.add_zero]
    · simp only [stInit, Nat.add_zero]
      exact stInit.table.one_le_card_rowSet
  let st₀ := lstarRepair hReg stInit teacher.mq_spec
  have hSpec₀ := lstarRepair_spec hReg stInit teacher.mq_spec
  have hInv₀ : LStarTableInv L st₀ := lstarRepair_inv hReg stInit teacher.mq_spec hInvInit
  have hCE₀ : st₀.counterexamples.length < st₀.table.rowSet.card := by
    rw [hSpec₀.counterexamples_eq]
    simp only [stInit, List.length_nil]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one st₀.table.one_le_card_rowSet
  exact lstarLoop_spec hReg teacher st₀ hSpec₀.agrees hSpec₀.isClosed hSpec₀.isConsistent
    hInv₀ hCE₀

/-- The final observation table produced by `lstarRun` is closed. -/
public theorem lstarRun_isClosed {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarRun hReg teacher).table.IsClosed :=
  (lstarRun_spec hReg teacher).isClosed

/-- The final observation table produced by `lstarRun` is consistent. -/
public theorem lstarRun_isConsistent {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarRun hReg teacher).table.IsConsistent :=
  (lstarRun_spec hReg teacher).isConsistent

/-- The final observation table produced by `lstarRun` agrees with `L`. -/
public theorem lstarRun_agreesWith {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarRun hReg teacher).table.AgreesWith L :=
  (lstarRun_spec hReg teacher).inv.agrees

/-- The hypothesis DFA output by Angluin's `L*` learner on `(hReg, teacher)`. -/
@[expose] public noncomputable def lstarHypothesis {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    DFA α ↥(lstarRun hReg teacher).table.rowSet :=
  (lstarRun hReg teacher).table.hypothesisDFA (lstarRun_isClosed hReg teacher)

/-- Correctness of `L*`: the learned hypothesis DFA accepts the exact target language `L`. -/
public theorem lstarHypothesis_accepts {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarHypothesis hReg teacher).accepts = L :=
  (lstarRun_spec hReg teacher).accepts_eq

/-- The learned hypothesis DFA is reachable. -/
public theorem lstarHypothesis_isReachable {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarHypothesis hReg teacher).IsReachable :=
  (lstarRun hReg teacher).table.hypothesisDFA_isReachable
    (lstarRun_isClosed hReg teacher) (lstarRun_isConsistent hReg teacher)

/-- The learned hypothesis DFA is reduced. -/
public theorem lstarHypothesis_isReduced {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarHypothesis hReg teacher).IsReduced :=
  (lstarRun hReg teacher).table.hypothesisDFA_isReduced
    (lstarRun_isClosed hReg teacher) (lstarRun_isConsistent hReg teacher)

/-- The learned hypothesis DFA is uniquely isomorphic to the canonical Myhill–Nerode minimal DFA
`L.toDFA`. -/
public theorem lstarHypothesis_existsUnique_iso_toDFA {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    ∃! _e : (lstarHypothesis hReg teacher).Iso L.toDFA, True :=
  DFA.existsUnique_iso_toDFA
    (lstarHypothesis_isReachable hReg teacher)
    (lstarHypothesis_isReduced hReg teacher)
    (lstarHypothesis_accepts hReg teacher)

/-- The final observation table has row count equal to `myhillNerodeIndex L`. -/
public theorem lstarRun_card_rowSet_eq {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarRun hReg teacher).table.rowSet.card = myhillNerodeIndex L := by
  have hEq := myhillNerodeIndex_eq_card_of_isReachable_isReduced
    (lstarHypothesis hReg teacher)
    (lstarHypothesis_isReachable hReg teacher)
    (lstarHypothesis_isReduced hReg teacher)
  rw [lstarHypothesis_accepts hReg teacher, Fintype.card_coe] at hEq
  exact hEq

/-- Equivalence query bound: `L*` issues at least `1` and at most `n = myhillNerodeIndex L`
equivalence queries. -/
public theorem lstarRun_eqCount_bounds {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    1 ≤ (lstarRun hReg teacher).eqCount ∧
      (lstarRun hReg teacher).eqCount ≤ myhillNerodeIndex L := by
  have hCE := (lstarRun_spec hReg teacher).ce_lt_rows
  have hRow := lstarRun_card_rowSet_eq hReg teacher
  rw [LStarState.eqCount]
  omega

/-- The total number of closure and consistency repairs across the entire `L*` run is at most
`n - 1`. -/
public theorem lstarRun_repairSteps_le {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarRun hReg teacher).closeSteps + (lstarRun hReg teacher).consSteps ≤
      myhillNerodeIndex L - 1 := by
  have hProg := (lstarRun_spec hReg teacher).inv.row_progress
  have hRow := lstarRun_card_rowSet_eq hReg teacher
  omega

/-- The final suffix set `E` has size at most `n = myhillNerodeIndex L`. -/
public theorem lstarRun_card_suffixes_le {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarRun hReg teacher).table.suffixes.card ≤ myhillNerodeIndex L := by
  have hSuf := (lstarRun_spec hReg teacher).inv.suffixes_card
  have hRep := lstarRun_repairSteps_le hReg teacher
  have hPos := myhillNerodeIndex_pos hReg
  omega

/-- The final prefix set `S` has size at most `n + (n - 1) * m`, where `n = myhillNerodeIndex L`
and `m` is the maximum length of any counterexample returned by the teacher. -/
public theorem lstarRun_card_prefixes_le {α : Type u} [DecidableEq α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarRun hReg teacher).table.prefixes.card ≤
      myhillNerodeIndex L +
        (myhillNerodeIndex L - 1) * maxWordLen (lstarRun hReg teacher).counterexamples := by
  have hPref := (lstarRun_spec hReg teacher).inv.prefixes_card
  have hRep := lstarRun_repairSteps_le hReg teacher
  have hPos := myhillNerodeIndex_pos hReg
  have hEq := (lstarRun_eqCount_bounds hReg teacher).right
  have hCECount : (lstarRun hReg teacher).counterexamples.length ≤ myhillNerodeIndex L - 1 := by
    rw [LStarState.eqCount] at hEq
    omega
  have hSum : ((lstarRun hReg teacher).counterexamples.map List.length).sum ≤
      (myhillNerodeIndex L - 1) * maxWordLen (lstarRun hReg teacher).counterexamples :=
    (sum_length_le_mul_maxWordLen _).trans (Nat.mul_le_mul_right _ hCECount)
  omega

/-- Exact table-domain bound of `L*`: the final table domain `(S ∪ S · Σ) · E` (which contains
every earlier table domain by `tableDomain_subset_of_extends`) has cardinality at most
`(1 + |Σ|) * (n + (n - 1) * m) * n`. -/
public theorem lstarRun_card_tableDomain_le {α : Type u} [DecidableEq α] [Fintype α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    (lstarRun hReg teacher).table.tableDomain.card ≤
      (1 + Fintype.card α) *
        (myhillNerodeIndex L +
          (myhillNerodeIndex L - 1) * maxWordLen (lstarRun hReg teacher).counterexamples) *
        myhillNerodeIndex L := by
  set st := lstarRun hReg teacher
  have hDom := st.table.card_tableDomain_le
  have hPref := lstarRun_card_prefixes_le hReg teacher
  have hSuf := lstarRun_card_suffixes_le hReg teacher
  calc st.table.tableDomain.card
      ≤ (1 + Fintype.card α) * st.table.prefixes.card * st.table.suffixes.card := hDom
    _ ≤ (1 + Fintype.card α) *
          (myhillNerodeIndex L +
            (myhillNerodeIndex L - 1) * maxWordLen st.counterexamples) *
          myhillNerodeIndex L :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hPref) hSuf

/-- Angluin (1987), Main Theorem (`L*` Exact Active Learning of Regular Languages):
for every regular language `L` over a finite alphabet `α` with Myhill–Nerode index `n` and any
minimally adequate teacher `teacher : Teacher L`, `L*` terminates and returns a minimal DFA
`M = lstarHypothesis hReg teacher` accepting `L`, uniquely isomorphic to `L.toDFA`, using at most
`n` equivalence queries and a final table domain `(S ∪ S · Σ) · E` (which contains every earlier
table domain by `tableDomain_subset_of_extends`) of cardinality at most
`(1 + |Σ|) * (n + (n - 1) * m) * n`, where `m` is the maximum counterexample length returned by
`teacher`. -/
public theorem lstar_exact_learning_theorem {α : Type u} [DecidableEq α] [Fintype α]
    {L : Language α} (hReg : L.IsRegular) (teacher : Teacher L) :
    let st := lstarRun hReg teacher
    let M := lstarHypothesis hReg teacher
    let n := myhillNerodeIndex L
    let m := maxWordLen st.counterexamples
    M.accepts = L ∧ M.IsReachable ∧ M.IsReduced ∧
      (∃! _e : M.Iso L.toDFA, True) ∧
      (1 ≤ st.eqCount ∧ st.eqCount ≤ n) ∧
      st.table.tableDomain.card ≤ (1 + Fintype.card α) * (n + (n - 1) * m) * n :=
  ⟨lstarHypothesis_accepts hReg teacher,
   lstarHypothesis_isReachable hReg teacher,
   lstarHypothesis_isReduced hReg teacher,
   lstarHypothesis_existsUnique_iso_toDFA hReg teacher,
   lstarRun_eqCount_bounds hReg teacher,
   lstarRun_card_tableDomain_le hReg teacher⟩

end Cslib.MachineLearning.ExactLearning
