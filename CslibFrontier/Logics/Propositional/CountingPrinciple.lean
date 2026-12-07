/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.FinRange
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Odd-set `MOD₂` Counting Principle (`Count₂`)

This module formalizes the propositional **odd-set `MOD₂` Counting Principle** `Count₂(m)`
(`Cslib.Logic.PL.CNF.countTwo m`) [Ajtai1990], [BeameEtAl1996]: the CNF asserting that a set of
`m` vertices (`Fin m`) can be partitioned into disjoint unordered pairs (a perfect matching on the
complete graph `K_m`).

Undirected edges are represented concretely without `Quotient`/`Sym2` overhead as ordered pairs
`CountEdge m := {e : Fin m × Fin m // e.1 < e.2}`, with symmetric edge lookup `countEdgeOfNe`.
For every vertex `u : Fin m`, `CNF.atLeastOneClause u` asserts that `u` is matched to at least one
distinct vertex `v ≠ u`, and for distinct `v < w` (both `≠ u`), `CNF.atMostOneClause u v w` asserts
that `u` is not matched to both `v` and `w`.

`CNF.countTwo m` is satisfiable if and only if `Even m` (`CNF.satisfiable_countTwo_iff`):
* For odd `m = 2 * n + 1`, any satisfying assignment induces a fixed-point-free involution on
  `Fin (2 * n + 1)`, which is impossible (`CNF.not_satisfiable_countTwo`).
* For even `m = 2 * k`, pairing `2 * i` with `2 * i + 1` satisfies every clause
  (`CNF.satisfiable_countTwo_two_mul`).

## Main definitions

* `Cslib.Logic.PL.CountEdge`: undirected edges `{e : Fin m × Fin m // e.1 < e.2}` on `m` vertices.
* `Cslib.Logic.PL.countEdgeOfNe`: symmetric edge lookup for distinct vertices `u ≠ v`.
* `Cslib.Logic.PL.CNF.atLeastOneClause`, `Cslib.Logic.PL.CNF.atMostOneClause`: the matching
  clauses of `Count₂(m)`.
* `Cslib.Logic.PL.CNF.countTwo`: the `Count₂(m)` CNF formula.

## Main results

* `Cslib.Logic.PL.countEdgeOfNe_comm`, `Cslib.Logic.PL.countEdgeOfNe_eq_iff`: symmetry and
  characterization of undirected edge lookup.
* `Cslib.Logic.PL.CNF.mem_countTwo`, `Cslib.Logic.PL.CNF.eval_countTwo_eq_true_iff`: clause
  membership and semantic characterization of `CNF.countTwo m`.
* `Cslib.Logic.PL.CNF.not_satisfiable_countTwo`: unsatisfiability of `Count₂(2n + 1)`.
* `Cslib.Logic.PL.CNF.satisfiable_countTwo_two_mul`,
  `Cslib.Logic.PL.CNF.satisfiable_countTwo_iff`: satisfiability of `Count₂(m)` iff `Even m`.

## References

* [M. Ajtai, *Parity and the Pigeonhole Principle*][Ajtai1990]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
-/

public section

namespace Cslib.Logic.PL

open Finset

/-- Canonical undirected edge variable on `m` vertices (`Fin m`): ordered pairs
`{e : Fin m × Fin m // e.1 < e.2}`. -/
abbrev CountEdge (m : ℕ) : Type :=
  {e : Fin m × Fin m // e.1 < e.2}

/-- Smaller endpoint of an undirected edge `e : CountEdge m`. -/
abbrev CountEdge.fst {m : ℕ} (e : CountEdge m) : Fin m := e.val.1

/-- Larger endpoint of an undirected edge `e : CountEdge m`. -/
abbrev CountEdge.snd {m : ℕ} (e : CountEdge m) : Fin m := e.val.2

/-- Symmetric undirected edge lookup for distinct vertices `u ≠ v`. -/
@[expose] def countEdgeOfNe {m : ℕ} (u v : Fin m) (h : u ≠ v) : CountEdge m :=
  if hlt : u < v then ⟨(u, v), hlt⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- `countEdgeOfNe` is symmetric in its two distinct endpoints. -/
theorem countEdgeOfNe_comm {m : ℕ} {u v : Fin m} (h : u ≠ v) :
    countEdgeOfNe u v h = countEdgeOfNe v u h.symm := by
  unfold countEdgeOfNe
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hnot : ¬ v < u := not_lt.mpr hlt.le
    simp only [hlt, hnot, ↓reduceDIte]
  · have hnot : ¬ u < v := not_lt.mpr hgt.le
    simp only [hgt, hnot, ↓reduceDIte]

/-- Equality of `countEdgeOfNe` values means the two unordered vertex pairs coincide. -/
theorem countEdgeOfNe_eq_iff {m : ℕ} {u₁ v₁ u₂ v₂ : Fin m} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    countEdgeOfNe u₁ v₁ h₁ = countEdgeOfNe u₂ v₂ h₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  unfold countEdgeOfNe
  rcases lt_or_gt_of_ne h₁ with h1 | h1 <;> rcases lt_or_gt_of_ne h₂ with h2 | h2
  · have hn1 : ¬ v₁ < u₁ := not_lt.mpr h1.le
    have hn2 : ¬ v₂ < u₂ := not_lt.mpr h2.le
    simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨rfl, rfl⟩)
      · exact h
      · exact absurd h2 hn1
  · have hn2 : ¬ u₂ < v₂ := not_lt.mpr h2.le
    simp only [h1, hn2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd h1 hn2
      · exact ⟨rfl, rfl⟩
  · have hn1 : ¬ u₁ < v₁ := not_lt.mpr h1.le
    simp only [hn1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd h2 hn1
      · exact ⟨rfl, rfl⟩
  · have hn1 : ¬ u₁ < v₁ := not_lt.mpr h1.le
    have hn2 : ¬ u₂ < v₂ := not_lt.mpr h2.le
    simp only [hn1, hn2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact absurd h2 (not_lt.mpr h1.le)

/-- `countEdgeOfNe u v h` equals an edge `e` iff `{u, v} = {e.fst, e.snd}`. -/
theorem countEdgeOfNe_eq_edge_iff {m : ℕ} {u v : Fin m} (h : u ≠ v) (e : CountEdge m) :
    countEdgeOfNe u v h = e ↔ (u = e.fst ∧ v = e.snd) ∨ (u = e.snd ∧ v = e.fst) := by
  have he : e = countEdgeOfNe e.fst e.snd e.property.ne := by
    simp [countEdgeOfNe, e.property]
  conv_lhs => rw [he]
  exact countEdgeOfNe_eq_iff h e.property.ne

/-- Rewriting `countEdgeOfNe` on the canonical endpoints of an edge `e` recovers `e`. -/
@[simp] theorem countEdgeOfNe_edge {m : ℕ} (e : CountEdge m) :
    countEdgeOfNe e.fst e.snd e.property.ne = e := by
  simp [countEdgeOfNe, e.property]

namespace CNF

variable {m : ℕ}

/-- The **at-least-one clause** for vertex `u : Fin m`: `u` is matched to some distinct `v ≠ u`. -/
@[expose] def atLeastOneClause (u : Fin m) : Clause (CountEdge m) :=
  (List.finRange m).filterMap fun v =>
    if h : u ≠ v then some (countEdgeOfNe u v h, true) else none

/-- The **at-most-one clause** for vertex `u` and distinct partners `v`, `w` (`u ≠ v`, `u ≠ w`):
`u` is not simultaneously matched to both `v` and `w`. -/
@[expose] def atMostOneClause (u v w : Fin m) (huv : u ≠ v) (huw : u ≠ w) : Clause (CountEdge m) :=
  [(countEdgeOfNe u v huv, false), (countEdgeOfNe u w huw, false)]

/-- **The odd-set `MOD₂` Counting Principle `Count₂(m)`** [Ajtai1990], [BeameEtAl1996]: every
vertex `u : Fin m` is matched to at least one distinct partner, and no vertex is matched to two
distinct partners `v < w`. -/
@[expose] def countTwo (m : ℕ) : CNF (CountEdge m) :=
  (List.finRange m).map atLeastOneClause ++
    (List.finRange m).flatMap fun u =>
      (List.finRange m).flatMap fun v =>
        (List.finRange m).filterMap fun w =>
          if h : v < w ∧ u ≠ v ∧ u ≠ w then
            let ⟨_, huv, huw⟩ := h
            some (atMostOneClause u v w huv huw)
          else none

/-- The clauses of `CNF.countTwo m` are the vertex at-least-one clauses and the pairwise
at-most-one clauses. -/
theorem mem_countTwo {c : Clause (CountEdge m)} :
    c ∈ countTwo m ↔
      (∃ u : Fin m, c = atLeastOneClause u) ∨
      ∃ (u v w : Fin m) (_ : v < w) (huv : u ≠ v) (huw : u ≠ w),
        c = atMostOneClause u v w huv huw := by
  simp only [countTwo, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨u, v, w, hw⟩)
    · exact Or.inl ⟨u, rfl⟩
    · split_ifs at hw with h
      · injection hw with hc
        exact Or.inr ⟨u, v, w, h.1, h.2.1, h.2.2, hc.symm⟩
  · rintro (⟨u, rfl⟩ | ⟨u, v, w, _, huv, huw, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · refine Or.inr ⟨u, v, w, ?_⟩
      have h : v < w ∧ u ≠ v ∧ u ≠ w := ⟨by assumption, huv, huw⟩
      simp [h]

/-- `atLeastOneClause u` evaluates to `true` under `σ` iff some edge incident to `u` is `true`. -/
@[simp] theorem eval_atLeastOneClause (σ : CountEdge m → Bool) (u : Fin m) :
    (atLeastOneClause u).eval σ = true ↔
      ∃ (v : Fin m) (h : u ≠ v), σ (countEdgeOfNe u v h) = true := by
  rw [atLeastOneClause, Clause.eval_eq_true_iff]
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨⟨e, b⟩, ⟨v, hv⟩, heval⟩
    split_ifs at hv with hne
    · injection hv with hpair
      injection hpair with he hb
      subst he; subst hb
      exact ⟨v, hne, by simpa using heval⟩
  · rintro ⟨v, hne, hv⟩
    exact ⟨(countEdgeOfNe u v hne, true), ⟨v, by simp [hne]⟩, by simp [hv]⟩

/-- `atMostOneClause u v w huv huw` evaluates to `true` under `σ` iff at least one of the two edges
incident to `u` is `false`. -/
@[simp] theorem eval_atMostOneClause (σ : CountEdge m → Bool) {u v w : Fin m}
    (huv : u ≠ v) (huw : u ≠ w) :
    (atMostOneClause u v w huv huw).eval σ = true ↔
      σ (countEdgeOfNe u v huv) = false ∨ σ (countEdgeOfNe u w huw) = false := by
  simp [atMostOneClause]

/-- **Semantics of `Count₂(m)`**: an assignment satisfies `CNF.countTwo m` iff every vertex `u`
has a unique matched partner `v ≠ u` with `σ (countEdgeOfNe u v _) = true`. -/
theorem eval_countTwo_eq_true_iff (σ : CountEdge m → Bool) :
    (countTwo m).eval σ = true ↔
      (∀ u : Fin m, ∃ (v : Fin m) (h : u ≠ v), σ (countEdgeOfNe u v h) = true) ∧
      (∀ (u v w : Fin m) (huv : u ≠ v) (huw : u ≠ w),
        σ (countEdgeOfNe u v huv) = true → σ (countEdgeOfNe u w huw) = true → v = w) := by
  rw [eval_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun u => (eval_atLeastOneClause σ u).mp (h _ (mem_countTwo.mpr (Or.inl ⟨u, rfl⟩))),
      fun u v w huv huw hv hw => by_contra fun hvw => ?_⟩
    rcases lt_or_gt_of_ne hvw with hlt | hgt
    · have hcl := (eval_atMostOneClause σ huv huw).mp
        (h _ (mem_countTwo.mpr (Or.inr ⟨u, v, w, hlt, huv, huw, rfl⟩)))
      rw [hv, hw] at hcl; simp at hcl
    · have hcl := (eval_atMostOneClause σ huw huv).mp
        (h _ (mem_countTwo.mpr (Or.inr ⟨u, w, v, hgt, huw, huv, rfl⟩)))
      rw [hv, hw] at hcl; simp at hcl
  · rintro ⟨hlo, hhi⟩ c hc
    rcases mem_countTwo.mp hc with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
    · exact (eval_atLeastOneClause σ u).mpr (hlo u)
    · rw [eval_atMostOneClause]
      by_contra hboth
      push Not at hboth
      have hv : σ (countEdgeOfNe u v huv) = true := by
        cases h : σ (countEdgeOfNe u v huv) <;> simp_all
      have hw : σ (countEdgeOfNe u w huw) = true := by
        cases h : σ (countEdgeOfNe u w huw) <;> simp_all
      exact hvw.ne (hhi u v w huv huw hv hw)

/-- Any fixed-point-free involution on `Fin m` forces `Even m` (the active matched edges partition
`Fin m` into disjoint 2-element sets). -/
private theorem even_of_fixedPointFree_involution {m : ℕ} (f : Fin m → Fin m)
    (hne : ∀ u, f u ≠ u) (hinv : ∀ u, f (f u) = u) : Even m := by
  let E : Finset (CountEdge m) := Finset.univ.filter fun e => f e.val.1 = e.val.2
  have hunion : (Finset.univ : Finset (Fin m)) = E.biUnion fun e => {e.val.1, e.val.2} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      true_iff]
    rcases lt_or_gt_of_ne (hne u) with hlt | hgt
    · refine ⟨⟨(f u, u), hlt⟩, ?_, Or.inr rfl⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hinv u]
    · refine ⟨⟨(u, f u), hgt⟩, ?_, Or.inl rfl⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdisj :
      Set.PairwiseDisjoint (E : Set (CountEdge m)) fun e => ({e.val.1,
          e.val.2} : Finset (Fin m)) := by
    intro e₁ he₁ e₂ he₂ hneE
    have hf1 : f e₁.val.1 = e₁.val.2 := (Finset.mem_filter.mp he₁).2
    have hf2 : f e₂.val.1 = e₂.val.2 := (Finset.mem_filter.mp he₂).2
    have hf1' : f e₁.val.2 = e₁.val.1 := by rw [← hf1, hinv]
    have hf2' : f e₂.val.2 = e₂.val.1 := by rw [← hf2, hinv]
    change Disjoint ({e₁.val.1, e₁.val.2} : Finset (Fin m)) {e₂.val.1, e₂.val.2}
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    apply hneE
    apply Subtype.ext
    apply Prod.ext
    · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact h
      · exact absurd (hf1 ▸ h ▸ hf2' ▸ e₂.property) (not_lt.mpr e₁.property.le)
      · exact absurd (hf2 ▸ h.symm ▸ hf1' ▸ e₁.property) (not_lt.mpr e₂.property.le)
      · exact hf1'.symm.trans (h ▸ hf2')
    · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · rw [← hf1, h, hf2]
      · exact absurd (hf1 ▸ h ▸ hf2' ▸ e₂.property) (not_lt.mpr e₁.property.le)
      · exact absurd (hf2 ▸ h.symm ▸ hf1' ▸ e₁.property) (not_lt.mpr e₂.property.le)
      · exact h
  have hcard : m = 2 * E.card := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj] at h1
    have h2 : ∑ e ∈ E, ({e.val.1, e.val.2} : Finset (Fin m)).card = ∑ _e ∈ E, 2 :=
      Finset.sum_congr rfl fun e _ => Finset.card_pair e.property.ne
    rw [h2, Finset.sum_const_nat (fun _ _ => rfl), mul_comm] at h1
    exact h1
  exact ⟨E.card, by omega⟩

/-- **Unsatisfiability of `Count₂(2n + 1)`**: no Boolean assignment satisfies
`CNF.countTwo (2 * n + 1)`. -/
theorem not_satisfiable_countTwo (n : ℕ) : ¬ (countTwo (2 * n + 1)).Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hlo, hhi⟩ := (eval_countTwo_eq_true_iff σ).mp hσ
  choose partner hne hmatch using hlo
  have hinv : ∀ u, partner (partner u) = u := fun u => by
    have h1 := hmatch (partner u)
    have h2 : σ (countEdgeOfNe (partner u) u (hne u).symm) = true := by
      rw [countEdgeOfNe_comm]; exact hmatch u
    exact hhi (partner u) (partner (partner u)) u (hne (partner u)) (hne u).symm h1 h2
  obtain ⟨k, hk⟩ := even_of_fixedPointFree_involution partner (fun u => (hne u).symm) hinv
  omega

/-- **Satisfiability witness for even `m = 2 * k`**: pairing consecutive vertices `2 * i` and
`2 * i + 1` satisfies `CNF.countTwo (2 * k)`. -/
theorem satisfiable_countTwo_two_mul (k : ℕ) : (countTwo (2 * k)).Satisfiable := by
  let σ : CountEdge (2 * k) → Bool := fun e =>
    decide (e.val.1.val % 2 = 0 ∧ e.val.2.val = e.val.1.val + 1)
  refine ⟨σ, (eval_countTwo_eq_true_iff σ).mpr ⟨?_, ?_⟩⟩
  · intro u
    by_cases hpar : u.val % 2 = 0
    · let v : Fin (2 * k) := ⟨u.val + 1, by omega⟩
      have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp only [v] at this; omega
      have hlt : u < v := by simp [Fin.lt_def, v]
      refine ⟨v, huv, ?_⟩
      simp only [σ, countEdgeOfNe, hlt, ↓reduceDIte, decide_eq_true_eq, hpar, v, and_self]
    · let v : Fin (2 * k) := ⟨u.val - 1, by omega⟩
      have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp only [v] at this; omega
      have hnot : ¬ u < v := by simp only [Fin.lt_def, v]; omega
      refine ⟨v, huv, ?_⟩
      simp only [σ, countEdgeOfNe, hnot, ↓reduceDIte, decide_eq_true_eq, v]
      omega
  · intro u v w huv huw hv hw
    simp only [σ, countEdgeOfNe, decide_eq_true_eq] at hv hw
    split_ifs at hv with h1 <;> split_ifs at hw with h2 <;> dsimp only at hv hw
    · exact Fin.ext (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact Fin.ext (by omega)

/-- **`Count₂(m)` is satisfiable if and only if `m` is even.** -/
theorem satisfiable_countTwo_iff (m : ℕ) : (countTwo m).Satisfiable ↔ Even m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨n, rfl⟩
  · rw [← two_mul]
    exact iff_of_true (satisfiable_countTwo_two_mul k) ⟨k, two_mul k⟩
  · exact iff_of_false (not_satisfiable_countTwo n) (by rintro ⟨k, hk⟩; omega)

/-- Every clause of `CNF.countTwo m` has at most `max m 2` literals. -/
theorem length_le_of_mem_countTwo {c : Clause (CountEdge m)} (hc : c ∈ countTwo m) :
    c.length ≤ max m 2 := by
  rcases mem_countTwo.mp hc with ⟨u, rfl⟩ | ⟨u, v, w, -, huv, huw, rfl⟩
  · exact (List.length_filterMap_le _ _).trans (by simp)
  · simp [atMostOneClause]

/-- `CNF.countTwo m` has at most `m + m ^ 3` clauses. -/
theorem length_countTwo_le (m : ℕ) : (countTwo m).length ≤ m + m ^ 3 := by
  rw [countTwo, List.length_append, List.length_map, List.length_finRange]
  refine Nat.add_le_add_left ?_ m
  refine (List.length_flatMap_le (k := m ^ 2) fun u _ => ?_).trans_eq (by
    rw [List.length_finRange]; ring)
  refine (List.length_flatMap_le (k := m) fun v _ => ?_).trans_eq (by
    rw [List.length_finRange]; ring)
  exact (List.length_filterMap_le _ _).trans_eq (List.length_finRange)

end CNF

end Cslib.Logic.PL
