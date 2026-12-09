/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander

import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import Mathlib.Tactic.Linarith

/-!
# Decision-Tree DAG Width Obstruction from Atserias–Dalmau Consistency and Expander Tseitin

This module establishes two general proof-complexity results building directly on
`Cslib.DecisionTree`, `Cslib.Logic.PL.CNF.DuplicatorStrategy` [AtseriasDalmau2008], and
`Cslib.Logic.PL.CNF.tseitinFormula` [Tseitin1983, BenSassonWigderson2001]:

1. **Decision-Tree DAG Width Obstruction (`DuplicatorStrategy.not_exists_decisionTreeDag`):**
   Upgrades `DuplicatorStrategy.not_refutableInWidth` from syntactic Resolution proofs to arbitrary
   finite topologically ordered semantic DAGs of out-degree at most `2` (`DecisionTreeDag`) whose
   vertices are labeled by Boolean functions computable by deterministic `Cslib.DecisionTree`s of
   depth at most `w`. Whenever `φ` admits a `3 * w`-pebble Atserias–Dalmau `DuplicatorStrategy`,
   no such semantic decision-tree DAG refutation of `φ` exists.
2. **Direct Connected-Component-Parity Atserias–Dalmau Strategy for Expander Tseitin Formulas
   (`Tseitin.duplicatorStrategyOfLtMinBalancedCut`):**
   For every connected finite multigraph `ends : E → Sym2 V` with `2 ≤ |V|`, every charge function
   `χ : V → Bool`, and every `k < Multigraph.minBalancedCut ends`, deleting at most `k` edges
   always leaves a unique giant connected component of size strictly greater than `2 |V| / 3`
   (`exists_giant_deletedCompVerts`). Consequently, the partial assignments of size `≤ k`
   satisfying the Tseitin parity constraint on every small connected component (`2 * |C| ≤ |V|`)
   form an explicit `k`-pebble `CNF.DuplicatorStrategy` for `CNF.tseitinFormula ends χ`—without any
   clause-width exclusion. Combining both parts yields unconditional nonexistence of depth-`w`
   `DecisionTreeDag` refutations for every connected multigraph with
   `3 * w < Multigraph.minBalancedCut ends`, for every finite multigraph of edge expansion
   `h(G) ≥ h₀` with `3 * w < h₀ * |V| / 3`, and unconditionally for the canonical expander Tseitin
   family `Tseitin.exists_expander_tseitinFormula`.

## Main definitions

* `Cslib.Logic.PL.DecisionTreeDag`: a finite topologically ordered out-degree-`≤ 2` semantic DAG
  whose vertices are labeled by Boolean functions computable by depth-`≤ w` decision trees.
* `Cslib.Logic.PL.Tseitin.deleteEdges`, `Cslib.Logic.PL.Tseitin.deletedCompVerts`,
  `Cslib.Logic.PL.Tseitin.smallCompParity`: edge-deleted simple graph, connected-component vertex
  sets, and the small-component Tseitin parity invariant.
* `Cslib.Logic.PL.Tseitin.duplicatorStrategyOfLtMinBalancedCut`: explicit connected-component
  parity `CNF.DuplicatorStrategy` for `CNF.tseitinFormula ends χ` with `k < minBalancedCut ends`.

## Main results

* `Cslib.Logic.PL.CNF.DuplicatorStrategy.walk_decisionTree`: simulating any depth-`≤ d` decision
  tree along an Atserias–Dalmau Duplicator strategy.
* `Cslib.Logic.PL.CNF.DuplicatorStrategy.not_exists_decisionTreeDag`: `3 * w`-pebble Duplicator
  strategies rule out all semantic depth-`w` `DecisionTreeDag` refutations.
* `Cslib.Logic.PL.Tseitin.exists_giant_deletedCompVerts`: unique giant connected component of size
  `> 2 |V| / 3` after deleting `< minBalancedCut ends` edges.
* `Cslib.Logic.PL.Tseitin.not_exists_decisionTreeDag_of_three_mul_lt_minBalancedCut`,
  `Cslib.Logic.PL.Tseitin.not_exists_decisionTreeDag_of_edgeExpansion`,
  `Cslib.Logic.PL.Tseitin.exists_expander_duplicatorStrategy_and_not_decisionTreeDag`:
  decision-tree DAG width lower bounds for expander Tseitin formulas.

## References

* [A. Atserias and V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [E. Ben-Sasson and A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

public section

open Finset Function

namespace Cslib.Logic.PL

/-! ### Part 1: Decision-Tree DAG Width Obstruction from `3w`-Consistency -/

/-- A finite topologically ordered semantic DAG of size `s` and out-degree at most `2` refuting a
CNF `φ`, where each vertex `v : Fin s` is labeled by a Boolean function computable by a
deterministic `Cslib.DecisionTree` of depth at most `w`. -/
structure DecisionTreeDag (V : Type*) (φ : CNF V) (w s : ℕ) where
  /-- Boolean function labeling each vertex of the DAG. -/
  label : Fin s → (V → Bool) → Bool
  /-- Each vertex label is computed by a deterministic decision tree of depth at most `w`. -/
  computable : ∀ v : Fin s, ∃ t : DecisionTree V Bool, t.depth ≤ w ∧ t.Computes (label v)
  /-- Distinguished root vertex. -/
  root : Fin s
  /-- The root label is identically `true`. -/
  root_eq_true : ∀ z : V → Bool, label root z = true
  /-- Each vertex is either a sink falsifying a clause of `φ`, an out-degree-`1` implication to an
  earlier vertex, or an out-degree-`2` disjunction over two earlier vertices. -/
  step : ∀ v : Fin s,
    (∃ c ∈ φ, ∀ z : V → Bool, label v z = true → c.eval z = false) ∨
    (∃ i₁ : Fin v.val, ∀ z : V → Bool, label v z = true →
      label (Fin.castLE v.isLt.le i₁) z = true) ∨
    (∃ i₁ i₂ : Fin v.val, ∀ z : V → Bool, label v z = true →
      label (Fin.castLE v.isLt.le i₁) z = true ∨ label (Fin.castLE v.isLt.le i₂) z = true)

namespace CNF.DuplicatorStrategy

variable {V : Type*} [DecidableEq V] {φ : CNF V}

/-- Walking a deterministic decision tree `t` starting from any Duplicator position `(σ, d)` with
`#d + t.depth ≤ k` extends `(σ, d)` to a position `(σ', d')` (`#d' ≤ #d + t.depth`) and extracts a
sub-assignment `(σ', q)` of size `#q ≤ t.depth` certifying a constant output `val` of `t`. -/
theorem walk_decisionTree {k : ℕ} (S : DuplicatorStrategy φ k) :
    ∀ (t : DecisionTree V Bool) {σ : V → Bool} {d : Finset V},
      S.Mem σ d → #d + t.depth ≤ k →
      ∃ (σ' : V → Bool) (d' q : Finset V) (val : Bool),
        d ⊆ d' ∧ (∀ x ∈ d, σ' x = σ x) ∧ S.Mem σ' d' ∧ #d' ≤ #d + t.depth ∧
        q ⊆ d' ∧ #q ≤ t.depth ∧ S.Mem σ' q ∧
        ∀ z : V → Bool, (∀ x ∈ q, z x = σ' x) → t.eval z = val
  | .leaf val, σ, d, hσ, _ =>
    ⟨σ, d, ∅, val, Subset.rfl, fun _ _ => rfl, hσ, by simp, empty_subset d, by simp,
      S.restrict hσ (empty_subset d), fun _ _ => rfl⟩
  | .node i t₀ t₁, σ, d, hσ, hcard => by
    have hstep : ∃ (σ₁ : V → Bool) (d₁ : Finset V), d ⊆ d₁ ∧ (∀ x ∈ d, σ₁ x = σ x) ∧
        i ∈ d₁ ∧ S.Mem σ₁ d₁ ∧ #d₁ ≤ #d + 1 := by
      by_cases hi : i ∈ d
      · exact ⟨σ, d, Subset.rfl, fun _ _ => rfl, hi, hσ, Nat.le_succ _⟩
      · have hlt : #d < k := by simp only [DecisionTree.depth_node] at hcard; omega
        obtain ⟨σ₁, hag, hmem⟩ := S.extend hσ hlt i
        exact ⟨σ₁, insert i d, subset_insert i d, hag, mem_insert_self i d, hmem,
          (card_insert_le i d)⟩
    obtain ⟨σ₁, d₁, hd₁sub, hd₁ag, hi₁, hσ₁, hd₁c⟩ := hstep
    simp only [DecisionTree.depth_node] at hcard
    cases hbit : σ₁ i
    · have hc₀ : #d₁ + t₀.depth ≤ k := by have := le_max_left t₀.depth t₁.depth; omega
      obtain ⟨σ', d', q₀, val, hd'sub, hd'ag, hσ', hd'c, hq₀sub, hq₀c, _, heval⟩ :=
        S.walk_decisionTree t₀ hσ₁ hc₀
      refine ⟨σ', d', insert i q₀, val, hd₁sub.trans hd'sub,
        fun x hx => (hd'ag x (hd₁sub hx)).trans (hd₁ag x hx), hσ',
        by have := le_max_left t₀.depth t₁.depth; simp only [DecisionTree.depth_node]; omega,
        insert_subset (hd'sub hi₁) hq₀sub,
        (card_insert_le i q₀).trans (by
          have := le_max_left t₀.depth t₁.depth; simp only [DecisionTree.depth_node]; omega),
        S.restrict hσ' (insert_subset (hd'sub hi₁) hq₀sub), fun z hz => ?_⟩
      have hzi : z i = false := (hz i (mem_insert_self i q₀)).trans ((hd'ag i hi₁).trans hbit)
      simp only [DecisionTree.eval_node, hzi, Bool.cond_false]
      exact heval z fun x hx => hz x (mem_insert_of_mem hx)
    · have hc₁ : #d₁ + t₁.depth ≤ k := by have := le_max_right t₀.depth t₁.depth; omega
      obtain ⟨σ', d', q₁, val, hd'sub, hd'ag, hσ', hd'c, hq₁sub, hq₁c, _, heval⟩ :=
        S.walk_decisionTree t₁ hσ₁ hc₁
      refine ⟨σ', d', insert i q₁, val, hd₁sub.trans hd'sub,
        fun x hx => (hd'ag x (hd₁sub hx)).trans (hd₁ag x hx), hσ',
        by have := le_max_right t₀.depth t₁.depth; simp only [DecisionTree.depth_node]; omega,
        insert_subset (hd'sub hi₁) hq₁sub,
        (card_insert_le i q₁).trans (by
          have := le_max_right t₀.depth t₁.depth; simp only [DecisionTree.depth_node]; omega),
        S.restrict hσ' (insert_subset (hd'sub hi₁) hq₁sub), fun z hz => ?_⟩
      have hzi : z i = true := (hz i (mem_insert_self i q₁)).trans ((hd'ag i hi₁).trans hbit)
      simp only [DecisionTree.eval_node, hzi, Bool.cond_true]
      exact heval z fun x hx => hz x (mem_insert_of_mem hx)

private theorem not_cube_falsifies_clause {k : ℕ} (S : DuplicatorStrategy φ k)
    {σ : V → Bool} {d : Finset V} (hσ : S.Mem σ d) {c : Clause V} (hc : c ∈ φ)
    (hfal : ∀ z : V → Bool, (∀ x ∈ d, z x = σ x) → c.eval z = false) : False := by
  have hnf : ¬ Falsifies σ d c := S.not_falsifies hσ c hc
  unfold Falsifies at hnf
  push Not at hnf
  obtain ⟨l, hl, hnl⟩ := hnf
  let z : V → Bool := fun x => if x ∈ d then σ x else l.2
  have hz : ∀ x ∈ d, z x = σ x := fun x hx => by simp [z, hx]
  have hlit : z l.1 = l.2 := by
    by_cases hmem : l.1 ∈ d
    · simpa [z, hmem] using hnl hmem
    · simp [z, hmem]
  have htrue : c.eval z = true := (Clause.eval_eq_true_iff z c).2 ⟨l, hl, hlit⟩
  exact absurd (htrue.symm.trans (hfal z hz)) (by decide)

/-- **Decision-Tree DAG Width Obstruction from Atserias–Dalmau `3w`-Consistency:**
if `φ` admits a `3 * w`-pebble `DuplicatorStrategy`, then no finite topologically ordered semantic
DAG of out-degree at most `2` whose vertices are computable by depth-`≤ w` deterministic decision
trees can refute `φ`. -/
theorem not_exists_decisionTreeDag {w s : ℕ} (S : DuplicatorStrategy φ (3 * w)) :
    IsEmpty (DecisionTreeDag V φ w s) := by
  refine ⟨fun D => ?_⟩
  have hno : ∀ n (hn : n < s),
      ¬ ∃ (σ : V → Bool) (d : Finset V), S.Mem σ d ∧ #d ≤ w ∧
        ∀ z : V → Bool, (∀ x ∈ d, z x = σ x) → D.label ⟨n, hn⟩ z = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro hn ⟨σ, d, hσ, hdc, htrue⟩
      rcases D.step ⟨n, hn⟩ with ⟨c, hc, hsink⟩ | ⟨i₁, hi₁⟩ | ⟨i₁, i₂, hi⟩
      · exact S.not_cube_falsifies_clause hσ hc fun z hz => hsink z (htrue z hz)
      · obtain ⟨t₁, ht₁d, ht₁c⟩ := D.computable (Fin.castLE hn.le i₁)
        obtain ⟨σ₁, d₁, q₁, val₁, hd₁sub, hd₁ag, hσ₁, _, _, hq₁c, hσ₁q, hev₁⟩ :=
          S.walk_decisionTree t₁ hσ (by omega)
        have hval₁ : val₁ = true := by
          have h1 : D.label ⟨n, hn⟩ σ₁ = true := htrue σ₁ fun x hx => hd₁ag x hx
          have h2 : D.label (Fin.castLE hn.le i₁) σ₁ = true := hi₁ σ₁ h1
          rw [← ht₁c σ₁, hev₁ σ₁ fun _ _ => rfl] at h2
          exact h2
        exact ih i₁.val i₁.isLt (lt_trans i₁.isLt hn)
          ⟨σ₁, q₁, hσ₁q, hq₁c.trans ht₁d, fun z hz => by
            change D.label (Fin.castLE hn.le i₁) z = true
            rw [← ht₁c z, hev₁ z hz, hval₁]⟩
      · obtain ⟨t₁, ht₁d, ht₁c⟩ := D.computable (Fin.castLE hn.le i₁)
        obtain ⟨σ₁, d₁, q₁, val₁, hd₁sub, hd₁ag, hσ₁, hd₁c, hq₁sub, hq₁c, hσ₁q, hev₁⟩ :=
          S.walk_decisionTree t₁ hσ (by omega)
        cases val₁ with
        | true =>
          exact ih i₁.val i₁.isLt (lt_trans i₁.isLt hn)
            ⟨σ₁, q₁, hσ₁q, hq₁c.trans ht₁d, fun z hz => by
              change D.label (Fin.castLE hn.le i₁) z = true
              rw [← ht₁c z, hev₁ z hz]⟩
        | false =>
          obtain ⟨t₂, ht₂d, ht₂c⟩ := D.computable (Fin.castLE hn.le i₂)
          obtain ⟨σ₂, d₂, q₂, val₂, hd₂sub, hd₂ag, _, _, _, hq₂c, hσ₂q, hev₂⟩ :=
            S.walk_decisionTree t₂ hσ₁ (by omega)
          have hval₂ : val₂ = true := by
            have hn2 : D.label ⟨n, hn⟩ σ₂ = true :=
              htrue σ₂ fun x hx => (hd₂ag x (hd₁sub hx)).trans (hd₁ag x hx)
            have hf1 : D.label (Fin.castLE hn.le i₁) σ₂ = false := by
              rw [← ht₁c σ₂]
              exact hev₁ σ₂ fun x hx => hd₂ag x (hq₁sub hx)
            rcases hi σ₂ hn2 with h1 | h2
            · exact absurd (h1.symm.trans hf1) (by decide)
            · rw [← ht₂c σ₂, hev₂ σ₂ fun _ _ => rfl] at h2; exact h2
          exact ih i₂.val i₂.isLt (lt_trans i₂.isLt hn)
            ⟨σ₂, q₂, hσ₂q, hq₂c.trans ht₂d, fun z hz => by
              change D.label (Fin.castLE hn.le i₂) z = true
              rw [← ht₂c z, hev₂ z hz, hval₂]⟩
  obtain ⟨σ₀, d₀, hσ₀⟩ := S.nonempty
  exact hno D.root.val D.root.isLt
    ⟨σ₀, ∅, S.restrict hσ₀ (empty_subset d₀), by simp, fun z _ => D.root_eq_true z⟩

end CNF.DuplicatorStrategy

/-! ### Part 2: Connected-Component Deletion and Expander Tseitin `DuplicatorStrategy` -/

namespace Tseitin

section Reachability

variable {V E : Type*} (ends : E → Sym2 V)

/-- Simple graph obtained from `ends : E → Sym2 V` by deleting all edges in `D : Finset E`. -/
@[expose] def deleteEdges (D : Finset E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, e ∉ D ∧ ends e = s(u, v)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ => ⟨hne.symm, e, he, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Vertex set of the connected component of `v` after deleting the edges in `D`. -/
@[expose] noncomputable def deletedCompVerts [Fintype V] (D : Finset E) (v : V) : Finset V := by
  classical exact univ.filter fun u => (deleteEdges ends D).Reachable v u

variable [Fintype V]

private theorem mem_deletedCompVerts {D : Finset E} {u v : V} :
    u ∈ deletedCompVerts ends D v ↔ (deleteEdges ends D).Reachable v u := by
  classical simp [deletedCompVerts]

private theorem self_mem_deletedCompVerts (D : Finset E) (v : V) : v ∈ deletedCompVerts ends D v :=
  (mem_deletedCompVerts ends).2 .rfl

private theorem deletedCompVerts_eq_of_mem {D : Finset E} {u v : V}
    (h : u ∈ deletedCompVerts ends D v) :
    deletedCompVerts ends D u = deletedCompVerts ends D v := by
  ext w
  simp only [mem_deletedCompVerts] at h ⊢
  exact ⟨fun hw => h.trans hw, fun hw => h.symm.trans hw⟩

private theorem deletedCompVerts_eq_or_disjoint (D : Finset E) (u v : V) :
    deletedCompVerts ends D u = deletedCompVerts ends D v ∨
      Disjoint (deletedCompVerts ends D u) (deletedCompVerts ends D v) := by
  by_cases h : u ∈ deletedCompVerts ends D v
  · exact .inl (deletedCompVerts_eq_of_mem ends h)
  · right
    rw [disjoint_left]
    intro w hwu hwv
    rw [mem_deletedCompVerts] at h hwu hwv
    exact h (hwv.trans hwu.symm)

private theorem deletedCompVerts_mono {D₁ D₂ : Finset E} (hsub : D₁ ⊆ D₂) (v : V) :
    deletedCompVerts ends D₂ v ⊆ deletedCompVerts ends D₁ v := fun u hu => by
  rw [mem_deletedCompVerts] at hu ⊢
  have hle : deleteEdges ends D₂ ≤ deleteEdges ends D₁ :=
    fun a b ⟨hne, e, he, heq⟩ => ⟨hne, e, fun hmem => he (hsub hmem), heq⟩
  exact hu.mono hle

/-- When deleting a non-bridge edge `e` (whose endpoints remain connected), all connected
components remain unchanged. -/
private theorem deletedCompVerts_insert_of_reachable [DecidableEq E] {D : Finset E} {e : E}
    {x y : V}
    (he : ends e = s(x, y)) (hreach : (deleteEdges ends (insert e D)).Reachable x y) (v : V) :
    deletedCompVerts ends (insert e D) v = deletedCompVerts ends D v := by
  refine Subset.antisymm (deletedCompVerts_mono ends (subset_insert e D) v) fun u hu => ?_
  rw [mem_deletedCompVerts] at hu ⊢
  obtain ⟨p⟩ := hu
  induction p with
  | nil => exact .rfl
  | @cons a b c hadj _ ih =>
    refine .trans ?_ ih
    obtain ⟨hne, e', he'D, he'eq⟩ := hadj
    by_cases heq : e' = e
    · subst heq
      rw [he] at he'eq
      rcases Sym2.eq_iff.1 he'eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach
      · exact hreach.symm
    · exact (show (deleteEdges ends (insert e D)).Adj a b from
        ⟨hne, e', fun hmem => (mem_insert.1 hmem).elim heq he'D, he'eq⟩).reachable

/-- Deleting a non-loop edge `e ∉ D` splits `deletedCompVerts ends D x` into the union of the new
components of `x` and `y`. -/
private theorem bridge_split_union [DecidableEq V] [DecidableEq E] {D : Finset E} {e : E} {x y : V}
    (he : ends e = s(x, y)) (hxy : x ≠ y) (heD : e ∉ D) :
    deletedCompVerts ends D x =
      deletedCompVerts ends (insert e D) x ∪ deletedCompVerts ends (insert e D) y := by
  have hyx : y ∈ deletedCompVerts ends D x :=
    (mem_deletedCompVerts ends).2
      (show (deleteEdges ends D).Adj x y from ⟨hxy, e, heD, he⟩).reachable
  refine Subset.antisymm ?_ (union_subset (deletedCompVerts_mono ends (subset_insert e D) x)
    ((deletedCompVerts_mono ends (subset_insert e D) y).trans
      (deletedCompVerts_eq_of_mem ends hyx).subset))
  intro u hu
  rw [mem_union, mem_deletedCompVerts, mem_deletedCompVerts]
  obtain ⟨p⟩ := (mem_deletedCompVerts ends).1 hu
  suffices hwalk : ∀ {a b : V}, (deleteEdges ends D).Walk a b →
      ((deleteEdges ends (insert e D)).Reachable x a ∨
        (deleteEdges ends (insert e D)).Reachable y a) →
      ((deleteEdges ends (insert e D)).Reachable x b ∨
        (deleteEdges ends (insert e D)).Reachable y b) from
    hwalk p (.inl .rfl)
  intro a b p
  induction p with
  | nil => exact id
  | @cons a b c hadj _ ih =>
    intro ha
    refine ih ?_
    obtain ⟨hne, e', he'D, he'eq⟩ := hadj
    by_cases heq : e' = e
    · subst heq
      rw [he] at he'eq
      rcases Sym2.eq_iff.1 he'eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr .rfl
      · exact .inl .rfl
    · have hadj' : (deleteEdges ends (insert e D)).Adj a b :=
        ⟨hne, e', fun hmem => (mem_insert.1 hmem).elim heq he'D, he'eq⟩
      exact ha.imp (fun h => h.trans hadj'.reachable) (fun h => h.trans hadj'.reachable)

/-- Any vertex outside `deletedCompVerts ends D x` keeps the exact same connected component after
deleting `e` (with `ends e = s(x, y)`). -/
private theorem deletedCompVerts_insert_of_not_mem [DecidableEq E] {D : Finset E} {e : E}
    {x y v : V} (he : ends e = s(x, y)) (hv : v ∉ deletedCompVerts ends D x) :
    deletedCompVerts ends (insert e D) v = deletedCompVerts ends D v := by
  refine Subset.antisymm (deletedCompVerts_mono ends (subset_insert e D) v) fun u hu => ?_
  rw [mem_deletedCompVerts] at hu ⊢
  obtain ⟨p⟩ := hu
  suffices hwalk : ∀ {a b : V}, (deleteEdges ends D).Walk a b →
      a ∉ deletedCompVerts ends D x → (deleteEdges ends (insert e D)).Reachable a b from
    hwalk p hv
  intro a b p
  induction p with
  | nil => intro _; exact .rfl
  | @cons a b c hadj _ ih =>
    intro ha
    have hb : b ∉ deletedCompVerts ends D x := fun hbx =>
      ha ((mem_deletedCompVerts ends).2
        (((mem_deletedCompVerts ends).1 hbx).trans hadj.symm.reachable))
    obtain ⟨hne, e', he'D, he'eq⟩ := hadj
    have hne_e : e' ≠ e := by
      intro h; subst h; rw [he] at he'eq
      rcases Sym2.eq_iff.1 he'eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha (self_mem_deletedCompVerts ends D x)
      · exact hb (self_mem_deletedCompVerts ends D x)
    exact (show (deleteEdges ends (insert e D)).Adj a b from
      ⟨hne, e', fun hmem => (mem_insert.1 hmem).elim hne_e he'D, he'eq⟩).reachable.trans (ih hb)

end Reachability

section MultigraphComponents

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
variable (ends : E → Sym2 V)

private theorem edgeCut_deletedCompVerts_subset (D : Finset E) (v : V) :
    Multigraph.edgeCut ends (deletedCompVerts ends D v) ⊆ D := by
  intro e he
  have hrep : ∃ a b, ends e = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) (ends e)
  rcases hrep with ⟨a, b, hab⟩
  have hcut := (Multigraph.mem_edgeCut_of_ends_eq hab).1 he
  by_contra hneD
  by_cases ha : a ∈ deletedCompVerts ends D v
  · have hb : b ∉ deletedCompVerts ends D v := hcut.1 ha
    have hne : a ≠ b := fun h => hb (h ▸ ha)
    have hreach : (deleteEdges ends D).Reachable v b :=
      ((mem_deletedCompVerts ends).1 ha).trans
        (show (deleteEdges ends D).Adj a b from ⟨hne, e, hneD, hab⟩).reachable
    exact hb ((mem_deletedCompVerts ends).2 hreach)
  · have hb : b ∈ deletedCompVerts ends D v := by tauto
    have hne : b ≠ a := fun h => ha (h ▸ hb)
    have hreach : (deleteEdges ends D).Reachable v a :=
      ((mem_deletedCompVerts ends).1 hb).trans
        (show (deleteEdges ends D).Adj b a from ⟨hne, e, hneD, by rwa [Sym2.eq_swap]⟩).reachable
    exact ha ((mem_deletedCompVerts ends).2 hreach)

private theorem edgeCut_biUnion_deletedCompVerts_subset (D : Finset E) (T : Finset (Finset V))
    (hT : ∀ C ∈ T, ∃ v : V, C = deletedCompVerts ends D v) :
    Multigraph.edgeCut ends (T.biUnion id) ⊆ D := by
  intro e he
  have hrep : ∃ a b, ends e = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) (ends e)
  rcases hrep with ⟨a, b, hab⟩
  have hcut := (Multigraph.mem_edgeCut_of_ends_eq hab).1 he
  by_cases ha : a ∈ T.biUnion id
  · obtain ⟨C, hCT, haC⟩ := mem_biUnion.1 ha
    obtain ⟨v, rfl⟩ := hT C hCT
    have hbC : b ∉ deletedCompVerts ends D v := fun hb => hcut.1 ha (mem_biUnion.2 ⟨_, hCT, hb⟩)
    exact edgeCut_deletedCompVerts_subset ends D v
      ((Multigraph.mem_edgeCut_of_ends_eq hab).2 (by tauto))
  · have hb : b ∈ T.biUnion id := by tauto
    obtain ⟨C, hCT, hbC⟩ := mem_biUnion.1 hb
    obtain ⟨v, rfl⟩ := hT C hCT
    have haC : a ∉ deletedCompVerts ends D v := fun ha' => ha (mem_biUnion.2 ⟨_, hCT, ha'⟩)
    exact edgeCut_deletedCompVerts_subset ends D v
      ((Multigraph.mem_edgeCut_of_ends_eq hab).2 (by tauto))

omit [Fintype E] in
private theorem pairwiseDisjoint_image_deletedCompVerts (D : Finset E) (S : Finset V) :
    ((S.image (deletedCompVerts ends D) : Finset (Finset V)) :
      Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨u, _, rfl⟩ := mem_image.1 hC₁
  obtain ⟨v, _, rfl⟩ := mem_image.1 hC₂
  exact (deletedCompVerts_eq_or_disjoint ends D u v).resolve_left hne

omit [Fintype E] in
private theorem biUnion_image_deletedCompVerts_of_closed (D : Finset E) (S : Finset V)
    (hclosed : ∀ u ∈ S, deletedCompVerts ends D u ⊆ S) :
    (S.image (deletedCompVerts ends D)).biUnion id = S := by
  classical
  ext u
  simp only [mem_biUnion, id, mem_image]
  constructor
  · rintro ⟨_, ⟨w, hwS, rfl⟩, huw⟩
    exact hclosed w hwS huw
  · intro huS
    exact ⟨deletedCompVerts ends D u, ⟨u, huS, rfl⟩, self_mem_deletedCompVerts ends D u⟩

/-- **Unique Giant Component Lemma:** if `#D < Multigraph.minBalancedCut ends` and `2 ≤ |V|`,
then `deleteEdges ends D` has a connected component containing strictly more than `2 |V| / 3`
vertices (and therefore every other component has strictly fewer than `|V| / 3` vertices). -/
theorem exists_giant_deletedCompVerts {D : Finset E} (hV : 2 ≤ Fintype.card V)
    (hD : #D < Multigraph.minBalancedCut ends) :
    ∃ v₀ : V, 2 * Fintype.card V < 3 * #(deletedCompVerts ends D v₀) := by
  classical
  let comps : Finset (Finset V) := univ.image (deletedCompVerts ends D)
  have hcomps_disj : (comps : Set (Finset V)).PairwiseDisjoint id :=
    pairwiseDisjoint_image_deletedCompVerts ends D univ
  have hcomps_cover : comps.biUnion id = univ :=
    biUnion_image_deletedCompVerts_of_closed ends D univ fun _ _ => subset_univ _
  have hbig : ∃ v₀ : V, Fintype.card V < 2 * #(deletedCompVerts ends D v₀) := by
    by_contra hall
    push Not at hall
    by_cases hmid : ∃ v : V, Fintype.card V ≤ 3 * #(deletedCompVerts ends D v)
    · obtain ⟨v, hv⟩ := hmid
      have hle2 : 3 * #(deletedCompVerts ends D v) ≤ 2 * Fintype.card V := by have := hall v; omega
      have hcut := Multigraph.minBalancedCut_le_card_edgeCut ends hv hle2
      have hsub := card_le_card (edgeCut_deletedCompVerts_subset ends D v)
      omega
    · push Not at hmid
      let P : Finset (Finset (Finset V)) :=
        comps.powerset.filter fun T => Fintype.card V ≤ 3 * #(T.biUnion id)
      have hPne : P.Nonempty := ⟨comps, mem_filter.2 ⟨mem_powerset.2 Subset.rfl, by
        rw [hcomps_cover, card_univ]; omega⟩⟩
      obtain ⟨T, hTP, hTmin⟩ := P.exists_min_image Finset.card hPne
      have hTsub : T ⊆ comps := mem_powerset.1 (mem_filter.1 hTP).1
      have hTge : Fintype.card V ≤ 3 * #(T.biUnion id) := (mem_filter.1 hTP).2
      have hTne : T.Nonempty := by
        rcases T.eq_empty_or_nonempty with rfl | hne
        · simp at hTge; omega
        · exact hne
      obtain ⟨C, hCT⟩ := hTne
      obtain ⟨v, _, rfl⟩ := mem_image.1 (hTsub hCT)
      let T' := T.erase (deletedCompVerts ends D v)
      have hT'lt : 3 * #(T'.biUnion id) < Fintype.card V := by
        by_contra hge
        have hT'P : T' ∈ P := mem_filter.2
          ⟨mem_powerset.2 ((erase_subset _ _).trans hTsub), not_lt.1 hge⟩
        exact not_lt.2 (hTmin T' hT'P) (card_erase_lt_of_mem hCT)
      have hcard_split : #(T.biUnion id) = #(T'.biUnion id) + #(deletedCompVerts ends D v) := by
        have hdisj : Disjoint (deletedCompVerts ends D v) (T'.biUnion id) := by
          rw [disjoint_biUnion_right]
          intro C' hC'
          exact hcomps_disj (hTsub hCT) (hTsub (mem_of_mem_erase hC'))
            (mem_erase.1 hC').1.symm
        have hunion : T.biUnion id = deletedCompVerts ends D v ∪ T'.biUnion id := by
          rw [← insert_erase hCT, biUnion_insert]; rfl
        rw [hunion, card_union_of_disjoint hdisj, add_comm]
      have hTle2 : 3 * #(T.biUnion id) ≤ 2 * Fintype.card V := by have := hmid v; omega
      have hcut := Multigraph.minBalancedCut_le_card_edgeCut ends hTge hTle2
      have hsub := card_le_card (edgeCut_biUnion_deletedCompVerts_subset ends D T fun C' hC' => by
        obtain ⟨u, _, rfl⟩ := mem_image.1 (hTsub hC'); exact ⟨u, rfl⟩)
      omega
  obtain ⟨v₀, hv₀⟩ := hbig
  refine ⟨v₀, ?_⟩
  set S := (deletedCompVerts ends D v₀)ᶜ
  have hScard : #S + #(deletedCompVerts ends D v₀) = Fintype.card V := card_compl_add_card _
  have hSle2 : 3 * #S ≤ 2 * Fintype.card V := by omega
  have hScut : #(Multigraph.edgeCut ends S) < Multigraph.minBalancedCut ends := by
    rw [Multigraph.edgeCut_compl]
    exact lt_of_le_of_lt (card_le_card (edgeCut_deletedCompVerts_subset ends D v₀)) hD
  have hSlt := Multigraph.three_mul_card_lt_of_card_edgeCut_lt hScut hSle2
  omega

omit [Fintype V] in
private theorem union_eq_symmDiff_of_disjoint {A B : Finset V} (h : Disjoint A B) :
    A ∪ B = symmDiff A B := by
  ext x
  simp only [mem_union, mem_symmDiff]
  have hnot : ¬ (x ∈ A ∧ x ∈ B) := fun ⟨ha, hb⟩ => disjoint_left.1 h ha hb
  tauto

omit [Fintype V] in
private theorem biUnion_bool_sum_of_disj {f : Finset V → Bool} (hempty : f ∅ = false)
    (hunion : ∀ {A B : Finset V}, Disjoint A B → f (A ∪ B) = xor (f A) (f B))
    (T : Finset (Finset V)) (hdisj : (T : Set (Finset V)).PairwiseDisjoint id) :
    f (T.biUnion id) = ∑ C ∈ T, f C := by
  classical
  induction T using Finset.induction with
  | empty => simp [hempty]; rfl
  | @insert C T hCT ih =>
    have hdisj' : (T : Set (Finset V)).PairwiseDisjoint id := hdisj.subset (subset_insert C T)
    have hCTdisj : Disjoint C (T.biUnion id) := by
      rw [disjoint_biUnion_right]
      intro C' hC'
      exact hdisj (mem_insert_self C T) (mem_insert_of_mem hC') (fun h => hCT (h ▸ hC'))
    rw [biUnion_insert, id, hunion hCTdisj, sum_insert hCT, ih hdisj', Bool.add_eq_xor]

private theorem parityOn_edgeCut_biUnion (T : Finset (Finset V))
    (hdisj : (T : Set (Finset V)).PairwiseDisjoint id) (σ : E → Bool) :
    parityOn (Multigraph.edgeCut ends (T.biUnion id)) σ =
      ∑ C ∈ T, parityOn (Multigraph.edgeCut ends C) σ := by
  classical
  exact biUnion_bool_sum_of_disj (f := fun C => parityOn (Multigraph.edgeCut ends C) σ)
    (by simp)
    (fun h => by
      rw [union_eq_symmDiff_of_disjoint h, Multigraph.edgeCut_symmDiff, parityOn_symmDiff])
    T hdisj

omit [Fintype V] in
private theorem parityOn_biUnion_disj (T : Finset (Finset V))
    (hdisj : (T : Set (Finset V)).PairwiseDisjoint id) (χ : V → Bool) :
    parityOn (T.biUnion id) χ = ∑ C ∈ T, parityOn C χ :=
  biUnion_bool_sum_of_disj (f := fun C => parityOn C χ)
    (by simp) (fun h => parityOn_union h χ) T hdisj

omit [Fintype E] in
private theorem exists_update_parityOn_eq [DecidableEq E] {S : Finset E} {e : E} (he : e ∈ S)
    (σ : E → Bool) (target : Bool) :
    ∃ b : Bool, parityOn S (update σ e b) = target := by
  by_cases h : parityOn S σ = target
  · exact ⟨σ e, by simpa [Function.update_eq_self] using h⟩
  · refine ⟨!σ e, ?_⟩
    rw [parityOn_update_not he]
    cases hp : parityOn S σ <;> cases target <;> simp_all

/-- Small-component Tseitin parity invariant for partial assignments `(σ, D)` of size `#D ≤ k`:
every connected component `C` of `deleteEdges ends D` with `2 * #C ≤ |V|` satisfies
`parityOn C χ = parityOn (Multigraph.edgeCut ends C) σ`. -/
@[expose] def smallCompParity (χ : V → Bool) (k : ℕ) (σ : E → Bool) (D : Finset E) : Prop :=
  #D ≤ k ∧ ∀ v : V, 2 * #(deletedCompVerts ends D v) ≤ Fintype.card V →
    parityOn (deletedCompVerts ends D v) χ =
      parityOn (Multigraph.edgeCut ends (deletedCompVerts ends D v)) σ

private theorem smallCompParity_restrict {χ : V → Bool} {k : ℕ} {σ : E → Bool}
    {D D' : Finset E} (h : smallCompParity ends χ k σ D) (hsub : D' ⊆ D) :
    smallCompParity ends χ k σ D' := by
  classical
  refine ⟨(card_le_card hsub).trans h.1, fun v hv => ?_⟩
  set C' := deletedCompVerts ends D' v
  let T : Finset (Finset V) := C'.image (deletedCompVerts ends D)
  have hTdisj : (T : Set (Finset V)).PairwiseDisjoint id :=
    pairwiseDisjoint_image_deletedCompVerts ends D C'
  have hclosed : ∀ w ∈ C', deletedCompVerts ends D w ⊆ C' := fun w hwC' =>
    (deletedCompVerts_mono ends hsub w).trans (deletedCompVerts_eq_of_mem ends hwC').subset
  have hTunion : T.biUnion id = C' :=
    biUnion_image_deletedCompVerts_of_closed ends D C' hclosed
  have hpar : ∀ C ∈ T, parityOn C χ = parityOn (Multigraph.edgeCut ends C) σ := by
    intro C hCT
    obtain ⟨u, huC', rfl⟩ := mem_image.1 hCT
    exact h.2 u (by have := card_le_card (hclosed u huC'); omega)
  rw [← hTunion, parityOn_biUnion_disj T hTdisj χ, parityOn_edgeCut_biUnion ends T hTdisj σ]
  exact sum_congr rfl hpar

variable [DecidableEq E]

private theorem smallCompParity_extend_bridge_small {χ : V → Bool} {k : ℕ} {σ : E → Bool}
    {D : Finset E} {e : E} {x y : V} (h : smallCompParity ends χ k σ D)
    (hlt : #D < k) (he : ends e = s(x, y)) (hxy : x ≠ y) (heD : e ∉ D)
    (hnr : ¬ (deleteEdges ends (insert e D)).Reachable x y)
    (hKsmall : 2 * #(deletedCompVerts ends D x) ≤ Fintype.card V) :
    ∃ τ : E → Bool, (∀ e' ∈ D, τ e' = σ e') ∧ smallCompParity ends χ k τ (insert e D) := by
  set K := deletedCompVerts ends D x
  set K₁ := deletedCompVerts ends (insert e D) x
  set K₂ := deletedCompVerts ends (insert e D) y
  have hdisj : Disjoint K₁ K₂ :=
    (deletedCompVerts_eq_or_disjoint ends (insert e D) x y).resolve_left fun heq => by
      have hyK₁ : y ∈ K₁ := by
        change y ∈ deletedCompVerts ends (insert e D) x
        rw [heq]; exact self_mem_deletedCompVerts ends (insert e D) y
      exact hnr ((mem_deletedCompVerts ends).1 hyK₁)
  have hunion : K = K₁ ∪ K₂ := bridge_split_union ends he hxy heD
  have heK₁ : e ∈ Multigraph.edgeCut ends K₁ :=
    (Multigraph.mem_edgeCut_of_ends_eq he).2
      ⟨fun _ hy => hnr ((mem_deletedCompVerts ends).1 hy),
        fun _ => self_mem_deletedCompVerts ends (insert e D) x⟩
  obtain ⟨b, hb⟩ := exists_update_parityOn_eq heK₁ σ (parityOn K₁ χ)
  let τ := update σ e b
  have hτD : ∀ e' ∈ D, τ e' = σ e' := fun e' he' =>
    update_of_ne (fun (h' : e' = e) => heD (h' ▸ he')) b σ
  have hK₂eq : parityOn K₂ χ = parityOn (Multigraph.edgeCut ends K₂) τ := by
    have hKsym : K = symmDiff K₁ K₂ := hunion.trans (union_eq_symmDiff_of_disjoint hdisj)
    have hKpar : parityOn K χ = parityOn (Multigraph.edgeCut ends K) τ := by
      have hsub := edgeCut_deletedCompVerts_subset ends D x
      rw [h.2 x hKsmall]
      exact parityOn_congr fun e' he' => (hτD e' (hsub he')).symm
    rw [hKsym, parityOn_symmDiff, Multigraph.edgeCut_symmDiff, parityOn_symmDiff, hb] at hKpar
    cases h1 : parityOn K₁ χ <;> cases h2 : parityOn K₂ χ <;>
      cases h3 : parityOn (Multigraph.edgeCut ends K₂) τ <;> simp_all
  refine ⟨τ, hτD, (card_insert_le e D).trans (by omega), fun v hv => ?_⟩
  by_cases hvK : v ∈ K
  · rcases mem_union.1 (hunion ▸ hvK) with hv₁ | hv₂
    · rw [deletedCompVerts_eq_of_mem ends hv₁]; exact hb.symm
    · rw [deletedCompVerts_eq_of_mem ends hv₂]; exact hK₂eq
  · rw [deletedCompVerts_insert_of_not_mem ends he hvK] at hv ⊢
    rw [h.2 v hv]
    exact parityOn_congr fun e' he' => (hτD e' (edgeCut_deletedCompVerts_subset ends D v he')).symm

private theorem smallCompParity_extend_bridge_giant_side {χ : V → Bool} {k : ℕ} {σ : E → Bool}
    {D : Finset E} {e : E} {x y : V} {Kbig Ksmall : Finset V}
    (h : smallCompParity ends χ k σ D) (hlt : #D < k) (he : ends e = s(x, y)) (heD : e ∉ D)
    (hunion : deletedCompVerts ends D x = Kbig ∪ Ksmall)
    (hKbig : Fintype.card V < 2 * #Kbig) (heKsmall : e ∈ Multigraph.edgeCut ends Ksmall)
    (hcomp_big : ∀ v ∈ Kbig, deletedCompVerts ends (insert e D) v = Kbig)
    (hcomp_small : ∀ v ∈ Ksmall, deletedCompVerts ends (insert e D) v = Ksmall) :
    ∃ τ : E → Bool, (∀ e' ∈ D, τ e' = σ e') ∧ smallCompParity ends χ k τ (insert e D) := by
  obtain ⟨b, hb⟩ := exists_update_parityOn_eq heKsmall σ (parityOn Ksmall χ)
  let τ := update σ e b
  have hτD : ∀ e' ∈ D, τ e' = σ e' := fun e' he' =>
    update_of_ne (fun (h' : e' = e) => heD (h' ▸ he')) b σ
  refine ⟨τ, hτD, (card_insert_le e D).trans (by omega), fun v hv => ?_⟩
  by_cases hvK : v ∈ deletedCompVerts ends D x
  · rcases mem_union.1 (hunion ▸ hvK) with hvB | hvS
    · rw [hcomp_big v hvB] at hv; omega
    · rw [hcomp_small v hvS]; exact hb.symm
  · rw [deletedCompVerts_insert_of_not_mem ends he hvK] at hv ⊢
    rw [h.2 v hv]
    exact parityOn_congr fun e' he' => (hτD e' (edgeCut_deletedCompVerts_subset ends D v he')).symm

private theorem smallCompParity_extend_bridge_giant {χ : V → Bool} {k : ℕ} {σ : E → Bool}
    {D : Finset E} {e : E} {x y : V} (hV : 2 ≤ Fintype.card V)
    (hk : k < Multigraph.minBalancedCut ends) (h : smallCompParity ends χ k σ D)
    (hlt : #D < k) (he : ends e = s(x, y)) (hxy : x ≠ y) (heD : e ∉ D)
    (hnr : ¬ (deleteEdges ends (insert e D)).Reachable x y)
    (hKbig : Fintype.card V < 2 * #(deletedCompVerts ends D x)) :
    ∃ τ : E → Bool, (∀ e' ∈ D, τ e' = σ e') ∧ smallCompParity ends χ k τ (insert e D) := by
  set K := deletedCompVerts ends D x
  set K₁ := deletedCompVerts ends (insert e D) x
  set K₂ := deletedCompVerts ends (insert e D) y
  have hunion : K = K₁ ∪ K₂ := bridge_split_union ends he hxy heD
  have hcardIns : #(insert e D) < Multigraph.minBalancedCut ends :=
    lt_of_le_of_lt ((card_insert_le e D).trans (by omega)) hk
  obtain ⟨v₀, hv₀⟩ := exists_giant_deletedCompVerts ends hV hcardIns
  have hbig_in_K : v₀ ∈ K := by
    by_contra hnot
    have hdisjK : Disjoint (deletedCompVerts ends D v₀) K :=
      (deletedCompVerts_eq_or_disjoint ends D v₀ x).resolve_left fun heq => by
        have hv₀K : v₀ ∈ K := by
          change v₀ ∈ deletedCompVerts ends D x
          rw [← heq]; exact self_mem_deletedCompVerts ends D v₀
        exact hnot hv₀K
    have hsub := card_le_card (deletedCompVerts_mono ends (subset_insert e D) v₀)
    have hsum := card_union_of_disjoint hdisjK
    have hle : #(deletedCompVerts ends D v₀ ∪ K) ≤ Fintype.card V := card_le_univ _
    omega
  have heK₁ : e ∈ Multigraph.edgeCut ends K₁ :=
    (Multigraph.mem_edgeCut_of_ends_eq he).2
      ⟨fun _ hy => hnr ((mem_deletedCompVerts ends).1 hy),
        fun _ => self_mem_deletedCompVerts ends (insert e D) x⟩
  have heK₂ : e ∈ Multigraph.edgeCut ends K₂ :=
    (Multigraph.mem_edgeCut_of_ends_eq he).2
      ⟨fun hx => absurd ((mem_deletedCompVerts ends).1 hx) (fun hr => hnr hr.symm),
        fun _ => absurd (self_mem_deletedCompVerts ends (insert e D) y) (by tauto)⟩
  rcases mem_union.1 (hunion ▸ hbig_in_K) with hv₀₁ | hv₀₂
  · have hK₁big : Fintype.card V < 2 * #K₁ := by
      have hEq : deletedCompVerts ends (insert e D) v₀ = K₁ := deletedCompVerts_eq_of_mem ends hv₀₁
      rw [hEq] at hv₀; omega
    exact smallCompParity_extend_bridge_giant_side ends h hlt he heD hunion hK₁big heK₂
      (fun _ => deletedCompVerts_eq_of_mem ends) (fun _ => deletedCompVerts_eq_of_mem ends)
  · have hK₂big : Fintype.card V < 2 * #K₂ := by
      have hEq : deletedCompVerts ends (insert e D) v₀ = K₂ := deletedCompVerts_eq_of_mem ends hv₀₂
      rw [hEq] at hv₀; omega
    exact smallCompParity_extend_bridge_giant_side ends h hlt he heD (hunion.trans (union_comm _ _))
      hK₂big heK₁
      (fun _ => deletedCompVerts_eq_of_mem ends) (fun _ => deletedCompVerts_eq_of_mem ends)

private theorem smallCompParity_extend {χ : V → Bool} {k : ℕ} {σ : E → Bool} {D : Finset E}
    (hV : 2 ≤ Fintype.card V) (hk : k < Multigraph.minBalancedCut ends)
    (h : smallCompParity ends χ k σ D) (hlt : #D < k) (e : E) :
    ∃ τ : E → Bool, (∀ e' ∈ D, τ e' = σ e') ∧ smallCompParity ends χ k τ (insert e D) := by
  by_cases heD : e ∈ D
  · exact ⟨σ, fun _ _ => rfl, by rwa [insert_eq_of_mem heD]⟩
  · have hrep : ∃ x y, ends e = s(x, y) := Sym2.ind (fun x y => ⟨x, y, rfl⟩) (ends e)
    rcases hrep with ⟨x, y, he⟩
    by_cases hxy : x = y
    · subst hxy
      refine ⟨σ, fun _ _ => rfl, (card_insert_le e D).trans (by omega), fun v hv => ?_⟩
      rw [deletedCompVerts_insert_of_reachable ends he .rfl v] at hv ⊢
      exact h.2 v hv
    · by_cases hreach : (deleteEdges ends (insert e D)).Reachable x y
      · refine ⟨σ, fun _ _ => rfl, (card_insert_le e D).trans (by omega), fun v hv => ?_⟩
        rw [deletedCompVerts_insert_of_reachable ends he hreach v] at hv ⊢
        exact h.2 v hv
      · by_cases hK : 2 * #(deletedCompVerts ends D x) ≤ Fintype.card V
        · exact smallCompParity_extend_bridge_small ends h hlt he hxy heD hreach hK
        · exact smallCompParity_extend_bridge_giant ends hV hk h hlt he hxy heD hreach
            (not_le.1 hK)

private theorem smallCompParity_not_falsifies {χ : V → Bool} {k : ℕ} {σ : E → Bool}
    {D : Finset E} (hV : 2 ≤ Fintype.card V) (h : smallCompParity ends χ k σ D)
    {c : Clause E} (hc : c ∈ CNF.tseitinFormula ends χ) :
    ¬ CNF.Falsifies σ D c := by
  intro hfal
  simp only [CNF.tseitinFormula, List.mem_flatMap, mem_toList, mem_univ, true_and] at hc
  obtain ⟨v, hcv⟩ := hc
  simp only [CNF.parityOnEq, List.mem_map, mem_toList, mem_filter, mem_powerset] at hcv
  obtain ⟨A, ⟨_, hApar⟩, rfl⟩ := hcv
  let y : E → Bool := fun e => decide (e ∈ A)
  have hincSub : Multigraph.incidence ends v ⊆ D := fun e he => by
    have hlit : (e, !y e) ∈ Clause.exclude (Multigraph.incidence ends v) y :=
      Clause.mem_exclude.2 ⟨he, rfl⟩
    exact (hfal (e, !y e) hlit).1
  have hagree : ∀ e ∈ Multigraph.incidence ends v, σ e = y e := fun e he => by
    have hlit : (e, !y e) ∈ Clause.exclude (Multigraph.incidence ends v) y :=
      Clause.mem_exclude.2 ⟨he, rfl⟩
    have hne := (hfal (e, !y e) hlit).2
    cases hσe : σ e <;> cases hye : y e <;> simp_all
  have hcomp : deletedCompVerts ends D v = {v} := by
    ext u
    rw [mem_deletedCompVerts, mem_singleton]
    constructor
    · rintro ⟨p⟩
      cases p with
      | nil => rfl
      | @cons _ w _ hadj _ =>
        exfalso
        obtain ⟨hne, e, heD, heq⟩ := hadj
        have heinc : e ∈ Multigraph.incidence ends v :=
          (Multigraph.mem_incidence_of_ends_eq heq).2 ⟨.inl rfl, hne⟩
        exact heD (hincSub heinc)
    · rintro rfl; exact .rfl
  have hpar := h.2 v (by rw [hcomp, card_singleton]; omega)
  rw [hcomp, parityOn_singleton, Multigraph.edgeCut_singleton, parityOn_congr hagree] at hpar
  exact hApar hpar.symm

/-- **Explicit Connected-Component-Parity Atserias–Dalmau Strategy for Tseitin Formulas:**
for every connected finite multigraph `ends : E → Sym2 V` with `2 ≤ |V|`, every charge function
`χ : V → Bool`, and every `k < Multigraph.minBalancedCut ends`, the small-component parity
invariant `smallCompParity ends χ k` forms a winning `k`-pebble `CNF.DuplicatorStrategy` on
`CNF.tseitinFormula ends χ`. -/
def duplicatorStrategyOfLtMinBalancedCut {χ : V → Bool} {k : ℕ}
    (hconn : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V)
    (hk : k < Multigraph.minBalancedCut ends) :
    CNF.DuplicatorStrategy (CNF.tseitinFormula ends χ) k where
  Mem := smallCompParity ends χ k
  nonempty := ⟨fun _ => false, ∅, Nat.zero_le k, fun v hv => by
    have hall : deletedCompVerts ends ∅ v = univ := by
      ext u
      rw [mem_deletedCompVerts]
      have hEq : deleteEdges ends ∅ = Multigraph.toSimpleGraph ends := by
        ext a b; simp [deleteEdges, Multigraph.toSimpleGraph_adj]
      rw [hEq]
      exact ⟨fun _ => mem_univ u, fun _ => hconn v u⟩
    rw [hall, card_univ] at hv
    omega⟩
  card_le h := h.1
  restrict h hsub := smallCompParity_restrict ends h hsub
  extend h hlt e := smallCompParity_extend ends hV hk h hlt e
  not_falsifies h _ hc := smallCompParity_not_falsifies ends hV h hc

/-- Membership in `duplicatorStrategyOfLtMinBalancedCut` is the small-component Tseitin parity
invariant `smallCompParity`. -/
@[simp] theorem mem_duplicatorStrategyOfLtMinBalancedCut_iff {χ : V → Bool} {k : ℕ}
    (hconn : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V)
    (hk : k < Multigraph.minBalancedCut ends) (σ : E → Bool) (D : Finset E) :
    (duplicatorStrategyOfLtMinBalancedCut ends (χ := χ) hconn hV hk).Mem σ D ↔
      smallCompParity ends χ k σ D :=
  Iff.rfl

/-- **Decision-Tree DAG Width Obstruction for Multigraph Tseitin Formulas:**
if `3 * w < Multigraph.minBalancedCut ends` on a connected multigraph with `2 ≤ |V|`, then no
finite depth-`w` `DecisionTreeDag` can refute `CNF.tseitinFormula ends χ`. -/
theorem not_exists_decisionTreeDag_of_three_mul_lt_minBalancedCut {χ : V → Bool} {w s : ℕ}
    (hconn : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V)
    (hw : 3 * w < Multigraph.minBalancedCut ends) :
    IsEmpty (DecisionTreeDag E (CNF.tseitinFormula ends χ) w s) :=
  (duplicatorStrategyOfLtMinBalancedCut ends hconn hV hw).not_exists_decisionTreeDag

/-- **Edge-Expansion to Decision-Tree DAG Width Lower Bound:**
if a finite multigraph `ends : E → Sym2 V` with `2 ≤ |V|` has edge expansion at least `h₀ > 0`
(i.e. `h₀ * #S ≤ #(Multigraph.edgeCut ends S)` for every `S` with `1 ≤ #S` and `2 * #S ≤ |V|`),
then for every `w` satisfying `3 * w < h₀ * |V| / 3`, `CNF.tseitinFormula ends χ` admits a
`3 * w`-pebble Atserias–Dalmau `DuplicatorStrategy` and has no depth-`w` `DecisionTreeDag`
refutation of any size. -/
theorem not_exists_decisionTreeDag_of_edgeExpansion {χ : V → Bool} {h₀ : ℝ} {w : ℕ}
    (hV : 2 ≤ Fintype.card V) (hh₀ : 0 < h₀)
    (hexp : ∀ S : Finset V, 1 ≤ #S → 2 * #S ≤ Fintype.card V →
      h₀ * (#S : ℝ) ≤ #(Multigraph.edgeCut ends S))
    (hw : (3 * w : ℝ) < h₀ * (Fintype.card V : ℝ) / 3) :
    Nonempty (CNF.DuplicatorStrategy (CNF.tseitinFormula ends χ) (3 * w)) ∧
      ∀ s : ℕ, IsEmpty (DecisionTreeDag E (CNF.tseitinFormula ends χ) w s) := by
  have hconn : (Multigraph.toSimpleGraph ends).Connected := by
    rw [Multigraph.connected_toSimpleGraph_iff]
    refine ⟨Fintype.card_pos_iff.1 (by omega), fun S hSne hSuniv => ?_⟩
    have hpos : ∀ T : Finset V, 1 ≤ #T → 2 * #T ≤ Fintype.card V →
        (Multigraph.edgeCut ends T).Nonempty := fun T hT1 hT2 => by
      have h1 : (0 : ℝ) < #(Multigraph.edgeCut ends T) := by
        have hTpos : (0 : ℝ) < #T := by exact_mod_cast hT1
        linarith [hexp T hT1 hT2, mul_pos hh₀ hTpos]
      exact card_pos.1 (by exact_mod_cast h1)
    by_cases hle : 2 * #S ≤ Fintype.card V
    · exact hpos S hSne.card_pos hle
    · rw [← Multigraph.edgeCut_compl]
      have hcompl : #Sᶜ + #S = Fintype.card V := card_compl_add_card S
      have hScne : 1 ≤ #Sᶜ := by
        have hlt : #S < Fintype.card V := by
          by_contra hge
          exact hSuniv (eq_univ_of_card S (le_antisymm (card_le_univ S) (not_lt.1 hge)))
        omega
      exact hpos Sᶜ hScne (by omega)
  have hmb : h₀ * (Fintype.card V : ℝ) / 3 ≤ Multigraph.minBalancedCut ends := by
    obtain ⟨S, h1, h2, hcut⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut ends hV
    rw [← hcut]
    by_cases hhalf : 2 * #S ≤ Fintype.card V
    · have hS1 : 1 ≤ #S := by omega
      have hSge : (Fintype.card V : ℝ) / 3 ≤ #S := by
        have : (Fintype.card V : ℝ) ≤ 3 * (#S : ℝ) := by exact_mod_cast h1
        linarith
      calc h₀ * (Fintype.card V : ℝ) / 3 = h₀ * ((Fintype.card V : ℝ) / 3) := by ring
        _ ≤ h₀ * (#S : ℝ) := mul_le_mul_of_nonneg_left hSge hh₀.le
        _ ≤ #(Multigraph.edgeCut ends S) := hexp S hS1 hhalf
    · rw [← Multigraph.edgeCut_compl]
      have hcompl : #Sᶜ + #S = Fintype.card V := card_compl_add_card S
      have hSc1 : 1 ≤ #Sᶜ := by omega
      have hSc2 : 2 * #Sᶜ ≤ Fintype.card V := by omega
      have hScge : (Fintype.card V : ℝ) / 3 ≤ #Sᶜ := by
        have : (Fintype.card V : ℝ) ≤ 3 * (#Sᶜ : ℝ) := by
          have : Fintype.card V ≤ 3 * #Sᶜ := by omega
          exact_mod_cast this
        linarith
      calc h₀ * (Fintype.card V : ℝ) / 3 = h₀ * ((Fintype.card V : ℝ) / 3) := by ring
        _ ≤ h₀ * (#Sᶜ : ℝ) := mul_le_mul_of_nonneg_left hScge hh₀.le
        _ ≤ #(Multigraph.edgeCut ends Sᶜ) := hexp Sᶜ hSc1 hSc2
  have hw_nat : 3 * w < Multigraph.minBalancedCut ends := by
    have : ((3 * w : ℕ) : ℝ) < (Multigraph.minBalancedCut ends : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  exact ⟨⟨duplicatorStrategyOfLtMinBalancedCut ends hconn hV hw_nat⟩,
    fun s => not_exists_decisionTreeDag_of_three_mul_lt_minBalancedCut ends hconn hV hw_nat⟩

/-- **Unconditional Expander Tseitin Decision-Tree DAG Lower Bound Family:**
for every `n ≥ 2` and `w : ℕ` with `54000 * w < n`, there exists an unsatisfiable bounded-width
Tseitin CNF on `m ≤ 120 * n` variables (clauses of length `≤ 120`, count `≤ 2 ^ 120 * n`)
admitting a `3 * w`-pebble Atserias–Dalmau `DuplicatorStrategy` and having no depth-`w`
`DecisionTreeDag` refutation of any size. -/
theorem exists_expander_duplicatorStrategy_and_not_decisionTreeDag (n w : ℕ)
    (hn : 2 ≤ n) (hw : 54000 * w < n) :
    ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      Nonempty (CNF.DuplicatorStrategy φ (3 * w)) ∧
      ∀ s : ℕ, IsEmpty (DecisionTreeDag (Fin m) φ w s) := by
  obtain ⟨m, hm, ends, χ, _, hconn, hmb, hlen, hclen, _, hunsat⟩ :=
    exists_expander_tseitinFormula n hn
  have hw_lt : 3 * w < Multigraph.minBalancedCut ends := by
    have h1 : (54000 * w : ℝ) < (n : ℝ) := by exact_mod_cast hw
    have h2 : ((3 * w : ℕ) : ℝ) < (Multigraph.minBalancedCut ends : ℝ) := by
      push_cast; linarith
    exact_mod_cast h2
  have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  exact ⟨m, hm, CNF.tseitinFormula ends χ, hlen, hclen, hunsat,
    ⟨duplicatorStrategyOfLtMinBalancedCut ends hconn hV hw_lt⟩,
    fun s => not_exists_decisionTreeDag_of_three_mul_lt_minBalancedCut ends hconn hV hw_lt⟩

end MultigraphComponents

end Tseitin

end Cslib.Logic.PL
