/-
Copyright (c) 2026 Nissan Hajaj, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.DecisionTree.Cost
public import Mathlib.Data.ENat.Lattice
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import Mathlib.Data.Fintype.BigOperators

/-!
# Exact Adversary Composition Lower Bounds for Deterministic Decision Trees

This module establishes exact deterministic query-complexity composition theorems for both
Boolean functions and general search relations [Montanaro2014], [Tal2013].

## Main definitions

* `Cslib.DecisionTree.Solves`: a decision tree solves a search relation.
* `Cslib.DecisionTree.relComplexity`: exact deterministic decision-tree complexity of a search
  relation in extended natural numbers (`ℕ∞`).
* `Cslib.DecisionTree.blockComposeRel`: block composition of a search relation with inner Boolean
  functions.
* `Cslib.DecisionTree.searchComposeRel`: sequential composition of two query search relations.

## Main results

1. **Block composition (multiplicative / weighted-depth)**:
   * `Cslib.DecisionTree.exists_solves_weightedDepth_le_of_solves_blockComposeRel`: for any
     search relation `R` and surjective inner Boolean functions `g i`, any decision tree `T`
     solving the block-composed relation simulates an outer decision tree `t` solving `R` with
     weighted depth at most `T.depth`.
   * `Cslib.DecisionTree.exists_solves_blockComposeRel_depth_le`: matching upper bound via
     `DecisionTree.substitute`.
   * `Cslib.DecisionTree.relComplexity_blockComposeRel_eq_mul`: exact multiplicative identity
     for uniform block-composed search relations with surjective inner Boolean function.
   * `Cslib.DecisionTree.complexity_blockCompose_eq_mul` and
     `Cslib.DecisionTree.complexity_booleanBlockCompose_eq_mul`: exact Montanaro–Tal
     multiplicative theorem `D(f ⋄ g) = D(f) · D(g)` for all inner Boolean functions `g`
     [Montanaro2014], [Tal2013].
   * `Cslib.DecisionTree.complexity_iterBlockCompose_eq_pow`: exact iterated power law
     `D(f^{(r)}) = D(f)^r` for repeated block composition.

2. **Sequential search-problem composition (additive)**:
   * `Cslib.DecisionTree.exists_relComplexity_add_le_depth_of_solves_searchComposeRel`: for any
     search relations `R₁` and `R₂`, any decision tree `T` solving their sequential composition has
     depth at least the sum of their query complexities along some outer output.
   * `Cslib.DecisionTree.exists_solves_searchComposeRel_depth_le`: matching upper bound via
     `DecisionTree.bind`.
   * `Cslib.DecisionTree.relComplexity_searchComposeRel_eq_add`: exact additive composition
     identity for uniform sequential search-problem composition.

## References

* [A. Montanaro, *A Composition Theorem for Decision Tree Complexity*][Montanaro2014]
* [A. Tal, *Properties and Applications of Boolean Function Composition*][Tal2013]
-/

open scoped BigOperators

public section

namespace Cslib.DecisionTree

open Cslib.BitString

section RelationalComplexity

/-- A decision tree `t` solves a search relation `R` if `R x (t.eval x)` holds for every
input `x`. -/
@[expose] def Solves {ι O : Type*} (t : DecisionTree ι O) (R : (ι → Bool) → O → Prop) : Prop :=
  ∀ x : ι → Bool, R x (t.eval x)

/-- Exact deterministic decision-tree complexity of a search relation `R` in `ℕ∞`. -/
@[expose] noncomputable def relComplexity {ι O : Type*} (R : (ι → Bool) → O → Prop) : ℕ∞ :=
  ⨅ (t : DecisionTree ι O) (_ : t.Solves R), (t.depth : ℕ∞)

/-- Any decision tree solving `R` upper-bounds `relComplexity R`. -/
theorem relComplexity_le_of_solves {ι O : Type*} {R : (ι → Bool) → O → Prop}
    {t : DecisionTree ι O} (ht : t.Solves R) :
    relComplexity R ≤ (t.depth : ℕ∞) :=
  iInf₂_le t ht

/-- Lower bound criterion for `relComplexity R`. -/
theorem le_relComplexity {ι O : Type*} {R : (ι → Bool) → O → Prop} {d : ℕ∞}
    (h : ∀ t : DecisionTree ι O, t.Solves R → d ≤ (t.depth : ℕ∞)) :
    d ≤ relComplexity R :=
  le_iInf₂ h

/-- If `relComplexity R ≤ d` for a natural number `d`, there is a solving tree of depth `≤ d`. -/
theorem exists_solves_depth_le_of_relComplexity_le {ι O : Type*}
    {R : (ι → Bool) → O → Prop} {d : ℕ}
    (h : relComplexity R ≤ (d : ℕ∞)) :
    ∃ t : DecisionTree ι O, t.Solves R ∧ t.depth ≤ d := by
  by_contra hno
  push Not at hno
  have hge : ((d + 1 : ℕ) : ℕ∞) ≤ relComplexity R :=
    le_relComplexity fun t ht => Nat.cast_le.2 (Nat.succ_le_of_lt (hno t ht))
  have hlt : (d : ℕ∞) < ((d + 1 : ℕ) : ℕ∞) := Nat.cast_lt.2 (Nat.lt_succ_self d)
  exact not_lt_of_ge (le_trans hge h) hlt

/-- For a total function `f`, `relComplexity` of its graph equals `DecisionTree.complexity f`. -/
theorem relComplexity_graph_eq_complexity {ι β : Type*} [Finite ι]
    (f : (ι → Bool) → β) :
    relComplexity (fun x y => y = f x) = (complexity f : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨t, htComp, htDepth⟩ := exists_computes_depth_eq_complexity f
    calc
      relComplexity (fun x y => y = f x) ≤ (t.depth : ℕ∞) :=
        relComplexity_le_of_solves htComp
      _ = (complexity f : ℕ∞) := by rw [htDepth]
  · refine le_relComplexity fun t ht => ?_
    exact Nat.cast_le.2 ((complexity_le_iff).2 ⟨t, ht, le_rfl⟩)

/-- Reindexing queries by an equivalence preserves `relComplexity`. -/
theorem relComplexity_equiv {ι κ O : Type*} (e : ι ≃ κ)
    (R : (κ → Bool) → O → Prop) :
    relComplexity (fun x : ι → Bool => fun o => R (x ∘ e.symm) o) = relComplexity R := by
  apply le_antisymm
  · refine le_relComplexity fun t ht => ?_
    have ht' : (mapQueries e.symm t).Solves (fun x o => R (x ∘ e.symm) o) := by
      intro x
      rw [eval_mapQueries]
      exact ht (x ∘ e.symm)
    calc
      relComplexity (fun x o => R (x ∘ e.symm) o) ≤ ((mapQueries e.symm t).depth : ℕ∞) :=
        relComplexity_le_of_solves ht'
      _ = (t.depth : ℕ∞) := by rw [depth_mapQueries]
  · refine le_relComplexity fun t ht => ?_
    have ht' : (mapQueries e t).Solves R := by
      intro y
      rw [eval_mapQueries]
      have hcomp : (y ∘ e) ∘ e.symm = y := by
        funext k
        simp
      simpa [hcomp] using ht (y ∘ e)
    calc
      relComplexity R ≤ ((mapQueries e t).depth : ℕ∞) :=
        relComplexity_le_of_solves ht'
      _ = (t.depth : ℕ∞) := by rw [depth_mapQueries]

/-- Reindexing queries by an equivalence preserves `DecisionTree.complexity`. -/
theorem complexity_equiv {ι κ β : Type*} [Finite ι] [Finite κ] (e : ι ≃ κ)
    (f : (κ → Bool) → β) :
    complexity (fun x : ι → Bool => f (x ∘ e.symm)) = complexity f := by
  have h := relComplexity_equiv e (fun y o => o = f y)
  rw [relComplexity_graph_eq_complexity, relComplexity_graph_eq_complexity] at h
  exact Nat.cast_inj.1 h

end RelationalComplexity

section PartialAssignmentHelpers

/-- Fix coordinate `j` to `b` in a partial assignment, preserving the `PartialAssignment` type. -/
private abbrev assign {α : Type*} [DecidableEq α] (ρ : PartialAssignment α) (j : α) (b : Bool) :
    PartialAssignment α :=
  Function.update ρ j (some b)

private theorem agrees_of_update_getD {α : Type*} [DecidableEq α]
    {ρ : PartialAssignment α} {x : α → Bool} {j : α}
    (hx : (assign ρ j ((ρ j).getD false)).Agrees x) :
    ρ.Agrees x := by
  cases hρj : ρ j with
  | none =>
      exact ((PartialAssignment.agrees_update_iff_of_eq_none hρj false x).1
        (by simpa [assign, hρj] using hx)).1
  | some c =>
      have hupd : assign ρ j ((ρ j).getD false) = ρ := by
        simp [assign, hρj]
      rwa [hupd] at hx

private theorem eval_node_of_agrees {α O : Type*} [DecidableEq α]
    {ρ : PartialAssignment α} {j : α} {t₀ t₁ : DecisionTree α O} {P : (α → Bool) → O → Prop}
    (h₀ : ∀ x : α → Bool, (assign ρ j false).Agrees x → P x (t₀.eval x))
    (h₁ : ∀ x : α → Bool, (assign ρ j true).Agrees x → P x (t₁.eval x)) :
    ∀ x : α → Bool, ρ.Agrees x → P x ((node j t₀ t₁).eval x) := by
  intro x hx
  rw [eval_node]
  cases hxj : x j with
  | false =>
      simp only [Bool.cond_false]
      exact h₀ x (hx.update hxj)
  | true =>
      simp only [Bool.cond_true]
      exact h₁ x (hx.update hxj)

private theorem isConst_of_not_surjective {α : Type*} {h : (α → Bool) → Bool}
    (hns : ¬ Function.Surjective h) : Function.IsConst h := by
  rw [Function.Surjective] at hns
  push Not at hns
  obtain ⟨c, hc⟩ := hns
  intro x y
  cases hfx : h x <;> cases hfy : h y <;> cases c <;> simp_all

private theorem one_le_complexity_of_surjective {α : Type*} [Finite α]
    {h : (α → Bool) → Bool} (hh : Function.Surjective h) :
    1 ≤ complexity h := by
  by_contra hlt
  have hconst : Function.IsConst h := complexity_eq_zero_iff.1 (by omega)
  obtain ⟨x, hx⟩ := hh false
  obtain ⟨y, hy⟩ := hh true
  have := hconst x y
  rw [hx, hy] at this
  cases this

private theorem exists_agrees_eq_of_one_le_complexity_comp_fill {α : Type*} [Finite α]
    {h : (α → Bool) → Bool} {ρ : PartialAssignment α}
    (hpos : 1 ≤ complexity (h ∘ ρ.fill)) (target : Bool) :
    ∃ u : α → Bool, ρ.Agrees u ∧ h u = target := by
  by_contra hno
  push Not at hno
  have hconst : Function.IsConst (h ∘ ρ.fill) := by
    intro x y
    have hfx : h (ρ.fill x) ≠ target := hno (ρ.fill x) (PartialAssignment.agrees_fill ρ x)
    have hfy : h (ρ.fill y) ≠ target := hno (ρ.fill y) (PartialAssignment.agrees_fill ρ y)
    simp only [Function.comp_apply]
    cases hx : h (ρ.fill x) <;> cases hy : h (ρ.fill y) <;> cases target <;> simp_all
  have h0 : complexity (h ∘ ρ.fill) = 0 := complexity_eq_zero_iff.2 hconst
  omega

private theorem complexity_comp_fill_le_max_add_one {α : Type*} [Finite α] [DecidableEq α]
    (h : (α → Bool) → Bool) (ρ : PartialAssignment α) (j : α) (hj : ρ j = none) :
    complexity (h ∘ ρ.fill) ≤
      max (complexity (h ∘ (assign ρ j false).fill))
          (complexity (h ∘ (assign ρ j true).fill)) + 1 := by
  obtain ⟨t₀, ht₀, hd₀⟩ :=
    exists_computes_depth_eq_complexity (h ∘ (assign ρ j false).fill)
  obtain ⟨t₁, ht₁, hd₁⟩ :=
    exists_computes_depth_eq_complexity (h ∘ (assign ρ j true).fill)
  have hnode : (node j t₀ t₁).Computes (h ∘ ρ.fill) := by
    intro x
    rw [eval_node, Function.comp_apply]
    cases hxj : x j with
    | false =>
        simp only [Bool.cond_false, ht₀ x, Function.comp_apply, assign,
          PartialAssignment.fill_update]
        have hfx : ρ.fill x j = false := by rw [PartialAssignment.fill_of_eq_none hj, hxj]
        rw [← hfx, Function.update_eq_self]
    | true =>
        simp only [Bool.cond_true, ht₁ x, Function.comp_apply, assign,
          PartialAssignment.fill_update]
        have hfx : ρ.fill x j = true := by rw [PartialAssignment.fill_of_eq_none hj, hxj]
        rw [← hfx, Function.update_eq_self]
  calc
    complexity (h ∘ ρ.fill) ≤ (node j t₀ t₁).depth := complexity_le_depth hnode
    _ = max t₀.depth t₁.depth + 1 := depth_node j t₀ t₁
    _ = max (complexity (h ∘ (assign ρ j false).fill))
            (complexity (h ∘ (assign ρ j true).fill)) + 1 := by rw [hd₀, hd₁]

end PartialAssignmentHelpers

section BlockCompositionLowerBound

/-- Block composition of a search relation `R` with inner Boolean functions `g`. -/
@[expose] def blockComposeRel {ι O : Type*} {κ : ι → Type*}
    (R : (ι → Bool) → O → Prop) (g : (i : ι) → (κ i → Bool) → Bool) :
    ((Σ i, κ i) → Bool) → O → Prop :=
  fun x o => R (fun i => g i (fun j => x ⟨i, j⟩)) o

private theorem blockComposeRel_eval_branch_of_update
    {ι O : Type*} [DecidableEq ι] {κ : ι → Type*} [∀ i, DecidableEq (κ i)]
    {R : (ι → Bool) → O → Prop} {g : (i : ι) → (κ i → Bool) → Bool}
    {ρ : (i : ι) → PartialAssignment (κ i)} {i : ι} {j : κ i} {b : Bool}
    {l r : DecisionTree (Σ i', κ i') O}
    (hExt : ∀ u : κ i → Bool, (assign (ρ i) j b).Agrees u → (ρ i).Agrees u)
    (hT : ∀ x : (Σ i', κ i') → Bool,
      (∀ i' : ι, (ρ i').Agrees (fun j' => x ⟨i', j'⟩)) →
      blockComposeRel R g x ((node ⟨i, j⟩ l r).eval x)) :
    ∀ x : (Σ i', κ i') → Bool,
      (∀ i' : ι,
        (Function.update ρ i (assign (ρ i) j b) i').Agrees (fun j' => x ⟨i', j'⟩)) →
      blockComposeRel R g x ((if b then r else l).eval x) := by
  intro x hx
  have hxi : (assign (ρ i) j b).Agrees (fun j' => x ⟨i, j'⟩) := by simpa using hx i
  have hxOrig : ∀ i' : ι, (ρ i').Agrees (fun j' => x ⟨i', j'⟩) := by
    intro i'
    by_cases heq : i' = i
    · subst heq
      exact hExt (fun j' => x ⟨i', j'⟩) hxi
    · simpa [Function.update_of_ne heq] using hx i'
  have hxb : x ⟨i, j⟩ = b := hxi j b (Function.update_self ..)
  have hEv := hT x hxOrig
  rw [eval_node, hxb] at hEv
  cases b <;> simpa using hEv

private theorem weightedDepth_leaf_case
    {ι O : Type*} {κ : ι → Type*} [∀ i, Finite (κ i)]
    {R : (ι → Bool) → O → Prop} {g : (i : ι) → (κ i → Bool) → Bool}
    {o : O} {openSet : Finset ι} {ρ : (i : ι) → PartialAssignment (κ i)} {val : ι → Bool}
    (hOpen : ∀ i ∈ openSet, 1 ≤ complexity (g i ∘ (ρ i).fill))
    (hClosed : ∀ i ∉ openSet, ∀ u : κ i → Bool, (ρ i).Agrees u → g i u = val i)
    (hT : ∀ x : (Σ i, κ i) → Bool,
      (∀ i : ι, (ρ i).Agrees (fun j => x ⟨i, j⟩)) →
      blockComposeRel R g x ((leaf o).eval x)) :
    ∃ t : DecisionTree ι O,
      (∀ z : ι → Bool, (∀ i ∉ openSet, z i = val i) → R z (t.eval z)) ∧
      t.weightedDepth (fun i => complexity (g i)) ≤
        (leaf o : DecisionTree (Σ i, κ i) O).depth +
          ∑ i ∈ openSet, (complexity (g i) - complexity (g i ∘ (ρ i).fill)) := by
  refine ⟨leaf o, ?_, by simp [weightedDepth_leaf]⟩
  intro z hz
  have hEx : ∀ i : ι, ∃ u : κ i → Bool, (ρ i).Agrees u ∧ g i u = z i := by
    intro i
    by_cases hi : i ∈ openSet
    · exact exists_agrees_eq_of_one_le_complexity_comp_fill (hOpen i hi) (z i)
    · refine ⟨(ρ i).fill (fun _ => false), PartialAssignment.agrees_fill (ρ i) _, ?_⟩
      rw [hClosed i hi _ (PartialAssignment.agrees_fill (ρ i) _), hz i hi]
  choose u huExt huEq using hEx
  let x : (Σ i, κ i) → Bool := fun p => u p.fst p.snd
  have hEval := hT x fun i => huExt i
  simp only [eval_leaf, blockComposeRel] at hEval
  have hgz : (fun i => g i (fun j => x ⟨i, j⟩)) = z := funext huEq
  rw [hgz] at hEval
  simpa [eval_leaf] using hEval

private theorem weightedDepth_open_fixed_case
    {ι O : Type*} {κ : ι → Type*} [∀ i, Finite (κ i)]
    {R : (ι → Bool) → O → Prop} {g : (i : ι) → (κ i → Bool) → Bool}
    {i : ι} {j : κ i} {b : Bool} {l r : DecisionTree (Σ i', κ i') O}
    {openSet : Finset ι} {ρ : (i' : ι) → PartialAssignment (κ i')} {val : ι → Bool}
    (hρij : ρ i j = some b)
    (hT : ∀ x : (Σ i', κ i') → Bool,
      (∀ i' : ι, (ρ i').Agrees (fun j' => x ⟨i', j'⟩)) →
      blockComposeRel R g x ((node ⟨i, j⟩ l r).eval x))
    (ihChild :
      (∀ x : (Σ i', κ i') → Bool,
        (∀ i' : ι, (ρ i').Agrees (fun j' => x ⟨i', j'⟩)) →
        blockComposeRel R g x ((if b then r else l).eval x)) →
      ∃ t : DecisionTree ι O,
        (∀ z : ι → Bool, (∀ i' ∉ openSet, z i' = val i') → R z (t.eval z)) ∧
        t.weightedDepth (fun i' => complexity (g i')) ≤
          (if b then r else l).depth +
            ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ i').fill))) :
    ∃ t : DecisionTree ι O,
      (∀ z : ι → Bool, (∀ i' ∉ openSet, z i' = val i') → R z (t.eval z)) ∧
      t.weightedDepth (fun i' => complexity (g i')) ≤
        (node ⟨i, j⟩ l r).depth +
          ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ i').fill)) := by
  have hTchild : ∀ x : (Σ i', κ i') → Bool,
      (∀ i' : ι, (ρ i').Agrees (fun j' => x ⟨i', j'⟩)) →
      blockComposeRel R g x ((if b then r else l).eval x) := by
    intro x hx
    have hEv := hT x hx
    have hxb : x ⟨i, j⟩ = b := hx i j b hρij
    rw [eval_node, hxb] at hEv
    cases b <;> simpa using hEv
  obtain ⟨t, htSol, htDepth⟩ := ihChild hTchild
  refine ⟨t, htSol, le_trans htDepth (Nat.add_le_add_right ?_ _)⟩
  rw [depth_node]
  cases b
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)

private theorem weightedDepth_open_keep_case
    {ι O : Type*} [DecidableEq ι] {κ : ι → Type*} [∀ i, Finite (κ i)] [∀ i, DecidableEq (κ i)]
    {R : (ι → Bool) → O → Prop} {g : (i : ι) → (κ i → Bool) → Bool}
    {i : ι} {j : κ i} {l r : DecisionTree (Σ i', κ i') O}
    {openSet : Finset ι} {ρ : (i' : ι) → PartialAssignment (κ i')} {val : ι → Bool}
    (hi : i ∈ openSet) (hρij : ρ i j = none)
    (hOpen : ∀ i' ∈ openSet, 1 ≤ complexity (g i' ∘ (ρ i').fill))
    (hClosed : ∀ i' ∉ openSet, ∀ u : κ i' → Bool, (ρ i').Agrees u → g i' u = val i')
    (hT : ∀ x : (Σ i', κ i') → Bool,
      (∀ i' : ι, (ρ i').Agrees (fun j' => x ⟨i', j'⟩)) →
      blockComposeRel R g x ((node ⟨i, j⟩ l r).eval x))
    {b : Bool} (hbPos : 1 ≤ complexity (g i ∘ (assign (ρ i) j b).fill))
    (hbStep : complexity (g i ∘ (ρ i).fill) ≤ complexity (g i ∘ (assign (ρ i) j b).fill) + 1)
    (ihChild :
      let ρ' := Function.update ρ i (assign (ρ i) j b)
      (∀ i' ∈ openSet, 1 ≤ complexity (g i' ∘ (ρ' i').fill)) →
      (∀ i' ∉ openSet, ∀ u : κ i' → Bool, (ρ' i').Agrees u → g i' u = val i') →
      (∀ x : (Σ i', κ i') → Bool,
        (∀ i' : ι, (ρ' i').Agrees (fun j' => x ⟨i', j'⟩)) →
        blockComposeRel R g x ((if b then r else l).eval x)) →
      ∃ t : DecisionTree ι O,
        (∀ z : ι → Bool, (∀ i' ∉ openSet, z i' = val i') → R z (t.eval z)) ∧
        t.weightedDepth (fun i' => complexity (g i')) ≤
          (if b then r else l).depth +
            ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ' i').fill))) :
    ∃ t : DecisionTree ι O,
      (∀ z : ι → Bool, (∀ i' ∉ openSet, z i' = val i') → R z (t.eval z)) ∧
      t.weightedDepth (fun i' => complexity (g i')) ≤
        (node ⟨i, j⟩ l r).depth +
          ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ i').fill)) := by
  let ρ' := Function.update ρ i (assign (ρ i) j b)
  have hOpen' : ∀ i' ∈ openSet, 1 ≤ complexity (g i' ∘ (ρ' i').fill) := fun i' hi' => by
    by_cases heq : i' = i
    · subst heq
      simpa [ρ'] using hbPos
    · simp [ρ', Function.update_of_ne heq, hOpen i' hi']
  have hClosed' :
      ∀ i' ∉ openSet, ∀ u : κ i' → Bool, (ρ' i').Agrees u → g i' u = val i' := fun i' hi' u hu => by
    have hne : i' ≠ i := fun heq => hi' (heq ▸ hi)
    exact hClosed i' hi' u (by simpa [ρ', Function.update_of_ne hne] using hu)
  have hSumDiff :
      ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ' i').fill)) ≤
        (∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ i').fill))) + 1 := by
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
    have hRest :
        ∑ i' ∈ openSet.erase i, (complexity (g i') - complexity (g i' ∘ (ρ' i').fill)) =
        ∑ i' ∈ openSet.erase i, (complexity (g i') - complexity (g i' ∘ (ρ i').fill)) :=
      Finset.sum_congr rfl fun i' hi' => by
        simp [ρ', Function.update_of_ne (Finset.mem_erase.1 hi').1]
    rw [hRest]
    have hle1 := complexity_comp_fill_le (ρ i) (g i)
    have hle2 := complexity_comp_fill_le (ρ' i) (g i)
    have hstep' : complexity (g i ∘ (ρ i).fill) ≤ complexity (g i ∘ (ρ' i).fill) + 1 := by
      simpa [ρ'] using hbStep
    omega
  have hTchild := blockComposeRel_eval_branch_of_update (b := b)
    (fun u hu => ((PartialAssignment.agrees_update_iff_of_eq_none hρij b u).1 hu).1) hT
  obtain ⟨t, htSol, htDepth⟩ := ihChild hOpen' hClosed' hTchild
  have hChildDepth : (if b then r else l).depth + 1 ≤ (node ⟨i, j⟩ l r).depth := by
    cases b <;> simp [depth_node]
  dsimp only [ρ'] at hSumDiff
  exact ⟨t, htSol, by omega⟩

private theorem weightedDepth_close_branch
    {ι O : Type*} [DecidableEq ι] {κ : ι → Type*} [∀ i, Finite (κ i)] [∀ i, DecidableEq (κ i)]
    {R : (ι → Bool) → O → Prop} {g : (i : ι) → (κ i → Bool) → Bool}
    {i : ι} {j : κ i} {l r : DecisionTree (Σ i', κ i') O}
    {openSet : Finset ι} {ρ : (i' : ι) → PartialAssignment (κ i')} {val : ι → Bool}
    (hi : i ∈ openSet) (hρij : ρ i j = none) (hrc1 : complexity (g i ∘ (ρ i).fill) = 1)
    (hOpen : ∀ i' ∈ openSet, 1 ≤ complexity (g i' ∘ (ρ i').fill))
    (hClosed : ∀ i' ∉ openSet, ∀ u : κ i' → Bool, (ρ i').Agrees u → g i' u = val i')
    (hT : ∀ x : (Σ i', κ i') → Bool,
      (∀ i' : ι, (ρ i').Agrees (fun j' => x ⟨i', j'⟩)) →
      blockComposeRel R g x ((node ⟨i, j⟩ l r).eval x))
    {target b : Bool}
    (hbConst : ∀ u : κ i → Bool, (assign (ρ i) j b).Agrees u → g i u = target)
    (ihChild :
      let ρ' := Function.update ρ i (assign (ρ i) j b)
      let val' := Function.update val i target
      (∀ i' ∈ openSet.erase i, 1 ≤ complexity (g i' ∘ (ρ' i').fill)) →
      (∀ i' ∉ openSet.erase i, ∀ u : κ i' → Bool, (ρ' i').Agrees u → g i' u = val' i') →
      (∀ x : (Σ i', κ i') → Bool,
        (∀ i' : ι, (ρ' i').Agrees (fun j' => x ⟨i', j'⟩)) →
        blockComposeRel R g x ((if b then r else l).eval x)) →
      ∃ tSub : DecisionTree ι O,
        (∀ z : ι → Bool, (∀ i' ∉ openSet.erase i, z i' = val' i') → R z (tSub.eval z)) ∧
        tSub.weightedDepth (fun i' => complexity (g i')) ≤
          (if b then r else l).depth +
            ∑ i' ∈ openSet.erase i, (complexity (g i') - complexity (g i' ∘ (ρ' i').fill))) :
    ∃ tSub : DecisionTree ι O,
      (∀ z : ι → Bool, (∀ i' ∉ openSet.erase i, z i' = Function.update val i target i') →
        R z (tSub.eval z)) ∧
      tSub.weightedDepth (fun i' => complexity (g i')) + complexity (g i) ≤
        (node ⟨i, j⟩ l r).depth +
          ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ i').fill)) := by
  let ρ' := Function.update ρ i (assign (ρ i) j b)
  let val' := Function.update val i target
  have hOpen' : ∀ i' ∈ openSet.erase i, 1 ≤ complexity (g i' ∘ (ρ' i').fill) := fun i' hi' => by
    rcases Finset.mem_erase.1 hi' with ⟨hne, hiMem⟩
    simpa [ρ', Function.update_of_ne hne] using hOpen i' hiMem
  have hClosed' :
      ∀ i' ∉ openSet.erase i, ∀ u : κ i' → Bool, (ρ' i').Agrees u → g i' u = val' i' := by
    intro i' hi' u hu
    by_cases heq : i' = i
    · subst heq
      simpa [ρ', val'] using hbConst u (by simpa [ρ'] using hu)
    · have hnotMem : i' ∉ openSet := fun hm => hi' (Finset.mem_erase.2 ⟨heq, hm⟩)
      have hu' : (ρ i').Agrees u := by simpa [ρ', Function.update_of_ne heq] using hu
      simpa [val', Function.update_of_ne heq] using hClosed i' hnotMem u hu'
  have hSumErase :
      ∑ i' ∈ openSet.erase i, (complexity (g i') - complexity (g i' ∘ (ρ' i').fill)) =
      ∑ i' ∈ openSet.erase i, (complexity (g i') - complexity (g i' ∘ (ρ i').fill)) :=
    Finset.sum_congr rfl fun i' hi' => by
      simp [ρ', Function.update_of_ne (Finset.mem_erase.1 hi').1]
  have hTchild := blockComposeRel_eval_branch_of_update (b := b)
    (fun u hu => ((PartialAssignment.agrees_update_iff_of_eq_none hρij b u).1 hu).1) hT
  obtain ⟨tSub, htSol, htDepth⟩ := ihChild hOpen' hClosed' hTchild
  rw [hSumErase] at htDepth
  have hChildDepth : (if b then r else l).depth + 1 ≤ (node ⟨i, j⟩ l r).depth := by
    cases b <;> simp [depth_node]
  have hCompGe1 : 1 ≤ complexity (g i) := hrc1 ▸ complexity_comp_fill_le (ρ i) (g i)
  refine ⟨tSub, htSol, ?_⟩
  rw [← Finset.add_sum_erase _ _ hi, hrc1]
  omega

private theorem exists_branch_const_of_both_zero {α : Type*} [Finite α] [DecidableEq α]
    {h : (α → Bool) → Bool} {ρ : PartialAssignment α} {j : α}
    (hpos : 1 ≤ complexity (h ∘ ρ.fill))
    (hd₀ : complexity (h ∘ (assign ρ j false).fill) = 0)
    (hd₁ : complexity (h ∘ (assign ρ j true).fill) = 0) :
    ∀ target : Bool, ∃ b : Bool,
      ∀ u : α → Bool, (assign ρ j b).Agrees u → h u = target := by
  have hc₀ : Function.IsConst (h ∘ (assign ρ j false).fill) := complexity_eq_zero_iff.1 hd₀
  have hc₁ : Function.IsConst (h ∘ (assign ρ j true).fill) := complexity_eq_zero_iff.1 hd₁
  set c₀ := h ((assign ρ j false).fill fun _ => false)
  set c₁ := h ((assign ρ j true).fill fun _ => false)
  have hval₀ : ∀ u, (assign ρ j false).Agrees u → h u = c₀ := fun u hu => by
    rw [← PartialAssignment.agrees_iff_fill_eq.1 hu]
    exact hc₀ u (fun _ => false)
  have hval₁ : ∀ u, (assign ρ j true).Agrees u → h u = c₁ := fun u hu => by
    rw [← PartialAssignment.agrees_iff_fill_eq.1 hu]
    exact hc₁ u (fun _ => false)
  have hcne : c₀ ≠ c₁ := by
    intro heq
    have hconst : Function.IsConst (h ∘ ρ.fill) := by
      have hall : ∀ u, ρ.Agrees u → h u = c₀ := fun u hu => by
        cases huj : u j with
        | false => exact hval₀ u (hu.update huj)
        | true => exact (hval₁ u (hu.update huj)).trans heq.symm
      intro x y
      simp only [Function.comp_apply]
      rw [hall _ (PartialAssignment.agrees_fill ρ x), hall _ (PartialAssignment.agrees_fill ρ y)]
    have := complexity_eq_zero_iff.2 hconst
    omega
  intro target
  cases hc₀v : c₀ <;> cases hc₁v : c₁ <;> cases target
  · exact absurd (hc₀v.trans hc₁v.symm) hcne
  · exact absurd (hc₀v.trans hc₁v.symm) hcne
  · exact ⟨false, fun u hu => (hval₀ u hu).trans hc₀v⟩
  · exact ⟨true, fun u hu => (hval₁ u hu).trans hc₁v⟩
  · exact ⟨true, fun u hu => (hval₁ u hu).trans hc₁v⟩
  · exact ⟨false, fun u hu => (hval₀ u hu).trans hc₀v⟩
  · exact absurd (hc₀v.trans hc₁v.symm) hcne
  · exact absurd (hc₀v.trans hc₁v.symm) hcne

private theorem weightedDepth_closed_case
    {ι O : Type*} [DecidableEq ι] {κ : ι → Type*} [∀ i, Finite (κ i)] [∀ i, DecidableEq (κ i)]
    {R : (ι → Bool) → O → Prop} {g : (i : ι) → (κ i → Bool) → Bool}
    {i : ι} {j : κ i} {l r : DecisionTree (Σ i', κ i') O}
    {openSet : Finset ι} {ρ : (i' : ι) → PartialAssignment (κ i')} {val : ι → Bool}
    (hi : i ∉ openSet)
    (hOpen : ∀ i' ∈ openSet, 1 ≤ complexity (g i' ∘ (ρ i').fill))
    (hClosed : ∀ i' ∉ openSet, ∀ u : κ i' → Bool, (ρ i').Agrees u → g i' u = val i')
    (hT : ∀ x : (Σ i', κ i') → Bool,
      (∀ i' : ι, (ρ i').Agrees (fun j' => x ⟨i', j'⟩)) →
      blockComposeRel R g x ((node ⟨i, j⟩ l r).eval x))
    (ihChild :
      let b := (ρ i j).getD false
      let ρ' := Function.update ρ i (assign (ρ i) j b)
      (∀ i' ∈ openSet, 1 ≤ complexity (g i' ∘ (ρ' i').fill)) →
      (∀ i' ∉ openSet, ∀ u : κ i' → Bool, (ρ' i').Agrees u → g i' u = val i') →
      (∀ x : (Σ i', κ i') → Bool,
        (∀ i' : ι, (ρ' i').Agrees (fun j' => x ⟨i', j'⟩)) →
        blockComposeRel R g x ((if b then r else l).eval x)) →
      ∃ t : DecisionTree ι O,
        (∀ z : ι → Bool, (∀ i' ∉ openSet, z i' = val i') → R z (t.eval z)) ∧
        t.weightedDepth (fun i' => complexity (g i')) ≤
          (if b then r else l).depth +
            ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ' i').fill))) :
    ∃ t : DecisionTree ι O,
      (∀ z : ι → Bool, (∀ i' ∉ openSet, z i' = val i') → R z (t.eval z)) ∧
      t.weightedDepth (fun i' => complexity (g i')) ≤
        (node ⟨i, j⟩ l r).depth +
          ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ i').fill)) := by
  let b : Bool := (ρ i j).getD false
  let ρ' := Function.update ρ i (assign (ρ i) j b)
  have hOpen' : ∀ i' ∈ openSet, 1 ≤ complexity (g i' ∘ (ρ' i').fill) := fun i' hi' => by
    have hne : i' ≠ i := fun heq => hi (heq ▸ hi')
    simpa [ρ', Function.update_of_ne hne] using hOpen i' hi'
  have hClosed' : ∀ i' ∉ openSet, ∀ u : κ i' → Bool, (ρ' i').Agrees u → g i' u = val i' := by
    intro i' hi' u hu
    by_cases heq : i' = i
    · subst heq
      exact hClosed i' hi' u (agrees_of_update_getD (by simpa [ρ', b] using hu))
    · exact hClosed i' hi' u (by simpa [ρ', Function.update_of_ne heq] using hu)
  have hSumEq :
      ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ' i').fill)) =
      ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ i').fill)) :=
    Finset.sum_congr rfl fun i' hi' => by
      have hne : i' ≠ i := fun heq => hi (heq ▸ hi')
      simp [ρ', Function.update_of_ne hne]
  have hTchild := blockComposeRel_eval_branch_of_update
    (b := b) (fun _ hu => agrees_of_update_getD hu) hT
  obtain ⟨t, htSol, htDepth⟩ := ihChild hOpen' hClosed' hTchild
  rw [hSumEq] at htDepth
  refine ⟨t, htSol, le_trans htDepth (Nat.add_le_add_right ?_ _)⟩
  rw [depth_node]
  split_ifs <;> omega

private theorem weightedDepth_open_close_case
    {ι O : Type*} [DecidableEq ι] {κ : ι → Type*} [∀ i, Finite (κ i)] [∀ i, DecidableEq (κ i)]
    {R : (ι → Bool) → O → Prop} {g : (i : ι) → (κ i → Bool) → Bool}
    {i : ι} {j : κ i} {l r : DecisionTree (Σ i', κ i') O}
    {openSet : Finset ι} {ρ : (i' : ι) → PartialAssignment (κ i')} {val : ι → Bool}
    (hi : i ∈ openSet) (hρij : ρ i j = none) (hrc1 : complexity (g i ∘ (ρ i).fill) = 1)
    (hOpen : ∀ i' ∈ openSet, 1 ≤ complexity (g i' ∘ (ρ i').fill))
    (hClosed : ∀ i' ∉ openSet, ∀ u : κ i' → Bool, (ρ i').Agrees u → g i' u = val i')
    (hT : ∀ x : (Σ i', κ i') → Bool,
      (∀ i' : ι, (ρ i').Agrees (fun j' => x ⟨i', j'⟩)) →
      blockComposeRel R g x ((node ⟨i, j⟩ l r).eval x))
    (hBranchFor : ∀ target : Bool, ∃ b : Bool,
      ∀ u : κ i → Bool, (assign (ρ i) j b).Agrees u → g i u = target)
    (ihChild : ∀ (b target : Bool),
      let ρ' := Function.update ρ i (assign (ρ i) j b)
      let val' := Function.update val i target
      (∀ i' ∈ openSet.erase i, 1 ≤ complexity (g i' ∘ (ρ' i').fill)) →
      (∀ i' ∉ openSet.erase i, ∀ u : κ i' → Bool, (ρ' i').Agrees u → g i' u = val' i') →
      (∀ x : (Σ i', κ i') → Bool,
        (∀ i' : ι, (ρ' i').Agrees (fun j' => x ⟨i', j'⟩)) →
        blockComposeRel R g x ((if b then r else l).eval x)) →
      ∃ tSub : DecisionTree ι O,
        (∀ z : ι → Bool, (∀ i' ∉ openSet.erase i, z i' = val' i') → R z (tSub.eval z)) ∧
        tSub.weightedDepth (fun i' => complexity (g i')) ≤
          (if b then r else l).depth +
            ∑ i' ∈ openSet.erase i, (complexity (g i') - complexity (g i' ∘ (ρ' i').fill))) :
    ∃ t : DecisionTree ι O,
      (∀ z : ι → Bool, (∀ i' ∉ openSet, z i' = val i') → R z (t.eval z)) ∧
      t.weightedDepth (fun i' => complexity (g i')) ≤
        (node ⟨i, j⟩ l r).depth +
          ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ i').fill)) := by
  have hBuild (target : Bool) :
      ∃ tSub : DecisionTree ι O,
        (∀ z : ι → Bool,
          (∀ i' ∉ openSet.erase i, z i' = Function.update val i target i') →
          R z (tSub.eval z)) ∧
        tSub.weightedDepth (fun i' => complexity (g i')) + complexity (g i) ≤
          (node ⟨i, j⟩ l r).depth +
            ∑ i' ∈ openSet, (complexity (g i') - complexity (g i' ∘ (ρ i').fill)) := by
    obtain ⟨b, hbConst⟩ := hBranchFor target
    exact weightedDepth_close_branch hi hρij hrc1 hOpen hClosed hT hbConst (ihChild b target)
  obtain ⟨t₀, ht₀Sol, ht₀Depth⟩ := hBuild false
  obtain ⟨t₁, ht₁Sol, ht₁Depth⟩ := hBuild true
  refine ⟨node i t₀ t₁, fun z hz => ?_, ?_⟩
  · have hUpd : ∀ i' ∉ openSet.erase i, z i' = Function.update val i (z i) i' := fun i' hi' => by
      by_cases heq : i' = i
      · subst heq
        simp
      · simp [Function.update_of_ne heq, hz i' fun hm => hi' (Finset.mem_erase.2 ⟨heq, hm⟩)]
    rw [eval_node]
    cases hzi : z i with
    | false => exact ht₀Sol z (by simpa [hzi] using hUpd)
    | true => exact ht₁Sol z (by simpa [hzi] using hUpd)
  · rw [weightedDepth_node]
    omega

/-- Inductive core of the exact weighted-depth adversary simulation for `blockComposeRel`. -/
private theorem exists_solves_weightedDepth_le_aux
    {ι O : Type*} {κ : ι → Type*} [∀ i, Finite (κ i)]
    {R : (ι → Bool) → O → Prop} {g : (i : ι) → (κ i → Bool) → Bool}
    (T : DecisionTree (Σ i, κ i) O) :
    ∀ (openSet : Finset ι) (ρ : (i : ι) → PartialAssignment (κ i)) (val : ι → Bool),
      (∀ i ∈ openSet, 1 ≤ complexity (g i ∘ (ρ i).fill)) →
      (∀ i ∉ openSet, ∀ u : κ i → Bool, (ρ i).Agrees u → g i u = val i) →
      (∀ x : (Σ i, κ i) → Bool,
        (∀ i : ι, (ρ i).Agrees (fun j => x ⟨i, j⟩)) →
        blockComposeRel R g x (T.eval x)) →
      ∃ t : DecisionTree ι O,
        (∀ z : ι → Bool, (∀ i ∉ openSet, z i = val i) → R z (t.eval z)) ∧
        t.weightedDepth (fun i => complexity (g i)) ≤
          T.depth + ∑ i ∈ openSet, (complexity (g i) - complexity (g i ∘ (ρ i).fill)) := by
  classical
  induction T with
  | leaf o =>
      intro openSet ρ val hOpen hClosed hT
      exact weightedDepth_leaf_case hOpen hClosed hT
  | node p l r ihl ihr =>
      intro openSet ρ val hOpen hClosed hT
      rcases p with ⟨i, j⟩
      by_cases hi : i ∈ openSet
      · cases hρij : ρ i j with
        | some b =>
            refine weightedDepth_open_fixed_case hρij hT fun hTchild => ?_
            cases b with
            | false => exact ihl openSet ρ val hOpen hClosed (by simpa using hTchild)
            | true => exact ihr openSet ρ val hOpen hClosed (by simpa using hTchild)
        | none =>
            let d₀ := complexity (g i ∘ (assign (ρ i) j false).fill)
            let d₁ := complexity (g i ∘ (assign (ρ i) j true).fill)
            have hBranch := complexity_comp_fill_le_max_add_one (g i) (ρ i) j hρij
            by_cases hMaxPos : 1 ≤ max d₀ d₁
            · have hChoice : ∃ b : Bool,
                  1 ≤ complexity (g i ∘ (assign (ρ i) j b).fill) ∧
                  complexity (g i ∘ (ρ i).fill) ≤
                    complexity (g i ∘ (assign (ρ i) j b).fill) + 1 := by
                rcases le_total d₀ d₁ with hle | hge
                · exact ⟨true, by simpa [d₀, d₁, max_eq_right hle] using hMaxPos,
                    by simpa [d₀, d₁, max_eq_right hle] using hBranch⟩
                · exact ⟨false, by simpa [d₀, d₁, max_eq_left hge] using hMaxPos,
                    by simpa [d₀, d₁, max_eq_left hge] using hBranch⟩
              obtain ⟨b, hbPos, hbStep⟩ := hChoice
              refine weightedDepth_open_keep_case hi hρij hOpen hClosed hT hbPos hbStep
                fun hOpen' hClosed' hTchild => ?_
              cases b with
              | false => exact ihl openSet _ val hOpen' hClosed' (by simpa using hTchild)
              | true => exact ihr openSet _ val hOpen' hClosed' (by simpa using hTchild)
            · have hrc1 : complexity (g i ∘ (ρ i).fill) = 1 := by
                have := hOpen i hi
                omega
              have hBranchFor := exists_branch_const_of_both_zero (hOpen i hi)
                (show d₀ = 0 by omega) (show d₁ = 0 by omega)
              refine weightedDepth_open_close_case hi hρij hrc1 hOpen hClosed hT hBranchFor
                fun b _ hOpen' hClosed' hTchild => ?_
              cases b with
              | false => exact ihl (openSet.erase i) _ _ hOpen' hClosed' (by simpa using hTchild)
              | true => exact ihr (openSet.erase i) _ _ hOpen' hClosed' (by simpa using hTchild)
      · refine weightedDepth_closed_case hi hOpen hClosed hT fun hOpen' hClosed' hTchild => ?_
        cases hb : (ρ i j).getD false with
        | false => simpa [hb] using ihl openSet _ val hOpen' hClosed' (by simpa [hb] using hTchild)
        | true => simpa [hb] using ihr openSet _ val hOpen' hClosed' (by simpa [hb] using hTchild)

/-- **Exact Heterogeneous Weighted-Depth Lower Bound for Block-Composed Search Relations**:
for any search relation `R` and surjective inner Boolean functions `g i`, every decision tree `T`
solving `blockComposeRel R g` yields an outer decision tree `t` solving `R` whose weighted depth
under `i ↦ complexity (g i)` is at most `T.depth`. -/
theorem exists_solves_weightedDepth_le_of_solves_blockComposeRel
    {ι O : Type*} [Finite ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)]
    {R : (ι → Bool) → O → Prop}
    {g : (i : ι) → (κ i → Bool) → Bool}
    (hg : ∀ i : ι, Function.Surjective (g i))
    {T : DecisionTree (Σ i, κ i) O}
    (hT : T.Solves (blockComposeRel R g)) :
    ∃ t : DecisionTree ι O,
      t.Solves R ∧ t.weightedDepth (fun i => complexity (g i)) ≤ T.depth := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hOpen : ∀ i ∈ (Finset.univ : Finset ι),
      1 ≤ complexity (g i ∘ (PartialAssignment.empty : PartialAssignment (κ i)).fill) := by
    intro i _
    simpa [Function.comp_def] using one_le_complexity_of_surjective (hg i)
  have hClosed : ∀ i ∉ (Finset.univ : Finset ι),
      ∀ u : κ i → Bool, (PartialAssignment.empty : PartialAssignment (κ i)).Agrees u →
        g i u = false := fun i hi => absurd (Finset.mem_univ i) hi
  obtain ⟨t, htSol, htDepth⟩ :=
    exists_solves_weightedDepth_le_aux (R := R) (g := g) T
      Finset.univ (fun _ => PartialAssignment.empty) (fun _ => false)
      hOpen hClosed (fun x _ => hT x)
  have hSumZero :
      ∑ i ∈ (Finset.univ : Finset ι),
        (complexity (g i) -
          complexity (g i ∘ (PartialAssignment.empty : PartialAssignment (κ i)).fill)) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [Function.comp_def]
  rw [hSumZero, Nat.add_zero] at htDepth
  exact ⟨t, fun z => htSol z fun i hi => absurd (Finset.mem_univ i) hi, htDepth⟩

/-- Upper bound for `blockComposeRel`: substituting optimal inner trees into `t` solves
`blockComposeRel R g` with depth at most `t.weightedDepth (fun i => complexity (g i))`. -/
theorem exists_solves_blockComposeRel_depth_le
    {ι O : Type*} {κ : ι → Type*} [∀ i, Finite (κ i)]
    {R : (ι → Bool) → O → Prop}
    {t : DecisionTree ι O} (ht : t.Solves R)
    (g : (i : ι) → (κ i → Bool) → Bool) :
    ∃ T : DecisionTree (Σ i, κ i) O,
      T.Solves (blockComposeRel R g) ∧
      T.depth ≤ t.weightedDepth (fun i => complexity (g i)) := by
  choose s hsComp hsDepth using fun i => exists_computes_depth_eq_complexity (g i)
  let liftTree : (i : ι) → DecisionTree (Σ i', κ i') Bool :=
    fun i => mapQueries (fun j => ⟨i, j⟩) (s i)
  refine ⟨t.substitute liftTree, ?_, ?_⟩
  · intro x
    rw [eval_substitute]
    have hEq : (fun i => (liftTree i).eval x) = (fun i => g i (fun j => x ⟨i, j⟩)) := by
      funext i
      simp only [liftTree, eval_mapQueries]
      exact hsComp i (fun j => x ⟨i, j⟩)
    rw [hEq]
    exact ht (fun i => g i (fun j => x ⟨i, j⟩))
  · calc
      (t.substitute liftTree).depth ≤ t.weightedDepth (fun i => (liftTree i).depth) :=
        depth_substitute_le t liftTree
      _ = t.weightedDepth (fun i => complexity (g i)) := by
        congr 1
        funext i
        simp [liftTree, depth_mapQueries, hsDepth i]

/-- **Exact Multiplicative Composition Theorem for Search Relations**:
if `g : (κ → Bool) → Bool` is surjective, then
`relComplexity (blockComposeRel R (fun _ => g)) = relComplexity R * complexity g`. -/
theorem relComplexity_blockComposeRel_eq_mul
    {ι κ O : Type*} [Finite ι] [Finite κ]
    (R : (ι → Bool) → O → Prop)
    (g : (κ → Bool) → Bool) (hg : Function.Surjective g) :
    relComplexity (blockComposeRel R (fun _ : ι => g)) =
      relComplexity R * (complexity g : ℕ∞) := by
  apply le_antisymm
  · by_cases htop : relComplexity R = ⊤
    · have hgPos : (complexity g : ℕ∞) ≠ 0 := by
        have h1 : 1 ≤ complexity g := one_le_complexity_of_surjective hg
        exact Nat.cast_ne_zero.2 (by omega)
      rw [htop, ENat.top_mul hgPos]
      exact le_top
    · lift (relComplexity R) to ℕ using htop with d hd
      obtain ⟨t, htSol, htDepth⟩ :=
        exists_solves_depth_le_of_relComplexity_le (le_of_eq hd.symm)
      obtain ⟨T, hTSol, hTDepth⟩ :=
        exists_solves_blockComposeRel_depth_le htSol (fun _ : ι => g)
      rw [weightedDepth_const] at hTDepth
      calc
        relComplexity (blockComposeRel R (fun _ : ι => g)) ≤ (T.depth : ℕ∞) :=
          relComplexity_le_of_solves hTSol
        _ ≤ ((t.depth * complexity g : ℕ) : ℕ∞) := Nat.cast_le.2 hTDepth
        _ ≤ ((d * complexity g : ℕ) : ℕ∞) := Nat.cast_le.2 (Nat.mul_le_mul_right _ htDepth)
        _ = (d : ℕ∞) * (complexity g : ℕ∞) := Nat.cast_mul d (complexity g)
  · refine le_relComplexity fun T hT => ?_
    obtain ⟨t, htSol, htWeighted⟩ :=
      exists_solves_weightedDepth_le_of_solves_blockComposeRel (fun _ => hg) hT
    rw [weightedDepth_const] at htWeighted
    calc
      relComplexity R * (complexity g : ℕ∞) ≤ (t.depth : ℕ∞) * (complexity g : ℕ∞) :=
        mul_le_mul_left (relComplexity_le_of_solves htSol) _
      _ = ((t.depth * complexity g : ℕ) : ℕ∞) := (Nat.cast_mul t.depth (complexity g)).symm
      _ ≤ (T.depth : ℕ∞) := Nat.cast_le.2 htWeighted

/-- **Exact Montanaro–Tal Multiplicative Decision-Tree Composition Theorem**
[Montanaro2014], [Tal2013]: for any outer function `f` and any inner Boolean function `g`,
`complexity (f ⋄ g) = complexity f * complexity g`. -/
theorem complexity_blockCompose_eq_mul
    {ι κ β : Type*} [Finite ι] [Finite κ]
    (f : (ι → Bool) → β) (g : (κ → Bool) → Bool) :
    complexity (fun x : (Σ _ : ι, κ) → Bool => f (fun i => g (fun j => x ⟨i, j⟩))) =
      complexity f * complexity g := by
  by_cases hg : Function.Surjective g
  · have hRel := relComplexity_blockComposeRel_eq_mul (fun z o => o = f z) g hg
    have hLHS :
        relComplexity (blockComposeRel (fun z o => o = f z) (fun _ : ι => g)) =
          (complexity (fun x : (Σ _ : ι, κ) → Bool =>
            f (fun i => g (fun j => x ⟨i, j⟩))) : ℕ∞) :=
      relComplexity_graph_eq_complexity _
    have hRHS : relComplexity (fun z o => o = f z) = (complexity f : ℕ∞) :=
      relComplexity_graph_eq_complexity f
    rw [hLHS, hRHS, ← Nat.cast_mul] at hRel
    exact Nat.cast_inj.1 hRel
  · have hconst : Function.IsConst g := isConst_of_not_surjective hg
    have hg0 : complexity g = 0 := complexity_eq_zero_iff.2 hconst
    have hcomp0 :
        complexity (fun x : (Σ _ : ι, κ) → Bool => f (fun i => g (fun j => x ⟨i, j⟩))) = 0 :=
      complexity_eq_zero_iff.2 fun x y => congrArg f (funext fun i => hconst _ _)
    rw [hcomp0, hg0, mul_zero]

/-- Exact multiplicative decision-tree complexity for canonical
`Cslib.BooleanFunction.blockCompose` [Montanaro2014], [Tal2013]. -/
theorem complexity_booleanBlockCompose_eq_mul
    {m k : ℕ} (f : Cslib.BooleanFunction m) (g : Cslib.BooleanFunction k) :
    complexity (f.blockCompose g) = complexity f * complexity g := by
  let e : (Σ _ : Fin m, Fin k) ≃ Fin (m * k) :=
    (Equiv.sigmaEquivProd (Fin m) (Fin k)).trans finProdFinEquiv
  have hEq :
      (fun x : (Σ _ : Fin m, Fin k) → Bool => (f.blockCompose g) (x ∘ e.symm)) =
        (fun x : (Σ _ : Fin m, Fin k) → Bool => f (fun i => g (fun j => x ⟨i, j⟩))) := by
    funext x
    rw [Cslib.BooleanFunction.blockCompose_apply]
    congr 1
    funext i
    congr 1
    funext j
    simp [Cslib.BitString.block, e]
  rw [← complexity_equiv e (f.blockCompose g), hEq]
  exact complexity_blockCompose_eq_mul f g

/-- Exact power law for deterministic decision-tree complexity of `iterBlockCompose`
[Montanaro2014], [Tal2013]. -/
theorem complexity_iterBlockCompose_eq_pow
    {m : ℕ} (f : Cslib.BooleanFunction m) :
    ∀ r : ℕ, complexity (Cslib.BooleanFunction.iterBlockCompose f r) = (complexity f) ^ r
  | 0 => by
      have hFun :
          Cslib.BooleanFunction.iterBlockCompose f 0 =
            (fun x : Cslib.BitString (m ^ 0) => x ⟨0, Nat.zero_lt_one⟩) :=
        funext (Cslib.BooleanFunction.iterBlockCompose_zero f)
      rw [hFun, pow_zero (complexity f)]
      apply le_antisymm
      · refine (complexity_le_iff).2 ⟨node ⟨0, Nat.zero_lt_one⟩ (leaf false) (leaf true), ?_, ?_⟩
        · intro x
          dsimp only
          rw [eval_node, eval_leaf, eval_leaf]
          cases x ⟨0, Nat.zero_lt_one⟩ <;> rfl
        · simp [depth_node, depth_leaf]
      · exact one_le_complexity_of_surjective fun b => ⟨fun _ => b, rfl⟩
  | r + 1 => by
      rw [Cslib.BooleanFunction.iterBlockCompose_succ f r]
      exact (complexity_booleanBlockCompose_eq_mul
        (Cslib.BooleanFunction.iterBlockCompose f r) f).trans
        (by rw [complexity_iterBlockCompose_eq_pow f r, pow_succ])

end BlockCompositionLowerBound

section SequentialSearchComposition

/-- Sequential composition of query search relations: given `(z₁, z₂)`, find `(i, j)` such that
`R₁ z₁ i` holds and `R₂ i (z₂ i) j` holds. -/
@[expose] def searchComposeRel {ι₁ ι₂ O₁ O₂ : Type*}
    (R₁ : (ι₁ → Bool) → O₁ → Prop) (R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop) :
    (ι₁ ⊕ (O₁ × ι₂) → Bool) → O₁ × O₂ → Prop :=
  fun z ans =>
    R₁ (fun u => z (Sum.inl u)) ans.fst ∧
      R₂ ans.fst (fun v => z (Sum.inr (ans.fst, v))) ans.snd

/-- Decision-tree complexity of a search relation `R` restricted to inputs agreeing with `ρ`. -/
private noncomputable def relRestrComplexity {α O : Type*}
    (R : (α → Bool) → O → Prop) (ρ : PartialAssignment α) : ℕ∞ :=
  ⨅ (t : DecisionTree α O) (_ : ∀ x, ρ.Agrees x → R x (t.eval x)), (t.depth : ℕ∞)

private theorem relRestrComplexity_empty {α O : Type*}
    (R : (α → Bool) → O → Prop) :
    relRestrComplexity R PartialAssignment.empty = relComplexity R := by
  apply le_antisymm
  · exact le_iInf₂ fun t ht => iInf₂_le t (fun x _ => ht x)
  · exact le_iInf₂ fun t ht => iInf₂_le t (fun x => ht x (PartialAssignment.agrees_empty x))

private theorem relRestrComplexity_le {α O : Type*}
    {R : (α → Bool) → O → Prop} {ρ : PartialAssignment α} {t : DecisionTree α O}
    (ht : ∀ x, ρ.Agrees x → R x (t.eval x)) :
    relRestrComplexity R ρ ≤ (t.depth : ℕ∞) :=
  iInf₂_le t ht

private theorem exists_tree_relRestrComplexity_le {α O : Type*}
    {R : (α → Bool) → O → Prop} {ρ : PartialAssignment α} {d : ℕ}
    (h : relRestrComplexity R ρ ≤ (d : ℕ∞)) :
    ∃ t : DecisionTree α O, (∀ x, ρ.Agrees x → R x (t.eval x)) ∧ t.depth ≤ d := by
  by_contra hno
  push Not at hno
  have hge : ((d + 1 : ℕ) : ℕ∞) ≤ relRestrComplexity R ρ :=
    le_iInf₂ fun t ht => Nat.cast_le.2 (Nat.succ_le_of_lt (hno t ht))
  have hlt : (d : ℕ∞) < ((d + 1 : ℕ) : ℕ∞) := Nat.cast_lt.2 (Nat.lt_succ_self d)
  exact not_lt_of_ge (le_trans hge h) hlt

private theorem relRestrComplexity_le_max_add_one {α O : Type*} [DecidableEq α]
    (R : (α → Bool) → O → Prop) (ρ : PartialAssignment α) (j : α) :
    relRestrComplexity R ρ ≤
      max (relRestrComplexity R (assign ρ j false))
          (relRestrComplexity R (assign ρ j true)) + 1 := by
  by_cases h0 : relRestrComplexity R (assign ρ j false) = ⊤
  · simp [h0]
  · by_cases h1 : relRestrComplexity R (assign ρ j true) = ⊤
    · simp [h1]
    · lift (relRestrComplexity R (assign ρ j false)) to ℕ using h0 with d₀ hd₀
      lift (relRestrComplexity R (assign ρ j true)) to ℕ using h1 with d₁ hd₁
      obtain ⟨t₀, ht₀, htd₀⟩ := exists_tree_relRestrComplexity_le (le_of_eq hd₀.symm)
      obtain ⟨t₁, ht₁, htd₁⟩ := exists_tree_relRestrComplexity_le (le_of_eq hd₁.symm)
      have hnode := eval_node_of_agrees ht₀ ht₁
      calc
        relRestrComplexity R ρ ≤ ((node j t₀ t₁).depth : ℕ∞) := relRestrComplexity_le hnode
        _ = ((max t₀.depth t₁.depth + 1 : ℕ) : ℕ∞) := by rw [depth_node]
        _ ≤ ((max d₀ d₁ + 1 : ℕ) : ℕ∞) :=
          Nat.cast_le.2 (Nat.add_le_add_right (max_le_max htd₀ htd₁) 1)
        _ = max (d₀ : ℕ∞) (d₁ : ℕ∞) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, Monotone.map_max Nat.mono_cast]

private theorem exists_update_relRestrComplexity_le_add_one {α O : Type*} [DecidableEq α]
    (R : (α → Bool) → O → Prop) (ρ : PartialAssignment α) (j : α) :
    ∃ b : Bool,
      relRestrComplexity R ρ ≤ relRestrComplexity R (assign ρ j b) + 1 := by
  have hBranch := relRestrComplexity_le_max_add_one R ρ j
  rcases le_total (relRestrComplexity R (assign ρ j false))
      (relRestrComplexity R (assign ρ j true)) with hle | hge
  · exact ⟨true, by simpa [max_eq_right hle] using hBranch⟩
  · exact ⟨false, by simpa [max_eq_left hge] using hBranch⟩

private theorem searchComposeRel_eval_inl_of_update
    {ι₁ ι₂ O₁ O₂ : Type*} [DecidableEq ι₁]
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    {ρ₁ : PartialAssignment ι₁} {ρ₂ : O₁ → PartialAssignment ι₂} {u : ι₁} {b : Bool}
    {l r : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂)}
    (hnone : ρ₁ u = none)
    (hT : ∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
      ρ₁.Agrees (fun u' => z (Sum.inl u')) →
      (∀ i : O₁, (ρ₂ i).Agrees (fun v => z (Sum.inr (i, v)))) →
      searchComposeRel R₁ R₂ z ((node (Sum.inl u) l r).eval z)) :
    ∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
      (assign ρ₁ u b).Agrees (fun u' => z (Sum.inl u')) →
      (∀ i : O₁, (ρ₂ i).Agrees (fun v => z (Sum.inr (i, v)))) →
      searchComposeRel R₁ R₂ z ((if b then r else l).eval z) := by
  intro z hz₁ hz₂
  obtain ⟨hOrig, hzu⟩ := (PartialAssignment.agrees_update_iff_of_eq_none hnone b _).1 hz₁
  have hEv := hT z hOrig hz₂
  rw [eval_node, hzu] at hEv
  cases b <;> simpa using hEv

private theorem searchComposeRel_eval_inr_of_update
    {ι₁ ι₂ O₁ O₂ : Type*} [DecidableEq ι₂] [DecidableEq O₁]
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    {ρ₁ : PartialAssignment ι₁} {ρ₂ : O₁ → PartialAssignment ι₂} {i₀ : O₁} {v : ι₂} {b : Bool}
    {l r : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂)}
    (hnone : ρ₂ i₀ v = none)
    (hT : ∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
      ρ₁.Agrees (fun u' => z (Sum.inl u')) →
      (∀ i : O₁, (ρ₂ i).Agrees (fun v' => z (Sum.inr (i, v')))) →
      searchComposeRel R₁ R₂ z ((node (Sum.inr (i₀, v)) l r).eval z)) :
    ∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
      ρ₁.Agrees (fun u' => z (Sum.inl u')) →
      (∀ i : O₁,
        (Function.update ρ₂ i₀ (assign (ρ₂ i₀) v b) i).Agrees (fun v' => z (Sum.inr (i, v')))) →
      searchComposeRel R₁ R₂ z ((if b then r else l).eval z) := by
  intro z hz₁ hz₂
  obtain ⟨hOrig₀, hzv⟩ :=
    (PartialAssignment.agrees_update_iff_of_eq_none hnone b _).1 (by simpa using hz₂ i₀)
  have hz₂Orig : ∀ i : O₁, (ρ₂ i).Agrees (fun v' => z (Sum.inr (i, v'))) := fun i => by
    by_cases heq : i = i₀
    · subst heq
      exact hOrig₀
    · simpa [Function.update_of_ne heq] using hz₂ i
  have hEv := hT z hz₁ hz₂Orig
  rw [eval_node, hzv] at hEv
  cases b <;> simpa using hEv

private theorem relRestrComplexity_leaf_case
    {ι₁ ι₂ O₁ O₂ : Type*}
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    {ans : O₁ × O₂} {ρ₁ : PartialAssignment ι₁} {ρ₂ : O₁ → PartialAssignment ι₂}
    (hT : ∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
      ρ₁.Agrees (fun u => z (Sum.inl u)) →
      (∀ i : O₁, (ρ₂ i).Agrees (fun v => z (Sum.inr (i, v)))) →
      searchComposeRel R₁ R₂ z ((leaf ans).eval z)) :
    ∃ i : O₁,
      relRestrComplexity R₁ ρ₁ + relRestrComplexity (R₂ i) (ρ₂ i) ≤
        ((leaf ans : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂)).depth : ℕ∞) := by
  classical
  rcases ans with ⟨i, j⟩
  have hR₁ : ∀ x₁ : ι₁ → Bool, ρ₁.Agrees x₁ → R₁ x₁ i := by
    intro x₁ hx₁
    let z : ι₁ ⊕ (O₁ × ι₂) → Bool := fun s =>
      match s with
      | Sum.inl u => x₁ u
      | Sum.inr pair => (ρ₂ pair.fst).fill (fun _ => false) pair.snd
    have hSol := hT z hx₁ fun i' => PartialAssignment.agrees_fill (ρ₂ i') _
    simpa [eval_leaf, searchComposeRel, z] using hSol.1
  have hR₂ : ∀ x₂ : ι₂ → Bool, (ρ₂ i).Agrees x₂ → R₂ i x₂ j := by
    intro x₂ hx₂
    let z : ι₁ ⊕ (O₁ × ι₂) → Bool := fun s =>
      match s with
      | Sum.inl u => ρ₁.fill (fun _ => false) u
      | Sum.inr pair =>
          if pair.fst = i then x₂ pair.snd
          else (ρ₂ pair.fst).fill (fun _ => false) pair.snd
    have hz₂ : ∀ i' : O₁, (ρ₂ i').Agrees (fun v => z (Sum.inr (i', v))) := fun i' => by
      by_cases hEq : i' = i
      · subst hEq
        simpa [z] using hx₂
      · simpa [z, hEq] using PartialAssignment.agrees_fill (ρ₂ i') _
    have hSol := hT z (PartialAssignment.agrees_fill ρ₁ _) hz₂
    simpa [eval_leaf, searchComposeRel, z] using hSol.2
  have h1 : relRestrComplexity R₁ ρ₁ ≤ (0 : ℕ∞) := by
    simpa [depth_leaf] using
      relRestrComplexity_le (t := leaf i) (fun x₁ hx₁ => by simpa [eval_leaf] using hR₁ x₁ hx₁)
  have h2 : relRestrComplexity (R₂ i) (ρ₂ i) ≤ (0 : ℕ∞) := by
    simpa [depth_leaf] using
      relRestrComplexity_le (t := leaf j) (fun x₂ hx₂ => by simpa [eval_leaf] using hR₂ x₂ hx₂)
  exact ⟨i, by simpa [depth_leaf] using add_le_add h1 h2⟩

private theorem relRestrComplexity_fixed_case
    {ι₁ ι₂ O₁ O₂ : Type*}
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    {q : ι₁ ⊕ (O₁ × ι₂)} {l r : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂)}
    {ρ₁ : PartialAssignment ι₁} {ρ₂ : O₁ → PartialAssignment ι₂} {b : Bool}
    (hq : ∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
      ρ₁.Agrees (fun u' => z (Sum.inl u')) →
      (∀ i : O₁, (ρ₂ i).Agrees (fun v' => z (Sum.inr (i, v')))) → z q = b)
    (hT : ∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
      ρ₁.Agrees (fun u' => z (Sum.inl u')) →
      (∀ i : O₁, (ρ₂ i).Agrees (fun v' => z (Sum.inr (i, v')))) →
      searchComposeRel R₁ R₂ z ((node q l r).eval z))
    (ihChild :
      (∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
        ρ₁.Agrees (fun u' => z (Sum.inl u')) →
        (∀ i : O₁, (ρ₂ i).Agrees (fun v' => z (Sum.inr (i, v')))) →
        searchComposeRel R₁ R₂ z ((if b then r else l).eval z)) →
      ∃ i : O₁,
        relRestrComplexity R₁ ρ₁ + relRestrComplexity (R₂ i) (ρ₂ i) ≤
          ((if b then r else l).depth : ℕ∞)) :
    ∃ i : O₁,
      relRestrComplexity R₁ ρ₁ + relRestrComplexity (R₂ i) (ρ₂ i) ≤ ((node q l r).depth : ℕ∞) := by
  have hChild : ∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
      ρ₁.Agrees (fun u' => z (Sum.inl u')) →
      (∀ i : O₁, (ρ₂ i).Agrees (fun v' => z (Sum.inr (i, v')))) →
      searchComposeRel R₁ R₂ z ((if b then r else l).eval z) := fun z hz₁ hz₂ => by
    have hEv := hT z hz₁ hz₂
    rw [eval_node, hq z hz₁ hz₂] at hEv
    cases b <;> simpa using hEv
  obtain ⟨i, hi⟩ := ihChild hChild
  refine ⟨i, le_trans hi ?_⟩
  rw [depth_node]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    exact Nat.cast_le.2 (by omega)

private theorem relRestrComplexity_inl_none_case
    {ι₁ ι₂ O₁ O₂ : Type*} [DecidableEq ι₁]
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    {u : ι₁} {l r : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂)}
    {ρ₁ : PartialAssignment ι₁} {ρ₂ : O₁ → PartialAssignment ι₂} {b : Bool}
    (hρu : ρ₁ u = none)
    (hbStep : relRestrComplexity R₁ ρ₁ ≤ relRestrComplexity R₁ (assign ρ₁ u b) + 1)
    (hT : ∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
      ρ₁.Agrees (fun u' => z (Sum.inl u')) →
      (∀ i : O₁, (ρ₂ i).Agrees (fun v' => z (Sum.inr (i, v')))) →
      searchComposeRel R₁ R₂ z ((node (Sum.inl u) l r).eval z))
    (ihChild :
      let ρ₁' := assign ρ₁ u b
      (∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
        ρ₁'.Agrees (fun u' => z (Sum.inl u')) →
        (∀ i : O₁, (ρ₂ i).Agrees (fun v' => z (Sum.inr (i, v')))) →
        searchComposeRel R₁ R₂ z ((if b then r else l).eval z)) →
      ∃ i : O₁,
        relRestrComplexity R₁ ρ₁' + relRestrComplexity (R₂ i) (ρ₂ i) ≤
          ((if b then r else l).depth : ℕ∞)) :
    ∃ i : O₁,
      relRestrComplexity R₁ ρ₁ + relRestrComplexity (R₂ i) (ρ₂ i) ≤
        ((node (Sum.inl u) l r).depth : ℕ∞) := by
  obtain ⟨i, hi⟩ := ihChild (searchComposeRel_eval_inl_of_update (b := b) hρu hT)
  have hChildDepth :
      ((if b then r else l).depth : ℕ∞) + 1 ≤ ((node (Sum.inl u) l r).depth : ℕ∞) := by
    rw [depth_node, ← Nat.cast_one, ← Nat.cast_add]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact Nat.cast_le.2 (by omega)
  refine ⟨i, ?_⟩
  calc
    relRestrComplexity R₁ ρ₁ + relRestrComplexity (R₂ i) (ρ₂ i)
        ≤ (relRestrComplexity R₁ (assign ρ₁ u b) + 1) +
            relRestrComplexity (R₂ i) (ρ₂ i) := add_le_add hbStep le_rfl
    _ = (relRestrComplexity R₁ (assign ρ₁ u b) +
          relRestrComplexity (R₂ i) (ρ₂ i)) + 1 := by ac_rfl
    _ ≤ ((if b then r else l).depth : ℕ∞) + 1 := add_le_add hi le_rfl
    _ ≤ ((node (Sum.inl u) l r).depth : ℕ∞) := hChildDepth

private theorem relRestrComplexity_inr_none_case
    {ι₁ ι₂ O₁ O₂ : Type*} [DecidableEq ι₂] [DecidableEq O₁]
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    {i₀ : O₁} {v : ι₂} {l r : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂)}
    {ρ₁ : PartialAssignment ι₁} {ρ₂ : O₁ → PartialAssignment ι₂} {b : Bool}
    (hρv : ρ₂ i₀ v = none)
    (hbStep : relRestrComplexity (R₂ i₀) (ρ₂ i₀) ≤
      relRestrComplexity (R₂ i₀) (assign (ρ₂ i₀) v b) + 1)
    (hT : ∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
      ρ₁.Agrees (fun u' => z (Sum.inl u')) →
      (∀ i : O₁, (ρ₂ i).Agrees (fun v' => z (Sum.inr (i, v')))) →
      searchComposeRel R₁ R₂ z ((node (Sum.inr (i₀, v)) l r).eval z))
    (ihChild :
      let ρ₂' := Function.update ρ₂ i₀ (assign (ρ₂ i₀) v b)
      (∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
        ρ₁.Agrees (fun u' => z (Sum.inl u')) →
        (∀ i : O₁, (ρ₂' i).Agrees (fun v' => z (Sum.inr (i, v')))) →
        searchComposeRel R₁ R₂ z ((if b then r else l).eval z)) →
      ∃ i : O₁,
        relRestrComplexity R₁ ρ₁ + relRestrComplexity (R₂ i) (ρ₂' i) ≤
          ((if b then r else l).depth : ℕ∞)) :
    ∃ i : O₁,
      relRestrComplexity R₁ ρ₁ + relRestrComplexity (R₂ i) (ρ₂ i) ≤
        ((node (Sum.inr (i₀, v)) l r).depth : ℕ∞) := by
  obtain ⟨i, hi⟩ := ihChild (searchComposeRel_eval_inr_of_update (b := b) hρv hT)
  have hChildDepth :
      ((if b then r else l).depth : ℕ∞) + 1 ≤ ((node (Sum.inr (i₀, v)) l r).depth : ℕ∞) := by
    rw [depth_node, ← Nat.cast_one, ← Nat.cast_add]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact Nat.cast_le.2 (by omega)
  refine ⟨i, ?_⟩
  by_cases heq : i = i₀
  · subst heq
    have hbStep' : relRestrComplexity (R₂ i) (ρ₂ i) ≤
        relRestrComplexity (R₂ i) (Function.update ρ₂ i (assign (ρ₂ i) v b) i) + 1 := by
      simpa using hbStep
    calc
      relRestrComplexity R₁ ρ₁ + relRestrComplexity (R₂ i) (ρ₂ i)
          ≤ relRestrComplexity R₁ ρ₁ +
              (relRestrComplexity (R₂ i) (Function.update ρ₂ i (assign (ρ₂ i) v b) i) + 1) :=
            add_le_add le_rfl hbStep'
      _ = (relRestrComplexity R₁ ρ₁ +
            relRestrComplexity (R₂ i) (Function.update ρ₂ i (assign (ρ₂ i) v b) i)) + 1 := by
          ac_rfl
      _ ≤ ((if b then r else l).depth : ℕ∞) + 1 := add_le_add hi le_rfl
      _ ≤ ((node (Sum.inr (i, v)) l r).depth : ℕ∞) := hChildDepth
  · have hEq' : Function.update ρ₂ i₀ (assign (ρ₂ i₀) v b) i = ρ₂ i :=
      Function.update_of_ne heq _ _
    rw [hEq'] at hi
    exact le_trans hi (le_trans le_self_add hChildDepth)

/-- Inductive core of the exact additive adversary lower bound for `searchComposeRel`. -/
private theorem exists_relRestrComplexity_add_le_depth_aux
    {ι₁ ι₂ O₁ O₂ : Type*}
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    (T : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂)) :
    ∀ (ρ₁ : PartialAssignment ι₁) (ρ₂ : O₁ → PartialAssignment ι₂),
      (∀ z : ι₁ ⊕ (O₁ × ι₂) → Bool,
        ρ₁.Agrees (fun u => z (Sum.inl u)) →
        (∀ i : O₁, (ρ₂ i).Agrees (fun v => z (Sum.inr (i, v)))) →
        searchComposeRel R₁ R₂ z (T.eval z)) →
      ∃ i : O₁,
        relRestrComplexity R₁ ρ₁ + relRestrComplexity (R₂ i) (ρ₂ i) ≤ (T.depth : ℕ∞) := by
  classical
  induction T with
  | leaf ans =>
      intro ρ₁ ρ₂ hT
      exact relRestrComplexity_leaf_case hT
  | node q l r ihl ihr =>
      intro ρ₁ ρ₂ hT
      cases q with
      | inl u =>
          cases hρu : ρ₁ u with
          | some b =>
              refine relRestrComplexity_fixed_case (fun _ hz₁ _ => hz₁ u b hρu) hT fun hChild => ?_
              cases b with
              | false => exact ihl ρ₁ ρ₂ hChild
              | true => exact ihr ρ₁ ρ₂ hChild
          | none =>
              obtain ⟨b, hbStep⟩ := exists_update_relRestrComplexity_le_add_one R₁ ρ₁ u
              refine relRestrComplexity_inl_none_case hρu hbStep hT fun hChild => ?_
              cases b with
              | false => exact ihl _ ρ₂ hChild
              | true => exact ihr _ ρ₂ hChild
      | inr pair =>
          rcases pair with ⟨i₀, v⟩
          cases hρv : ρ₂ i₀ v with
          | some b =>
              refine relRestrComplexity_fixed_case
                (fun _ _ hz₂ => hz₂ i₀ v b hρv) hT fun hChild => ?_
              cases b with
              | false => exact ihl ρ₁ ρ₂ hChild
              | true => exact ihr ρ₁ ρ₂ hChild
          | none =>
              obtain ⟨b, hbStep⟩ := exists_update_relRestrComplexity_le_add_one (R₂ i₀) (ρ₂ i₀) v
              refine relRestrComplexity_inr_none_case hρv hbStep hT fun hChild => ?_
              cases b with
              | false => exact ihl ρ₁ _ hChild
              | true => exact ihr ρ₁ _ hChild

/-- **Exact Additive Adversary Lower Bound for Sequential Search-Problem Composition**:
every decision tree `T` solving `searchComposeRel R₁ R₂` has depth at least
`relComplexity R₁ + relComplexity (R₂ i)` for some outer witness `i : O₁`. -/
theorem exists_relComplexity_add_le_depth_of_solves_searchComposeRel
    {ι₁ ι₂ O₁ O₂ : Type*}
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    {T : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂)}
    (hT : T.Solves (searchComposeRel R₁ R₂)) :
    ∃ i : O₁, relComplexity R₁ + relComplexity (R₂ i) ≤ (T.depth : ℕ∞) := by
  obtain ⟨i, hi⟩ :=
    exists_relRestrComplexity_add_le_depth_aux (R₁ := R₁) (R₂ := R₂) T
      PartialAssignment.empty (fun _ => PartialAssignment.empty) (fun z _ _ => hT z)
  rw [relRestrComplexity_empty, relRestrComplexity_empty] at hi
  exact ⟨i, hi⟩

/-- Upper bound for sequential search-problem composition via `DecisionTree.bind`. -/
theorem exists_solves_searchComposeRel_depth_le
    {ι₁ ι₂ O₁ O₂ : Type*}
    {R₁ : (ι₁ → Bool) → O₁ → Prop} {R₂ : O₁ → (ι₂ → Bool) → O₂ → Prop}
    {t₁ : DecisionTree ι₁ O₁} (ht₁ : t₁.Solves R₁)
    {t₂ : (i : O₁) → DecisionTree ι₂ O₂} (ht₂ : ∀ i : O₁, (t₂ i).Solves (R₂ i))
    {d₂ : ℕ} (hd₂ : ∀ i : O₁, (t₂ i).depth ≤ d₂) :
    ∃ T : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂),
      T.Solves (searchComposeRel R₁ R₂) ∧ T.depth ≤ t₁.depth + d₂ := by
  let outer : DecisionTree (ι₁ ⊕ (O₁ × ι₂)) O₁ := mapQueries Sum.inl t₁
  let inner : O₁ → DecisionTree (ι₁ ⊕ (O₁ × ι₂)) (O₁ × O₂) :=
    fun i => (mapQueries (fun v => Sum.inr (i, v)) (t₂ i)).map (fun j => (i, j))
  refine ⟨outer.bind inner, ?_, ?_⟩
  · intro z
    rw [eval_bind]
    have hOut : outer.eval z = t₁.eval (fun u => z (Sum.inl u)) := by
      simp [outer, eval_mapQueries, Function.comp_def]
    rw [hOut]
    set i := t₁.eval (fun u => z (Sum.inl u))
    have hIn : (inner i).eval z = (i, (t₂ i).eval (fun v => z (Sum.inr (i, v)))) := by
      simp [inner, eval_map, eval_mapQueries, Function.comp_def]
    rw [hIn]
    exact ⟨ht₁ (fun u => z (Sum.inl u)), ht₂ i (fun v => z (Sum.inr (i, v)))⟩
  · have hInDepth : ∀ i : O₁, (inner i).depth ≤ d₂ := fun i => by
      simpa [inner, depth_map, depth_mapQueries] using hd₂ i
    calc
      (outer.bind inner).depth ≤ outer.depth + d₂ := depth_bind_le outer inner hInDepth
      _ = t₁.depth + d₂ := by simp [outer, depth_mapQueries]

/-- **Exact Additive Composition Identity for Homogeneous Search Relations**:
`relComplexity (searchComposeRel R (fun _ => S)) = relComplexity R + relComplexity S`. -/
theorem relComplexity_searchComposeRel_eq_add
    {ι₁ ι₂ O₁ O₂ : Type*}
    (R : (ι₁ → Bool) → O₁ → Prop) (S : (ι₂ → Bool) → O₂ → Prop) :
    relComplexity (searchComposeRel R (fun _ : O₁ => S)) =
      relComplexity R + relComplexity S := by
  apply le_antisymm
  · by_cases hR : relComplexity R = ⊤
    · rw [hR, top_add]
      exact le_top
    · by_cases hS : relComplexity S = ⊤
      · rw [hS, add_top]
        exact le_top
      · lift (relComplexity R) to ℕ using hR with d₁ hd₁
        lift (relComplexity S) to ℕ using hS with d₂ hd₂
        obtain ⟨t₁, ht₁, hd₁'⟩ :=
          exists_solves_depth_le_of_relComplexity_le (le_of_eq hd₁.symm)
        obtain ⟨t₂, ht₂, hd₂'⟩ :=
          exists_solves_depth_le_of_relComplexity_le (le_of_eq hd₂.symm)
        obtain ⟨T, hTSol, hTDepth⟩ :=
          exists_solves_searchComposeRel_depth_le ht₁ (fun _ : O₁ => ht₂) (fun _ => hd₂')
        calc
          relComplexity (searchComposeRel R (fun _ : O₁ => S)) ≤ (T.depth : ℕ∞) :=
            relComplexity_le_of_solves hTSol
          _ ≤ ((t₁.depth + d₂ : ℕ) : ℕ∞) := Nat.cast_le.2 hTDepth
          _ ≤ ((d₁ + d₂ : ℕ) : ℕ∞) := Nat.cast_le.2 (Nat.add_le_add_right hd₁' d₂)
          _ = (d₁ : ℕ∞) + (d₂ : ℕ∞) := Nat.cast_add d₁ d₂
  · refine le_relComplexity fun T hT => ?_
    obtain ⟨_, hi⟩ := exists_relComplexity_add_le_depth_of_solves_searchComposeRel hT
    exact hi

end SequentialSearchComposition

end Cslib.DecisionTree
