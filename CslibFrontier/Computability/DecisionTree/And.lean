/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.MonomialSparsity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# AND-decision trees

An *AND-decision tree* over Boolean variables indexed by `ι` queries arbitrary conjunctions
(monomials) `andOn S x = ∏_{i ∈ S} xᵢ` at each internal node and branches on the Boolean answer
([KnopLovettMcGuireYuan2021a]; [KnopLovettMcGuireYuan2021b]; [McGuire2026], Section 1). Its depth
is the longest root-to-leaf path, and the *AND-decision tree depth* `AndDecisionTree.complexity f`
(`DT_∧(f)`) is the least depth of an AND-decision tree computing `f`.

Every ordinary coordinate decision tree embeds into an AND-decision tree by querying singletons
(`AndDecisionTree.ofDecisionTree`), so `DT_∧(f) ≤ D(f) ≤ |ι|`
(`complexity_le_decisionTree_complexity`, `complexity_le_card`). Conversely, every AND-decision
tree of depth `d` computes a Boolean function whose multilinear representation has at most `3 ^ d`
nonzero monomials and monomial `ℓ₁`-norm at most `3 ^ d` ([KnopLovettMcGuireYuan2021a];
[McGuire2026], Sections 1–2), giving `log₃ spar(f) ≤ DT_∧(f)` and `‖f‖₁ ≤ 3 ^ DT_∧(f)`.

The dimension-free upper bound `DT_∧(f) = O(log⁷ spar(f))` of Sam McGuire [McGuire2026] is proved
in `CslibFrontier.Computability.DecisionTree.AndSparsity`.

## Main definitions

* `Cslib.BitString.andOn`: the conjunction `∏_{i ∈ S} xᵢ` of a subset `S` of coordinates.
* `Cslib.AndDecisionTree`: AND-decision trees over `ι` with outputs in `β`.
* `Cslib.AndDecisionTree.eval`, `Cslib.AndDecisionTree.depth`, `Cslib.AndDecisionTree.leafCount`,
  `Cslib.AndDecisionTree.Computes`, `Cslib.AndDecisionTree.complexity`.
* `Cslib.AndDecisionTree.ofDecisionTree`, `Cslib.AndDecisionTree.map`,
  `Cslib.AndDecisionTree.mapQueries`.

## Main results

* `Cslib.AndDecisionTree.complexity_le_decisionTree_complexity`,
  `Cslib.AndDecisionTree.complexity_le_card`: `DT_∧(f) ≤ D(f) ≤ |ι|`.
* `Cslib.AndDecisionTree.complexity_const`, `Cslib.AndDecisionTree.complexity_andOn`,
  `Cslib.AndDecisionTree.complexity_not`,
  `Cslib.AndDecisionTree.complexity_comp_equiv`: basic values and invariance laws.
* `Cslib.AndDecisionTree.card_monomialSupport_le_three_pow_complexity`,
  `Cslib.AndDecisionTree.monomialSparsity_le_three_pow_complexity`,
  `Cslib.AndDecisionTree.logb_three_monomialSparsity_le_complexity`:
  `spar(f) ≤ 3 ^ DT_∧(f)` and `log₃ spar(f) ≤ DT_∧(f)`.
* `Cslib.AndDecisionTree.monomialL1Norm_le_three_pow_complexity`: `‖f‖₁ ≤ 3 ^ DT_∧(f)`.

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Guest column: Models of computation between decision
  trees and communication*][KnopLovettMcGuireYuan2021a]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Log-rank and lifting for
  AND-functions*][KnopLovettMcGuireYuan2021b]
-/

public section

namespace Cslib

namespace BitString

/-- The conjunction `∏_{i ∈ S} xᵢ` of the bits of `x` on the subset `S : Finset ι`. -/
@[expose] def andOn {ι : Type*} (S : Finset ι) (x : ι → Bool) : Bool :=
  decide (∀ i ∈ S, x i = true)

@[simp]
theorem andOn_empty {ι : Type*} (x : ι → Bool) : andOn (∅ : Finset ι) x = true := by
  simp [andOn]

@[simp]
theorem andOn_singleton {ι : Type*} (i : ι) (x : ι → Bool) : andOn ({i} : Finset ι) x = x i := by
  simp [andOn]

theorem andOn_eq_true_iff {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    andOn S x = true ↔ ∀ i ∈ S, x i = true := by
  simp [andOn]

theorem andOn_indicator_iff {ι : Type*} [DecidableEq ι] (S X : Finset ι) :
    andOn S (fun i => decide (i ∈ X)) = true ↔ S ⊆ X := by
  simp [andOn, Finset.subset_iff]

theorem andOn_union {ι : Type*} [DecidableEq ι] (S T : Finset ι) (x : ι → Bool) :
    andOn (S ∪ T) x = (andOn S x && andOn T x) := by
  by_cases hS : ∀ i ∈ S, x i = true <;> by_cases hT : ∀ i ∈ T, x i = true <;>
    simp [andOn, Finset.mem_union, or_imp, forall_and, hS, hT]

theorem andOn_and {ι : Type*} (S : Finset ι) (x y : ι → Bool) :
    andOn S (fun i => x i && y i) = (andOn S x && andOn S y) := by
  by_cases hx : ∀ i ∈ S, x i = true <;> by_cases hy : ∀ i ∈ S, y i = true <;>
    simp [andOn, Bool.and_eq_true, forall_and, hx, hy]

theorem bitVal_andOn {ι R : Type*} [CommRing R] (S : Finset ι) (x : ι → Bool) :
    bitVal R (andOn S x) = monomial R S x := by
  rw [andOn, monomial_apply]
  by_cases h : ∀ i ∈ S, x i = true
  · rw [decide_eq_true h, ite_eq_left h, bitVal_true]
  · rw [decide_eq_false h, ite_eq_right h, bitVal_false]

end BitString

/-- An **AND-decision tree** over Boolean variables indexed by `ι` with outputs in `β`: each
internal node queries the conjunction `BitString.andOn query x = ∏_{i ∈ query} xᵢ` and branches
to `ifFalse` (`0`) or `ifTrue` (`1`) ([KnopLovettMcGuireYuan2021b]; [McGuire2026], Section 1). -/
inductive AndDecisionTree (ι β : Type*) : Type _
  /-- Output `val`. -/
  | leaf (val : β) : AndDecisionTree ι β
  /-- Query `BitString.andOn query x`, continuing with `ifFalse` or `ifTrue`. -/
  | node (query : Finset ι) (ifFalse ifTrue : AndDecisionTree ι β) : AndDecisionTree ι β

namespace AndDecisionTree

open BitString Finset

section Core

variable {ι ι' β γ : Type*}

/-- Evaluate an AND-decision tree on input `x : ι → Bool`. -/
@[expose] def eval : AndDecisionTree ι β → (ι → Bool) → β
  | .leaf b, _ => b
  | .node S t₀ t₁, x => if andOn S x then t₁.eval x else t₀.eval x

/-- The depth (longest root-to-leaf path) of an AND-decision tree. -/
@[expose] def depth : AndDecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- The number of leaves of an AND-decision tree. -/
@[expose] def leafCount : AndDecisionTree ι β → ℕ
  | .leaf _ => 1
  | .node _ t₀ t₁ => t₀.leafCount + t₁.leafCount

/-- Predicate asserting that `t` computes `f` on every input `x : ι → Bool`. -/
@[expose] def Computes (t : AndDecisionTree ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ x : ι → Bool, t.eval x = f x

@[simp] theorem eval_leaf (b : β) (x : ι → Bool) : (leaf b).eval x = b := rfl

@[simp] theorem eval_node (S : Finset ι) (t₀ t₁ : AndDecisionTree ι β) (x : ι → Bool) :
    (node S t₀ t₁).eval x = if andOn S x then t₁.eval x else t₀.eval x := rfl

@[simp] theorem depth_leaf (b : β) : (leaf b : AndDecisionTree ι β).depth = 0 := rfl

@[simp] theorem depth_node (S : Finset ι) (t₀ t₁ : AndDecisionTree ι β) :
    (node S t₀ t₁).depth = max t₀.depth t₁.depth + 1 := rfl

/-- Embed an ordinary decision tree as an AND-decision tree querying singletons `{i}`. -/
@[expose] def ofDecisionTree : DecisionTree ι β → AndDecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node {i} (ofDecisionTree t₀) (ofDecisionTree t₁)

@[simp]
theorem eval_ofDecisionTree (t : DecisionTree ι β) (x : ι → Bool) :
    (ofDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [ofDecisionTree, eval, DecisionTree.eval, andOn_singleton]
    cases x i <;> simp [ih₀, ih₁]

@[simp]
theorem depth_ofDecisionTree (t : DecisionTree ι β) : (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp only [ofDecisionTree, depth, DecisionTree.depth, ih₀, ih₁]

/-- Relabel the leaves of an AND-decision tree. -/
@[expose] def map (g : β → γ) : AndDecisionTree ι β → AndDecisionTree ι γ
  | .leaf b => .leaf (g b)
  | .node S t₀ t₁ => .node S (t₀.map g) (t₁.map g)

@[simp]
theorem eval_map (g : β → γ) (t : AndDecisionTree ι β) (x : ι → Bool) :
    (t.map g).eval x = g (t.eval x) := by
  induction t with
  | leaf b => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [map, eval]
    cases andOn S x <;> simp [ih₀, ih₁]

@[simp]
theorem depth_map (g : β → γ) (t : AndDecisionTree ι β) : (t.map g).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ t₀ t₁ ih₀ ih₁ => simp only [map, depth, ih₀, ih₁]

/-- Map every query set `S : Finset ι'` along an embedding `e : ι' ↪ ι`. -/
@[expose] def mapQueries (e : ι' ↪ ι) : AndDecisionTree ι' β → AndDecisionTree ι β
  | .leaf b => .leaf b
  | .node S t₀ t₁ => .node (S.map e) (t₀.mapQueries e) (t₁.mapQueries e)

@[simp]
theorem depth_mapQueries (e : ι' ↪ ι) (t : AndDecisionTree ι' β) :
    (t.mapQueries e).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ t₀ t₁ ih₀ ih₁ => simp only [mapQueries, depth, ih₀, ih₁]

@[simp]
theorem eval_mapQueries (e : ι' ↪ ι) (t : AndDecisionTree ι' β) (x : ι → Bool) :
    (t.mapQueries e).eval x = t.eval (x ∘ e) := by
  induction t with
  | leaf _ => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    have hand : andOn (S.map e) x = andOn S (x ∘ e) := by
      simp [andOn]
    simp only [mapQueries, eval, hand]
    cases andOn S (x ∘ e) <;> simp [ih₀, ih₁]

/-- Deterministic **AND-decision tree depth** `DT_∧(f)`: the minimum depth of an AND-decision tree
computing `f` ([McGuire2026], Section 1). Finiteness ensures the feasible set is nonempty. -/
-- Finiteness restricts the public domain; `sInf` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def complexity [Finite ι] (f : (ι → Bool) → β) : ℕ :=
  sInf {d : ℕ | ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}

/-- Every function `(ι → Bool) → β` on finitely many variables is computed by an AND-decision tree
of depth at most `|ι|`. -/
theorem exists_computes [Fintype ι] (f : (ι → Bool) → β) :
    ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes f
  exact ⟨ofDecisionTree t, fun x => (eval_ofDecisionTree t x).trans (ht x),
    (depth_ofDecisionTree t).le.trans hd⟩

/-- Witness extraction: there exists an AND-decision tree computing `f` of depth at most
`complexity f`. -/
theorem exists_computes_complexity [Finite ι] (f : (ι → Bool) → β) :
    ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth ≤ complexity f := by
  have := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := exists_computes f
  exact Nat.sInf_mem (s := {d : ℕ | ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth ≤ d})
    ⟨t₀.depth, t₀, ht₀, le_rfl⟩

/-- Upper-bound rule: any AND-decision tree computing `f` bounds `DT_∧(f)` by its depth. -/
theorem complexity_le_of_computes [Finite ι] {f : (ι → Bool) → β} {t : AndDecisionTree ι β}
    (ht : t.Computes f) : complexity f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- `DT_∧(f) ≤ D(f)`: AND-decision trees generalize ordinary coordinate decision trees. -/
theorem complexity_le_decisionTree_complexity [Finite ι] (f : (ι → Bool) → β) :
    complexity f ≤ DecisionTree.complexity f := by
  have := Fintype.ofFinite ι
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  have hcomp : (ofDecisionTree t).Computes f := fun x => (eval_ofDecisionTree t x).trans (ht x)
  exact (complexity_le_of_computes hcomp).trans ((depth_ofDecisionTree t).trans hd).le

/-- `DT_∧(f) ≤ |ι|`. -/
theorem complexity_le_card [Fintype ι] (f : (ι → Bool) → β) : complexity f ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_computes f
  exact (complexity_le_of_computes ht).trans hd

/-- Constant functions have AND-decision tree depth `0`. -/
theorem complexity_const [Finite ι] (b : β) : complexity (fun _ : ι → Bool => b) = 0 :=
  Nat.le_zero.mp (complexity_le_of_computes (t := .leaf b) fun _ => rfl)

theorem complexity_eq_zero_of_const [Finite ι] {f : (ι → Bool) → β}
    (h : ∃ b, ∀ x, f x = b) : complexity f = 0 := by
  obtain ⟨b, hb⟩ := h
  exact Nat.le_zero.mp (complexity_le_of_computes (t := .leaf b) fun x => (hb x).symm)

/-- Any conjunction `andOn S` has AND-decision tree depth `1` if `S` is nonempty and `0` if `S` is
empty (contrasting with ordinary decision tree depth `|S|`). -/
theorem complexity_andOn [Finite ι] (S : Finset ι) :
    complexity (andOn S) = if S.Nonempty then 1 else 0 := by
  by_cases hS : S.Nonempty
  · rw [ite_eq_left hS]
    refine le_antisymm ?_ ?_
    · refine (complexity_le_of_computes (t := .node S (.leaf false) (.leaf true)) fun x => ?_).trans
        (by simp)
      cases h : andOn S x <;> simp [h]
    · obtain ⟨t, ht, hd⟩ := exists_computes_complexity (andOn S)
      cases t with
      | leaf b =>
        have h1 : b = true := by simpa [andOn] using ht (fun _ => true)
        have h0 : b = false := by
          obtain ⟨i, hi⟩ := hS
          have := ht (fun _ => false)
          have hf : andOn S (fun _ => false) = false := by
            rw [andOn, decide_eq_false_iff_not]
            exact fun h => Bool.false_ne_true (h i hi)
          rw [eval_leaf, hf] at this
          exact this
        exact absurd (h1.symm.trans h0) (by decide)
      | node _ _ _ => simp at hd; omega
  · rw [ite_eq_right hS]
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact complexity_eq_zero_of_const ⟨true, andOn_empty⟩

/-- Negating the output of a Boolean function preserves `DT_∧(f)`. -/
theorem complexity_not [Finite ι] (f : (ι → Bool) → Bool) :
    complexity (fun x => !f x) = complexity f := by
  have key (g : (ι → Bool) → Bool) : complexity (fun x => !g x) ≤ complexity g := by
    obtain ⟨t, ht, hd⟩ := exists_computes_complexity g
    exact (complexity_le_of_computes (t := t.map (!·)) fun x => by
      simp [ht x]).trans (by simpa using hd)
  refine le_antisymm (key f) ?_
  simpa only [Bool.not_not] using key fun x => !f x

/-- Relabeling variables along an equivalence preserves `DT_∧(f)`. -/
theorem complexity_comp_equiv [Finite ι] [Finite ι'] (e : ι ≃ ι') (f : (ι' → Bool) → β) :
    complexity (fun x => f (x ∘ e.symm)) = complexity f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht, hd⟩ := exists_computes_complexity f
    refine (complexity_le_of_computes (t := t.mapQueries e.symm.toEmbedding) fun x => ?_).trans
      (by simpa using hd)
    rw [eval_mapQueries]
    exact ht (x ∘ e.symm)
  · obtain ⟨t, ht, hd⟩ := exists_computes_complexity (fun x => f (x ∘ e.symm))
    refine (complexity_le_of_computes (t := t.mapQueries e.toEmbedding) fun y => ?_).trans
      (by simpa using hd)
    have hcomp : (y ∘ e) ∘ e.symm = y := by
      funext j
      simp
    simpa [hcomp] using ht (y ∘ e)

end Core

section SparsityAndL1LowerBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem bitVal_eval_node (S : Finset ι) (t₀ t₁ : AndDecisionTree ι Bool) (x : ι → Bool) :
    bitVal ℝ ((node S t₀ t₁).eval x) =
      bitVal ℝ (t₀.eval x) +
        monomial ℝ S x * (bitVal ℝ (t₁.eval x) - bitVal ℝ (t₀.eval x)) := by
  rw [eval_node, ← bitVal_andOn]
  cases andOn S x <;> simp

omit [Fintype ι] [DecidableEq ι] in
private theorem measure_eval_le_three_pow_depth (μ : ((ι → Bool) → ℝ) → ℝ)
    (hconst : ∀ b : Bool, μ (fun _ => bitVal ℝ b) ≤ 1)
    (hadd : ∀ f g, μ (fun x => f x + g x) ≤ μ f + μ g)
    (hsub : ∀ f g, μ (fun x => f x - g x) ≤ μ f + μ g)
    (hmul : ∀ (S : Finset ι) (g : (ι → Bool) → ℝ),
      μ (fun x => monomial ℝ S x * g x) ≤ μ g)
    (t : AndDecisionTree ι Bool) :
    μ (fun x => bitVal ℝ (t.eval x)) ≤ (3 : ℝ) ^ t.depth := by
  induction t with
  | leaf b =>
    simpa [depth] using hconst b
  | node S t₀ t₁ ih₀ ih₁ =>
    have hfun : (fun x => bitVal ℝ ((node S t₀ t₁).eval x)) =
        fun x => bitVal ℝ (t₀.eval x) +
          monomial ℝ S x * (bitVal ℝ (t₁.eval x) - bitVal ℝ (t₀.eval x)) :=
      funext (bitVal_eval_node S t₀ t₁)
    rw [hfun, depth_node, pow_succ]
    have h1 := hadd (fun x => bitVal ℝ (t₀.eval x))
      (fun x => monomial ℝ S x * (bitVal ℝ (t₁.eval x) - bitVal ℝ (t₀.eval x)))
    have h2 := hmul S (fun x => bitVal ℝ (t₁.eval x) - bitVal ℝ (t₀.eval x))
    have h3 := hsub (fun x => bitVal ℝ (t₁.eval x)) (fun x => bitVal ℝ (t₀.eval x))
    have hp0 : (3 : ℝ) ^ t₀.depth ≤ (3 : ℝ) ^ max t₀.depth t₁.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have hp1 : (3 : ℝ) ^ t₁.depth ≤ (3 : ℝ) ^ max t₀.depth t₁.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    linarith

/-- An AND-decision tree of depth `d` computes a function with at most `3 ^ d` nonzero monomials
([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
theorem card_monomialSupport_eval_le_three_pow_depth (t : AndDecisionTree ι Bool) :
    #(monomialSupport fun x => bitVal ℝ (t.eval x)) ≤ 3 ^ t.depth := by
  have h := measure_eval_le_three_pow_depth (ι := ι)
    (fun g => (#(monomialSupport g) : ℝ))
    (fun b => by exact_mod_cast card_monomialSupport_const_le (ι := ι) (bitVal ℝ b))
    (fun f g => by exact_mod_cast card_monomialSupport_add_le f g)
    (fun f g => by exact_mod_cast card_monomialSupport_sub_le f g)
    (fun S g => by exact_mod_cast card_monomialSupport_mul_monomial_le S g)
    t
  exact_mod_cast h

/-- An AND-decision tree of depth `d` computes a function with monomial `ℓ₁`-norm at most `3 ^ d`
([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
theorem monomialL1Norm_eval_le_three_pow_depth (t : AndDecisionTree ι Bool) :
    monomialL1Norm (fun x => bitVal ℝ (t.eval x)) ≤ (3 : ℝ) ^ t.depth :=
  measure_eval_le_three_pow_depth (ι := ι) monomialL1Norm
    (fun b => by rw [monomialL1Norm_const]; cases b <;> norm_num)
    monomialL1Norm_add_le monomialL1Norm_sub_le monomialL1Norm_mul_monomial_le t

/-- Total monomial support size is at most `3 ^ DT_∧(f)`. -/
theorem card_monomialSupport_le_three_pow_complexity (f : (ι → Bool) → Bool) :
    #(monomialSupport fun x => bitVal ℝ (f x)) ≤ 3 ^ complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_complexity f
  have heq : (fun x => bitVal ℝ (f x)) = fun x => bitVal ℝ (t.eval x) :=
    funext fun x => congrArg (bitVal ℝ) (ht x).symm
  rw [heq]
  exact (card_monomialSupport_eval_le_three_pow_depth t).trans
    (Nat.pow_le_pow_right (by norm_num) hd)

/-- Sparsity lower bound on AND-decision tree depth: `spar(f) ≤ 3 ^ DT_∧(f)`
([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
theorem monomialSparsity_le_three_pow_complexity (f : (ι → Bool) → Bool) :
    monomialSparsity (fun x => bitVal ℝ (f x)) ≤ 3 ^ complexity f :=
  (monomialSparsity_le_card_monomialSupport _).trans
    (card_monomialSupport_le_three_pow_complexity f)

/-- Logarithmic form of the sparsity lower bound: `log₃(spar(f)) ≤ DT_∧(f)`
([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
theorem logb_three_monomialSparsity_le_complexity (f : (ι → Bool) → Bool) :
    Real.logb 3 (monomialSparsity fun x => bitVal ℝ (f x)) ≤ complexity f := by
  set s := monomialSparsity fun x => bitVal ℝ (f x)
  rcases Nat.eq_zero_or_pos s with hs0 | hspos
  · simp [hs0]
  · rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 3) (by positivity)]
    rw [Real.rpow_natCast]
    exact_mod_cast monomialSparsity_le_three_pow_complexity f

/-- Monomial `ℓ₁`-norm upper bound in terms of AND-decision tree depth: `‖f‖₁ ≤ 3 ^ DT_∧(f)`
([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
theorem monomialL1Norm_le_three_pow_complexity (f : (ι → Bool) → Bool) :
    monomialL1Norm (fun x => bitVal ℝ (f x)) ≤ (3 : ℝ) ^ complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_complexity f
  have heq : (fun x => bitVal ℝ (f x)) = fun x => bitVal ℝ (t.eval x) :=
    funext fun x => congrArg (bitVal ℝ) (ht x).symm
  rw [heq]
  exact (monomialL1Norm_eval_le_three_pow_depth t).trans
    (pow_le_pow_right₀ (by norm_num) hd)

end SparsityAndL1LowerBounds

end AndDecisionTree

end Cslib
