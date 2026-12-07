/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.Completeness
public import CslibFrontier.Logics.Propositional.Frege.Resolution
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Logics.Propositional.Frege.PHPSwitching
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential lower bounds for bounded-depth Frege proofs of the pigeonhole principle

This module proves the stretched-exponential lower bound
`2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)` for bounded-depth propositional proofs of the pigeonhole
principle `PHP^{n+1}_n` [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996], for both:

1. **Canonical Hilbert–Frege proofs (`Cslib.Logic.PL.Frege.IsProof`)** of bounded alternation depth
   (`Cslib.Logic.PL.Frege.Formula.altDepth φ ≤ d`) refuting
   `(CNF.pigeonhole (n + 1) n).map Clause.toFormula`, lower-bounding the total symbol size
   `Cslib.Logic.PL.Frege.proofSize L`
   (`Cslib.Logic.PL.Frege.two_pow_le_proofSize_of_pigeonhole_refutation` and
   `Cslib.Logic.PL.Frege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`).
2. **Unbounded-fan-in De Morgan `AC⁰`-Frege proofs (`Cslib.Logic.PL.PHP.DMFrege.IsProof`)**
   with excluded middle, arbitrary-arity weakening/permutation/contraction (`weaken`),
   merging/unmerging (`orMerge`/`orUnmerge`), unbounded-fan-in conjunction introduction
   (`andIntro`), and cut (`cut`), refuting `(CNF.pigeonhole (n + 1) n).map DMFormula.ofClause`
   (`Cslib.Logic.PL.PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` and
   `Cslib.Logic.PL.PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`).

The proof constructs a `k`-evaluation (`MatchingTree` assignment) bottom-up across alternation
levels `0, 1, ..., d` using the Pigeonhole Switching Lemma
(`Cslib.Logic.PL.PHP.exists_extension_canonTree_height_lt`), establishes exact local Boolean
homomorphism for negation, flattening disjunction/conjunction/implication, and arbitrary-arity
merging/subset rules, verifies `MatchingTree.IsValid` for all `PHP^{n+1}_n` clauses and every
inference step, and obtains a contradiction at `⊥` (`MatchingTree.not_isValid_leaf_false`).

## Main definitions

* `Cslib.Logic.PL.PHP.DMFormula`: unbounded-fan-in De Morgan formulas (`lit`, `or`, `and`), with
  Boolean evaluation (`eval`), negation (`neg`), syntax-tree size (`subSize`), alternation depth
  (`depth`), and CNF clause translation (`ofClause`).
* `Cslib.Logic.PL.PHP.DMFrege.IsProof`, `Cslib.Logic.PL.PHP.DMFrege.proofSize`: unbounded-fan-in
  De Morgan `AC⁰`-Frege proof system and symbol-size measure.
* `Cslib.Logic.PL.Frege.Formula.toDM`, `Cslib.Logic.PL.Frege.Formula.altDepth`: normalized De
  Morgan translation and alternation depth of canonical `Frege.Formula`s.

## Main results

* `Cslib.Logic.PL.PHP.DMFrege.IsProof.eval`: soundness of unbounded-fan-in `AC⁰`-Frege proofs.
* `Cslib.Logic.PL.Frege.Formula.eval_toDM`,
  `Cslib.Logic.PL.Frege.Formula.altDepth_toFormula_clause_le`: semantic faithfulness of
  `Formula.toDM` and constant alternation depth (`≤ 1`) of `Clause.toFormula`.
* `Cslib.Logic.PL.PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` and
  `Cslib.Logic.PL.PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`:
  stretched-exponential and superpolynomial lower bounds for unbounded-fan-in `AC⁰`-Frege
  refutations of `PHP^{n+1}_n`.
* `Cslib.Logic.PL.Frege.two_pow_le_proofSize_of_pigeonhole_refutation` and
  `Cslib.Logic.PL.Frege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`:
  stretched-exponential and superpolynomial lower bounds on `Frege.proofSize` for bounded-depth
  canonical `Frege.IsProof` refutations of `PHP^{n+1}_n`.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
-/

public section

namespace Cslib.Logic.PL.PHP

open Finset

/-! ### Unbounded-fan-in De Morgan formulas (`DMFormula`) -/

/-- Unbounded-fan-in De Morgan formulas with literals, unbounded `∨`, and unbounded `∧`.
The empty disjunction `.or []` represents `⊥` and the empty conjunction `.and []` represents `⊤`. -/
inductive DMFormula (V : Type*) where
  /-- A literal `(v, true)` (positive) or `(v, false)` (negated). -/
  | lit (v : V) (pos : Bool)
  /-- Unbounded-fan-in disjunction. -/
  | or (fs : List (DMFormula V))
  /-- Unbounded-fan-in conjunction. -/
  | and (fs : List (DMFormula V))

namespace DMFormula

variable {V : Type*}

mutual
  private def dmDecEq [DecidableEq V] : (a b : DMFormula V) → Decidable (a = b)
    | .lit v₁ p₁, .lit v₂ p₂ =>
      match decEq v₁ v₂, decEq p₁ p₂ with
      | isTrue hv, isTrue hp => isTrue (by subst hv; subst hp; rfl)
      | isFalse hv, _ => isFalse (by intro h; cases h; exact hv rfl)
      | _, isFalse hp => isFalse (by intro h; cases h; exact hp rfl)
    | .or fs₁, .or fs₂ =>
      match dmDecEqList fs₁ fs₂ with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .and fs₁, .and fs₂ =>
      match dmDecEqList fs₁ fs₂ with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .lit _ _, .or _ => isFalse (by intro h; cases h)
    | .lit _ _, .and _ => isFalse (by intro h; cases h)
    | .or _, .lit _ _ => isFalse (by intro h; cases h)
    | .or _, .and _ => isFalse (by intro h; cases h)
    | .and _, .lit _ _ => isFalse (by intro h; cases h)
    | .and _, .or _ => isFalse (by intro h; cases h)

  private def dmDecEqList [DecidableEq V] : (as bs : List (DMFormula V)) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
      match dmDecEq a b, dmDecEqList as bs with
      | isTrue ha, isTrue has => isTrue (by subst ha; subst has; rfl)
      | isFalse ha, _ => isFalse (by intro h; cases h; exact ha rfl)
      | _, isFalse has => isFalse (by intro h; cases h; exact has rfl)
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
end

/-- Decidable equality on De Morgan formulas. -/
def decEq [DecidableEq V] : DecidableEq (DMFormula V) := dmDecEq

instance [DecidableEq V] : DecidableEq (DMFormula V) := decEq

mutual
  private def evalAux (σ : V → Bool) : DMFormula V → Bool
    | .lit v pos => if pos then σ v else !σ v
    | .or fs => evalAny σ fs
    | .and fs => evalAll σ fs

  private def evalAny (σ : V → Bool) : List (DMFormula V) → Bool
    | [] => false
    | f :: fs => evalAux σ f || evalAny σ fs

  private def evalAll (σ : V → Bool) : List (DMFormula V) → Bool
    | [] => true
    | f :: fs => evalAux σ f && evalAll σ fs
end

/-- Boolean evaluation of a De Morgan formula. -/
def eval (σ : V → Bool) (f : DMFormula V) : Bool := evalAux σ f

@[simp] theorem eval_lit (σ : V → Bool) (v : V) (pos : Bool) :
    (DMFormula.lit v pos).eval σ = if pos then σ v else !σ v := by
  unfold eval evalAux
  rfl

@[simp] theorem eval_or (σ : V → Bool) (fs : List (DMFormula V)) :
    (DMFormula.or fs).eval σ = fs.any fun f => f.eval σ := by
  change evalAny σ fs = fs.any (evalAux σ)
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [evalAny, List.any_cons, ih]

@[simp] theorem eval_and (σ : V → Bool) (fs : List (DMFormula V)) :
    (DMFormula.and fs).eval σ = fs.all fun f => f.eval σ := by
  change evalAll σ fs = fs.all (evalAux σ)
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [evalAll, List.all_cons, ih]

mutual
  private def negAux : DMFormula V → DMFormula V
    | .lit v pos => .lit v (!pos)
    | .or fs => .and (negList fs)
    | .and fs => .or (negList fs)

  private def negList : List (DMFormula V) → List (DMFormula V)
    | [] => []
    | f :: fs => negAux f :: negList fs
end

/-- Negation pushed to the literals via De Morgan's laws. -/
def neg (f : DMFormula V) : DMFormula V := negAux f

private theorem negList_eq_map (fs : List (DMFormula V)) : negList fs = fs.map neg := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [negList, List.map_cons, neg, ih]

@[simp] theorem neg_lit (v : V) (pos : Bool) : (lit v pos).neg = lit v (!pos) := by
  unfold neg negAux
  rfl

@[simp] theorem neg_or (fs : List (DMFormula V)) : (DMFormula.or fs).neg = .and (fs.map neg) :=
  congrArg DMFormula.and (negList_eq_map fs)

@[simp] theorem neg_and (fs : List (DMFormula V)) : (DMFormula.and fs).neg = .or (fs.map neg) :=
  congrArg DMFormula.or (negList_eq_map fs)

mutual
  private theorem negAux_negAux : ∀ f : DMFormula V, negAux (negAux f) = f
    | .lit v pos => by simp [negAux]
    | .or fs => congrArg DMFormula.or (negList_negList fs)
    | .and fs => congrArg DMFormula.and (negList_negList fs)

  private theorem negList_negList : ∀ fs : List (DMFormula V), negList (negList fs) = fs
    | [] => rfl
    | f :: fs => by simp only [negList, negAux_negAux f, negList_negList fs]
end

@[simp] theorem neg_neg (f : DMFormula V) : f.neg.neg = f := negAux_negAux f

mutual
  private theorem evalAux_negAux (σ : V → Bool) :
      ∀ f : DMFormula V, evalAux σ (negAux f) = !evalAux σ f
    | .lit v pos => by cases pos <;> cases h : σ v <;> simp [negAux, evalAux, h]
    | .or fs => evalAll_negList σ fs
    | .and fs => evalAny_negList σ fs

  private theorem evalAll_negList (σ : V → Bool) :
      ∀ fs : List (DMFormula V), evalAll σ (negList fs) = !evalAny σ fs
    | [] => rfl
    | f :: fs => by
      simp only [negList, evalAll, evalAny, evalAux_negAux σ f, evalAll_negList σ fs, Bool.not_or]

  private theorem evalAny_negList (σ : V → Bool) :
      ∀ fs : List (DMFormula V), evalAny σ (negList fs) = !evalAll σ fs
    | [] => rfl
    | f :: fs => by
      simp only [negList, evalAll, evalAny, evalAux_negAux σ f, evalAny_negList σ fs, Bool.not_and]
end

@[simp] theorem eval_neg (σ : V → Bool) (f : DMFormula V) : f.neg.eval σ = !f.eval σ :=
  evalAux_negAux σ f

mutual
  private def subSizeAux : DMFormula V → ℕ
    | .lit _ _ => 1
    | .or fs => 1 + subSizeList fs
    | .and fs => 1 + subSizeList fs

  private def subSizeList : List (DMFormula V) → ℕ
    | [] => 0
    | f :: fs => subSizeAux f + subSizeList fs
end

/-- Syntax-tree size (number of nodes) of a De Morgan formula. -/
def subSize (f : DMFormula V) : ℕ := subSizeAux f

private theorem subSizeList_eq (fs : List (DMFormula V)) :
    subSizeList fs = (fs.map subSize).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [subSizeList, List.map_cons, List.sum_cons, subSize, ih]

@[simp] theorem subSize_lit (v : V) (pos : Bool) : (DMFormula.lit v pos).subSize = 1 := by
  unfold subSize subSizeAux
  rfl

@[simp] theorem subSize_or (fs : List (DMFormula V)) :
    (DMFormula.or fs).subSize = 1 + (fs.map subSize).sum :=
  congrArg (1 + ·) (subSizeList_eq fs)

@[simp] theorem subSize_and (fs : List (DMFormula V)) :
    (DMFormula.and fs).subSize = 1 + (fs.map subSize).sum :=
  congrArg (1 + ·) (subSizeList_eq fs)

private theorem subSize_pos (f : DMFormula V) : 1 ≤ f.subSize := by
  cases f <;> simp

mutual
  private theorem subSizeAux_negAux : ∀ f : DMFormula V, subSizeAux (negAux f) = subSizeAux f
    | .lit _ _ => rfl
    | .or fs => congrArg (1 + ·) (subSizeList_negList fs)
    | .and fs => congrArg (1 + ·) (subSizeList_negList fs)

  private theorem subSizeList_negList :
      ∀ fs : List (DMFormula V), subSizeList (negList fs) = subSizeList fs
    | [] => rfl
    | f :: fs => by simp only [negList, subSizeList, subSizeAux_negAux f, subSizeList_negList fs]
end

@[simp] theorem subSize_neg (f : DMFormula V) : f.neg.subSize = f.subSize := subSizeAux_negAux f

mutual
  private def depthAux : DMFormula V → ℕ
    | .lit _ _ => 0
    | .or [] => 0
    | .or (f :: fs) => 1 + listDepthAux (f :: fs)
    | .and [] => 0
    | .and (f :: fs) => 1 + listDepthAux (f :: fs)

  private def listDepthAux : List (DMFormula V) → ℕ
    | [] => 0
    | f :: fs => max (depthAux f) (listDepthAux fs)
end

/-- Alternation depth of a De Morgan formula (literals and `⊥`/`⊤` have depth `0`). -/
def depth (f : DMFormula V) : ℕ := depthAux f

/-- Maximum alternation depth across a list of De Morgan formulas (`0` for the empty list). -/
def listDepth (fs : List (DMFormula V)) : ℕ := listDepthAux fs

@[simp] theorem depth_lit (v : V) (pos : Bool) : (DMFormula.lit v pos).depth = 0 := by
  unfold depth depthAux
  rfl

@[simp] theorem depth_or_nil : (DMFormula.or ([] : List (DMFormula V))).depth = 0 := by
  unfold depth depthAux
  rfl

@[simp] theorem depth_and_nil : (DMFormula.and ([] : List (DMFormula V))).depth = 0 := by
  unfold depth depthAux
  rfl

theorem depth_or_cons (f : DMFormula V) (fs : List (DMFormula V)) :
    (DMFormula.or (f :: fs)).depth = 1 + listDepth (f :: fs) := by
  unfold depth depthAux listDepth
  rfl

theorem depth_and_cons (f : DMFormula V) (fs : List (DMFormula V)) :
    (DMFormula.and (f :: fs)).depth = 1 + listDepth (f :: fs) := by
  unfold depth depthAux listDepth
  rfl

theorem depth_le_listDepth {f : DMFormula V} {fs : List (DMFormula V)} (h : f ∈ fs) :
    f.depth ≤ listDepth fs := by
  induction fs with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | hl
    · exact Nat.le_max_left _ _
    · exact (ih hl).trans (Nat.le_max_right _ _)

theorem listDepth_le_iff {fs : List (DMFormula V)} {k : ℕ} :
    listDepth fs ≤ k ↔ ∀ f ∈ fs, f.depth ≤ k := by
  induction fs with
  | nil => simp [listDepth, listDepthAux]
  | cons a l ih =>
    change max a.depth (listDepth l) ≤ k ↔ _
    simp [ih]

theorem depth_or_le {fs : List (DMFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (DMFormula.or fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp
  | cons a l =>
    have := listDepth_le_iff.mpr h
    rw [depth_or_cons]
    omega

theorem depth_and_le {fs : List (DMFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (DMFormula.and fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp
  | cons a l =>
    have := listDepth_le_iff.mpr h
    rw [depth_and_cons]
    omega

theorem depth_lt_of_mem_or {f : DMFormula V} {fs : List (DMFormula V)} (h : f ∈ fs) :
    f.depth < (DMFormula.or fs).depth := by
  cases fs with
  | nil => cases h
  | cons a l =>
    have := depth_le_listDepth h
    rw [depth_or_cons]
    omega

mutual
  private theorem depthAux_negAux : ∀ f : DMFormula V, depthAux (negAux f) = depthAux f
    | .lit _ _ => rfl
    | .or [] => rfl
    | .or (g :: gs) => by
      simp only [negAux, negList, depthAux, listDepthAux, depthAux_negAux g, listDepth_negList gs]
    | .and [] => rfl
    | .and (g :: gs) => by
      simp only [negAux, negList, depthAux, listDepthAux, depthAux_negAux g, listDepth_negList gs]

  private theorem listDepth_negList :
      ∀ fs : List (DMFormula V), listDepthAux (negList fs) = listDepthAux fs
    | [] => rfl
    | f :: fs => by simp only [negList, listDepthAux, depthAux_negAux f, listDepth_negList fs]
end

@[simp] theorem depth_neg (f : DMFormula V) : f.neg.depth = f.depth := depthAux_negAux f

/-- Canonical unbounded-fan-in De Morgan clause formula. -/
@[expose] def ofClause (c : Clause V) : DMFormula V :=
  .or (c.map fun l => .lit l.1 l.2)

@[simp] theorem eval_ofClause (σ : V → Bool) (c : Clause V) :
    (ofClause c).eval σ = c.eval σ := by
  rw [ofClause, eval_or, List.any_map, Clause.eval]
  congr 1
  funext l
  cases hl : l.2 <;> simp [Literal.eval, hl]

theorem depth_ofClause_le (c : Clause V) : (ofClause c).depth ≤ 1 := by
  refine depth_or_le fun f hf => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hf
  exact le_rfl

/-! #### Normalization and closure machinery for `DMFormula` -/

/-- Immediate disjuncts of a De Morgan formula (unwrapping a top-level `.or`). -/
@[expose] def disjuncts : DMFormula V → List (DMFormula V)
  | .or fs => fs
  | f => [f]

/-- Flatten one level of nested top-level `.or` nodes across a list of De Morgan formulas. -/
@[expose] def flattenOr : List (DMFormula V) → List (DMFormula V)
  | [] => []
  | f :: fs => disjuncts f ++ flattenOr fs

/-- Normalized disjunction flattening nested `.or` nodes and collapsing singletons. -/
@[expose] def mkOr (fs : List (DMFormula V)) : DMFormula V :=
  match flattenOr fs with
  | [f] => f
  | gs => .or gs

/-- Normalized conjunction defined by De Morgan duality from `mkOr`. -/
@[expose] def mkAnd (fs : List (DMFormula V)) : DMFormula V :=
  (mkOr (fs.map neg)).neg

/-- Normalized implication `a → b` as `mkOr [a.neg, b]`. -/
@[expose] def mkImp (a b : DMFormula V) : DMFormula V :=
  mkOr [a.neg, b]

theorem flattenOr_eq_flatMap (fs : List (DMFormula V)) :
    flattenOr fs = fs.flatMap disjuncts := by
  induction fs with
  | nil => rfl
  | cons a l ih => simp [flattenOr, ih]

private theorem eval_disjuncts (σ : V → Bool) (f : DMFormula V) :
    (disjuncts f).any (eval σ) = f.eval σ := by
  cases f <;> simp [disjuncts]

private theorem eval_mkOr (σ : V → Bool) (fs : List (DMFormula V)) :
    (mkOr fs).eval σ = fs.any (eval σ) := by
  have hfl : (flattenOr fs).any (eval σ) = fs.any (eval σ) := by
    rw [flattenOr_eq_flatMap, List.any_flatMap]
    congr 1
    funext f
    exact eval_disjuncts σ f
  unfold mkOr
  cases h : flattenOr fs with
  | nil => simpa [h] using hfl
  | cons a l =>
    cases l with
    | nil => simpa [h] using hfl
    | cons b l' => simpa [h] using hfl

private theorem eval_mkAnd (σ : V → Bool) (fs : List (DMFormula V)) :
    (mkAnd fs).eval σ = fs.all (eval σ) := by
  rw [mkAnd, eval_neg, eval_mkOr, List.any_map, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.any_eq_false, List.all_eq_true, Function.comp_apply, eval_neg]
  refine forall_congr' fun f => imp_congr_right fun _ => ?_
  cases f.eval σ <;> simp

private theorem eval_mkImp (σ : V → Bool) (a b : DMFormula V) :
    (mkImp a b).eval σ = (!a.eval σ || b.eval σ) := by
  simp [mkImp, eval_mkOr]

/-- Predicate holding on non-empty disjunctions `.or (_ :: _)`. -/
@[expose] def IsNonemptyOr : DMFormula V → Prop
  | .or (_ :: _) => True
  | _ => False

instance : DecidablePred (IsNonemptyOr (V := V))
  | .lit _ _ => isFalse id
  | .or [] => isFalse id
  | .or (_ :: _) => isTrue trivial
  | .and _ => isFalse id

/-- Insert both `f` and `f.neg` into a finite set of De Morgan formulas. -/
@[expose] def insertPair [DecidableEq V] (f : DMFormula V) (S : Finset (DMFormula V)) :
    Finset (DMFormula V) :=
  Insert.insert f (Insert.insert f.neg S)

private theorem insertPair_subset_insertPair [DecidableEq V] {f : DMFormula V}
    {S T : Finset (DMFormula V)} (h : S ⊆ T) :
    insertPair f S ⊆ insertPair f T :=
  Finset.insert_subset_insert f (Finset.insert_subset_insert f.neg h)

private theorem mem_insertPair_neg [DecidableEq V] {f x : DMFormula V} {S : Finset (DMFormula V)}
    (hS : x ∈ S → x.neg ∈ S) (hx : x ∈ insertPair f S) :
    x.neg ∈ insertPair f S := by
  simp only [insertPair, Finset.mem_insert] at hx ⊢
  rcases hx with rfl | rfl | hxS
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (neg_neg _)
  · exact Or.inr (Or.inr (hS hxS))

private theorem card_filter_insertPair_le [DecidableEq V] (f : DMFormula V)
    (S : Finset (DMFormula V)) :
    ((insertPair f S).filter IsNonemptyOr).card ≤ 1 + (S.filter IsNonemptyOr).card := by
  have hnotBoth : ¬ (f.IsNonemptyOr ∧ f.neg.IsNonemptyOr) := by
    rintro ⟨h1, h2⟩
    cases f with
    | lit _ _ | and _ => exact h1
    | or fs =>
      rw [neg_or] at h2
      exact h2
  simp only [insertPair, Finset.filter_insert]
  split_ifs with h1 h2
  · exact absurd ⟨h1, h2⟩ hnotBoth
  · have := Finset.card_insert_le f (S.filter IsNonemptyOr)
    omega
  · have := Finset.card_insert_le f.neg (S.filter IsNonemptyOr)
    omega
  · omega

/-- Children of a top-level `.or` node, or `[]` for literals and conjunctions. -/
@[expose] def orChildren : DMFormula V → List (DMFormula V)
  | .or fs => fs
  | _ => []

/-- Strictly alternating De Morgan normal form: no singleton `.or`/`.and` and no adjacent identical
connectives. -/
inductive IsNormal : DMFormula V → Prop
  /-- Every literal is in normal form. -/
  | lit (v : V) (pos : Bool) : IsNormal (.lit v pos)
  /-- A disjunction is normal when non-unary and all children are normal non-disjunctions. -/
  | or {fs : List (DMFormula V)} (hlen : fs.length ≠ 1)
      (hno : ∀ g ∈ fs, ∀ hs, g ≠ .or hs) (hch : ∀ g ∈ fs, IsNormal g) : IsNormal (.or fs)
  /-- A conjunction is normal when non-unary and all children are normal non-conjunctions. -/
  | and {fs : List (DMFormula V)} (hlen : fs.length ≠ 1)
      (hno : ∀ g ∈ fs, ∀ hs, g ≠ .and hs) (hch : ∀ g ∈ fs, IsNormal g) : IsNormal (.and fs)

private theorem neg_mem_map_ne {fs : List (DMFormula V)}
    {ctor₁ ctor₂ : List (DMFormula V) → DMFormula V}
    (hdual : ∀ hs, (ctor₂ hs).neg = ctor₁ (hs.map neg))
    (hno : ∀ g ∈ fs, ∀ hs, g ≠ ctor₁ hs) :
    ∀ g ∈ fs.map neg, ∀ hs, g ≠ ctor₂ hs := by
  intro g hg hs hEq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  have hx' := congrArg neg hEq
  rw [neg_neg, hdual] at hx'
  exact hno x hx _ hx'

mutual
  private theorem IsNormal.negAux : ∀ {f : DMFormula V}, f.IsNormal → f.neg.IsNormal
    | .lit _ _, _ => .lit _ _
    | .or _, .or hlen hno hch =>
      neg_or _ ▸ .and (by simp [hlen]) (neg_mem_map_ne neg_and hno) (IsNormal.negOfMem hch)
    | .and _, .and hlen hno hch =>
      neg_and _ ▸ .or (by simp [hlen]) (neg_mem_map_ne neg_or hno) (IsNormal.negOfMem hch)

  private theorem IsNormal.negOfMem : ∀ {fs : List (DMFormula V)},
      (∀ y ∈ fs, y.IsNormal) → ∀ g ∈ fs.map DMFormula.neg, g.IsNormal
    | [], _, _, h => by cases h
    | a :: l, hall, g, hg => by
      rcases List.mem_cons.mp hg with rfl | hl
      · exact IsNormal.negAux (hall a (List.mem_cons_self ..))
      · exact IsNormal.negOfMem (fun y hy => hall y (List.mem_cons_of_mem _ hy)) g hl
end

theorem IsNormal.neg {f : DMFormula V} (h : f.IsNormal) : f.neg.IsNormal :=
  IsNormal.negAux h

private theorem IsNormal.disjuncts_spec {f : DMFormula V} (hf : f.IsNormal) :
    ∀ g ∈ disjuncts f, (∀ hs, g ≠ .or hs) ∧ g.IsNormal := by
  cases hf with
  | lit v pos =>
    intro g hg
    simp only [disjuncts, List.mem_singleton] at hg
    subst hg
    exact ⟨(fun _ h => by cases h), .lit v pos⟩
  | and hlen hno hch =>
    intro g hg
    simp only [disjuncts, List.mem_singleton] at hg
    subst hg
    exact ⟨(fun _ h => by cases h), .and hlen hno hch⟩
  | or _ hno hch => exact fun g hg => ⟨hno g hg, hch g hg⟩

theorem IsNormal.mkOr {fs : List (DMFormula V)} (h : ∀ f ∈ fs, f.IsNormal) :
    (DMFormula.mkOr fs).IsNormal := by
  unfold DMFormula.mkOr
  cases hfl : flattenOr fs with
  | nil => exact .or (by simp) (fun _ hm => by cases hm) (fun _ hm => by cases hm)
  | cons a l =>
    have hall : ∀ g ∈ a :: l, (∀ hs, g ≠ .or hs) ∧ g.IsNormal := by
      intro g hg
      have hg' : g ∈ fs.flatMap disjuncts := by
        rw [← flattenOr_eq_flatMap, hfl]
        exact hg
      obtain ⟨f, hf, hgf⟩ := List.mem_flatMap.mp hg'
      exact (h f hf).disjuncts_spec g hgf
    cases l with
    | nil => exact (hall a (List.mem_cons_self ..)).2
    | cons b l' =>
      exact .or (by simp) (fun g hg => (hall g hg).1) (fun g hg => (hall g hg).2)

theorem IsNormal.mkAnd {fs : List (DMFormula V)} (h : ∀ f ∈ fs, f.IsNormal) :
    (DMFormula.mkAnd fs).IsNormal := by
  refine (IsNormal.mkOr fun g hg => ?_).neg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  exact (h f hf).neg

theorem IsNormal.mkImp {a b : DMFormula V} (ha : a.IsNormal) (hb : b.IsNormal) :
    (DMFormula.mkImp a b).IsNormal :=
  IsNormal.mkOr fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ha.neg
    · exact hb

theorem disjuncts_mkOr_of_isNormal {fs : List (DMFormula V)} (h : ∀ f ∈ fs, f.IsNormal) :
    disjuncts (mkOr fs) = flattenOr fs := by
  unfold mkOr
  cases hf : flattenOr fs with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil =>
      have ha : a ∈ fs.flatMap disjuncts := by
        rw [← flattenOr_eq_flatMap, hf]
        exact List.mem_cons_self ..
      obtain ⟨f, hfmem, hamem⟩ := List.mem_flatMap.mp ha
      have hno := ((h f hfmem).disjuncts_spec a hamem).1
      cases a with
      | or hs => exact absurd rfl (hno hs)
      | lit _ _ => rfl
      | and _ => rfl
    | cons b l' => rfl

private theorem length_disjuncts_le_flattenOr {f : DMFormula V} {fs : List (DMFormula V)}
    (hmem : f ∈ fs) : f.disjuncts.length ≤ (flattenOr fs).length := by
  induction fs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [flattenOr, List.length_append]
    rcases List.mem_cons.mp hmem with rfl | hxs
    · exact Nat.le_add_right _ _
    · exact (ih hxs).trans (Nat.le_add_left _ _)

private theorem depth_le_mkOr {f : DMFormula V} {fs : List (DMFormula V)}
    (hf : f.IsNormal) (hmem : f ∈ fs) : f.depth ≤ (mkOr fs).depth := by
  have hdisjSub : ∀ x ∈ f.disjuncts, x ∈ flattenOr fs := fun x hx =>
    (flattenOr_eq_flatMap fs) ▸ List.mem_flatMap.mpr ⟨f, hmem, hx⟩
  have hlenLe := length_disjuncts_le_flattenOr hmem
  unfold mkOr
  cases hfl : flattenOr fs with
  | nil =>
    cases f with
    | lit _ _ => simp
    | or gs =>
      cases gs with
      | nil => simp
      | cons g _ =>
        have := hdisjSub g (List.mem_cons_self ..)
        rw [hfl] at this
        cases this
    | and gs =>
      have := hdisjSub (.and gs) (List.mem_cons_self ..)
      rw [hfl] at this
      cases this
  | cons a l =>
    cases l with
    | nil =>
      cases f with
      | lit _ _ => simp
      | or gs =>
        cases gs with
        | nil => simp
        | cons g gs' =>
          cases gs' with
          | nil => cases hf with | or hlen _ _ => exact absurd rfl hlen
          | cons g₂ gs'' =>
            rw [hfl] at hlenLe
            simp [disjuncts] at hlenLe
      | and gs =>
        have ha := hdisjSub (.and gs) (List.mem_cons_self ..)
        rw [hfl, List.mem_singleton] at ha
        rw [ha]
    | cons b l' =>
      dsimp only
      cases f with
      | lit _ _ => simp
      | or gs =>
        cases gs with
        | nil => simp
        | cons g gs' =>
          rw [depth_or_cons, depth_or_cons]
          have hle : listDepth (g :: gs') ≤ listDepth (a :: b :: l') :=
            listDepth_le_iff.mpr fun x hx => depth_le_listDepth (hfl ▸ hdisjSub x hx)
          omega
      | and gs =>
        have hlt := depth_lt_of_mem_or (hfl ▸ hdisjSub (.and gs) (List.mem_cons_self ..))
        omega

mutual
  private def closureAux [DecidableEq V] : DMFormula V → Finset (DMFormula V)
    | .lit v pos => insertPair (.lit v pos) ∅
    | .or fs => insertPair (.or fs) (closureList fs)
    | .and fs => insertPair (.and fs) (closureList fs)

  private def closureList [DecidableEq V] : List (DMFormula V) → Finset (DMFormula V)
    | [] => ∅
    | f :: fs => closureAux f ∪ closureList fs
end

/-- Negation-closed subformula closure of a De Morgan formula. -/
def closure [DecidableEq V] (f : DMFormula V) : Finset (DMFormula V) := closureAux f

private theorem mem_closureList_iff [DecidableEq V] {fs : List (DMFormula V)} {x : DMFormula V} :
    x ∈ closureList fs ↔ ∃ g ∈ fs, x ∈ closure g := by
  induction fs with
  | nil => simp [closureList]
  | cons a l ih =>
    simp only [closureList, closure, Finset.mem_union, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun ha => ⟨a, Or.inl rfl, ha⟩) fun ⟨g, hg, hgx⟩ => ⟨g, Or.inr hg, hgx⟩,
      fun ⟨g, hg, hgx⟩ => hg.elim (fun hEq => Or.inl (hEq ▸ hgx)) fun hg' => Or.inr ⟨g, hg', hgx⟩⟩

theorem self_mem_closure [DecidableEq V] (f : DMFormula V) : f ∈ f.closure := by
  cases f <;> exact Finset.mem_insert_self _ _

mutual
  private theorem neg_mem_closureAux [DecidableEq V] :
      ∀ {f x : DMFormula V}, x ∈ closureAux f → x.neg ∈ closureAux f
    | .lit v pos, _, hx => mem_insertPair_neg (fun h => by cases h) hx
    | .or fs, _, hx | .and fs, _, hx => mem_insertPair_neg neg_mem_closureList_of_mem hx

  private theorem neg_mem_closureList_of_mem [DecidableEq V] :
      ∀ {fs : List (DMFormula V)} {x : DMFormula V}, x ∈ closureList fs → x.neg ∈ closureList fs
    | [], _, h => by simp [closureList] at h
    | a :: l, _, hx =>
      Finset.mem_union.mpr <| (Finset.mem_union.mp hx).imp
        neg_mem_closureAux neg_mem_closureList_of_mem
end

theorem neg_mem_closure_of_mem [DecidableEq V] {f x : DMFormula V} (hx : x ∈ f.closure) :
    x.neg ∈ f.closure :=
  neg_mem_closureAux hx

mutual
  private theorem child_mem_closureAux [DecidableEq V] :
      ∀ {f g : DMFormula V} {fs : List (DMFormula V)},
        DMFormula.or fs ∈ closureAux f → g ∈ fs → g ∈ closureAux f
    | .lit v pos, _, _, hf, _ => by
      simp only [closureAux, insertPair, neg_lit, Finset.mem_insert, Finset.notMem_empty,
        or_false] at hf
      rcases hf with h | h <;> cases h
    | .or gs, g, fs, hf, hg => by
      simp only [closureAux, insertPair, Finset.mem_insert] at hf ⊢
      rcases hf with hEq | hNeg | hl
      · injection hEq with hfs
        subst hfs
        exact Or.inr (Or.inr (mem_closureList_iff.mpr ⟨g, hg, self_mem_closure g⟩))
      · rw [neg_or] at hNeg
        cases hNeg
      · exact Or.inr (Or.inr (child_mem_closureList hl hg))
    | .and gs, g, fs, hf, hg => by
      simp only [closureAux, insertPair, Finset.mem_insert] at hf ⊢
      rcases hf with hEq | hNeg | hl
      · cases hEq
      · rw [neg_and] at hNeg
        injection hNeg with hfs
        rw [hfs] at hg
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
        exact Or.inr (Or.inr
          (mem_closureList_iff.mpr ⟨y, hy, neg_mem_closure_of_mem (self_mem_closure y)⟩))
      · exact Or.inr (Or.inr (child_mem_closureList hl hg))

  private theorem child_mem_closureList [DecidableEq V] :
      ∀ {gs fs : List (DMFormula V)} {g : DMFormula V},
        DMFormula.or fs ∈ closureList gs → g ∈ fs → g ∈ closureList gs
    | [], _, _, h, _ => by simp [closureList] at h
    | a :: l, _, _, hf, hg =>
      Finset.mem_union.mpr <| (Finset.mem_union.mp hf).imp
        (fun ha => child_mem_closureAux ha hg) (fun hl => child_mem_closureList hl hg)
end

theorem child_mem_closure [DecidableEq V] {f g : DMFormula V} {fs : List (DMFormula V)}
    (hf : DMFormula.or fs ∈ f.closure) (hg : g ∈ fs) : g ∈ f.closure :=
  child_mem_closureAux hf hg

mutual
  private theorem depth_le_of_mem_closureAux [DecidableEq V] :
      ∀ {f x : DMFormula V}, x ∈ closureAux f → x.depth ≤ f.depth
    | .lit v pos, x, hx => by
      simp only [closureAux, insertPair, neg_lit, Finset.mem_insert, Finset.notMem_empty,
        or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    | .or fs, x, hx => by
      simp only [closureAux, insertPair, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hl
      · exact le_rfl
      · rw [depth_neg]
      · cases fs with
        | nil => simp [closureList] at hl
        | cons _ _ =>
          have hle := depth_le_of_mem_closureList hl
          rw [depth_or_cons]
          omega
    | .and fs, x, hx => by
      simp only [closureAux, insertPair, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hl
      · exact le_rfl
      · rw [depth_neg]
      · cases fs with
        | nil => simp [closureList] at hl
        | cons _ _ =>
          have hle := depth_le_of_mem_closureList hl
          rw [depth_and_cons]
          omega

  private theorem depth_le_of_mem_closureList [DecidableEq V] :
      ∀ {fs : List (DMFormula V)} {x : DMFormula V}, x ∈ closureList fs → x.depth ≤ listDepth fs
    | [], _, h => by simp [closureList] at h
    | a :: l, x, hx => by
      simp only [closureList, Finset.mem_union] at hx
      change x.depth ≤ max a.depth (listDepth l)
      exact hx.elim (fun ha => (depth_le_of_mem_closureAux ha).trans (Nat.le_max_left _ _))
        (fun hl => (depth_le_of_mem_closureList hl).trans (Nat.le_max_right _ _))
end

theorem depth_le_of_mem_closure [DecidableEq V] {f x : DMFormula V} (hx : x ∈ f.closure) :
    x.depth ≤ f.depth :=
  depth_le_of_mem_closureAux hx

mutual
  private theorem card_filter_isNonemptyOr_closureAux_le [DecidableEq V] :
      ∀ f : DMFormula V, ((closureAux f).filter IsNonemptyOr).card ≤ f.subSize
    | .lit v pos => by simpa [closureAux] using card_filter_insertPair_le (.lit v pos) ∅
    | .or fs => by
      rw [subSize_or]
      exact (card_filter_insertPair_le (.or fs) (closureList fs)).trans
        (Nat.add_le_add_left (card_filter_isNonemptyOr_closureList_le fs) 1)
    | .and fs => by
      rw [subSize_and]
      exact (card_filter_insertPair_le (.and fs) (closureList fs)).trans
        (Nat.add_le_add_left (card_filter_isNonemptyOr_closureList_le fs) 1)

  private theorem card_filter_isNonemptyOr_closureList_le [DecidableEq V] :
      ∀ fs : List (DMFormula V), ((closureList fs).filter IsNonemptyOr).card ≤ (fs.map subSize).sum
    | [] => by simp [closureList]
    | a :: l => by
      simp only [closureList, List.map_cons, List.sum_cons, Finset.filter_union]
      exact (Finset.card_union_le ..).trans <|
        Nat.add_le_add (card_filter_isNonemptyOr_closureAux_le a)
          (card_filter_isNonemptyOr_closureList_le l)
end

theorem card_filter_isNonemptyOr_closure_le [DecidableEq V] (f : DMFormula V) :
    (f.closure.filter IsNonemptyOr).card ≤ f.subSize :=
  card_filter_isNonemptyOr_closureAux_le f

mutual
  private theorem closure_neg_eq [DecidableEq V] : ∀ f : DMFormula V, f.neg.closure = f.closure
    | .lit v pos => by
      ext x
      simp only [neg_lit, closure, closureAux, insertPair, Finset.mem_insert, Finset.notMem_empty,
        Bool.not_not, or_false]
      tauto
    | .or fs | .and fs => by
      ext x
      simp only [neg, negAux, closure, closureAux, insertPair, Finset.mem_insert,
        closureList_negList fs, negList_negList fs]
      tauto

  private theorem closureList_negList [DecidableEq V] :
      ∀ fs : List (DMFormula V), closureList (negList fs) = closureList fs
    | [] => rfl
    | a :: l => by
      change a.neg.closure ∪ closureList (negList l) = a.closure ∪ closureList l
      rw [closure_neg_eq a, closureList_negList l]
end

end DMFormula

/-! ### Relative partial matchings and stage-wise hole budget -/

/-- Relative matching `π \ ρ`: keeps only the pairs of `π` whose pigeons are unmatched in `ρ`. -/
private def diffMatching {m n : ℕ} (π ρ : PartialMatching m n) : PartialMatching m n where
  toFun := fun i => if ρ.toFun i = none then π.toFun i else none
  inj := by
    intro i₁ i₂ j h₁ h₂
    split_ifs at h₁ with hρ₁
    split_ifs at h₂ with hρ₂
    exact π.inj h₁ h₂

private theorem size_diffMatching_le {m n k : ℕ} {π ρ : PartialMatching m n}
    (hExt : π.Extends ρ) (hsz : π.size ≤ ρ.size + k) : (diffMatching π ρ).size ≤ k := by
  have hdom : (diffMatching π ρ).dom = π.dom \ ρ.dom := by
    ext i
    simp only [PartialMatching.mem_dom_iff, Finset.mem_sdiff, diffMatching]
    by_cases hρ : ρ.toFun i = none
    · simp [hρ]
    · cases hc : ρ.toFun i with
      | none => exact absurd hc hρ
      | some j => simp
  rw [PartialMatching.size, hdom, Finset.card_sdiff, Finset.inter_eq_left.mpr hExt.dom_subset]
  unfold PartialMatching.size at hsz
  omega

private theorem extends_of_extends_diffMatching {m n : ℕ} {σ π ρ : PartialMatching m n}
    (hσρ : σ.Extends ρ) (hπρ : π.Extends ρ) (hδ : σ.Extends (diffMatching π ρ)) :
    σ.Extends π := by
  intro i j hπ
  cases hρ : ρ.toFun i with
  | none =>
    apply hδ i j
    simp [diffMatching, hρ, hπ]
  | some j' =>
    have h1 := hπρ i j' hρ
    rw [hπ] at h1
    injection h1 with hj
    exact hσρ i j (hj ▸ hρ)

private theorem extends_diffMatching_of_extends {m n : ℕ} {σ π ρ : PartialMatching m n}
    (hσπ : σ.Extends π) : σ.Extends (diffMatching π ρ) := by
  intro i j hδ
  simp only [diffMatching] at hδ
  split_ifs at hδ with hρ
  exact hσπ i j hδ

/-- Backwards free-hole budget across switching stages:
`stageHoles s 0 = 32 * s` and `stageHoles s (k + 1) = 64 * s * (stageHoles s k) ^ 4`. -/
private def stageHoles (s : ℕ) : ℕ → ℕ
  | 0 => 32 * s
  | k + 1 => 64 * s * (stageHoles s k) ^ 4

private theorem thirtytwo_mul_le_stageHoles (s k : ℕ) (hs : 1 ≤ s) :
    32 * s ≤ stageHoles s k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    unfold stageHoles
    have hpow : 1 ≤ (stageHoles s k) ^ 4 := Nat.pow_pos (by omega)
    have hmul : 64 * s ≤ 64 * s * (stageHoles s k) ^ 4 := Nat.le_mul_of_pos_right _ hpow
    omega

private theorem stageHoles_le_pow (s k : ℕ) (hs : 1 ≤ s) :
    stageHoles s k ≤ (64 * s) ^ (2 * 4 ^ k) := by
  have hstrong : stageHoles s k ≤ (64 * s) ^ (2 * 4 ^ k - 1) := by
    induction k with
    | zero =>
      simp only [stageHoles, pow_zero, mul_one]
      have : 2 - 1 = 1 := rfl
      rw [this, pow_one]
      omega
    | succ k ih =>
      unfold stageHoles
      have hpos : 1 ≤ 2 * 4 ^ k := by
        have := Nat.one_le_pow k 4 (by omega)
        omega
      have hexp : 1 + 4 * (2 * 4 ^ k - 1) ≤ 2 * 4 ^ (k + 1) - 1 := by
        rw [pow_succ]
        omega
      have h64s : 1 ≤ 64 * s := Nat.mul_pos (by omega) hs
      calc 64 * s * (stageHoles s k) ^ 4
          ≤ 64 * s * ((64 * s) ^ (2 * 4 ^ k - 1)) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih 4)
        _ = (64 * s) ^ (1 + 4 * (2 * 4 ^ k - 1)) := by
            rw [← pow_mul, ← pow_succ', add_comm, mul_comm 4]
        _ ≤ (64 * s) ^ (2 * 4 ^ (k + 1) - 1) :=
            Nat.pow_le_pow_right h64s hexp
  exact hstrong.trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hs) (Nat.sub_le _ 1))

/-! ### `PHP` matching-tree `k`-evaluations (`KEval`) -/

/-- Depth-`d` matching-tree `k`-evaluation over `PHP^{n+1}_n`. -/
private structure KEval (n s : ℕ) (𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))) (d : ℕ) where
  ρ : PartialMatching (n + 1) n
  tree : DMFormula (Fin (n + 1) × Fin n) → MatchingTree (n + 1) n
  heightLt : ∀ f ∈ 𝒮, f.depth ≤ d → (tree f).height < 2 * s
  treeNeg : ∀ f, tree f.neg = (tree f).neg
  treeOrNil : tree (.or []) = .leaf false
  evalOrIff : ∀ f ∈ 𝒮, f.depth ≤ d → ∀ fs, f = .or fs →
    ∀ τ, τ.Extends ρ → ∀ b, MatchingTree.leaves τ (tree f) = [(τ, b)] →
      (b = true ↔ ∃ g ∈ fs, MatchingTree.leaves τ (tree g) = [(τ, true)])

namespace KEval

variable {n s d : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}

private theorem freeHoles_sub_le_of_mem_leaves {ρ π : PartialMatching (n + 1) n}
    {T : MatchingTree (n + 1) n} {b : Bool} (hmem : (π, b) ∈ MatchingTree.leaves ρ T) :
    π.Extends ρ ∧ ρ.freeHoles.card - T.height ≤ π.freeHoles.card := by
  obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hmem
  have h1 := ρ.card_freeHoles_add_size
  have h2 := π.card_freeHoles_add_size
  exact ⟨hExt, by omega⟩

private theorem extendByTree {π : PartialMatching (n + 1) n} {T : MatchingTree (n + 1) n}
    (hht : T.height ≤ π.freeHoles.card) :
    ∃ τ b, τ.Extends π ∧ π.freeHoles.card - T.height ≤ τ.freeHoles.card ∧
      MatchingTree.leaves τ T = [(τ, b)] := by
  obtain ⟨τ, b, hmem⟩ := MatchingTree.exists_mem_leaves_of_height_le (Nat.le_succ n) hht
  obtain ⟨hExt, hfree⟩ := freeHoles_sub_le_of_mem_leaves hmem
  exact ⟨τ, b, hExt, hfree, MatchingTree.leaves_of_extends_mem_leaves hmem (.refl τ)⟩

private theorem extendByList (E : KEval n s 𝒮 d) {π : PartialMatching (n + 1) n}
    {fs : List (DMFormula (Fin (n + 1) × Fin n))}
    (hfs : ∀ f ∈ fs, f ∈ 𝒮 ∧ f.depth ≤ d)
    (hfree : fs.length * (2 * s) ≤ π.freeHoles.card) :
    ∃ τ, τ.Extends π ∧ π.freeHoles.card - fs.length * (2 * s) ≤ τ.freeHoles.card ∧
      ∀ f ∈ fs, ∃ b, MatchingTree.leaves τ (E.tree f) = [(τ, b)] := by
  induction fs generalizing π with
  | nil => exact ⟨π, .refl π, by simp, fun _ h => by cases h⟩
  | cons a l ih =>
    have ha := hfs a (List.mem_cons_self ..)
    have hht : (E.tree a).height < 2 * s := E.heightLt a ha.1 ha.2
    simp only [List.length_cons, Nat.add_mul, one_mul] at hfree ⊢
    obtain ⟨π₁, ba, hExt₁, hfree₁, hleaf₁⟩ := extendByTree (π := π) (T := E.tree a) (by omega)
    obtain ⟨τ, hExt₂, hfree₂, hdec⟩ := ih (π := π₁)
      (fun f hf => hfs f (List.mem_cons_of_mem _ hf)) (by omega)
    refine ⟨τ, hExt₂.trans hExt₁, by omega, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hl
    · have hmem₁ : (π₁, ba) ∈ MatchingTree.leaves π₁ (E.tree f) := by
        rw [hleaf₁]
        exact List.mem_cons_self ..
      exact ⟨ba, MatchingTree.leaves_of_extends_mem_leaves hmem₁ hExt₂⟩
    · exact hdec f hl

private theorem extendFromLeaf (E : KEval n s 𝒮 d) (hfree : 32 * s ≤ E.ρ.freeHoles.card)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    {π : PartialMatching (n + 1) n} {b : Bool}
    (hleaf : (π, b) ∈ MatchingTree.leaves E.ρ (E.tree f))
    (fs : List (DMFormula (Fin (n + 1) × Fin n))) (hlen : fs.length ≤ 14)
    (hfs : ∀ g ∈ fs, g ∈ 𝒮 ∧ g.depth ≤ d) :
    ∃ τ : PartialMatching (n + 1) n, τ.Extends π ∧ τ.Extends E.ρ ∧
      (15 - fs.length) * (2 * s) ≤ τ.freeHoles.card ∧
      MatchingTree.leaves τ (E.tree f) = [(τ, b)] ∧
      ∀ g ∈ fs, ∃ bg, MatchingTree.leaves τ (E.tree g) = [(τ, bg)] := by
  obtain ⟨hπExt, hπfreeSub⟩ := freeHoles_sub_le_of_mem_leaves hleaf
  have hht := E.heightLt f hfS hfdep
  have hπfree : 15 * (2 * s) ≤ π.freeHoles.card := by omega
  have hmul : fs.length * (2 * s) ≤ 15 * (2 * s) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨τ, hτρ, hτfree, hdec⟩ := E.extendByList hfs (hmul.trans hπfree)
  have hsub : (15 - fs.length) * (2 * s) = 15 * (2 * s) - fs.length * (2 * s) :=
    Nat.sub_mul 15 fs.length (2 * s)
  exact ⟨τ, hτρ, hτρ.trans hπExt, by omega,
    MatchingTree.leaves_of_extends_mem_leaves hleaf hτρ, hdec⟩

private theorem extendFromLeaf1 (E : KEval n s 𝒮 d) (hfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hdepS : ∀ x ∈ 𝒮, x.depth ≤ d) {f g : DMFormula (Fin (n + 1) × Fin n)}
    (hfS : f ∈ 𝒮) (hgS : g ∈ 𝒮) {π : PartialMatching (n + 1) n} {b : Bool}
    (hleaf : (π, b) ∈ MatchingTree.leaves E.ρ (E.tree f)) :
    ∃ τ bg, τ.Extends π ∧ τ.Extends E.ρ ∧ 28 * s ≤ τ.freeHoles.card ∧
      MatchingTree.leaves τ (E.tree f) = [(τ, b)] ∧
      MatchingTree.leaves τ (E.tree g) = [(τ, bg)] := by
  obtain ⟨τ, hτπ, hτρ, hτf, hdet, hdec⟩ := E.extendFromLeaf hfree hfS (hdepS _ hfS) hleaf
    [g] (by simp) fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨hgS, hdepS _ hgS⟩
  obtain ⟨bg, hbg⟩ := hdec g (List.mem_cons_self ..)
  exact ⟨τ, bg, hτπ, hτρ, by simp at hτf; omega, hdet, hbg⟩

private theorem extendFromLeaf2 (E : KEval n s 𝒮 d) (hfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hdepS : ∀ x ∈ 𝒮, x.depth ≤ d) {f g₁ g₂ : DMFormula (Fin (n + 1) × Fin n)}
    (hfS : f ∈ 𝒮) (hg₁S : g₁ ∈ 𝒮) (hg₂S : g₂ ∈ 𝒮) {π : PartialMatching (n + 1) n} {b : Bool}
    (hleaf : (π, b) ∈ MatchingTree.leaves E.ρ (E.tree f)) :
    ∃ τ b₁ b₂, τ.Extends E.ρ ∧ MatchingTree.leaves τ (E.tree f) = [(τ, b)] ∧
      MatchingTree.leaves τ (E.tree g₁) = [(τ, b₁)] ∧
      MatchingTree.leaves τ (E.tree g₂) = [(τ, b₂)] := by
  obtain ⟨τ, -, hτρ, -, hdet, hdec⟩ := E.extendFromLeaf hfree hfS (hdepS _ hfS) hleaf
    [g₁, g₂] (by simp) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hg₁S, hdepS _ hg₁S⟩
      · exact ⟨hg₂S, hdepS _ hg₂S⟩
  obtain ⟨b₁, hb₁⟩ := hdec g₁ (List.mem_cons_self ..)
  obtain ⟨b₂, hb₂⟩ := hdec g₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨τ, b₁, b₂, hτρ, hdet, hb₁, hb₂⟩

private theorem eval_eq_true_of_isValid (E : KEval n s 𝒮 d) {f : DMFormula (Fin (n + 1) × Fin n)}
    (hval : (E.tree f).IsValid E.ρ) {τ : PartialMatching (n + 1) n} (hτρ : τ.Extends E.ρ)
    {b : Bool} (hleaf : MatchingTree.leaves τ (E.tree f) = [(τ, b)]) : b = true :=
  (hval.mono hτρ) τ b (hleaf ▸ List.mem_cons_self ..)

private theorem exists_true_child_of_isValid (E : KEval n s 𝒮 d)
    {fs : List (DMFormula (Fin (n + 1) × Fin n))}
    (hS : .or fs ∈ 𝒮) (hdep : (DMFormula.or fs).depth ≤ d)
    (hval : (E.tree (.or fs)).IsValid E.ρ) {τ : PartialMatching (n + 1) n} (hτρ : τ.Extends E.ρ)
    {b : Bool} (hleaf : MatchingTree.leaves τ (E.tree (.or fs)) = [(τ, b)]) :
    ∃ x ∈ fs, MatchingTree.leaves τ (E.tree x) = [(τ, true)] := by
  have hb := E.eval_eq_true_of_isValid hval hτρ hleaf
  subst hb
  exact (E.evalOrIff _ hS hdep fs rfl τ hτρ true hleaf).mp rfl

private theorem eval_neg_iff (E : KEval n s 𝒮 d) {τ : PartialMatching (n + 1) n}
    {f : DMFormula (Fin (n + 1) × Fin n)} {b : Bool}
    (h : MatchingTree.leaves τ (E.tree f) = [(τ, b)]) :
    MatchingTree.leaves τ (E.tree f.neg) = [(τ, !b)] := by
  rw [E.treeNeg, MatchingTree.leaves_neg, h]
  rfl

private theorem eval_disjuncts_iff (E : KEval n s 𝒮 d) {f : DMFormula (Fin (n + 1) × Fin n)}
    (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d) {τ : PartialMatching (n + 1) n} (hτρ : τ.Extends E.ρ)
    {b : Bool} (hleaf : MatchingTree.leaves τ (E.tree f) = [(τ, b)]) :
    b = true ↔ ∃ g ∈ f.disjuncts, MatchingTree.leaves τ (E.tree g) = [(τ, true)] := by
  cases f with
  | or fs => exact E.evalOrIff (.or fs) hfS hfdep fs rfl τ hτρ b hleaf
  | lit _ _ | and _ =>
    simp only [DMFormula.disjuncts, List.mem_singleton, exists_eq_left, hleaf, List.singleton_inj,
      Prod.mk.injEq, true_and]

private theorem eval_mkOr_two (E : KEval n s 𝒮 d) {X Y : DMFormula (Fin (n + 1) × Fin n)}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮)
    (hZS : DMFormula.mkOr [X, Y] ∈ 𝒮) (hXd : X.depth ≤ d) (hYd : Y.depth ≤ d)
    (hZd : (DMFormula.mkOr [X, Y]).depth ≤ d) {τ : PartialMatching (n + 1) n} (hτρ : τ.Extends E.ρ)
    {bX bY bZ : Bool} (hX : MatchingTree.leaves τ (E.tree X) = [(τ, bX)])
    (hY : MatchingTree.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : MatchingTree.leaves τ (E.tree (DMFormula.mkOr [X, Y])) = [(τ, bZ)]) :
    bZ = (bX || bY) := by
  have hnorm : ∀ f ∈ [X, Y], f.IsNormal := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> assumption
  have hdisj : (DMFormula.mkOr [X, Y]).disjuncts = X.disjuncts ++ Y.disjuncts := by
    rw [DMFormula.disjuncts_mkOr_of_isNormal hnorm]
    simp [DMFormula.flattenOr]
  rw [Bool.eq_iff_iff, Bool.or_eq_true, E.eval_disjuncts_iff hZS hZd hτρ hZ, hdisj,
    E.eval_disjuncts_iff hXS hXd hτρ hX, E.eval_disjuncts_iff hYS hYd hτρ hY]
  constructor
  · rintro ⟨g, hg, hgleaf⟩
    rcases List.mem_append.mp hg with h1 | h2
    · exact Or.inl ⟨g, h1, hgleaf⟩
    · exact Or.inr ⟨g, h2, hgleaf⟩
  · rintro (⟨g, hg, hgleaf⟩ | ⟨g, hg, hgleaf⟩)
    · exact ⟨g, List.mem_append_left _ hg, hgleaf⟩
    · exact ⟨g, List.mem_append_right _ hg, hgleaf⟩

private theorem eval_mkImp (E : KEval n s 𝒮 d) {X Y : DMFormula (Fin (n + 1) × Fin n)}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮) (hZS : DMFormula.mkImp X Y ∈ 𝒮)
    (hXd : X.depth ≤ d) (hYd : Y.depth ≤ d) (hZd : (DMFormula.mkImp X Y).depth ≤ d)
    {τ : PartialMatching (n + 1) n} (hτρ : τ.Extends E.ρ) {bX bY bZ : Bool}
    (hX : MatchingTree.leaves τ (E.tree X) = [(τ, bX)])
    (hY : MatchingTree.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : MatchingTree.leaves τ (E.tree (DMFormula.mkImp X Y)) = [(τ, bZ)]) :
    bZ = (!bX || bY) :=
  E.eval_mkOr_two hXn.neg hYn (hneg X hXS) hYS hZS (by simpa using hXd) hYd hZd hτρ
    (E.eval_neg_iff hX) hY hZ

private theorem eval_mkAnd_two (E : KEval n s 𝒮 d) {X Y : DMFormula (Fin (n + 1) × Fin n)}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮) (hZS : DMFormula.mkAnd [X, Y] ∈ 𝒮)
    (hXd : X.depth ≤ d) (hYd : Y.depth ≤ d) (hZd : (DMFormula.mkAnd [X, Y]).depth ≤ d)
    {τ : PartialMatching (n + 1) n} (hτρ : τ.Extends E.ρ) {bX bY bZ : Bool}
    (hX : MatchingTree.leaves τ (E.tree X) = [(τ, bX)])
    (hY : MatchingTree.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : MatchingTree.leaves τ (E.tree (DMFormula.mkAnd [X, Y])) = [(τ, bZ)]) :
    bZ = (bX && bY) := by
  have hZneg : MatchingTree.leaves τ (E.tree (DMFormula.mkOr [X.neg, Y.neg])) = [(τ, !bZ)] := by
    have h1 := E.eval_neg_iff hZ
    simpa [DMFormula.mkAnd] using h1
  have hSneg : DMFormula.mkOr [X.neg, Y.neg] ∈ 𝒮 := by
    have := hneg _ hZS
    simpa [DMFormula.mkAnd] using this
  have hDneg : (DMFormula.mkOr [X.neg, Y.neg]).depth ≤ d := by
    have := hZd
    simpa [DMFormula.mkAnd] using this
  have hor := E.eval_mkOr_two hXn.neg hYn.neg (hneg X hXS) (hneg Y hYS) hSneg
    (by simpa using hXd) (by simpa using hYd) hDneg hτρ
    (E.eval_neg_iff hX) (E.eval_neg_iff hY) hZneg
  cases bX <;> cases bY <;> cases bZ <;> simp at hor ⊢

end KEval

/-! ### Bottom-up `PHP` `k`-evaluation construction and clause validity -/

private def HasLitTrees {n : ℕ}
    (tree : DMFormula (Fin (n + 1) × Fin n) → MatchingTree (n + 1) n) : Prop :=
  ∀ i j₀, tree (.lit (i, j₀) true) = .queryPigeon i fun j' => .leaf (decide (j' = j₀))

private def baseTree (n : ℕ) : DMFormula (Fin (n + 1) × Fin n) → MatchingTree (n + 1) n
  | .lit (i, j₀) true => .queryPigeon i fun j' => .leaf (decide (j' = j₀))
  | .lit (i, j₀) false => (MatchingTree.queryPigeon i fun j' => .leaf (decide (j' = j₀))).neg
  | .or _ => .leaf false
  | .and _ => .leaf true

private theorem baseTree_neg (n : ℕ) (f : DMFormula (Fin (n + 1) × Fin n)) :
    baseTree n f.neg = (baseTree n f).neg := by
  cases f with
  | lit v pos =>
    rcases v with ⟨i, j₀⟩
    cases pos
    · rw [DMFormula.neg_lit, Bool.not_false, baseTree, baseTree, MatchingTree.neg_neg]
    · rfl
  | or fs => rw [DMFormula.neg_or]; rfl
  | and fs => rw [DMFormula.neg_and]; rfl

private theorem height_baseTree_lit (n : ℕ) (i : Fin (n + 1)) (j₀ : Fin n) (pos : Bool) :
    (baseTree n (.lit (i, j₀) pos)).height = 1 := by
  cases pos
  · change ((MatchingTree.queryPigeon i fun j' => .leaf (decide (j' = j₀))).neg).height = 1
    rw [MatchingTree.height_neg, MatchingTree.height]
    simp
  · change (MatchingTree.queryPigeon i fun j' => .leaf (decide (j' = j₀))).height = 1
    rw [MatchingTree.height]
    simp

private def mkBaseKEval (n s : ℕ) (hs : 1 ≤ s)
    (𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))) : KEval n s 𝒮 0 where
  ρ := PartialMatching.empty
  tree := baseTree n
  heightLt := fun f _ _ => by
    cases f with
    | lit v pos =>
      rcases v with ⟨i, j₀⟩
      rw [height_baseTree_lit]
      omega
    | or fs | and fs => simp [baseTree]; omega
  treeNeg := baseTree_neg n
  treeOrNil := rfl
  evalOrIff := fun f _ hdep fs hf τ _ b hleaf => by
    subst hf
    cases fs with
    | nil =>
      simp only [baseTree, MatchingTree.leaves_leaf, List.singleton_inj,
        Prod.mk.injEq, true_and] at hleaf
      subst hleaf
      simp
    | cons _ _ =>
      rw [DMFormula.depth_or_cons] at hdep
      omega

/-- Relative DNF formed from the `true`-leaves of the children `fs` above `E.ρ`. -/
private def dnfOf {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 j) (fs : List (DMFormula (Fin (n + 1) × Fin n))) :
    List (PartialMatching (n + 1) n) :=
  fs.flatMap fun g =>
    ((MatchingTree.leaves E.ρ (E.tree g)).filter Prod.snd).map fun p => diffMatching p.1 E.ρ

private theorem mem_dnfOf_iff {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 j) {fs : List (DMFormula (Fin (n + 1) × Fin n))}
    {δ : PartialMatching (n + 1) n} :
    δ ∈ dnfOf E fs ↔
      ∃ g ∈ fs, ∃ π, (π, true) ∈ MatchingTree.leaves E.ρ (E.tree g) ∧
        δ = diffMatching π E.ρ := by
  simp only [dnfOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨g, hg, π, b, ⟨hmem, hb⟩, rfl⟩
    cases b with
    | false => cases hb
    | true => exact ⟨g, hg, π, hmem, rfl⟩
  · rintro ⟨g, hg, π, hmem, rfl⟩
    exact ⟨g, hg, π, true, ⟨hmem, rfl⟩, rfl⟩

private def stepTree {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 j) (ρ' : PartialMatching (n + 1) n)
    (f : DMFormula (Fin (n + 1) × Fin n)) : MatchingTree (n + 1) n :=
  if f.depth = j + 1 then
    match f with
    | .or fs => canonTree (dnfOf E fs) ρ'
    | .and fs => (canonTree (dnfOf E (fs.map DMFormula.neg)) ρ').neg
    | .lit _ _ => E.tree f
  else E.tree f

private theorem stepTree_neg {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 j) (ρ' : PartialMatching (n + 1) n)
    (f : DMFormula (Fin (n + 1) × Fin n)) :
    stepTree E ρ' f.neg = (stepTree E ρ' f).neg := by
  unfold stepTree
  rw [DMFormula.depth_neg]
  split_ifs with hdep
  · cases f with
    | lit v pos => exact E.treeNeg (.lit v pos)
    | or fs =>
      rw [DMFormula.neg_or]
      dsimp only
      have hid : List.map (DMFormula.neg ∘ DMFormula.neg) fs = fs :=
        List.map_id'' (fun g => DMFormula.neg_neg g) fs
      rw [List.map_map, hid]
    | and fs =>
      rw [DMFormula.neg_and]
      dsimp only
      rw [MatchingTree.neg_neg]
  · exact E.treeNeg f

private theorem stepTree_heightLt {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (E : KEval n s 𝒮 j) {ρ' : PartialMatching (n + 1) n}
    (hgood : ∀ f ∈ 𝒮, f.IsNonemptyOr → f.depth = j + 1 →
      (canonTree (dnfOf E f.orChildren) ρ').height < 2 * s)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ j + 1) :
    (stepTree E ρ' f).height < 2 * s := by
  by_cases hle : f.depth ≤ j
  · simp only [stepTree, show f.depth ≠ j + 1 by omega, ↓reduceIte]
    exact E.heightLt f hfS hle
  · have heq : f.depth = j + 1 := by omega
    cases f with
    | lit _ _ => simp at heq
    | or fs =>
      cases fs with
      | nil => simp at heq
      | cons g gs =>
        simp only [stepTree, heq, ↓reduceIte]
        exact hgood (.or (g :: gs)) hfS trivial heq
    | and fs =>
      cases fs with
      | nil => simp at heq
      | cons g gs =>
        simp only [stepTree, heq, ↓reduceIte, MatchingTree.height_neg]
        have hnegMem : DMFormula.or ((g :: gs).map DMFormula.neg) ∈ 𝒮 :=
          DMFormula.neg_and (g :: gs) ▸ hneg _ hfS
        have hnegDep : (DMFormula.or ((g :: gs).map DMFormula.neg)).depth = j + 1 := by
          rw [← DMFormula.neg_and, DMFormula.depth_neg]
          exact heq
        exact hgood (.or ((g :: gs).map DMFormula.neg)) hnegMem trivial hnegDep

private theorem stepTree_evalOrIff {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 j) {ρ' : PartialMatching (n + 1) n} (hρ'Ext : ρ'.Extends E.ρ)
    {fs : List (DMFormula (Fin (n + 1) × Fin n))} (hfS : .or fs ∈ 𝒮)
    (hfdep : (DMFormula.or fs).depth ≤ j + 1) {τ : PartialMatching (n + 1) n}
    (hτρ' : τ.Extends ρ') {b : Bool}
    (hleaf : MatchingTree.leaves τ (stepTree E ρ' (.or fs)) = [(τ, b)]) :
    b = true ↔ ∃ g ∈ fs, MatchingTree.leaves τ (stepTree E ρ' g) = [(τ, true)] := by
  have hchildTree : ∀ g ∈ fs, stepTree E ρ' g = E.tree g := fun g hg => by
    have hgne : g.depth ≠ j + 1 := by
      have := DMFormula.depth_lt_of_mem_or hg
      omega
    simp only [stepTree, hgne, ↓reduceIte]
  by_cases hle : (DMFormula.or fs).depth ≤ j
  · have hne : (DMFormula.or fs).depth ≠ j + 1 := by omega
    simp only [stepTree, hne, ↓reduceIte] at hleaf
    rw [E.evalOrIff (.or fs) hfS hle fs rfl τ (hτρ'.trans hρ'Ext) b hleaf]
    exact exists_congr fun g => and_congr_right fun hg => by rw [hchildTree g hg]
  · have heq : (DMFormula.or fs).depth = j + 1 := by omega
    simp only [stepTree, heq, ↓reduceIte] at hleaf
    have hmemτ : (τ, b) ∈ MatchingTree.leaves τ (canonTree (dnfOf E fs) ρ') :=
      hleaf ▸ List.mem_cons_self ..
    obtain ⟨σ, hσleaf, hτσ⟩ :=
      MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends hτρ' hmemτ
    constructor
    · intro hb
      subst hb
      obtain ⟨δ, hδmem, hσδ⟩ := (canonTree_leaf_true_iff hσleaf).mp rfl
      obtain ⟨g, hg, π, hπleaf, rfl⟩ := (mem_dnfOf_iff E).mp hδmem
      have hπExt := (MatchingTree.extends_and_size_le_of_mem_leaves hπleaf).1
      have hσExt := (MatchingTree.extends_and_size_le_of_mem_leaves hσleaf).1
      refine ⟨g, hg, ?_⟩
      rw [hchildTree g hg]
      exact MatchingTree.leaves_of_extends_mem_leaves hπleaf
        (hτσ.trans (extends_of_extends_diffMatching (hσExt.trans hρ'Ext) hπExt hσδ))
    · rintro ⟨g, hg, hgleaf⟩
      rw [hchildTree g hg] at hgleaf
      obtain ⟨π, hπleaf, hτπ⟩ := MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends
        (hτρ'.trans hρ'Ext) (hgleaf ▸ List.mem_cons_self ..)
      have hδmem : diffMatching π E.ρ ∈ dnfOf E fs :=
        (mem_dnfOf_iff E).mpr ⟨g, hg, π, hπleaf, rfl⟩
      have hcons : σ.Consistent (diffMatching π E.ρ) :=
        PartialMatching.Consistent.of_extends hτσ (extends_diffMatching_of_extends hτπ)
      cases b with
      | true => rfl
      | false => exact absurd hcons ((canonTree_leaf_false_iff hσleaf).mp rfl _ hδmem)

/-- Advance a `k`-evaluation by one alternation level using the Pigeonhole Switching Lemma. -/
private theorem stepKEval {n s j k : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (hs : 1 ≤ s) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (E : KEval n s 𝒮 j) (hlit : HasLitTrees E.tree)
    (hholes : stageHoles s (k + 1) ≤ E.ρ.freeHoles.card) :
    ∃ E' : KEval n s 𝒮 (j + 1),
      stageHoles s k ≤ E'.ρ.freeHoles.card ∧ HasLitTrees E'.tree := by
  set ℓ := stageHoles s k
  set Sstage := 𝒮.filter fun f => f.IsNonemptyOr ∧ f.depth = j + 1
  set ℱ := Sstage.image fun f => dnfOf E f.orChildren
  have hℱcard : ℱ.card < 2 ^ s :=
    Finset.card_image_le.trans_lt <| (Finset.card_le_card fun f hf =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩).trans_lt
      hcard
  have hℱwidth : ∀ F ∈ ℱ, ∀ δ ∈ F, δ.size ≤ 2 * s := by
    intro F hF δ hδ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hfS, hor, _⟩ := Finset.mem_filter.mp hf
    cases f with
    | lit _ _ | and _ => simp [DMFormula.IsNonemptyOr] at hor
    | or fs =>
      dsimp only [DMFormula.orChildren] at hδ
      obtain ⟨g, hg, π, hleaf, rfl⟩ := (mem_dnfOf_iff E).mp hδ
      have hgdep : g.depth ≤ j := by
        have := DMFormula.depth_lt_of_mem_or hg
        omega
      have hht : (E.tree g).height < 2 * s := E.heightLt g (hchild fs hfS g hg) hgdep
      obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hleaf
      exact size_diffMatching_le hExt (by omega)
  have hℓ32 : 32 * s ≤ ℓ := thirtytwo_mul_le_stageHoles s k hs
  have hparam : 32 * (2 * s) * ℓ ^ 4 ≤ E.ρ.freeHoles.card := by
    have : 32 * (2 * s) * ℓ ^ 4 = stageHoles s (k + 1) := by
      unfold stageHoles
      ring
    omega
  have hℓle : ℓ ≤ E.ρ.freeHoles.card := by
    have h1 : 1 ≤ ℓ ^ 3 := Nat.pow_pos (by omega)
    have h2 : ℓ ≤ 64 * s * (ℓ * ℓ ^ 3) :=
      (Nat.le_mul_of_pos_left ℓ (by omega)).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right ℓ h1))
    have h3 : 64 * s * (ℓ * ℓ ^ 3) = stageHoles s (k + 1) := by
      unfold stageHoles
      ring
    omega
  obtain ⟨ρ', hρ'mem, hgood⟩ :=
    exists_extension_canonTree_height_lt hℱwidth hℱcard (by omega) hℓle hparam
  obtain ⟨hρ'Ext, hρ'Free⟩ := PartialMatching.mem_extensions_iff.mp hρ'mem
  have hgoodF : ∀ f ∈ 𝒮, f.IsNonemptyOr → f.depth = j + 1 →
      (canonTree (dnfOf E f.orChildren) ρ').height < 2 * s := fun f hfS hor hdep =>
    hgood _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfS, hor, hdep⟩, rfl⟩)
  refine ⟨{
    ρ := ρ'
    tree := stepTree E ρ'
    heightLt := fun f hfS hfdep => stepTree_heightLt hneg E hgoodF hfS hfdep
    treeNeg := stepTree_neg E ρ'
    treeOrNil := by
      simp only [stepTree, DMFormula.depth_or_nil, Nat.zero_ne_add_one, ↓reduceIte]
      exact E.treeOrNil
    evalOrIff := fun f hfS hfdep fs hfEq τ hτρ' b hleaf => by
      subst hfEq
      exact stepTree_evalOrIff E hρ'Ext hfS hfdep hτρ' hleaf
  }, hρ'Free.ge, fun i j₀ => by
    simp only [stepTree, DMFormula.depth_lit, Nat.zero_ne_add_one, ↓reduceIte]
    exact hlit i j₀⟩

/-- Existence of a full depth-`d` `KEval` leaving `≥ 32 * s` free holes. -/
private theorem exists_kEval {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (hs : 1 ≤ s) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (hn : stageHoles s d ≤ n) :
    ∃ E : KEval n s 𝒮 d, 32 * s ≤ E.ρ.freeHoles.card ∧ HasLitTrees E.tree := by
  have haux : ∀ j ≤ d, ∃ E : KEval n s 𝒮 j,
      stageHoles s (d - j) ≤ E.ρ.freeHoles.card ∧ HasLitTrees E.tree := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨mkBaseKEval n s hs 𝒮, ?_, fun _ _ => rfl⟩
      simpa [mkBaseKEval] using hn
    | succ j ih =>
      obtain ⟨E, hEholes, hlit⟩ := ih (by omega)
      rw [show d - j = (d - (j + 1)) + 1 by omega] at hEholes
      exact stepKEval hs hneg hchild hcard E hlit hEholes
  obtain ⟨E, hE, hlit⟩ := haux d le_rfl
  rw [Nat.sub_self] at hE
  exact ⟨E, hE, hlit⟩

private theorem leaves_lit_eq_true {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hlit : HasLitTrees E.tree)
    {τ : PartialMatching (n + 1) n} {i : Fin (n + 1)} {j₀ j' : Fin n} {pos : Bool}
    (h : τ.toFun i = some j') (hpos : decide (j' = j₀) = pos) :
    MatchingTree.leaves τ (E.tree (.lit (i, j₀) pos)) = [(τ, true)] := by
  cases pos
  · have hneg : DMFormula.lit (i, j₀) false = (DMFormula.lit (i, j₀) true).neg := rfl
    rw [hneg, E.treeNeg, MatchingTree.leaves_neg, hlit]
    unfold MatchingTree.leaves
    simp [h, hpos]
  · rw [hlit]
    unfold MatchingTree.leaves
    simp [h, hpos]

private theorem exists_extends_toFun_notMem {n : ℕ} {π : PartialMatching (n + 1) n}
    (i : Fin (n + 1)) (bad : Finset (Fin n)) (hcard : bad.card < π.freeHoles.card)
    (hnot : ∀ j ∈ bad, π.toFun i ≠ some j) :
    ∃ (π' : PartialMatching (n + 1) n) (j' : Fin n),
      π'.Extends π ∧ π'.toFun i = some j' ∧ j' ∉ bad := by
  cases hi : π.toFun i with
  | some j' => exact ⟨π, j', .refl π, hi, fun hm => hnot j' hm hi⟩
  | none =>
    obtain ⟨j', hj'⟩ : (π.freeHoles \ bad).Nonempty :=
      Finset.sdiff_nonempty.mpr fun hsub => (Finset.card_le_card hsub).not_gt hcard
    rw [Finset.mem_sdiff] at hj'
    have hj'free : ∀ i₀, π.toFun i₀ ≠ some j' := PartialMatching.mem_freeHoles_iff.mp hj'.1
    exact ⟨π.insert i j' hj'free, j', PartialMatching.extends_insert hi hj'free,
      PartialMatching.insert_toFun_self π hj'free, hj'.2⟩

private theorem isValid_of_exists_lit {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hlit : HasLitTrees E.tree)
    (hholes : 32 * s ≤ E.ρ.freeHoles.card)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    (hstep : ∀ π : PartialMatching (n + 1) n, 2 ≤ π.freeHoles.card →
      ∃ (π' : PartialMatching (n + 1) n) (i : Fin (n + 1)) (j₀ j' : Fin n) (pos : Bool),
        π'.Extends π ∧ π'.toFun i = some j' ∧ decide (j' = j₀) = pos ∧
        DMFormula.lit (i, j₀) pos ∈ f.disjuncts) :
    (E.tree f).IsValid E.ρ := by
  intro π b hleaf
  obtain ⟨hπExt, hπfreeSub⟩ := KEval.freeHoles_sub_le_of_mem_leaves hleaf
  have hht : (E.tree f).height < 2 * s := E.heightLt f hfS hfdep
  obtain ⟨π', i, j₀, j', pos, hExt', hij', hpos, hdisj⟩ := hstep π (by omega)
  have hdet := MatchingTree.leaves_of_extends_mem_leaves hleaf hExt'
  exact (E.eval_disjuncts_iff hfS hfdep (hExt'.trans hπExt) hdet).mpr
    ⟨.lit (i, j₀) pos, hdisj, leaves_lit_eq_true E hlit hij' hpos⟩

private theorem isValid_pigeonClause {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hlit : HasLitTrees E.tree)
    (hholes : 32 * s ≤ E.ρ.freeHoles.card)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    (i : Fin (n + 1)) (hdisj : ∀ j : Fin n, DMFormula.lit (i, j) true ∈ f.disjuncts) :
    (E.tree f).IsValid E.ρ :=
  isValid_of_exists_lit E hlit hholes hfS hfdep fun π hfree => by
    obtain ⟨π', j, hExt', hij, -⟩ :=
      exists_extends_toFun_notMem (π := π) i ∅ (by rw [Finset.card_empty]; omega) (by simp)
    exact ⟨π', i, j, j, true, hExt', hij, decide_eq_true rfl, hdisj j⟩

private theorem isValid_holeClause {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hlit : HasLitTrees E.tree)
    (hholes : 32 * s ≤ E.ρ.freeHoles.card)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    {i i' : Fin (n + 1)} {j : Fin n} (hne : i ≠ i')
    (hdisj₁ : DMFormula.lit (i, j) false ∈ f.disjuncts)
    (hdisj₂ : DMFormula.lit (i', j) false ∈ f.disjuncts) :
    (E.tree f).IsValid E.ρ :=
  isValid_of_exists_lit E hlit hholes hfS hfdep fun π hfree => by
    have hcard : ({j} : Finset (Fin n)).card < π.freeHoles.card := by
      rw [Finset.card_singleton]
      omega
    by_cases hi : π.toFun i = some j
    · obtain ⟨π', j', hExt', hij', hj'⟩ := exists_extends_toFun_notMem i' {j} hcard
        (fun _ hm h' => hne (π.inj hi ((Finset.mem_singleton.mp hm) ▸ h')))
      exact ⟨π', i', j, j', false, hExt', hij',
        decide_eq_false (Finset.notMem_singleton.mp hj'), hdisj₂⟩
    · obtain ⟨π', j', hExt', hij', hj'⟩ := exists_extends_toFun_notMem i {j} hcard
        (fun _ hm => (Finset.mem_singleton.mp hm) ▸ hi)
      exact ⟨π', i, j, j', false, hExt', hij',
        decide_eq_false (Finset.notMem_singleton.mp hj'), hdisj₁⟩

/-! ### Pure arithmetic helpers for the stretched-exponential & superpolynomial bounds -/

theorem card_filter_biUnion_toFinset_le {α V : Type*} [DecidableEq α] [DecidableEq V]
    (cl : α → Finset (DMFormula V)) (sz : α → ℕ)
    (hcl : ∀ a, ((cl a).filter DMFormula.IsNonemptyOr).card ≤ sz a) (L : List α) :
    ((L.toFinset.biUnion cl).filter DMFormula.IsNonemptyOr).card ≤ (L.map sz).sum := by
  have hsub : (L.toFinset.biUnion cl).filter DMFormula.IsNonemptyOr ⊆
      L.toFinset.biUnion fun a => (cl a).filter DMFormula.IsNonemptyOr := by
    intro x hx
    obtain ⟨hxU, hxo⟩ := Finset.mem_filter.mp hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hxU
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hxa, hxo⟩⟩
  have hsum : ∀ M : List α, ∑ a ∈ M.toFinset, sz a ≤ (M.map sz).sum := fun M => by
    induction M with
    | nil => simp
    | cons a l ih =>
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases ha : a ∈ l.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        exact ih.trans (Nat.le_add_left _ _)
      · rw [Finset.sum_insert ha]
        exact Nat.add_le_add_left ih _
  exact (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun a _ => hcl a).trans (hsum L)

theorem pow_le_iff_le_rpow_one_div {m n k : ℕ} (hk : 0 < k) :
    m ^ k ≤ n ↔ (m : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast]
  exact_mod_cast Iff.rfl

private theorem stageHoles_le_of_floor (n d : ℕ) (hn : 64 ^ (2 * 4 ^ d) ≤ n) :
    let s := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64
    1 ≤ s ∧ stageHoles s d ≤ n := by
  set k : ℕ := 2 * 4 ^ d
  have hkcast : (k : ℝ) = (2 * 4 ^ d : ℝ) := by
    push_cast [k]
    rfl
  have hkpos : 0 < k := by
    have := Nat.one_le_pow d 4 (by omega)
    omega
  have hfloor64 : 64 ≤ Nat.floor ((n : ℝ) ^ (1 / (k : ℝ))) :=
    Nat.le_floor ((pow_le_iff_le_rpow_one_div hkpos).mp hn)
  set s := Nat.floor ((n : ℝ) ^ (1 / (k : ℝ))) / 64
  have hs1 : 1 ≤ s := Nat.div_pos hfloor64 (by omega)
  have h64s : ((64 * s : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
    (Nat.cast_le.mpr (Nat.mul_div_le _ 64)).trans (Nat.floor_le (by positivity))
  have hpow : (64 * s) ^ k ≤ n := (pow_le_iff_le_rpow_one_div hkpos).mpr h64s
  simpa [s, hkcast] using And.intro hs1 ((stageHoles_le_pow s d hs1).trans hpow)

private theorem floor_rpow_div_eq_zero_of_lt {n d : ℕ} (h : n < 64 ^ (2 * 4 ^ d)) :
    Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64 = 0 := by
  set k : ℕ := 2 * 4 ^ d
  have hkcast : (k : ℝ) = (2 * 4 ^ d : ℝ) := by
    push_cast [k]
    rfl
  have hkpos : 0 < k := by
    have := Nat.one_le_pow d 4 (by omega)
    omega
  have hlt : Nat.floor ((n : ℝ) ^ (1 / (k : ℝ))) < 64 := by
    by_contra hge
    have h64 : (64 : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
      (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_not_lt hge)
    have hpow := (pow_le_iff_le_rpow_one_div hkpos).mpr h64
    exact Nat.not_lt_of_ge hpow h
  rw [← hkcast]
  exact Nat.div_eq_of_lt hlt

private theorem two_pow_floor_div_le_of_stageHoles {n d M : ℕ} (h1 : 1 ≤ M)
    (hmain : ∀ s, 1 ≤ s → stageHoles s d ≤ n → 2 ^ s ≤ M) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ M := by
  by_cases hn : 64 ^ (2 * 4 ^ d) ≤ n
  · obtain ⟨hs1, hholes⟩ := stageHoles_le_of_floor n d hn
    exact hmain _ hs1 hholes
  · rw [floor_rpow_div_eq_zero_of_lt (Nat.lt_of_not_ge hn), pow_zero]
    exact h1

theorem exists_forall_pow_lt_two_pow (A B : ℕ) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s ≥ s₀, (A * (s + 1)) ^ B < 2 ^ s := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · exact ⟨1, le_rfl, fun s hs => by
      simp only [pow_zero]
      have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
      omega⟩
  · let C := 4 * B * (A + 1) + 1
    refine ⟨2 * B * C + 1, by omega, fun s hs => ?_⟩
    set q := s / (2 * B)
    have hqC : C ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    have hq1 : 1 ≤ q := by dsimp only [C] at hqC; omega
    have h2Bq_le : 2 * B * q ≤ s := Nat.mul_div_le s (2 * B)
    have hs_lt : s < 2 * B * (q + 1) := by
      have hdiv := Nat.lt_div_mul_add (a := s) (b := 2 * B) (by omega)
      change s < q * (2 * B) + 2 * B at hdiv
      linarith
    have hs1 : s + 1 ≤ 4 * B * q := by nlinarith
    have hqlt : q < 2 ^ q := Nat.lt_two_pow_self
    have hbase : A * (s + 1) < 2 ^ (2 * q) := by
      have h3 : A * (s + 1) ≤ C * q := by
        calc A * (s + 1) ≤ A * (4 * B * q) := Nat.mul_le_mul_left A hs1
          _ = 4 * B * A * q := by ring
          _ ≤ C * q := Nat.mul_le_mul_right q (by dsimp only [C]; nlinarith)
      calc A * (s + 1) ≤ C * q := h3
        _ < 2 ^ q * 2 ^ q := Nat.mul_lt_mul_of_lt_of_lt (hqC.trans_lt hqlt) hqlt
        _ = 2 ^ (2 * q) := by rw [← pow_add, two_mul]
    calc (A * (s + 1)) ^ B < (2 ^ (2 * q)) ^ B := Nat.pow_lt_pow_left hbase (by omega)
      _ = 2 ^ (2 * B * q) := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) h2Bq_le

private theorem exists_forall_pow_lt_two_pow_floor (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, n ^ c < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) := by
  set k := 2 * 4 ^ d
  have hkcast : (k : ℝ) = (2 * 4 ^ d : ℝ) := by
    push_cast [k]
    rfl
  have hkpos : 0 < k := by
    have := Nat.one_le_pow d 4 (by omega)
    omega
  obtain ⟨s₀, -, hs₀⟩ := exists_forall_pow_lt_two_pow 64 (c * k)
  refine ⟨(64 * s₀) ^ k, fun n hn => ?_⟩
  set x : ℝ := (n : ℝ) ^ (1 / (k : ℝ))
  set s := Nat.floor x / 64
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  have hsge : s₀ ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr <| by
    rw [mul_comm]
    exact Nat.le_floor ((pow_le_iff_le_rpow_one_div hkpos).mp hn)
  have hnlt : n < (64 * (s + 1)) ^ k := by
    have hfl : Nat.floor x < 64 * (s + 1) := by
      have hdiv := Nat.lt_div_mul_add (a := Nat.floor x) (b := 64) (by omega)
      change Nat.floor x < s * 64 + 64 at hdiv
      nlinarith
    have hxlt : x < ((64 * (s + 1) : ℕ) : ℝ) :=
      (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hfl)
    have hpow : x ^ k < ((64 * (s + 1) : ℕ) : ℝ) ^ k :=
      pow_lt_pow_left₀ hxlt (by positivity) hkpos.ne'
    rw [← Real.rpow_natCast x k, ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hkne,
      Real.rpow_one] at hpow
    exact_mod_cast hpow
  have hgoal : n ^ c < 2 ^ s := by
    calc n ^ c ≤ (64 * (s + 1)) ^ (c * k) := by
          rw [mul_comm c k, pow_mul]
          exact Nat.pow_le_pow_left hnlt.le c
      _ < 2 ^ s := hs₀ s hsge
  simpa [s, x, hkcast] using hgoal

/-! ### Unbounded-fan-in De Morgan `AC⁰`-Frege (`DMFrege`) lower bound -/

private theorem forall_mem_cons_of {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := fun x hx =>
  (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hl x)

private theorem exists_phpKEval_of_biUnion {α : Type*} [DecidableEq α] {n d s : ℕ}
    (cl : α → Finset (DMFormula (Fin (n + 1) × Fin n))) (sz : α → ℕ) (dp : α → ℕ)
    (hcl_neg : ∀ a x, x ∈ cl a → x.neg ∈ cl a)
    (hcl_child : ∀ a fs g, DMFormula.or fs ∈ cl a → g ∈ fs → g ∈ cl a)
    (hcl_dep : ∀ a x, x ∈ cl a → x.depth ≤ dp a)
    (hcl_card : ∀ a, ((cl a).filter DMFormula.IsNonemptyOr).card ≤ sz a)
    {L : List α} (hdepth : ∀ a ∈ L, dp a ≤ d) (hs : 1 ≤ s) (hn : stageHoles s d ≤ n)
    (hlt : (L.map sz).sum < 2 ^ s) :
    let 𝒮 := L.toFinset.biUnion cl
    ∃ E : KEval n s 𝒮 d,
      32 * s ≤ E.ρ.freeHoles.card ∧ HasLitTrees E.tree ∧
      (∀ f ∈ 𝒮, f.neg ∈ 𝒮) ∧ (∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮) ∧
      (∀ f ∈ 𝒮, f.depth ≤ d) := by
  set 𝒮 := L.toFinset.biUnion cl
  have hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮 := fun f hf =>
    let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
    Finset.mem_biUnion.mpr ⟨a, ha, hcl_neg a f hfa⟩
  have hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮 := fun fs hfs x hx =>
    let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hfs
    Finset.mem_biUnion.mpr ⟨a, ha, hcl_child a fs x hfa hx⟩
  have hdepS : ∀ f ∈ 𝒮, f.depth ≤ d := fun f hf =>
    let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
    (hcl_dep a f hfa).trans (hdepth a (List.mem_toFinset.mp ha))
  have hcardS : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s :=
    (card_filter_biUnion_toFinset_le cl sz hcl_card L).trans_lt hlt
  obtain ⟨E, hEholes, hlit⟩ := exists_kEval hs hnegS hchildS hcardS hn
  exact ⟨E, hEholes, hlit, hnegS, hchildS, hdepS⟩

namespace DMFrege

variable {V : Type*}

/-- Unbounded-fan-in De Morgan `AC⁰`-Frege proof system
[Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996],
listed from the last line to the first. -/
inductive IsProof (Γ : List (DMFormula V)) : List (DMFormula V) → Prop
  /-- The empty proof. -/
  | nil : IsProof Γ []
  /-- A hypothesis from `Γ`. -/
  | hyp {L : List (DMFormula V)} {f : DMFormula V} : IsProof Γ L → f ∈ Γ → IsProof Γ (f :: L)
  /-- Excluded middle axiom `f ∨ ¬f`. -/
  | excludedMiddle {L : List (DMFormula V)} (f : DMFormula V) :
      IsProof Γ L → IsProof Γ (.or [f, f.neg] :: L)
  /-- Arbitrary-arity weakening, permutation, and contraction of a disjunction. -/
  | weaken {L : List (DMFormula V)} {fs gs : List (DMFormula V)} :
      IsProof Γ L → .or fs ∈ L → (∀ x ∈ fs, x ∈ gs) → IsProof Γ (.or gs :: L)
  /-- Merging a nested disjunction `fs₁ ∨ (⋁ fs₂) ∨ fs₃ ⊢ fs₁ ∨ fs₂ ∨ fs₃`. -/
  | orMerge {L : List (DMFormula V)} {fs₁ fs₂ fs₃ : List (DMFormula V)} :
      IsProof Γ L → .or (fs₁ ++ [.or fs₂] ++ fs₃) ∈ L →
      IsProof Γ (.or (fs₁ ++ fs₂ ++ fs₃) :: L)
  /-- Unmerging a disjunction `fs₁ ∨ fs₂ ∨ fs₃ ⊢ fs₁ ∨ (⋁ fs₂) ∨ fs₃`. -/
  | orUnmerge {L : List (DMFormula V)} {fs₁ fs₂ fs₃ : List (DMFormula V)} :
      IsProof Γ L → .or (fs₁ ++ fs₂ ++ fs₃) ∈ L →
      IsProof Γ (.or (fs₁ ++ [.or fs₂] ++ fs₃) :: L)
  /-- Unbounded-fan-in conjunction introduction with arbitrary side disjuncts `fs`. -/
  | andIntro {L : List (DMFormula V)} {fs gs : List (DMFormula V)} :
      IsProof Γ L → (∀ g ∈ gs, .or (g :: fs) ∈ L) →
      IsProof Γ (.or (.and gs :: fs) :: L)
  /-- Cut rule: from `a ∨ fs` and `¬a ∨ gs`, infer `fs ∨ gs`. -/
  | cut {L : List (DMFormula V)} {fs gs : List (DMFormula V)} {a : DMFormula V} :
      IsProof Γ L → .or (a :: fs) ∈ L → .or (a.neg :: gs) ∈ L →
      IsProof Γ (.or (fs ++ gs) :: L)

private theorem eval_orMerge_step {σ : V → Bool} {fs₁ fs₂ fs₃ : List (DMFormula V)}
    (hp : (DMFormula.or (fs₁ ++ [.or fs₂] ++ fs₃)).eval σ = true) :
    (DMFormula.or (fs₁ ++ fs₂ ++ fs₃)).eval σ = true := by
  rw [DMFormula.eval_or, List.any_eq_true] at hp ⊢
  obtain ⟨x, hx, hxe⟩ := hp
  simp only [List.mem_append, List.mem_singleton] at hx ⊢
  rcases hx with (h1 | rfl) | h3
  · exact ⟨x, Or.inl (Or.inl h1), hxe⟩
  · rw [DMFormula.eval_or, List.any_eq_true] at hxe
    obtain ⟨y, hy, hye⟩ := hxe
    exact ⟨y, Or.inl (Or.inr hy), hye⟩
  · exact ⟨x, Or.inr h3, hxe⟩

private theorem eval_orUnmerge_step {σ : V → Bool} {fs₁ fs₂ fs₃ : List (DMFormula V)}
    (hp : (DMFormula.or (fs₁ ++ fs₂ ++ fs₃)).eval σ = true) :
    (DMFormula.or (fs₁ ++ [.or fs₂] ++ fs₃)).eval σ = true := by
  rw [DMFormula.eval_or, List.any_eq_true] at hp ⊢
  obtain ⟨x, hx, hxe⟩ := hp
  simp only [List.mem_append, List.mem_singleton] at hx ⊢
  rcases hx with (h1 | h2) | h3
  · exact ⟨x, Or.inl (Or.inl h1), hxe⟩
  · exact ⟨.or _, Or.inl (Or.inr rfl), by
      rw [DMFormula.eval_or, List.any_eq_true]
      exact ⟨x, h2, hxe⟩⟩
  · exact ⟨x, Or.inr h3, hxe⟩

private theorem eval_andIntro_step {σ : V → Bool} {fs gs : List (DMFormula V)}
    (hprem : ∀ g ∈ gs, (DMFormula.or (g :: fs)).eval σ = true) :
    (DMFormula.or (.and gs :: fs)).eval σ = true := by
  rw [DMFormula.eval_or, List.any_eq_true]
  by_cases hfs : ∃ x ∈ fs, x.eval σ = true
  · obtain ⟨x, hx, hxe⟩ := hfs
    exact ⟨x, List.mem_cons_of_mem _ hx, hxe⟩
  · refine ⟨.and gs, List.mem_cons_self .., ?_⟩
    rw [DMFormula.eval_and, List.all_eq_true]
    intro g hg
    have hp := hprem g hg
    rw [DMFormula.eval_or, List.any_eq_true] at hp
    obtain ⟨x, hx, hxe⟩ := hp
    rcases List.mem_cons.mp hx with rfl | hxfs
    · exact hxe
    · exact absurd ⟨x, hxfs, hxe⟩ hfs

private theorem eval_cut_step {σ : V → Bool} {fs gs : List (DMFormula V)} {a : DMFormula V}
    (hp1 : (DMFormula.or (a :: fs)).eval σ = true)
    (hp2 : (DMFormula.or (a.neg :: gs)).eval σ = true) :
    (DMFormula.or (fs ++ gs)).eval σ = true := by
  rw [DMFormula.eval_or, List.any_eq_true] at hp1 hp2 ⊢
  cases ha : a.eval σ
  · obtain ⟨x, hx, hxe⟩ := hp1
    rcases List.mem_cons.mp hx with rfl | hxfs
    · rw [ha] at hxe
      cases hxe
    · exact ⟨x, List.mem_append_left _ hxfs, hxe⟩
  · obtain ⟨x, hx, hxe⟩ := hp2
    rcases List.mem_cons.mp hx with rfl | hxgs
    · simp [ha] at hxe
    · exact ⟨x, List.mem_append_right _ hxgs, hxe⟩

/-- Soundness of unbounded-fan-in De Morgan `AC⁰`-Frege proofs. -/
theorem IsProof.eval {Γ L : List (DMFormula V)} (h : IsProof Γ L) {σ : V → Bool}
    (hσ : ∀ γ ∈ Γ, γ.eval σ = true) : ∀ f ∈ L, f.eval σ = true := by
  induction h with
  | nil => intro _ hm; cases hm
  | hyp _ hγ ih => exact forall_mem_cons_of (hσ _ hγ) ih
  | excludedMiddle g _ ih =>
    refine forall_mem_cons_of ?_ ih
    rw [DMFormula.eval_or]
    cases hg : g.eval σ <;> simp [hg]
  | weaken _ hmem hsub ih =>
    refine forall_mem_cons_of ?_ ih
    have hp := ih _ hmem
    rw [DMFormula.eval_or, List.any_eq_true] at hp ⊢
    obtain ⟨x, hx, hxe⟩ := hp
    exact ⟨x, hsub x hx, hxe⟩
  | orMerge _ hmem ih => exact forall_mem_cons_of (eval_orMerge_step (ih _ hmem)) ih
  | orUnmerge _ hmem ih => exact forall_mem_cons_of (eval_orUnmerge_step (ih _ hmem)) ih
  | andIntro _ hprem ih =>
    exact forall_mem_cons_of (eval_andIntro_step fun g hg => ih _ (hprem g hg)) ih
  | cut _ h1 h2 ih => exact forall_mem_cons_of (eval_cut_step (ih _ h1) (ih _ h2)) ih

/-- Total symbol size (sum of `DMFormula.subSize`) of a `DMFrege` proof. -/
@[expose] def proofSize (L : List (DMFormula V)) : ℕ :=
  (L.map DMFormula.subSize).sum

private theorem isValid_excludedMiddle {n s d : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hEfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {g : DMFormula (Fin (n + 1) × Fin n)}
    (horS : DMFormula.or [g, g.neg] ∈ 𝒮) :
    (E.tree (.or [g, g.neg])).IsValid E.ρ := by
  intro π b hleaf
  obtain ⟨τ, bg, -, hτρ, -, hdet, hbg⟩ :=
    E.extendFromLeaf1 hEfree hdepS horS (hchildS _ horS g (List.mem_cons_self ..)) hleaf
  refine (E.evalOrIff _ horS (hdepS _ horS) _ rfl τ hτρ b hdet).mpr ?_
  cases bg with
  | true => exact ⟨g, List.mem_cons_self .., hbg⟩
  | false => exact ⟨g.neg, List.mem_cons_of_mem _ (List.mem_cons_self ..), E.eval_neg_iff hbg⟩

private theorem isValid_weaken {n s d : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hEfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {fs gs : List (DMFormula (Fin (n + 1) × Fin n))}
    (hfsS : .or fs ∈ 𝒮) (hgsS : .or gs ∈ 𝒮) (hsublist : ∀ x ∈ fs, x ∈ gs)
    (hprem : (E.tree (.or fs)).IsValid E.ρ) :
    (E.tree (.or gs)).IsValid E.ρ := by
  intro π b hleaf
  obtain ⟨τ, bf, -, hτρ, -, hdet, hbf⟩ := E.extendFromLeaf1 hEfree hdepS hgsS hfsS hleaf
  obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hfsS (hdepS _ hfsS) hprem hτρ hbf
  exact (E.evalOrIff _ hgsS (hdepS _ hgsS) gs rfl τ hτρ b hdet).mpr ⟨x, hsublist x hx, hxleaf⟩

private theorem isValid_orMerge {n s d : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hEfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {fs₁ fs₂ fs₃ : List (DMFormula (Fin (n + 1) × Fin n))}
    (hpremS : .or (fs₁ ++ [.or fs₂] ++ fs₃) ∈ 𝒮) (hconclS : .or (fs₁ ++ fs₂ ++ fs₃) ∈ 𝒮)
    (hprem : (E.tree (.or (fs₁ ++ [.or fs₂] ++ fs₃))).IsValid E.ρ) :
    (E.tree (.or (fs₁ ++ fs₂ ++ fs₃))).IsValid E.ρ := by
  intro π b hleaf
  have hfs₂S := hchildS _ hpremS (.or fs₂) (by simp)
  obtain ⟨τ, bp, -, hτρ, -, hdet, hbp⟩ := E.extendFromLeaf1 hEfree hdepS hconclS hpremS hleaf
  obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hpremS (hdepS _ hpremS) hprem hτρ hbp
  refine (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr ?_
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with (h1 | rfl) | h3
  · exact ⟨x, by simp [h1], hxleaf⟩
  · obtain ⟨y, hy, hyleaf⟩ :=
      (E.evalOrIff _ hfs₂S (hdepS _ hfs₂S) fs₂ rfl τ hτρ true hxleaf).mp rfl
    exact ⟨y, by simp [hy], hyleaf⟩
  · exact ⟨x, by simp [h3], hxleaf⟩

private theorem isValid_orUnmerge {n s d : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hEfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {fs₁ fs₂ fs₃ : List (DMFormula (Fin (n + 1) × Fin n))}
    (hpremS : .or (fs₁ ++ fs₂ ++ fs₃) ∈ 𝒮) (hconclS : .or (fs₁ ++ [.or fs₂] ++ fs₃) ∈ 𝒮)
    (hprem : (E.tree (.or (fs₁ ++ fs₂ ++ fs₃))).IsValid E.ρ) :
    (E.tree (.or (fs₁ ++ [.or fs₂] ++ fs₃))).IsValid E.ρ := by
  intro π b hleaf
  have hfs₂S := hchildS _ hconclS (.or fs₂) (by simp)
  obtain ⟨τ, bp, b2, hτρ, hdet, hbp, hb2⟩ :=
    E.extendFromLeaf2 hEfree hdepS hconclS hpremS hfs₂S hleaf
  obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hpremS (hdepS _ hpremS) hprem hτρ hbp
  refine (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr ?_
  simp only [List.mem_append] at hx
  rcases hx with (h1 | h2) | h3
  · exact ⟨x, by simp [h1], hxleaf⟩
  · have hb2True := (E.evalOrIff _ hfs₂S (hdepS _ hfs₂S) fs₂ rfl τ hτρ b2 hb2).mpr ⟨x, h2, hxleaf⟩
    subst hb2True
    exact ⟨.or fs₂, by simp, hb2⟩
  · exact ⟨x, by simp [h3], hxleaf⟩

private theorem isValid_andIntro {n s d : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hEfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {fs gs : List (DMFormula (Fin (n + 1) × Fin n))}
    (hconclS : .or (.and gs :: fs) ∈ 𝒮)
    (hpremS : ∀ g ∈ gs, .or (g :: fs) ∈ 𝒮)
    (hpremVal : ∀ g ∈ gs, (E.tree (.or (g :: fs))).IsValid E.ρ) :
    (E.tree (.or (.and gs :: fs))).IsValid E.ρ := by
  intro π b hleaf
  have handS := hchildS _ hconclS (.and gs) (List.mem_cons_self ..)
  have horNegS : DMFormula.or (gs.map DMFormula.neg) ∈ 𝒮 :=
    DMFormula.neg_and gs ▸ hnegS _ handS
  obtain ⟨τ, ba, hτπ, hτρ, hτfree, hdet, hba⟩ :=
    E.extendFromLeaf1 hEfree hdepS hconclS handS hleaf
  cases ba with
  | true =>
    exact (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr
      ⟨.and gs, List.mem_cons_self .., hba⟩
  | false =>
    have hnegTrue : MatchingTree.leaves τ (E.tree (.or (gs.map DMFormula.neg))) = [(τ, true)] := by
      rw [← DMFormula.neg_and]
      exact E.eval_neg_iff hba
    obtain ⟨gn, hgn, hgnleaf⟩ :=
      (E.evalOrIff _ horNegS (hdepS _ horNegS) _ rfl τ hτρ true hnegTrue).mp rfl
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgn
    have hgFalse : MatchingTree.leaves τ (E.tree g) = [(τ, false)] := by
      have := E.eval_neg_iff hgnleaf
      rwa [DMFormula.neg_neg] at this
    have hpgS := hpremS g hg
    obtain ⟨τ', hτ'τ, -, hdec'⟩ := E.extendByList (π := τ) (fs := [.or (g :: fs)])
      (fun x hx => by
        simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨hpgS, hdepS _ hpgS⟩)
      (by simp; omega)
    obtain ⟨bp, hbp⟩ := hdec' _ (List.mem_cons_self ..)
    obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hpgS (hdepS _ hpgS)
      (hpremVal g hg) (hτ'τ.trans hτρ) hbp
    rcases List.mem_cons.mp hx with rfl | hxfs
    · have hdetg := MatchingTree.leaves_of_extends_mem_leaves
        (hgFalse ▸ List.mem_cons_self ..) hτ'τ
      rw [hxleaf] at hdetg
      simp at hdetg
    · have hdet' := MatchingTree.leaves_of_extends_mem_leaves hleaf (hτ'τ.trans hτπ)
      exact (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ' (hτ'τ.trans hτρ)
        b hdet').mpr ⟨x, List.mem_cons_of_mem _ hxfs, hxleaf⟩

private theorem isValid_cut {n s d : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hEfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {fs gs : List (DMFormula (Fin (n + 1) × Fin n))}
    {a : DMFormula (Fin (n + 1) × Fin n)}
    (h1S : .or (a :: fs) ∈ 𝒮) (h2S : .or (a.neg :: gs) ∈ 𝒮) (hconclS : .or (fs ++ gs) ∈ 𝒮)
    (h1Val : (E.tree (.or (a :: fs))).IsValid E.ρ)
    (h2Val : (E.tree (.or (a.neg :: gs))).IsValid E.ρ) :
    (E.tree (.or (fs ++ gs))).IsValid E.ρ := by
  intro π b hleaf
  have haS := hchildS _ h1S a (List.mem_cons_self ..)
  obtain ⟨τ, -, hτρ, -, hdet, hdec⟩ := E.extendFromLeaf hEfree hconclS (hdepS _ hconclS)
    hleaf [a, .or (a :: fs), .or (a.neg :: gs)] (by simp) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨haS, hdepS _ haS⟩
      · exact ⟨h1S, hdepS _ h1S⟩
      · exact ⟨h2S, hdepS _ h2S⟩
  obtain ⟨ba, hba⟩ := hdec a (List.mem_cons_self ..)
  obtain ⟨b1, hb1⟩ := hdec _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨b2, hb2⟩ :=
    hdec _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  refine (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr ?_
  cases ba with
  | false =>
    obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid h1S (hdepS _ h1S) h1Val hτρ hb1
    rcases List.mem_cons.mp hx with rfl | hxfs
    · rw [hba] at hxleaf
      simp at hxleaf
    · exact ⟨x, List.mem_append_left _ hxfs, hxleaf⟩
  | true =>
    obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid h2S (hdepS _ h2S) h2Val hτρ hb2
    rcases List.mem_cons.mp hx with rfl | hxgs
    · rw [E.eval_neg_iff hba] at hxleaf
      simp at hxleaf
    · exact ⟨x, List.mem_append_right _ hxgs, hxleaf⟩

private theorem not_refutable_of_kEval {n s d : ℕ}
    {Γ L : List (DMFormula (Fin (n + 1) × Fin n))}
    {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))} (E : KEval n s 𝒮 d)
    (hEfree : 32 * s ≤ E.ρ.freeHoles.card) (hmemS : ∀ f ∈ L, f ∈ 𝒮)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) (hproof : IsProof Γ L) (href : .or [] ∈ L)
    (hhyp : ∀ γ ∈ Γ, γ ∈ 𝒮 → (E.tree γ).IsValid E.ρ) : False := by
  have stepCons {a : DMFormula (Fin (n + 1) × Fin n)} {L₀ : List (DMFormula (Fin (n + 1) × Fin n))}
      (ih : (∀ x ∈ L₀, x ∈ 𝒮) → ∀ x ∈ L₀, (E.tree x).IsValid E.ρ)
      (ha : (∀ x ∈ L₀, x ∈ 𝒮) → (∀ x ∈ L₀, (E.tree x).IsValid E.ρ) → a ∈ 𝒮 →
        (E.tree a).IsValid E.ρ)
      (hsub : ∀ x ∈ a :: L₀, x ∈ 𝒮) : ∀ x ∈ a :: L₀, (E.tree x).IsValid E.ρ :=
    let hsub₀ : ∀ x ∈ L₀, x ∈ 𝒮 := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    forall_mem_cons_of (ha hsub₀ (ih hsub₀) (hsub a (List.mem_cons_self ..))) (ih hsub₀)
  have hvalid : ∀ L', IsProof Γ L' → (∀ f ∈ L', f ∈ 𝒮) →
      ∀ f ∈ L', (E.tree f).IsValid E.ρ := by
    intro L' hp
    induction hp with
    | nil => intro _ _ hm; cases hm
    | hyp _ hγ ih => exact stepCons ih fun _ _ haS => hhyp _ hγ haS
    | excludedMiddle _ _ ih =>
      exact stepCons ih fun _ _ horS => isValid_excludedMiddle E hEfree hchildS hdepS horS
    | weaken _ hmem hsublist ih =>
      exact stepCons ih fun hsub₀ ih₀ hgsS =>
        isValid_weaken E hEfree hdepS (hsub₀ _ hmem) hgsS hsublist (ih₀ _ hmem)
    | orMerge _ hmem ih =>
      exact stepCons ih fun hsub₀ ih₀ hconclS =>
        isValid_orMerge E hEfree hchildS hdepS (hsub₀ _ hmem) hconclS (ih₀ _ hmem)
    | orUnmerge _ hmem ih =>
      exact stepCons ih fun hsub₀ ih₀ hconclS =>
        isValid_orUnmerge E hEfree hchildS hdepS (hsub₀ _ hmem) hconclS (ih₀ _ hmem)
    | andIntro _ hprem ih =>
      exact stepCons ih fun hsub₀ ih₀ hconclS =>
        isValid_andIntro E hEfree hnegS hchildS hdepS hconclS
          (fun g hg => hsub₀ _ (hprem g hg)) (fun g hg => ih₀ _ (hprem g hg))
    | cut _ h1 h2 ih =>
      exact stepCons ih fun hsub₀ ih₀ hconclS =>
        isValid_cut E hEfree hchildS hdepS (hsub₀ _ h1) (hsub₀ _ h2) hconclS (ih₀ _ h1) (ih₀ _ h2)
  have hbot : (E.tree (.or [])).IsValid E.ρ := hvalid L hproof hmemS (.or []) href
  rw [E.treeOrNil] at hbot
  exact MatchingTree.not_isValid_leaf_false E.ρ hbot

private theorem two_pow_le_proofSize_of_stageHoles {n d s : ℕ}
    {L : List (DMFormula (Fin (n + 1) × Fin n))}
    (hproof : IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L)
    (href : .or [] ∈ L) (hdepth : ∀ f ∈ L, f.depth ≤ d)
    (hs : 1 ≤ s) (hn : stageHoles s d ≤ n) :
    2 ^ s ≤ proofSize L := by
  by_contra hlt
  push Not at hlt
  obtain ⟨E, hEholes, hlit, hnegS, hchildS, hdepS⟩ := exists_phpKEval_of_biUnion
    DMFormula.closure DMFormula.subSize DMFormula.depth
    (fun _ _ => DMFormula.neg_mem_closure_of_mem)
    (fun _ _ _ => DMFormula.child_mem_closure)
    (fun _ _ => DMFormula.depth_le_of_mem_closure)
    DMFormula.card_filter_isNonemptyOr_closure_le hdepth hs hn hlt
  exact not_refutable_of_kEval E hEholes
    (fun f hf => Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf, DMFormula.self_mem_closure f⟩)
    hnegS hchildS hdepS hproof href fun γ hγ hγS => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
      rcases CNF.mem_pigeonhole.mp hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
      · exact isValid_pigeonClause E hlit hEholes hγS (hdepS _ hγS) i fun j =>
          List.mem_map.mpr ⟨((i, j), true), List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩
      · exact isValid_holeClause E hlit hEholes hγS (hdepS _ hγS) hii'.ne
          (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- **Stretched-exponential lower bound for unbounded-fan-in De Morgan `AC⁰`-Frege refutations of
`PHP^{n+1}_n`** [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
every depth-`d` `AC⁰`-Frege refutation `L` of `(CNF.pigeonhole (n + 1) n).map DMFormula.ofClause`
has total symbol size at least `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)`. -/
theorem two_pow_le_proofSize_of_pigeonhole_refutation {n d : ℕ}
    {L : List (DMFormula (Fin (n + 1) × Fin n))}
    (hproof : IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L)
    (href : .or [] ∈ L) (hdepth : ∀ f ∈ L, f.depth ≤ d) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ proofSize L :=
  two_pow_floor_div_le_of_stageHoles
    ((DMFormula.subSize_pos (.or [])).trans
      (List.le_sum_of_mem (List.mem_map_of_mem (f := DMFormula.subSize) href)))
    fun _ hs1 hholes => two_pow_le_proofSize_of_stageHoles hproof href hdepth hs1 hholes

/-- **Superpolynomial lower bound for bounded-depth `AC⁰`-Frege refutations of `PHP^{n+1}_n`**
[Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
for every fixed depth `d` and polynomial degree `c`, eventually every depth-`d` `AC⁰`-Frege
refutation of `PHP^{n+1}_n` has symbol size strictly greater than `n ^ c`. -/
theorem exists_forall_pow_lt_proofSize_of_pigeonhole_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (Fin (n + 1) × Fin n)),
      IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) → n ^ c < proofSize L := by
  obtain ⟨n₀, hdom⟩ := exists_forall_pow_lt_two_pow_floor d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le (two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdepth)⟩

end DMFrege

end Cslib.Logic.PL.PHP

/-! ### Canonical `Cslib.Logic.PL.Frege` translation, alternation depth, and lower bound -/

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL.PHP

namespace Formula

variable {V : Type*}

/-- Translation of a canonical `Frege.Formula` (`Cslib.Logic.PL.Proposition`) into a normalized
alternating unbounded-fan-in De Morgan formula (`DMFormula`). -/
@[expose] def toDM : Formula V → DMFormula V
  | .atom v => .lit v true
  | .falsum => .or []
  | .and a b => DMFormula.mkAnd [toDM a, toDM b]
  | .or a b => DMFormula.mkOr [toDM a, toDM b]
  | .imp a b => DMFormula.mkImp (toDM a) (toDM b)

/-- Alternation depth of a canonical `Frege.Formula`, measured as the De Morgan alternation depth
of `toDM φ` (so chains of `∨`, `∧`, or right-nested clause implications stay depth `1`). -/
@[expose] def altDepth (φ : Formula V) : ℕ :=
  (toDM φ).depth

@[simp] theorem toDM_atom (v : V) : toDM (.atom v) = .lit v true := by
  unfold toDM
  rfl

@[simp] theorem toDM_falsum : toDM (⊥ : Formula V) = .or [] := by
  unfold toDM
  rfl

/-- `Formula.toDM` preserves Boolean truth value under every assignment. -/
@[simp] theorem eval_toDM (σ : V → Bool) : ∀ φ : Formula V, (toDM φ).eval σ = φ.eval σ
  | .atom v => by simp [toDM]
  | .falsum => by simp [toDM]
  | .and a b => by
    simp only [toDM, DMFormula.eval_mkAnd, List.all_cons, List.all_nil, Bool.and_true,
      Proposition.eval_and_bool, eval_toDM σ a, eval_toDM σ b]
  | .or a b => by
    simp only [toDM, DMFormula.eval_mkOr, List.any_cons, List.any_nil, Bool.or_false,
      Proposition.eval_or_bool, eval_toDM σ a, eval_toDM σ b]
  | .imp a b => by
    simp only [toDM, DMFormula.eval_mkImp, Proposition.eval_imp_bool,
      eval_toDM σ a, eval_toDM σ b]

theorem isNormal_toDM (φ : Formula V) : (toDM φ).IsNormal := by
  induction φ with
  | atom v => exact .lit v true
  | falsum => exact .or (by simp) (fun _ h => by cases h) (fun _ h => by cases h)
  | and a b iha ihb =>
    exact DMFormula.IsNormal.mkAnd fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> assumption
  | or a b iha ihb =>
    exact DMFormula.IsNormal.mkOr fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> assumption
  | imp a b iha ihb => exact DMFormula.IsNormal.mkImp iha ihb

/-- Negation-closed subformula closure of `toDM φ` along the syntax tree of `φ`. -/
@[expose] def dmClosure [DecidableEq V] : Formula V → Finset (DMFormula V)
  | .atom v => DMFormula.insertPair (toDM (.atom v)) ∅
  | .falsum => DMFormula.insertPair (toDM .falsum) ∅
  | .and a b => DMFormula.insertPair (toDM (.and a b)) (dmClosure a ∪ dmClosure b)
  | .or a b => DMFormula.insertPair (toDM (.or a b)) (dmClosure a ∪ dmClosure b)
  | .imp a b => DMFormula.insertPair (toDM (.imp a b)) (dmClosure a ∪ dmClosure b)

theorem toDM_mem_dmClosure [DecidableEq V] (φ : Formula V) : toDM φ ∈ dmClosure φ := by
  cases φ <;> exact Finset.mem_insert_self _ _

theorem neg_mem_dmClosure_of_mem [DecidableEq V] {φ : Formula V} {x : DMFormula V}
    (hx : x ∈ dmClosure φ) : x.neg ∈ dmClosure φ := by
  induction φ with
  | atom _ | falsum => exact DMFormula.mem_insertPair_neg (fun h => by cases h) hx
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    exact DMFormula.mem_insertPair_neg
      (fun hy => Finset.mem_union.mpr ((Finset.mem_union.mp hy).imp iha ihb)) hx

theorem subset_insertPair_union [DecidableEq V] {f : DMFormula V}
    {A B : Finset (DMFormula V)} :
    A ⊆ DMFormula.insertPair f (A ∪ B) ∧ B ⊆ DMFormula.insertPair f (A ∪ B) :=
  ⟨fun _ hx => by simp [DMFormula.insertPair, hx], fun _ hx => by simp [DMFormula.insertPair, hx]⟩

private theorem closure_subset_of_mem_disjuncts [DecidableEq V] {f g : DMFormula V}
    (hg : g ∈ f.disjuncts) : g.closure ⊆ f.closure := by
  cases f with
  | lit _ _ | and _ =>
    simp only [DMFormula.disjuncts, List.mem_singleton] at hg
    subst hg
    exact le_rfl
  | or fs =>
    intro x hx
    simp only [DMFormula.closure, DMFormula.closureAux, DMFormula.insertPair, Finset.mem_insert,
      DMFormula.mem_closureList_iff]
    exact Or.inr (Or.inr ⟨g, hg, hx⟩)

private theorem closure_mkOr_two_subset [DecidableEq V] {a b : DMFormula V} :
    (DMFormula.mkOr [a, b]).closure ⊆
      DMFormula.insertPair (DMFormula.mkOr [a, b]) (a.closure ∪ b.closure) := by
  have hmemDisj : ∀ g ∈ DMFormula.flattenOr [a, b], g.closure ⊆ a.closure ∪ b.closure := by
    intro g hg
    rw [DMFormula.flattenOr_eq_flatMap] at hg
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hg
    exact hg.elim (fun ha => (closure_subset_of_mem_disjuncts ha).trans Finset.subset_union_left)
      (fun hb => (closure_subset_of_mem_disjuncts hb).trans Finset.subset_union_right)
  unfold DMFormula.mkOr
  cases hfl : DMFormula.flattenOr [a, b] with
  | nil =>
    intro x hx
    simp only [DMFormula.closure, DMFormula.closureAux, DMFormula.closureList, DMFormula.insertPair,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | cons g gs =>
    cases gs with
    | nil =>
      exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hmemDisj g (hfl ▸ List.mem_cons_self ..) hx))
    | cons g₂ gs' =>
      intro x hx
      simp only [DMFormula.closure, DMFormula.closureAux, DMFormula.insertPair, Finset.mem_insert,
        DMFormula.mem_closureList_iff] at hx ⊢
      rcases hx with rfl | rfl | ⟨y, hy, hyx⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hmemDisj y (hfl ▸ hy) hyx))

private theorem closure_toDM_subset_dmClosure [DecidableEq V] (φ : Formula V) :
    (toDM φ).closure ⊆ dmClosure φ := by
  induction φ with
  | atom _ | falsum => exact le_rfl
  | or a b iha ihb =>
    exact closure_mkOr_two_subset.trans
      (DMFormula.insertPair_subset_insertPair (Finset.union_subset_union iha ihb))
  | imp a b iha ihb =>
    exact closure_mkOr_two_subset.trans (DMFormula.insertPair_subset_insertPair
      (Finset.union_subset_union (by rw [DMFormula.closure_neg_eq]; exact iha) ihb))
  | and a b iha ihb =>
    rw [show (toDM (.and a b)).closure = (DMFormula.mkOr [(toDM a).neg, (toDM b).neg]).closure from
      DMFormula.closure_neg_eq _]
    refine closure_mkOr_two_subset.trans fun x hx => ?_
    simp only [dmClosure, toDM, DMFormula.mkAnd, List.map_cons, List.map_nil, DMFormula.insertPair,
      Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with rfl | rfl | ha | hb
    · exact Or.inr (Or.inl (DMFormula.neg_neg _).symm)
    · exact Or.inl rfl
    · rw [DMFormula.closure_neg_eq] at ha
      exact Or.inr (Or.inr (Or.inl (iha ha)))
    · rw [DMFormula.closure_neg_eq] at hb
      exact Or.inr (Or.inr (Or.inr (ihb hb)))

theorem child_mem_dmClosure [DecidableEq V] {φ : Formula V} {fs : List (DMFormula V)}
    {g : DMFormula V} (hfs : DMFormula.or fs ∈ dmClosure φ) (hg : g ∈ fs) :
    g ∈ dmClosure φ := by
  induction φ with
  | atom v =>
    simp only [dmClosure, toDM, DMFormula.insertPair, DMFormula.neg_lit, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hfs
    rcases hfs with h | h <;> cases h
  | falsum =>
    simp only [dmClosure, toDM, DMFormula.insertPair, DMFormula.neg_or, List.map_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hfs
    rcases hfs with h | h
    · injection h with hnil
      rw [hnil] at hg
      cases hg
    · cases h
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [dmClosure, DMFormula.insertPair, Finset.mem_insert, Finset.mem_union] at hfs
    rcases hfs with hEq | hNeg | ha | hb
    · exact closure_toDM_subset_dmClosure _
        (DMFormula.child_mem_closure (hEq ▸ DMFormula.self_mem_closure _) hg)
    · exact closure_toDM_subset_dmClosure _
        (DMFormula.child_mem_closure
          (hNeg ▸ DMFormula.neg_mem_closure_of_mem (DMFormula.self_mem_closure _)) hg)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (iha ha)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihb hb)))

theorem depth_le_altDepth_of_mem_dmClosure [DecidableEq V] {φ : Formula V}
    {x : DMFormula V} (hx : x ∈ dmClosure φ) : x.depth ≤ altDepth φ := by
  have binStep {top ga gb : DMFormula V} {a b : Formula V}
      (hx : x ∈ DMFormula.insertPair top (dmClosure a ∪ dmClosure b))
      (htop : (DMFormula.mkOr [ga, gb]).depth = top.depth)
      (hnga : ga.IsNormal) (hngb : gb.IsNormal)
      (hda : altDepth a = ga.depth) (hdb : altDepth b = gb.depth)
      (iha : x ∈ dmClosure a → x.depth ≤ altDepth a)
      (ihb : x ∈ dmClosure b → x.depth ≤ altDepth b) : x.depth ≤ top.depth := by
    simp only [DMFormula.insertPair, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | rfl | ha | hb
    · exact le_rfl
    · rw [DMFormula.depth_neg]
    · exact (iha ha).trans (hda ▸ htop ▸ DMFormula.depth_le_mkOr hnga (List.mem_cons_self ..))
    · exact (ihb hb).trans
        (hdb ▸ htop ▸ DMFormula.depth_le_mkOr hngb (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  induction φ with
  | atom _ =>
    simp only [dmClosure, toDM, DMFormula.insertPair, DMFormula.neg_lit, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  | falsum =>
    simp only [dmClosure, toDM, DMFormula.insertPair, DMFormula.neg_or, List.map_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  | or a b iha ihb =>
    exact binStep hx rfl (isNormal_toDM a) (isNormal_toDM b) rfl rfl iha ihb
  | and a b iha ihb =>
    exact binStep hx (DMFormula.depth_neg _).symm (isNormal_toDM a).neg (isNormal_toDM b).neg
      (DMFormula.depth_neg _).symm (DMFormula.depth_neg _).symm iha ihb
  | imp a b iha ihb =>
    exact binStep hx rfl (isNormal_toDM a).neg (isNormal_toDM b)
      (DMFormula.depth_neg _).symm rfl iha ihb

theorem card_filter_isNonemptyOr_dmClosure_le [DecidableEq V] (φ : Formula V) :
    ((dmClosure φ).filter DMFormula.IsNonemptyOr).card ≤ φ.size := by
  induction φ with
  | atom v =>
    simpa [dmClosure, Proposition.size] using DMFormula.card_filter_insertPair_le (toDM (.atom v)) ∅
  | falsum =>
    simpa [dmClosure, Proposition.size] using
      DMFormula.card_filter_insertPair_le (toDM (V := V) .falsum) ∅
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    refine (DMFormula.card_filter_insertPair_le _ _).trans ?_
    rw [Finset.filter_union]
    have := Finset.card_union_le ((dmClosure a).filter DMFormula.IsNonemptyOr)
      ((dmClosure b).filter DMFormula.IsNonemptyOr)
    simp only [Proposition.size]
    omega

private theorem toDM_negFormula_neg (l : Literal V) :
    (toDM (Literal.negFormula l)).neg = .lit l.1 l.2 := by
  obtain ⟨v, b⟩ := l
  cases b with
  | true =>
    change (DMFormula.mkImp (.lit v true) (.or [])).neg = .lit v true
    simp [DMFormula.mkImp, DMFormula.mkOr, DMFormula.flattenOr, DMFormula.disjuncts]
  | false => rfl

theorem disjuncts_toDM_clause [DecidableEq V] (c : Clause V) :
    (toDM (Clause.toFormula c)).disjuncts = c.dedup.map fun l => .lit l.1 l.2 := by
  unfold Clause.toFormula
  have haux : ∀ ls : List (Literal V),
      (toDM (imps (ls.map Literal.negFormula) ⊥)).disjuncts = ls.map fun l => .lit l.1 l.2 := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [List.map_cons, imps_cons]
      have hnorm : ∀ f ∈ [(toDM (Literal.negFormula l)).neg,
          toDM (imps (ls.map Literal.negFormula) ⊥)], f.IsNormal := fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact (isNormal_toDM _).neg
        · exact isNormal_toDM _
      change (DMFormula.mkOr [(toDM (Literal.negFormula l)).neg,
          toDM (imps (ls.map Literal.negFormula) ⊥)]).disjuncts = _
      rw [DMFormula.disjuncts_mkOr_of_isNormal hnorm]
      simp only [DMFormula.flattenOr, List.append_nil, toDM_negFormula_neg, ih]
      rfl
  exact haux c.dedup

/-- Every CNF clause translated by `Clause.toFormula` has alternation depth at most `1`,
independently of the number of literals in the clause. -/
theorem altDepth_toFormula_clause_le [DecidableEq V] (c : Clause V) :
    altDepth (Clause.toFormula c) ≤ 1 := by
  have hdisj := disjuncts_toDM_clause c
  unfold altDepth
  cases hf : toDM (Clause.toFormula c) with
  | lit _ _ => simp
  | or fs =>
    refine DMFormula.depth_or_le fun g hg => ?_
    have hg' : g ∈ c.dedup.map fun l => DMFormula.lit l.1 l.2 := by
      rw [← hdisj, hf]
      exact hg
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hg'
    exact le_rfl
  | and fs =>
    have hmem : DMFormula.and fs ∈ c.dedup.map fun l => DMFormula.lit l.1 l.2 := by
      rw [← hdisj, hf]
      exact List.mem_cons_self ..
    obtain ⟨l, -, hEq⟩ := List.mem_map.mp hmem
    cases hEq

end Formula

/-- Three-element assignment `Fin 3 → α` for instantiating 3-variable Frege axiom schemata. -/
@[expose] def env3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

/-- List of all subformulas of a propositional schema `Proposition α`. -/
@[expose] def subList {α : Type*} : Proposition α → List (Proposition α)
  | .atom x => [.atom x]
  | .falsum => [.falsum]
  | .and x y => .and x y :: (subList x ++ subList y)
  | .or x y => .or x y :: (subList x ++ subList y)
  | .imp x y => .imp x y :: (subList x ++ subList y)

theorem dmClosure_subst_subset_of_mem_subList {α V : Type*} [DecidableEq V]
    {σ : α → Formula V} {S T : Proposition α} (hT : T ∈ subList S) :
    Formula.dmClosure (T.subst σ) ⊆ Formula.dmClosure (S.subst σ) := by
  induction S with
  | atom _ | falsum =>
    simp only [subList, List.mem_singleton] at hT
    subst hT
    exact le_rfl
  | and x y ihx ihy | or x y ihx ihy | imp x y ihx ihy =>
    rcases List.mem_cons.mp hT with rfl | hxy
    · exact le_rfl
    · exact (List.mem_append.mp hxy).elim
        (fun hx => (ihx hx).trans Formula.subset_insertPair_union.1)
        (fun hy => (ihy hy).trans Formula.subset_insertPair_union.2)

private theorem eval_toDM_subst {α : Type*} {n d s : ℕ}
    {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    {σ : α → Formula (Fin (n + 1) × Fin n)} {τ : PartialMatching (n + 1) n} (hτρ : τ.Extends E.ρ)
    {val : α → Bool}
    (hval : ∀ i, (∃ v, MatchingTree.leaves τ (E.tree (Formula.toDM (σ i))) = [(τ, v)]) →
      MatchingTree.leaves τ (E.tree (Formula.toDM (σ i))) = [(τ, val i)])
    {T : Proposition α} (hsub : Formula.dmClosure (T.subst σ) ⊆ 𝒮)
    (hdec : ∀ U ∈ subList T,
      ∃ v, MatchingTree.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) :
    MatchingTree.leaves τ (E.tree (Formula.toDM (T.subst σ))) = [(τ, T.eval val)] := by
  have binArgs {x y : Proposition α} {Z : Formula (Fin (n + 1) × Fin n)}
      (hsubZ : DMFormula.insertPair (Formula.toDM Z)
        (Formula.dmClosure (x.subst σ) ∪ Formula.dmClosure (y.subst σ)) ⊆ 𝒮)
      (ihx : Formula.dmClosure (x.subst σ) ⊆ 𝒮 →
        (∀ U ∈ subList x,
          ∃ v, MatchingTree.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) →
        MatchingTree.leaves τ (E.tree (Formula.toDM (x.subst σ))) = [(τ, x.eval val)])
      (ihy : Formula.dmClosure (y.subst σ) ⊆ 𝒮 →
        (∀ U ∈ subList y,
          ∃ v, MatchingTree.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) →
        MatchingTree.leaves τ (E.tree (Formula.toDM (y.subst σ))) = [(τ, y.eval val)])
      (hdecXY : ∀ U ∈ subList x ++ subList y,
        ∃ v, MatchingTree.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) :
      Formula.toDM (x.subst σ) ∈ 𝒮 ∧ Formula.toDM (y.subst σ) ∈ 𝒮 ∧ Formula.toDM Z ∈ 𝒮 ∧
        MatchingTree.leaves τ (E.tree (Formula.toDM (x.subst σ))) = [(τ, x.eval val)] ∧
        MatchingTree.leaves τ (E.tree (Formula.toDM (y.subst σ))) = [(τ, y.eval val)] := by
    have hsubX := Formula.subset_insertPair_union.1.trans hsubZ
    have hsubY := Formula.subset_insertPair_union.2.trans hsubZ
    exact ⟨hsubX (Formula.toDM_mem_dmClosure _), hsubY (Formula.toDM_mem_dmClosure _),
      hsubZ (Finset.mem_insert_self _ _),
      ihx hsubX fun U hU => hdecXY U (List.mem_append_left _ hU),
      ihy hsubY fun U hU => hdecXY U (List.mem_append_right _ hU)⟩
  induction T with
  | atom i => exact hval i (hdec (.atom i) (List.mem_cons_self ..))
  | falsum => simp [Proposition.subst, Formula.toDM, E.treeOrNil]
  | and x y ihx ihy =>
    obtain ⟨vZ, hvZ⟩ := hdec (.and x y) (List.mem_cons_self ..)
    obtain ⟨hX, hY, hZ, hx, hy⟩ :=
      binArgs hsub ihx ihy fun U hU => hdec U (List.mem_cons_of_mem _ hU)
    rw [Proposition.eval_and_bool, ← E.eval_mkAnd_two (Formula.isNormal_toDM _)
      (Formula.isNormal_toDM _) hneg hX hY hZ (hdepS _ hX) (hdepS _ hY) (hdepS _ hZ) hτρ hx hy hvZ]
    exact hvZ
  | or x y ihx ihy =>
    obtain ⟨vZ, hvZ⟩ := hdec (.or x y) (List.mem_cons_self ..)
    obtain ⟨hX, hY, hZ, hx, hy⟩ :=
      binArgs hsub ihx ihy fun U hU => hdec U (List.mem_cons_of_mem _ hU)
    rw [Proposition.eval_or_bool, ← E.eval_mkOr_two (Formula.isNormal_toDM _)
      (Formula.isNormal_toDM _) hX hY hZ (hdepS _ hX) (hdepS _ hY) (hdepS _ hZ) hτρ hx hy hvZ]
    exact hvZ
  | imp x y ihx ihy =>
    obtain ⟨vZ, hvZ⟩ := hdec (.imp x y) (List.mem_cons_self ..)
    obtain ⟨hX, hY, hZ, hx, hy⟩ :=
      binArgs hsub ihx ihy fun U hU => hdec U (List.mem_cons_of_mem _ hU)
    rw [Proposition.eval_imp_bool, ← E.eval_mkImp (Formula.isNormal_toDM _)
      (Formula.isNormal_toDM _) hneg hX hY hZ (hdepS _ hX) (hdepS _ hY) (hdepS _ hZ) hτρ hx hy hvZ]
    exact hvZ

private theorem isValid_toDM_of_schema {n d s : ℕ}
    {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    (S : Proposition (Fin 3)) (hlen : (subList S).length ≤ 14)
    (htaut : ∀ a b c : Bool, S.eval (env3 a b c) = true) (A B C : Formula (Fin (n + 1) × Fin n))
    (hsub : Formula.dmClosure (S.subst (env3 A B C)) ⊆ 𝒮) :
    (E.tree (Formula.toDM (S.subst (env3 A B C)))).IsValid E.ρ := by
  classical
  have hS := hsub (Formula.toDM_mem_dmClosure _)
  intro π b hleaf
  obtain ⟨τ, -, hτρ, -, htop, hdec⟩ := E.extendFromLeaf hfree hS (hdepS _ hS) hleaf
    ((subList S).map fun T => Formula.toDM (T.subst (env3 A B C)))
    (by rw [List.length_map]; exact hlen)
    (fun x hx => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hx
      have hTS := hsub (dmClosure_subst_subset_of_mem_subList hT (Formula.toDM_mem_dmClosure _))
      exact ⟨hTS, hdepS _ hTS⟩)
  let val (i : Fin 3) : Bool :=
    if h : ∃ v, MatchingTree.leaves τ (E.tree (Formula.toDM (env3 A B C i))) = [(τ, v)] then
      h.choose
    else false
  have hval : ∀ i, (∃ v, MatchingTree.leaves τ (E.tree (Formula.toDM (env3 A B C i))) = [(τ, v)]) →
      MatchingTree.leaves τ (E.tree (Formula.toDM (env3 A B C i))) = [(τ, val i)] := fun i h => by
    dsimp only [val]
    rw [dite_eq_left h]
    exact h.choose_spec
  have hvalEq : val = env3 (val 0) (val 1) (val 2) := funext fun
    | 0 | 1 | 2 => rfl
  have hev := eval_toDM_subst E hneg hdepS hτρ hval hsub
    (fun U hU => hdec _ (List.mem_map.mpr ⟨U, hU, rfl⟩))
  rw [hvalEq, htaut, htop] at hev
  exact (Prod.mk.inj (List.cons.inj hev).1).2

private theorem isValid_toDM_of_isAxiom {n d s : ℕ}
    {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : KEval n s 𝒮 d) (hfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    {φ : Formula (Fin (n + 1) × Fin n)} (hax : IsAxiom φ) (hsub : Formula.dmClosure φ ⊆ 𝒮) :
    (E.tree (Formula.toDM φ)).IsValid E.ρ := by
  cases hax with
  | k A B =>
    exact isValid_toDM_of_schema E hfree hneg hdepS
      (.imp (.atom 0) (.imp (.atom 1) (.atom 0))) (by decide) (by decide) A B A hsub
  | s A B C =>
    exact isValid_toDM_of_schema E hfree hneg hdepS
      (.imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))
        (.imp (.imp (.atom 0) (.atom 1)) (.imp (.atom 0) (.atom 2))))
      (by decide) (by decide) A B C hsub
  | dne A =>
    exact isValid_toDM_of_schema E hfree hneg hdepS
      (.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0)) (by decide) (by decide) A A A hsub
  | andElimL A B =>
    exact isValid_toDM_of_schema E hfree hneg hdepS
      (.imp (.and (.atom 0) (.atom 1)) (.atom 0)) (by decide) (by decide) A B A hsub
  | andElimR A B =>
    exact isValid_toDM_of_schema E hfree hneg hdepS
      (.imp (.and (.atom 0) (.atom 1)) (.atom 1)) (by decide) (by decide) A B A hsub
  | andIntro A B =>
    exact isValid_toDM_of_schema E hfree hneg hdepS
      (.imp (.atom 0) (.imp (.atom 1) (.and (.atom 0) (.atom 1))))
      (by decide) (by decide) A B A hsub
  | orIntroL A B =>
    exact isValid_toDM_of_schema E hfree hneg hdepS
      (.imp (.atom 0) (.or (.atom 0) (.atom 1))) (by decide) (by decide) A B A hsub
  | orIntroR A B =>
    exact isValid_toDM_of_schema E hfree hneg hdepS
      (.imp (.atom 1) (.or (.atom 0) (.atom 1))) (by decide) (by decide) A B A hsub
  | orElim A B C =>
    exact isValid_toDM_of_schema E hfree hneg hdepS
      (.imp (.imp (.atom 0) (.atom 2))
        (.imp (.imp (.atom 1) (.atom 2)) (.imp (.or (.atom 0) (.atom 1)) (.atom 2))))
      (by decide) (by decide) A B C hsub

private theorem not_refutable_of_kEval {n s d : ℕ}
    {Γ L : List (Formula (Fin (n + 1) × Fin n))}
    {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))} (E : KEval n s 𝒮 d)
    (hEfree : 32 * s ≤ E.ρ.freeHoles.card)
    (hsubS : ∀ φ ∈ L, Formula.dmClosure φ ⊆ 𝒮)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    (hproof : IsProof Γ L) (href : (⊥ : Formula (Fin (n + 1) × Fin n)) ∈ L)
    (hhyp : ∀ γ ∈ Γ, Formula.toDM γ ∈ 𝒮 → (E.tree (Formula.toDM γ)).IsValid E.ρ) : False := by
  have hvalid : ∀ L', IsProof Γ L' → (∀ φ ∈ L', Formula.dmClosure φ ⊆ 𝒮) →
      ∀ φ ∈ L', (E.tree (Formula.toDM φ)).IsValid E.ρ := by
    intro L' hp
    induction hp with
    | nil => intro _ _ hm; cases hm
    | hyp _ hγ ih =>
      intro hsub
      exact forall_mem_cons_of
        (hhyp _ hγ (hsub _ (List.mem_cons_self ..) (Formula.toDM_mem_dmClosure _)))
        (ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    | ax _ hax ih =>
      intro hsub
      exact forall_mem_cons_of
        (isValid_toDM_of_isAxiom E hEfree hnegS hdepS hax (hsub _ (List.mem_cons_self ..)))
        (ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    | @mp L₀ A B _ hA hAB ih =>
      intro hsub
      have hsub₀ : ∀ x ∈ L₀, Formula.dmClosure x ⊆ 𝒮 :=
        fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine forall_mem_cons_of (fun π b hleaf => ?_) (ih hsub₀)
      have hAS := hsub₀ A hA (Formula.toDM_mem_dmClosure A)
      have hBS := hsub B (List.mem_cons_self ..) (Formula.toDM_mem_dmClosure B)
      have hABS := hsub₀ (.imp A B) hAB (Formula.toDM_mem_dmClosure _)
      obtain ⟨τ, bA, bAB, hτρ, hdet, hbA, hbAB⟩ :=
        E.extendFromLeaf2 hEfree hdepS hBS hAS hABS hleaf
      have hbATrue := E.eval_eq_true_of_isValid (ih hsub₀ A hA) hτρ hbA
      have hbABTrue := E.eval_eq_true_of_isValid (ih hsub₀ (.imp A B) hAB) hτρ hbAB
      subst hbATrue
      subst hbABTrue
      simpa using (E.eval_mkImp (Formula.isNormal_toDM A) (Formula.isNormal_toDM B) hnegS
        hAS hBS hABS (hdepS _ hAS) (hdepS _ hBS) (hdepS _ hABS) hτρ hbA hdet hbAB).symm
  have hbot : (E.tree (Formula.toDM (⊥ : Formula (Fin (n + 1) × Fin n)))).IsValid E.ρ :=
    hvalid L hproof hsubS ⊥ href
  change (E.tree (.or [])).IsValid E.ρ at hbot
  rw [E.treeOrNil] at hbot
  exact MatchingTree.not_isValid_leaf_false E.ρ hbot

private theorem two_pow_le_proofSize_of_stageHoles {n d s : ℕ}
    {L : List (Formula (Fin (n + 1) × Fin n))}
    (hproof : IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L)
    (href : ⊥ ∈ L) (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d)
    (hs : 1 ≤ s) (hn : stageHoles s d ≤ n) :
    2 ^ s ≤ proofSize L := by
  by_contra hlt
  push Not at hlt
  obtain ⟨E, hEholes, hlit, hnegS, -, hdepS⟩ := exists_phpKEval_of_biUnion
    Formula.dmClosure Proposition.size Formula.altDepth
    (fun _ _ => Formula.neg_mem_dmClosure_of_mem)
    (fun _ _ _ => Formula.child_mem_dmClosure)
    (fun _ _ => Formula.depth_le_altDepth_of_mem_dmClosure)
    Formula.card_filter_isNonemptyOr_dmClosure_le hdepth hs hn hlt
  exact not_refutable_of_kEval E hEholes
    (fun φ hφ _ hx => Finset.mem_biUnion.mpr ⟨φ, List.mem_toFinset.mpr hφ, hx⟩)
    hnegS hdepS hproof href fun γ hγ hdmS => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
      rcases CNF.mem_pigeonhole.mp hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
      · refine isValid_pigeonClause E hlit hEholes hdmS (hdepS _ hdmS) i fun j => ?_
        rw [Formula.disjuncts_toDM_clause]
        exact List.mem_map.mpr ⟨((i, j), true),
          List.mem_dedup.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩), rfl⟩
      · refine isValid_holeClause E hlit (j := j) hEholes hdmS (hdepS _ hdmS) hii'.ne ?_ ?_
        · rw [Formula.disjuncts_toDM_clause]
          exact List.mem_map.mpr
            ⟨((i, j), false), List.mem_dedup.mpr (by simp [CNF.holeClause]), rfl⟩
        · rw [Formula.disjuncts_toDM_clause]
          exact List.mem_map.mpr
            ⟨((i', j), false), List.mem_dedup.mpr (by simp [CNF.holeClause]), rfl⟩

/-- **Stretched-exponential lower bound for canonical bounded-alternation-depth `Frege`
refutations of `PHP^{n+1}_n`** [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
every `Frege.IsProof` refutation `L` of `(CNF.pigeonhole (n + 1) n).map Clause.toFormula` whose
lines all have alternation depth at most `d` has total symbol size
`proofSize L ≥ 2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)`. -/
theorem two_pow_le_proofSize_of_pigeonhole_refutation {n d : ℕ}
    {L : List (Formula (Fin (n + 1) × Fin n))}
    (hproof : IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L)
    (href : ⊥ ∈ L) (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ proofSize L :=
  two_pow_floor_div_le_of_stageHoles
    (by
      have h1 : 1 ≤ (⊥ : Formula (Fin (n + 1) × Fin n)).size := by
        simp [Proposition.size]
      exact h1.trans (List.le_sum_of_mem (List.mem_map_of_mem (f := Proposition.size) href)))
    fun _ hs1 hholes => two_pow_le_proofSize_of_stageHoles hproof href hdepth hs1 hholes

/-- **Superpolynomial lower bound for bounded-alternation-depth canonical `Frege` refutations of
`PHP^{n+1}_n`** [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
for every fixed alternation depth `d` and polynomial degree `c`, eventually every depth-`d` Frege
refutation of `PHP^{n+1}_n` has symbol size strictly greater than `n ^ c`. -/
theorem exists_forall_pow_lt_proofSize_of_pigeonhole_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (Fin (n + 1) × Fin n)),
      IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L →
      ⊥ ∈ L → (∀ φ ∈ L, Formula.altDepth φ ≤ d) → n ^ c < proofSize L := by
  obtain ⟨n₀, hdom⟩ := exists_forall_pow_lt_two_pow_floor d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le (two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdepth)⟩

end Cslib.Logic.PL.Frege
