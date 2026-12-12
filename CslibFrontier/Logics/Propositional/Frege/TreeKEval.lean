/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.Completeness
public import CslibFrontier.Logics.Propositional.Frege.Resolution
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared unbounded-fan-in De Morgan `AC⁰`-Frege (`DMFrege`) and matching-tree `k`-evaluation engine

This module provides the shared formula, proof-system, and soundness machinery for bounded-depth
Frege (`AC⁰`-Frege) lower bounds proved by bottom-up matching-tree `k`-evaluations (used by both
`BoundedDepthPHP.lean` for `PHP^{n+1}_n` and `BoundedDepthCountTwo.lean` for `Count₂(2n + 1)`):

1. **Unbounded-fan-in De Morgan formulas and `DMFrege` (`Cslib.Logic.PL.PHP`):**
   - `DMFormula V`: literals, unbounded `∨`, and unbounded `∧` (with `.or [] = ⊥`, `.and [] = ⊤`),
     evaluation `eval`, De Morgan negation `neg`, syntax-tree size `subSize`, syntactic gate
     depth `depth` (agreeing with alternation depth on normalized `IsNormal` formulas), normalized
     connectives `mkOr`/`mkAnd`/`mkImp`, normal form `IsNormal`, and clause translation `ofClause`.
   - `DMFrege.IsProof`, `DMFrege.proofSize`, and soundness `DMFrege.IsProof.eval`.
2. **Normalized translation from canonical Hilbert `Frege` (`Cslib.Logic.PL.Frege.Formula`):**
   - `Formula.toDM` and `Formula.altDepth` (gate depth of the `IsNormal` formula `toDM φ`), with
     semantic faithfulness `Formula.eval_toDM`, normal-form preservation `Formula.isNormal_toDM`,
     and constant alternation depth (`≤ 1`) of `Clause.toFormula`
     (`Formula.altDepth_toFormula_clause_le`).
3. **Parametric matching-tree `k`-evaluation soundness engine (`Cslib.Logic.PL.Frege`):**
   - `TreeSystem R T`: abstract partial-assignment and decision-tree interface supporting
     `k`-evaluations and validity (`TreeSystem.IsValid`).
   - `TreeKEval S s 𝒮 j`: depth-`j` matching-tree `k`-evaluation over a `TreeSystem`.
   - `stageBound C s k`: backwards free-coordinate stage budget across switching stages, with
     stretched-exponential floor/asymptotic helpers (`stageBound_le_of_floor`,
     `two_pow_floor_div_le_of_stageBound`, `exists_forall_pow_lt_two_pow_floor_div`).
   - `two_pow_le_dmProofSize_of_treeKEval` and `two_pow_le_fregeProofSize_of_treeKEval`:
     soundness-based size lower bounds for both unbounded-fan-in `DMFrege` and canonical
     bounded-alternation-depth Hilbert `Frege`, keeping all subformula-closure and axiom-schema
     plumbing private to this module.

## Main definitions

* `Cslib.Logic.PL.PHP.DMFormula`: unbounded-fan-in De Morgan formulas (`lit`, `or`, `and`).
* `Cslib.Logic.PL.PHP.DMFrege.IsProof`, `Cslib.Logic.PL.PHP.DMFrege.proofSize`: unbounded-fan-in
  De Morgan `AC⁰`-Frege proof system and symbol-size measure.
* `Cslib.Logic.PL.Frege.Formula.toDM`, `Cslib.Logic.PL.Frege.Formula.altDepth`: normalized
  `IsNormal` De Morgan translation and normalized gate/alternation depth of canonical
  `Frege.Formula`s.
* `Cslib.Logic.PL.Frege.TreeSystem`, `Cslib.Logic.PL.Frege.TreeKEval`,
  `Cslib.Logic.PL.Frege.stageBound`: parametric `k`-evaluation interface and stage budget.

## Main results

* `Cslib.Logic.PL.PHP.DMFrege.IsProof.eval`, `Cslib.Logic.PL.PHP.DMFrege.IsProof.append`,
  `Cslib.Logic.PL.CNF.IsProof.dmFrege`: soundness, concatenation, and depth-`1`, linear-line
  simulation of Resolution in unbounded-fan-in `AC⁰`-Frege.
* `Cslib.Logic.PL.Frege.Formula.eval_toDM`, `Cslib.Logic.PL.Frege.Formula.subSize_toDM_le`,
  `Cslib.Logic.PL.Frege.Formula.altDepth_toFormula_clause_le`: semantic faithfulness,
  size bound, and constant alternation depth of `Formula.toDM`.
* `Cslib.Logic.PL.Frege.IsProof.toDMFrege`, `Cslib.Logic.PL.Frege.IsProof.toDMFrege_of_cnf`:
  depth-preserving (`+1`), quadratic-size simulation of canonical Hilbert `Frege` proofs and CNF
  refutations in `DMFrege`.
* `Cslib.Logic.PL.Frege.two_pow_le_dmProofSize_of_treeKEval`,
  `Cslib.Logic.PL.Frege.two_pow_le_fregeProofSize_of_treeKEval`: parametric `DMFrege` and
  Hilbert `Frege` size lower bounds from a `TreeKEval` construction.
* `Cslib.Logic.PL.Frege.exists_forall_pow_lt_two_pow_floor_div`: superpolynomial dominance of
  stretched-exponential bounds `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / C)`.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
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

private instance [DecidableEq V] : DecidableEq (DMFormula V) := dmDecEq

namespace Detail

mutual
  /-- Mutual evaluation helper for `DMFormula.eval`. -/
  @[expose] def evalAux (σ : V → Bool) : DMFormula V → Bool
    | .lit v pos => if pos then σ v else !σ v
    | .or fs => evalAny σ fs
    | .and fs => evalAll σ fs

  /-- Mutual disjunction evaluation helper for `DMFormula.eval`. -/
  @[expose] def evalAny (σ : V → Bool) : List (DMFormula V) → Bool
    | [] => false
    | f :: fs => evalAux σ f || evalAny σ fs

  /-- Mutual conjunction evaluation helper for `DMFormula.eval`. -/
  @[expose] def evalAll (σ : V → Bool) : List (DMFormula V) → Bool
    | [] => true
    | f :: fs => evalAux σ f && evalAll σ fs
end

end Detail

open Detail

/-- Boolean evaluation of a De Morgan formula. -/
@[expose] def eval (σ : V → Bool) (f : DMFormula V) : Bool := evalAux σ f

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

namespace Detail

mutual
  /-- Mutual negation helper for `DMFormula.neg`. -/
  @[expose] def negAux : DMFormula V → DMFormula V
    | .lit v pos => .lit v (!pos)
    | .or fs => .and (negList fs)
    | .and fs => .or (negList fs)

  /-- Mutual list-negation helper for `DMFormula.neg`. -/
  @[expose] def negList : List (DMFormula V) → List (DMFormula V)
    | [] => []
    | f :: fs => negAux f :: negList fs
end

end Detail

/-- Negation pushed to the literals via De Morgan's laws. -/
@[expose] def neg (f : DMFormula V) : DMFormula V := negAux f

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

namespace Detail

mutual
  /-- Mutual syntax-tree size helper for `DMFormula.subSize`. -/
  @[expose] def subSizeAux : DMFormula V → ℕ
    | .lit _ _ => 1
    | .or fs => 1 + subSizeList fs
    | .and fs => 1 + subSizeList fs

  /-- Mutual list syntax-tree size helper for `DMFormula.subSize`. -/
  @[expose] def subSizeList : List (DMFormula V) → ℕ
    | [] => 0
    | f :: fs => subSizeAux f + subSizeList fs
end

end Detail

/-- Syntax-tree size (number of nodes) of a De Morgan formula. -/
@[expose] def subSize (f : DMFormula V) : ℕ := subSizeAux f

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

theorem subSize_pos (f : DMFormula V) : 1 ≤ f.subSize := by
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

namespace Detail

mutual
  /-- Mutual syntactic gate-depth helper for `DMFormula.depth`. -/
  @[expose] def depthAux : DMFormula V → ℕ
    | .lit _ _ => 0
    | .or [] => 0
    | .or (f :: fs) => 1 + listDepthAux (f :: fs)
    | .and [] => 0
    | .and (f :: fs) => 1 + listDepthAux (f :: fs)

  /-- Mutual list syntactic gate-depth helper for `DMFormula.listDepth`. -/
  @[expose] def listDepthAux : List (DMFormula V) → ℕ
    | [] => 0
    | f :: fs => max (depthAux f) (listDepthAux fs)
end

end Detail

/-- Uncollapsed syntactic gate depth of a De Morgan formula (literals and `.or []`/`.and []`
have depth `0`; every nonempty `.or`/`.and` node adds `1`, matching alternation depth on normalized
`IsNormal` formulas). -/
@[expose] def depth (f : DMFormula V) : ℕ := depthAux f

/-- Maximum syntactic gate depth across a list of De Morgan formulas (`0` for the empty list). -/
@[expose] def listDepth (fs : List (DMFormula V)) : ℕ := listDepthAux fs

@[simp] theorem depth_lit (v : V) (pos : Bool) : (DMFormula.lit v pos).depth = 0 := by
  unfold depth depthAux
  rfl

@[simp] theorem depth_or_nil : (DMFormula.or ([] : List (DMFormula V))).depth = 0 := by
  unfold depth depthAux
  rfl

@[simp] theorem depth_and_nil : (DMFormula.and ([] : List (DMFormula V))).depth = 0 := by
  unfold depth depthAux
  rfl

@[simp] theorem listDepth_nil : listDepth ([] : List (DMFormula V)) = 0 := by
  unfold listDepth listDepthAux
  rfl

@[simp] theorem listDepth_cons (f : DMFormula V) (fs : List (DMFormula V)) :
    listDepth (f :: fs) = max f.depth (listDepth fs) := by
  conv_lhs => unfold listDepth listDepthAux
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

/-! #### Normalization and private closure machinery for `DMFormula` -/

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

private def insertPair [DecidableEq V] (f : DMFormula V) (S : Finset (DMFormula V)) :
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

private def closure [DecidableEq V] (f : DMFormula V) : Finset (DMFormula V) := closureAux f

private theorem mem_closureList_iff [DecidableEq V] {fs : List (DMFormula V)} {x : DMFormula V} :
    x ∈ closureList fs ↔ ∃ g ∈ fs, x ∈ closure g := by
  induction fs with
  | nil => simp [closureList]
  | cons a l ih =>
    simp only [closureList, closure, Finset.mem_union, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun ha => ⟨a, Or.inl rfl, ha⟩) fun ⟨g, hg, hgx⟩ => ⟨g, Or.inr hg, hgx⟩,
      fun ⟨g, hg, hgx⟩ => hg.elim (fun hEq => Or.inl (hEq ▸ hgx)) fun hg' => Or.inr ⟨g, hg', hgx⟩⟩

private theorem self_mem_closure [DecidableEq V] (f : DMFormula V) : f ∈ f.closure := by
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

private theorem neg_mem_closure_of_mem [DecidableEq V] {f x : DMFormula V} (hx : x ∈ f.closure) :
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

private theorem child_mem_closure [DecidableEq V] {f g : DMFormula V} {fs : List (DMFormula V)}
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

private theorem depth_le_of_mem_closure [DecidableEq V] {f x : DMFormula V} (hx : x ∈ f.closure) :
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

private theorem card_filter_isNonemptyOr_closure_le [DecidableEq V] (f : DMFormula V) :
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

/-! ### Unbounded-fan-in De Morgan `AC⁰`-Frege (`DMFrege`) -/

private theorem forall_mem_cons_of {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := fun x hx =>
  (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hl x)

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

/-- Prepend a `DMFrege` proof `M` from `Δ` onto a proof `L` from `Γ`, discharging each hypothesis
`f ∈ Δ` via `hhyp` on top of any extension of `L`. -/
theorem IsProof.append_of_hyp {Γ Δ M L : List (DMFormula V)}
    (hM : IsProof Δ M) (hL : IsProof Γ L)
    (hhyp : ∀ {L' : List (DMFormula V)} {f : DMFormula V},
      IsProof Γ L' → (∀ x ∈ L, x ∈ L') → f ∈ Δ → IsProof Γ (f :: L')) :
    IsProof Γ (M ++ L) := by
  induction hM with
  | nil => exact hL
  | hyp _ hf ih => exact hhyp ih (fun _ hx => List.mem_append_right _ hx) hf
  | excludedMiddle f _ ih => exact .excludedMiddle f ih
  | weaken _ hm hsub ih => exact .weaken ih (List.mem_append_left _ hm) hsub
  | orMerge _ hm ih => exact .orMerge ih (List.mem_append_left _ hm)
  | orUnmerge _ hm ih => exact .orUnmerge ih (List.mem_append_left _ hm)
  | andIntro _ hprem ih => exact .andIntro ih fun g hg => List.mem_append_left _ (hprem g hg)
  | cut _ h1 h2 ih => exact .cut ih (List.mem_append_left _ h1) (List.mem_append_left _ h2)

/-- Concatenating two `DMFrege` proofs from the same hypotheses `Γ` yields a `DMFrege` proof. -/
theorem IsProof.append {Γ L₁ L₂ : List (DMFormula V)}
    (h₁ : IsProof Γ L₁) (h₂ : IsProof Γ L₂) : IsProof Γ (L₁ ++ L₂) :=
  h₁.append_of_hyp h₂ fun ih _ hf => .hyp ih hf

/-- Total symbol size (sum of `DMFormula.subSize`) of a `DMFrege` proof. -/
@[expose] def proofSize (L : List (DMFormula V)) : ℕ :=
  (L.map DMFormula.subSize).sum

theorem proofSize_nil : proofSize ([] : List (DMFormula V)) = 0 := rfl

theorem proofSize_cons (f : DMFormula V) (L : List (DMFormula V)) :
    proofSize (f :: L) = f.subSize + proofSize L := rfl

theorem proofSize_append (L₁ L₂ : List (DMFormula V)) :
    proofSize (L₁ ++ L₂) = proofSize L₁ + proofSize L₂ := by
  simp [proofSize]

end DMFrege

end Cslib.Logic.PL.PHP

namespace Cslib.Logic.PL.CNF

/-- Depth-`1`, linear-line (`L.length ≤ 4 * ls.length`) simulation of Resolution proofs in
unbounded-fan-in De Morgan `AC⁰`-Frege (`PHP.DMFrege.IsProof`): each hypothesis emits `1` line and
each resolution step emits `3` lines (two weakenings moving each pivot ahead of its filtered tail,
followed by a direct cut producing `ofClause (c₁.resolvent c₂ v)`). -/
theorem IsProof.dmFrege {V : Type*} [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) :
    ∃ L, PHP.DMFrege.IsProof (φ.map PHP.DMFormula.ofClause) L ∧
      (∀ c ∈ ls, PHP.DMFormula.ofClause c ∈ L) ∧
      (∀ f ∈ L, f.depth ≤ 1) ∧ L.length ≤ 4 * ls.length := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp⟩
  | @mem ls c _ hc ih =>
    obtain ⟨L, hL, hmem, hdep, hlen⟩ := ih
    refine ⟨PHP.DMFormula.ofClause c :: L, hL.hyp (List.mem_map_of_mem hc),
      List.forall_mem_cons.mpr ⟨List.mem_cons_self,
        fun c' h' => List.mem_cons_of_mem _ (hmem c' h')⟩,
      List.forall_mem_cons.mpr ⟨PHP.DMFormula.depth_ofClause_le c, hdep⟩, ?_⟩
    simp only [List.length_cons]
    omega
  | @resolvent ls c₁ c₂ v _ hc₁ hc₂ _ _ ih =>
    obtain ⟨L, hL, hmem, hdep, hlen⟩ := ih
    let lits (c : Clause V) : List (PHP.DMFormula V) := c.map fun l => .lit l.1 l.2
    let R₁ := lits (c₁.filter (· ≠ (v, true)))
    let R₂ := lits (c₂.filter (· ≠ (v, false)))
    have hsub (b : Bool) (c : Clause V) :
        ∀ x ∈ lits c, x ∈ PHP.DMFormula.lit v b :: lits (c.filter (· ≠ (v, b))) := fun _ hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      by_cases hlv : l = (v, b)
      · rw [hlv]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, by simp [hlv]⟩))
    have hL₁ := hL.weaken (hmem c₁ hc₁) (hsub true c₁)
    have hL₂ := hL₁.weaken (List.mem_cons_of_mem _ (hmem c₂ hc₂)) (hsub false c₂)
    have hL₃ := hL₂.cut (a := .lit v true) (gs := R₂) (List.mem_cons_of_mem _ List.mem_cons_self)
      (by simpa only [PHP.DMFormula.neg_lit, Bool.not_true] using List.mem_cons_self)
    have hres : PHP.DMFormula.ofClause (c₁.resolvent c₂ v) = .or (R₁ ++ R₂) := by
      simp [PHP.DMFormula.ofClause, Clause.resolvent, R₁, R₂, lits, List.map_append]
    refine ⟨_, hL₃, List.forall_mem_cons.mpr ⟨hres ▸ List.mem_cons_self,
        fun c' h' => by simp [hmem c' h']⟩,
      List.forall_mem_cons.mpr ⟨hres ▸ PHP.DMFormula.depth_ofClause_le _,
        List.forall_mem_cons.mpr ⟨PHP.DMFormula.depth_ofClause_le ((v, false) :: _),
          List.forall_mem_cons.mpr ⟨PHP.DMFormula.depth_ofClause_le ((v, true) :: _), hdep⟩⟩⟩, ?_⟩
    simp only [List.length_cons]
    omega

end Cslib.Logic.PL.CNF

/-! ### Canonical `Cslib.Logic.PL.Frege` translation, `TreeSystem`, and `TreeKEval` engine -/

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

/-- Alternation depth of a canonical `Frege.Formula`, measured as the syntactic gate depth of
its normalized `IsNormal` De Morgan translation `toDM φ` (`(toDM φ).depth`, so chains of `∨`, `∧`,
or right-nested clause implications flatten to depth `1` under `toDM`). -/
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

private theorem sum_subSize_disjuncts_le (f : DMFormula V) :
    (f.disjuncts.map DMFormula.subSize).sum ≤ f.subSize := by
  cases f <;> simp [DMFormula.disjuncts]

private theorem subSize_mkOr_two_le (x y : DMFormula V) :
    (DMFormula.mkOr [x, y]).subSize ≤ 1 + x.subSize + y.subSize := by
  have hsum : ((DMFormula.flattenOr [x, y]).map DMFormula.subSize).sum ≤ x.subSize + y.subSize := by
    simp only [DMFormula.flattenOr, List.append_nil, List.map_append, List.sum_append]
    exact Nat.add_le_add (sum_subSize_disjuncts_le x) (sum_subSize_disjuncts_le y)
  unfold DMFormula.mkOr
  cases hfl : DMFormula.flattenOr [x, y] with
  | nil =>
    simp only [DMFormula.subSize_or, List.map_nil, List.sum_nil, add_zero]
    omega
  | cons a l =>
    rw [hfl] at hsum
    cases l with
    | nil =>
      dsimp only
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
      omega
    | cons b l' =>
      rw [DMFormula.subSize_or]
      omega

/-- Normalized translation `Formula.toDM` does not increase syntax-tree size. -/
theorem subSize_toDM_le : ∀ φ : Formula V, (toDM φ).subSize ≤ φ.size
  | .atom _ => le_rfl
  | .falsum => le_rfl
  | .or a b => by
    have ha := subSize_toDM_le a
    have hb := subSize_toDM_le b
    have hm := subSize_mkOr_two_le (toDM a) (toDM b)
    simp only [toDM, Proposition.size]
    omega
  | .imp a b => by
    have ha := subSize_toDM_le a
    have hb := subSize_toDM_le b
    have hm := subSize_mkOr_two_le (toDM a).neg (toDM b)
    simp only [toDM, DMFormula.mkImp, DMFormula.subSize_neg, Proposition.size] at hm ⊢
    omega
  | .and a b => by
    have ha := subSize_toDM_le a
    have hb := subSize_toDM_le b
    have hm := subSize_mkOr_two_le (toDM a).neg (toDM b).neg
    simp only [toDM, DMFormula.mkAnd, List.map_cons, List.map_nil, DMFormula.subSize_neg,
      Proposition.size] at hm ⊢
    omega

private def dmClosure [DecidableEq V] : Formula V → Finset (DMFormula V)
  | .atom v => DMFormula.insertPair (toDM (.atom v)) ∅
  | .falsum => DMFormula.insertPair (toDM .falsum) ∅
  | .and a b => DMFormula.insertPair (toDM (.and a b)) (dmClosure a ∪ dmClosure b)
  | .or a b => DMFormula.insertPair (toDM (.or a b)) (dmClosure a ∪ dmClosure b)
  | .imp a b => DMFormula.insertPair (toDM (.imp a b)) (dmClosure a ∪ dmClosure b)

private theorem toDM_mem_dmClosure [DecidableEq V] (φ : Formula V) : toDM φ ∈ dmClosure φ := by
  cases φ <;> exact Finset.mem_insert_self _ _

private theorem neg_mem_dmClosure_of_mem [DecidableEq V] {φ : Formula V} {x : DMFormula V}
    (hx : x ∈ dmClosure φ) : x.neg ∈ dmClosure φ := by
  induction φ with
  | atom _ | falsum => exact DMFormula.mem_insertPair_neg (fun h => by cases h) hx
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    exact DMFormula.mem_insertPair_neg
      (fun hy => Finset.mem_union.mpr ((Finset.mem_union.mp hy).imp iha ihb)) hx

private theorem subset_insertPair_union [DecidableEq V] {f : DMFormula V}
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

private theorem child_mem_dmClosure [DecidableEq V] {φ : Formula V} {fs : List (DMFormula V)}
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

private theorem depth_le_altDepth_of_mem_dmClosure [DecidableEq V] {φ : Formula V}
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

private theorem card_filter_isNonemptyOr_dmClosure_le [DecidableEq V] (φ : Formula V) :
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

/-! ### Stage-wise switching budget and stretched-exponential arithmetic -/

/-- Backwards free-coordinate budget across switching stages:
`stageBound C s 0 = 32 * s` and `stageBound C s (k + 1) = C * s * (stageBound C s k) ^ 4`. -/
@[expose] def stageBound (C s : ℕ) : ℕ → ℕ
  | 0 => 32 * s
  | k + 1 => C * s * (stageBound C s k) ^ 4

theorem thirtytwo_mul_le_stageBound {C : ℕ} (hC : 32 ≤ C) (s k : ℕ) (hs : 1 ≤ s) :
    32 * s ≤ stageBound C s k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    unfold stageBound
    have hpow : 1 ≤ (stageBound C s k) ^ 4 := Nat.pow_pos (by omega)
    have hmul : C * s ≤ C * s * (stageBound C s k) ^ 4 := Nat.le_mul_of_pos_right _ hpow
    have hcs : 32 * s ≤ C * s := Nat.mul_le_mul_right s hC
    omega

private theorem stageBound_le_pow {C : ℕ} (hC : 32 ≤ C) (s k : ℕ) (hs : 1 ≤ s) :
    stageBound C s k ≤ (C * s) ^ (2 * 4 ^ k) := by
  have hCs : 1 ≤ C * s := Nat.mul_pos (by omega) hs
  have hstrong : stageBound C s k ≤ (C * s) ^ (2 * 4 ^ k - 1) := by
    induction k with
    | zero => exact (Nat.mul_le_mul_right s hC).trans (by simp)
    | succ k ih =>
      have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
      calc stageBound C s (k + 1)
          = C * s * (stageBound C s k) ^ 4 := rfl
        _ ≤ C * s * ((C * s) ^ (2 * 4 ^ k - 1)) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih 4)
        _ = (C * s) ^ (1 + 4 * (2 * 4 ^ k - 1)) := by
            rw [← pow_mul, ← pow_succ', add_comm, mul_comm 4]
        _ ≤ (C * s) ^ (2 * 4 ^ (k + 1) - 1) :=
            Nat.pow_le_pow_right hCs (by rw [pow_succ]; omega)
  exact hstrong.trans (Nat.pow_le_pow_right hCs (Nat.sub_le _ 1))

private theorem pow_le_iff_le_rpow_one_div {m n k : ℕ} (hk : 0 < k) :
    m ^ k ≤ n ↔ (m : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast]
  exact_mod_cast Iff.rfl

theorem stageBound_le_of_floor {C : ℕ} (hC : 32 ≤ C) (n d : ℕ) (hn : C ^ (2 * 4 ^ d) ≤ n) :
    let s := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / C
    1 ≤ s ∧ stageBound C s d ≤ n := by
  set k : ℕ := 2 * 4 ^ d
  have hkcast : (k : ℝ) = (2 * 4 ^ d : ℝ) := by push_cast [k]; rfl
  have hkpos : 0 < k := by
    have := Nat.one_le_pow d 4 (by omega)
    omega
  have hfloorC : C ≤ Nat.floor ((n : ℝ) ^ (1 / (k : ℝ))) :=
    Nat.le_floor ((pow_le_iff_le_rpow_one_div hkpos).mp hn)
  set s := Nat.floor ((n : ℝ) ^ (1 / (k : ℝ))) / C
  have hs1 : 1 ≤ s := Nat.div_pos hfloorC (by omega)
  have hCs : ((C * s : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
    (Nat.cast_le.mpr (Nat.mul_div_le _ C)).trans (Nat.floor_le (by positivity))
  have hpow : (C * s) ^ k ≤ n := (pow_le_iff_le_rpow_one_div hkpos).mpr hCs
  simpa [s, hkcast] using And.intro hs1 ((stageBound_le_pow hC s d hs1).trans hpow)

private theorem floor_rpow_div_eq_zero_of_lt {C : ℕ} (_hC : 1 ≤ C) {n d : ℕ}
    (h : n < C ^ (2 * 4 ^ d)) :
    Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / C = 0 := by
  set k : ℕ := 2 * 4 ^ d
  have hkcast : (k : ℝ) = (2 * 4 ^ d : ℝ) := by push_cast [k]; rfl
  have hkpos : 0 < k := by
    have := Nat.one_le_pow d 4 (by omega)
    omega
  have hlt : Nat.floor ((n : ℝ) ^ (1 / (k : ℝ))) < C := by
    by_contra hge
    have hC' : (C : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
      (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_not_lt hge)
    exact Nat.not_lt_of_ge ((pow_le_iff_le_rpow_one_div hkpos).mpr hC') h
  rw [← hkcast]
  exact Nat.div_eq_of_lt hlt

/-- Lift a `stageBound C`-gated size lower bound to an unconditional stretched-exponential bound
`2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / C) ≤ M` (handling small `n < C ^ (2 * 4 ^ d)` via `1 ≤ M`). -/
theorem two_pow_floor_div_le_of_stageBound {C : ℕ} (hC : 32 ≤ C) {n d M : ℕ} (h1 : 1 ≤ M)
    (hmain : ∀ s, 1 ≤ s → stageBound C s d ≤ n → 2 ^ s ≤ M) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / C) ≤ M := by
  by_cases hn : C ^ (2 * 4 ^ d) ≤ n
  · obtain ⟨hs1, hbd⟩ := stageBound_le_of_floor hC n d hn
    exact hmain _ hs1 hbd
  · rw [floor_rpow_div_eq_zero_of_lt (by omega) (Nat.lt_of_not_ge hn), pow_zero]
    exact h1

private theorem exists_forall_pow_lt_two_pow (A B : ℕ) :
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

/-- For every constant `C ≥ 1`, depth `d`, and exponent `c`, the stretched exponential
`2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / C)` eventually dominates `n ^ c`. -/
theorem exists_forall_pow_lt_two_pow_floor_div {C : ℕ} (hC : 1 ≤ C) (d c : ℕ) :
    ∃ n₀ : ℕ, C ^ (2 * 4 ^ d) ≤ n₀ ∧
      ∀ n ≥ n₀, n ^ c < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / C) := by
  set k := 2 * 4 ^ d
  have hkcast : (k : ℝ) = (2 * 4 ^ d : ℝ) := by push_cast [k]; rfl
  have hkpos : 0 < k := by
    have := Nat.one_le_pow d 4 (by omega)
    omega
  obtain ⟨s₀, hs₀1, hs₀⟩ := exists_forall_pow_lt_two_pow C (c * k)
  refine ⟨(C * s₀) ^ k, Nat.pow_le_pow_left (Nat.le_mul_of_pos_right C hs₀1) k, fun n hn => ?_⟩
  set x : ℝ := (n : ℝ) ^ (1 / (k : ℝ))
  set s := Nat.floor x / C
  have hsge : s₀ ≤ s := (Nat.le_div_iff_mul_le hC).mpr <| by
    rw [mul_comm]
    exact Nat.le_floor ((pow_le_iff_le_rpow_one_div hkpos).mp hn)
  have hnlt : n < (C * (s + 1)) ^ k := by
    by_contra hge
    have hfl : C * (s + 1) ≤ Nat.floor x :=
      Nat.le_floor ((pow_le_iff_le_rpow_one_div hkpos).mp (not_lt.mp hge))
    have hdiv := Nat.lt_div_mul_add (a := Nat.floor x) (b := C) hC
    change Nat.floor x < s * C + C at hdiv
    nlinarith
  have hgoal : n ^ c < 2 ^ s :=
    (Nat.pow_le_pow_left hnlt.le c).trans_lt (by rw [← pow_mul, mul_comm k c]; exact hs₀ s hsge)
  simpa [s, x, hkcast] using hgoal

/-! ### Abstract matching-tree system (`TreeSystem`) and `k`-evaluation (`TreeKEval`) -/

/-- Abstract matching-tree system interface supporting `k`-evaluations for `DMFrege` and `Frege`. -/
structure TreeSystem (R T : Type*) where
  /-- Refinement/extension preorder on partial restrictions `R`. -/
  extendsRel : R → R → Prop
  /-- Reflexivity of `extendsRel`. -/
  extends_refl : ∀ ρ, extendsRel ρ ρ
  /-- Transitivity of `extendsRel`. -/
  extends_trans : ∀ {a b c}, extendsRel a b → extendsRel b c → extendsRel a c
  /-- Remaining free capacity (free holes or free vertex pairs) of a restriction `ρ`. -/
  freeCount : R → ℕ
  /-- Query height of a decision tree `t : T`. -/
  height : T → ℕ
  /-- Output-bit negation on decision trees. -/
  neg : T → T
  /-- Constant leaf decision tree. -/
  leaf : Bool → T
  /-- List of `(leafRestriction, outputBit)` pairs reached by evaluating `t` under `ρ`. -/
  leaves : R → T → List (R × Bool)
  /-- Constant leaves have height `0`. -/
  height_leaf : ∀ b, height (leaf b) = 0
  /-- Negation preserves height. -/
  height_neg : ∀ t, height (neg t) = height t
  /-- Negation is an involution. -/
  neg_neg : ∀ t, neg (neg t) = t
  /-- Evaluating a constant leaf returns the singleton `[(ρ, b)]`. -/
  leaves_leaf : ∀ ρ b, leaves ρ (leaf b) = [(ρ, b)]
  /-- Evaluating a negated tree flips every leaf bit. -/
  leaves_neg : ∀ ρ t, leaves ρ (neg t) = (leaves ρ t).map fun p => (p.1, !p.2)
  /-- Every leaf restriction extends `ρ` and consumes at most `height t` free coordinates. -/
  extends_and_free_sub_le : ∀ {ρ π t b}, (π, b) ∈ leaves ρ t →
    extendsRel π ρ ∧ freeCount ρ - height t ≤ freeCount π
  /-- Any tree of height at most `freeCount ρ` has at least one reachable leaf. -/
  exists_mem_leaves_of_height_le : ∀ {ρ t}, height t ≤ freeCount ρ →
    ∃ π b, (π, b) ∈ leaves ρ t
  /-- Extending a reached leaf fixes the tree's output to that leaf's bit. -/
  leaves_of_extends_mem_leaves : ∀ {ρ π τ t b}, (π, b) ∈ leaves ρ t →
    extendsRel τ π → leaves τ t = [(τ, b)]
  /-- Every leaf reached from an extension `σ` of `ρ` refines a leaf reached from `ρ`. -/
  exists_mem_leaves_of_mem_leaves_of_extends : ∀ {ρ σ π t b}, extendsRel σ ρ →
    (π, b) ∈ leaves σ t → ∃ π₀, (π₀, b) ∈ leaves ρ t ∧ extendsRel π π₀

/-- A tree `t` is valid under `ρ` when every reachable leaf outputs `true`. -/
@[expose] def TreeSystem.IsValid {R T : Type*} (S : TreeSystem R T) (ρ : R) (t : T) : Prop :=
  ∀ π b, (π, b) ∈ S.leaves ρ t → b = true

theorem TreeSystem.IsValid.mono {R T : Type*} {S : TreeSystem R T} {ρ σ : R} {t : T}
    (hval : S.IsValid ρ t) (hσρ : S.extendsRel σ ρ) : S.IsValid σ t := fun _ b hmem =>
  let ⟨π₀, hπ₀, _⟩ := S.exists_mem_leaves_of_mem_leaves_of_extends hσρ hmem
  hval π₀ b hπ₀

theorem TreeSystem.not_isValid_leaf_false {R T : Type*} (S : TreeSystem R T) (ρ : R) :
    ¬ S.IsValid ρ (S.leaf false) := fun h => by
  have h1 := h ρ false (by rw [S.leaves_leaf]; exact List.mem_cons_self ..)
  cases h1

/-- Abstract depth-`j` matching-tree `k`-evaluation over a `TreeSystem`. -/
structure TreeKEval {V R T : Type*} (S : TreeSystem R T) (s : ℕ)
    (𝒮 : Finset (DMFormula V)) (j : ℕ) where
  /-- Base restriction reached at depth `j`. -/
  ρ : R
  /-- Decision tree assigned to each De Morgan formula. -/
  tree : DMFormula V → T
  /-- Every formula in `𝒮` of depth `≤ j` has tree height `< 2 * s`. -/
  heightLt : ∀ f ∈ 𝒮, f.depth ≤ j → S.height (tree f) < 2 * s
  /-- `tree` commutes with De Morgan negation. -/
  treeNeg : ∀ f, tree f.neg = S.neg (tree f)
  /-- The empty disjunction `⊥ = .or []` maps to `leaf false`. -/
  treeOrNil : tree (.or []) = S.leaf false
  /-- Exact local `OR` soundness/completeness on extensions of `ρ`. -/
  evalOrIff : ∀ f ∈ 𝒮, f.depth ≤ j → ∀ fs, f = .or fs →
    ∀ τ, S.extendsRel τ ρ → ∀ b, S.leaves τ (tree f) = [(τ, b)] →
      (b = true ↔ ∃ g ∈ fs, S.leaves τ (tree g) = [(τ, true)])

namespace TreeKEval

/-- Relative DNF formed from the `true`-leaves of the children `fs` above `E.ρ`, using `diff` to
subtract the base restriction `E.ρ`. -/
@[expose] def dnfOf {V R T : Type*} {S : TreeSystem R T} {s j : ℕ} {𝒮 : Finset (DMFormula V)}
    (diff : R → R → R) (E : TreeKEval S s 𝒮 j) (fs : List (DMFormula V)) : List R :=
  fs.flatMap fun g => ((S.leaves E.ρ (E.tree g)).filter Prod.snd).map fun p => diff p.1 E.ρ

/-- Membership characterization for `TreeKEval.dnfOf`. -/
theorem mem_dnfOf_iff {V R T : Type*} {S : TreeSystem R T} {s j : ℕ} {𝒮 : Finset (DMFormula V)}
    (diff : R → R → R) (E : TreeKEval S s 𝒮 j) {fs : List (DMFormula V)} {δ : R} :
    δ ∈ E.dnfOf diff fs ↔
      ∃ g ∈ fs, ∃ π, (π, true) ∈ S.leaves E.ρ (E.tree g) ∧ δ = diff π E.ρ := by
  simp only [dnfOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists]
  exact ⟨fun ⟨g, hg, π, b, ⟨hmem, hb⟩, hδ⟩ =>
    ⟨g, hg, π, by cases b <;> [cases hb; exact hmem], hδ.symm⟩,
    fun ⟨g, hg, π, hmem, hδ⟩ => ⟨g, hg, π, true, ⟨hmem, rfl⟩, hδ.symm⟩⟩

/-- Exact local `OR` soundness and completeness for a decision tree `t` whose `true`- and
`false`-leaves over `ρ'` witness the relative DNF `E.dnfOf diff fs`. -/
theorem evalOrIff_of_dnfTree {V R T : Type*} {S : TreeSystem R T} {s j : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 j) {diff : R → R → R}
    {consistent : R → R → Prop} {ρ' τ : R} {t : T}
    (hρ'Ext : S.extendsRel ρ' E.ρ) (hτρ' : S.extendsRel τ ρ')
    {fs : List (DMFormula V)} {b : Bool} (hleaf : S.leaves τ t = [(τ, b)])
    (htrue : ∀ {σ}, (σ, true) ∈ S.leaves ρ' t → ∃ δ ∈ E.dnfOf diff fs, S.extendsRel σ δ)
    (hfalse : ∀ {σ}, (σ, false) ∈ S.leaves ρ' t → ∀ δ ∈ E.dnfOf diff fs, ¬consistent σ δ)
    (hext_diff : ∀ {σ π}, S.extendsRel σ E.ρ → S.extendsRel π E.ρ →
      S.extendsRel σ (diff π E.ρ) → S.extendsRel σ π)
    (hcons : ∀ {σ π}, S.extendsRel τ σ → S.extendsRel τ π → consistent σ (diff π E.ρ)) :
    b = true ↔ ∃ g ∈ fs, S.leaves τ (E.tree g) = [(τ, true)] := by
  obtain ⟨σ, hσleaf, hτσ⟩ :=
    S.exists_mem_leaves_of_mem_leaves_of_extends hτρ' (hleaf ▸ List.mem_cons_self ..)
  constructor
  · rintro rfl
    obtain ⟨δ, hδmem, hσδ⟩ := htrue hσleaf
    obtain ⟨g, hg, π, hπleaf, rfl⟩ := (E.mem_dnfOf_iff diff).mp hδmem
    have hπExt := (S.extends_and_free_sub_le hπleaf).1
    have hσExt := (S.extends_and_free_sub_le hσleaf).1
    exact ⟨g, hg, S.leaves_of_extends_mem_leaves hπleaf
      (S.extends_trans hτσ (hext_diff (S.extends_trans hσExt hρ'Ext) hπExt hσδ))⟩
  · rintro ⟨g, hg, hgleaf⟩
    obtain ⟨π, hπleaf, hτπ⟩ := S.exists_mem_leaves_of_mem_leaves_of_extends
      (S.extends_trans hτρ' hρ'Ext) (hgleaf ▸ List.mem_cons_self ..)
    have hδmem : diff π E.ρ ∈ E.dnfOf diff fs := (E.mem_dnfOf_iff diff).mpr ⟨g, hg, π, hπleaf, rfl⟩
    cases b with
    | true => rfl
    | false => exact absurd (hcons hτσ hτπ) (hfalse hσleaf _ hδmem)

/-- One-level tree update replacing depth-`(j + 1)` disjunctions by `mkOrTree` and
depth-`(j + 1)` conjunctions by negated `mkOrTree` on their negated children. -/
@[expose] def stepTree {V R T : Type*} {S : TreeSystem R T} {s j : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 j) (mkOrTree : List (DMFormula V) → T) (f : DMFormula V) : T :=
  if f.depth = j + 1 then
    match f with
    | .or fs => mkOrTree fs
    | .and fs => S.neg (mkOrTree (fs.map DMFormula.neg))
    | .lit _ _ => E.tree f
  else E.tree f

private theorem stepTree_heightLt {V R T : Type*} {S : TreeSystem R T} {s j : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 j) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (mkOrTree : List (DMFormula V) → T)
    (hgood : ∀ f ∈ 𝒮, f.IsNonemptyOr → f.depth = j + 1 → S.height (mkOrTree f.orChildren) < 2 * s)
    {f : DMFormula V} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ j + 1) :
    S.height (E.stepTree mkOrTree f) < 2 * s := by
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
        simp only [stepTree, heq, ↓reduceIte, S.height_neg]
        have hnegMem : DMFormula.or ((g :: gs).map DMFormula.neg) ∈ 𝒮 :=
          DMFormula.neg_and (g :: gs) ▸ hneg _ hfS
        have hnegDep : (DMFormula.or ((g :: gs).map DMFormula.neg)).depth = j + 1 := by
          rw [← DMFormula.neg_and, DMFormula.depth_neg]
          exact heq
        exact hgood (.or ((g :: gs).map DMFormula.neg)) hnegMem trivial hnegDep

private theorem stepTree_neg {V R T : Type*} {S : TreeSystem R T} {s j : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 j) (mkOrTree : List (DMFormula V) → T)
    (f : DMFormula V) :
    E.stepTree mkOrTree f.neg = S.neg (E.stepTree mkOrTree f) := by
  unfold stepTree
  rw [DMFormula.depth_neg]
  split_ifs with hdep
  · cases f with
    | lit v pos => simpa [DMFormula.neg_lit] using E.treeNeg (.lit v pos)
    | or fs =>
      rw [DMFormula.neg_or]
      dsimp only
      have hid : List.map (DMFormula.neg ∘ DMFormula.neg) fs = fs :=
        List.map_id'' (fun g => DMFormula.neg_neg g) fs
      rw [List.map_map, hid]
    | and fs =>
      rw [DMFormula.neg_and]
      dsimp only
      rw [S.neg_neg]
  · exact E.treeNeg f

private theorem stepTree_evalOrIff {V R T : Type*} {S : TreeSystem R T} {s j : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 j) {ρ' : R} (hρ'Ext : S.extendsRel ρ' E.ρ)
    (mkOrTree : List (DMFormula V) → T)
    (heval : ∀ fs τ, S.extendsRel τ ρ' → ∀ b, S.leaves τ (mkOrTree fs) = [(τ, b)] →
      (b = true ↔ ∃ g ∈ fs, S.leaves τ (E.tree g) = [(τ, true)]))
    {f : DMFormula V} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ j + 1) {fs : List (DMFormula V)}
    (hfEq : f = .or fs) {τ : R} (hτρ' : S.extendsRel τ ρ') {b : Bool}
    (hleaf : S.leaves τ (E.stepTree mkOrTree f) = [(τ, b)]) :
    b = true ↔ ∃ g ∈ fs, S.leaves τ (E.stepTree mkOrTree g) = [(τ, true)] := by
  subst hfEq
  have hchildTree : ∀ g ∈ fs, E.stepTree mkOrTree g = E.tree g := fun g hg => by
    have hgne : g.depth ≠ j + 1 := by
      have := DMFormula.depth_lt_of_mem_or hg
      omega
    simp only [stepTree, hgne, ↓reduceIte]
  by_cases hle : (DMFormula.or fs).depth ≤ j
  · simp only [stepTree, show (DMFormula.or fs).depth ≠ j + 1 by omega, ↓reduceIte] at hleaf
    rw [E.evalOrIff (.or fs) hfS hle fs rfl τ (S.extends_trans hτρ' hρ'Ext) b hleaf]
    exact exists_congr fun g => and_congr_right fun hg => by rw [hchildTree g hg]
  · simp only [stepTree, show (DMFormula.or fs).depth = j + 1 by omega, ↓reduceIte] at hleaf
    rw [heval fs τ hτρ' b hleaf]
    exact exists_congr fun g => and_congr_right fun hg => by rw [hchildTree g hg]

/-- Advance a depth-`j` `TreeKEval` to depth `j + 1` along an extension `ρ'` using a height-bounded
and locally sound disjunction tree builder `mkOrTree`. -/
def step {V R T : Type*} {S : TreeSystem R T} {s j : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 j) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) {ρ' : R} (hρ'Ext : S.extendsRel ρ' E.ρ)
    (mkOrTree : List (DMFormula V) → T)
    (hgood : ∀ f ∈ 𝒮, f.IsNonemptyOr → f.depth = j + 1 → S.height (mkOrTree f.orChildren) < 2 * s)
    (heval : ∀ fs τ, S.extendsRel τ ρ' → ∀ b, S.leaves τ (mkOrTree fs) = [(τ, b)] →
      (b = true ↔ ∃ g ∈ fs, S.leaves τ (E.tree g) = [(τ, true)])) :
    TreeKEval S s 𝒮 (j + 1) where
  ρ := ρ'
  tree := E.stepTree mkOrTree
  heightLt := fun _ hfS hfdep => E.stepTree_heightLt hneg mkOrTree hgood hfS hfdep
  treeNeg := E.stepTree_neg mkOrTree
  treeOrNil := by
    simp only [stepTree, DMFormula.depth_or_nil, Nat.zero_ne_add_one, ↓reduceIte]
    exact E.treeOrNil
  evalOrIff := fun _ hfS hfdep _ hfEq _ hτρ' _ hleaf =>
    E.stepTree_evalOrIff hρ'Ext mkOrTree heval hfS hfdep hfEq hτρ' hleaf

@[simp] theorem step_ρ {V R T : Type*} {S : TreeSystem R T} {s j : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 j) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) {ρ' : R} (hρ'Ext : S.extendsRel ρ' E.ρ)
    (mkOrTree : List (DMFormula V) → T)
    (hgood : ∀ f ∈ 𝒮, f.IsNonemptyOr → f.depth = j + 1 → S.height (mkOrTree f.orChildren) < 2 * s)
    (heval : ∀ fs τ, S.extendsRel τ ρ' → ∀ b, S.leaves τ (mkOrTree fs) = [(τ, b)] →
      (b = true ↔ ∃ g ∈ fs, S.leaves τ (E.tree g) = [(τ, true)])) :
    (E.step hneg hρ'Ext mkOrTree hgood heval).ρ = ρ' := by rfl

@[simp] theorem step_tree {V R T : Type*} {S : TreeSystem R T} {s j : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 j) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) {ρ' : R}
    (hρ'Ext : S.extendsRel ρ' E.ρ) (mkOrTree : List (DMFormula V) → T)
    (hgood : ∀ f ∈ 𝒮, f.IsNonemptyOr → f.depth = j + 1 → S.height (mkOrTree f.orChildren) < 2 * s)
    (heval : ∀ fs τ, S.extendsRel τ ρ' → ∀ b, S.leaves τ (mkOrTree fs) = [(τ, b)] →
      (b = true ↔ ∃ g ∈ fs, S.leaves τ (E.tree g) = [(τ, true)])) :
    (E.step hneg hρ'Ext mkOrTree hgood heval).tree = E.stepTree mkOrTree := by rfl

private theorem extendByTree {R T : Type*} {S : TreeSystem R T} {π : R} {t : T}
    (hht : S.height t ≤ S.freeCount π) :
    ∃ τ b, S.extendsRel τ π ∧ S.freeCount π - S.height t ≤ S.freeCount τ ∧
      S.leaves τ t = [(τ, b)] := by
  obtain ⟨τ, b, hmem⟩ := S.exists_mem_leaves_of_height_le hht
  obtain ⟨hExt, hfree⟩ := S.extends_and_free_sub_le hmem
  exact ⟨τ, b, hExt, hfree, S.leaves_of_extends_mem_leaves hmem (S.extends_refl τ)⟩

private theorem extendByList {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {π : R} {fs : List (DMFormula V)}
    (hfs : ∀ f ∈ fs, f ∈ 𝒮 ∧ f.depth ≤ d) (hfree : fs.length * (2 * s) ≤ S.freeCount π) :
    ∃ τ, S.extendsRel τ π ∧ S.freeCount π - fs.length * (2 * s) ≤ S.freeCount τ ∧
      ∀ f ∈ fs, ∃ b, S.leaves τ (E.tree f) = [(τ, b)] := by
  induction fs generalizing π with
  | nil => exact ⟨π, S.extends_refl π, by simp, fun _ h => by cases h⟩
  | cons a l ih =>
    have ha := hfs a (List.mem_cons_self ..)
    have hht : S.height (E.tree a) < 2 * s := E.heightLt a ha.1 ha.2
    simp only [List.length_cons, Nat.add_mul, one_mul] at hfree ⊢
    obtain ⟨π₁, ba, hExt₁, hfree₁, hleaf₁⟩ :=
      extendByTree (S := S) (π := π) (t := E.tree a) (by omega)
    obtain ⟨τ, hExt₂, hfree₂, hdec⟩ := ih (π := π₁)
      (fun f hf => hfs f (List.mem_cons_of_mem _ hf)) (by omega)
    refine ⟨τ, S.extends_trans hExt₂ hExt₁, by omega, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hl
    · have hmem₁ : (π₁, ba) ∈ S.leaves π₁ (E.tree f) := by
        rw [hleaf₁]; exact List.mem_cons_self ..
      exact ⟨ba, S.leaves_of_extends_mem_leaves hmem₁ hExt₂⟩
    · exact hdec f hl

private theorem extendFromLeaf {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    {f : DMFormula V} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d) {π : R} {b : Bool}
    (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) (fs : List (DMFormula V)) (hlen : fs.length ≤ 14)
    (hfs : ∀ g ∈ fs, g ∈ 𝒮 ∧ g.depth ≤ d) :
    ∃ τ : R, S.extendsRel τ π ∧ S.extendsRel τ E.ρ ∧
      (15 - fs.length) * (2 * s) ≤ S.freeCount τ ∧
      S.leaves τ (E.tree f) = [(τ, b)] ∧
      ∀ g ∈ fs, ∃ bg, S.leaves τ (E.tree g) = [(τ, bg)] := by
  obtain ⟨hπExt, hπfreeSub⟩ := S.extends_and_free_sub_le hleaf
  have hht := E.heightLt f hfS hfdep
  obtain ⟨τ, hτρ, hτfree, hdec⟩ :=
    E.extendByList (π := π) hfs ((Nat.mul_le_mul_right (2 * s) (by omega)).trans (by omega))
  exact ⟨τ, hτρ, S.extends_trans hτρ hπExt, by rw [Nat.sub_mul]; omega,
    S.leaves_of_extends_mem_leaves hleaf hτρ, hdec⟩

private theorem extendFromLeaf1 {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    (hdepS : ∀ x ∈ 𝒮, x.depth ≤ d) {f g : DMFormula V} (hfS : f ∈ 𝒮) (hgS : g ∈ 𝒮)
    {π : R} {b : Bool} (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) :
    ∃ τ bg, S.extendsRel τ π ∧ S.extendsRel τ E.ρ ∧ 28 * s ≤ S.freeCount τ ∧
      S.leaves τ (E.tree f) = [(τ, b)] ∧ S.leaves τ (E.tree g) = [(τ, bg)] := by
  obtain ⟨τ, hτπ, hτρ, hτf, hdet, hdec⟩ := E.extendFromLeaf hfree hfS (hdepS _ hfS) hleaf
    [g] (by simp) fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact ⟨hgS, hdepS _ hgS⟩
  obtain ⟨bg, hbg⟩ := hdec g (List.mem_cons_self ..)
  exact ⟨τ, bg, hτπ, hτρ, by simp at hτf; omega, hdet, hbg⟩

private theorem extendFromLeaf2 {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    (hdepS : ∀ x ∈ 𝒮, x.depth ≤ d) {f g₁ g₂ : DMFormula V}
    (hfS : f ∈ 𝒮) (hg₁S : g₁ ∈ 𝒮) (hg₂S : g₂ ∈ 𝒮) {π : R} {b : Bool}
    (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) :
    ∃ τ b₁ b₂, S.extendsRel τ E.ρ ∧ S.leaves τ (E.tree f) = [(τ, b)] ∧
      S.leaves τ (E.tree g₁) = [(τ, b₁)] ∧ S.leaves τ (E.tree g₂) = [(τ, b₂)] := by
  obtain ⟨τ, -, hτρ, -, hdet, hdec⟩ := E.extendFromLeaf hfree hfS (hdepS _ hfS) hleaf
    [g₁, g₂] (by simp) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hg₁S, hdepS _ hg₁S⟩
      · exact ⟨hg₂S, hdepS _ hg₂S⟩
  obtain ⟨b₁, hb₁⟩ := hdec g₁ (List.mem_cons_self ..)
  obtain ⟨b₂, hb₂⟩ := hdec g₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨τ, b₁, b₂, hτρ, hdet, hb₁, hb₂⟩

private theorem extendFromLeaf3 {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    (hdepS : ∀ x ∈ 𝒮, x.depth ≤ d) {f g₁ g₂ g₃ : DMFormula V}
    (hfS : f ∈ 𝒮) (hg₁S : g₁ ∈ 𝒮) (hg₂S : g₂ ∈ 𝒮) (hg₃S : g₃ ∈ 𝒮) {π : R} {b : Bool}
    (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) :
    ∃ τ b₁ b₂ b₃, S.extendsRel τ E.ρ ∧ S.leaves τ (E.tree f) = [(τ, b)] ∧
      S.leaves τ (E.tree g₁) = [(τ, b₁)] ∧ S.leaves τ (E.tree g₂) = [(τ, b₂)] ∧
      S.leaves τ (E.tree g₃) = [(τ, b₃)] := by
  obtain ⟨τ, -, hτρ, -, hdet, hdec⟩ := E.extendFromLeaf hfree hfS (hdepS _ hfS) hleaf
    [g₁, g₂, g₃] (by simp) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hg₁S, hdepS _ hg₁S⟩
      · exact ⟨hg₂S, hdepS _ hg₂S⟩
      · exact ⟨hg₃S, hdepS _ hg₃S⟩
  obtain ⟨b₁, hb₁⟩ := hdec g₁ (List.mem_cons_self ..)
  obtain ⟨b₂, hb₂⟩ := hdec g₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨b₃, hb₃⟩ :=
    hdec g₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact ⟨τ, b₁, b₂, b₃, hτρ, hdet, hb₁, hb₂, hb₃⟩

private theorem eval_eq_true_of_isValid {V R T : Type*} {S : TreeSystem R T}
    {s d : ℕ} {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {f : DMFormula V}
    (hval : S.IsValid E.ρ (E.tree f)) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {b : Bool} (hleaf : S.leaves τ (E.tree f) = [(τ, b)]) : b = true :=
  (hval.mono hτρ) τ b (hleaf ▸ List.mem_cons_self ..)

private theorem exists_true_child_of_isValid {V R T : Type*} {S : TreeSystem R T}
    {s d : ℕ} {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {fs : List (DMFormula V)}
    (hS : .or fs ∈ 𝒮) (hdep : (DMFormula.or fs).depth ≤ d)
    (hval : S.IsValid E.ρ (E.tree (.or fs))) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {b : Bool} (hleaf : S.leaves τ (E.tree (.or fs)) = [(τ, b)]) :
    ∃ x ∈ fs, S.leaves τ (E.tree x) = [(τ, true)] := by
  have hb := E.eval_eq_true_of_isValid hval hτρ hleaf
  subst hb
  exact (E.evalOrIff _ hS hdep fs rfl τ hτρ true hleaf).mp rfl

private theorem eval_neg_iff {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {τ : R} {f : DMFormula V} {b : Bool}
    (h : S.leaves τ (E.tree f) = [(τ, b)]) : S.leaves τ (E.tree f.neg) = [(τ, !b)] := by
  rw [E.treeNeg, S.leaves_neg, h]; rfl

/-- Characterization of a leaf evaluation of `f` in terms of its top-level `disjuncts`. -/
theorem eval_disjuncts_iff {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {f : DMFormula V}
    (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {b : Bool} (hleaf : S.leaves τ (E.tree f) = [(τ, b)]) :
    b = true ↔ ∃ g ∈ f.disjuncts, S.leaves τ (E.tree g) = [(τ, true)] := by
  cases f with
  | or fs => exact E.evalOrIff (.or fs) hfS hfdep fs rfl τ hτρ b hleaf
  | lit _ _ | and _ =>
    simp only [DMFormula.disjuncts, List.mem_singleton, exists_eq_left, hleaf, List.singleton_inj,
      Prod.mk.injEq, true_and]

private theorem eval_mkOr_two {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {X Y : DMFormula V}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮)
    (hZS : DMFormula.mkOr [X, Y] ∈ 𝒮) (hXd : X.depth ≤ d) (hYd : Y.depth ≤ d)
    (hZd : (DMFormula.mkOr [X, Y]).depth ≤ d) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {bX bY bZ : Bool} (hX : S.leaves τ (E.tree X) = [(τ, bX)])
    (hY : S.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : S.leaves τ (E.tree (DMFormula.mkOr [X, Y])) = [(τ, bZ)]) :
    bZ = (bX || bY) := by
  have hnorm : ∀ f ∈ [X, Y], f.IsNormal := fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> assumption
  have hdisj : (DMFormula.mkOr [X, Y]).disjuncts = X.disjuncts ++ Y.disjuncts := by
    rw [DMFormula.disjuncts_mkOr_of_isNormal hnorm]; simp [DMFormula.flattenOr]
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

private theorem eval_mkImp {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {X Y : DMFormula V}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮) (hZS : DMFormula.mkImp X Y ∈ 𝒮)
    (hXd : X.depth ≤ d) (hYd : Y.depth ≤ d) (hZd : (DMFormula.mkImp X Y).depth ≤ d)
    {τ : R} (hτρ : S.extendsRel τ E.ρ) {bX bY bZ : Bool}
    (hX : S.leaves τ (E.tree X) = [(τ, bX)]) (hY : S.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : S.leaves τ (E.tree (DMFormula.mkImp X Y)) = [(τ, bZ)]) :
    bZ = (!bX || bY) :=
  E.eval_mkOr_two hXn.neg hYn (hneg X hXS) hYS hZS (by simpa using hXd) hYd hZd hτρ
    (E.eval_neg_iff hX) hY hZ

private theorem eval_mkAnd_two {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {X Y : DMFormula V}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮) (hZS : DMFormula.mkAnd [X, Y] ∈ 𝒮)
    (hXd : X.depth ≤ d) (hYd : Y.depth ≤ d) (hZd : (DMFormula.mkAnd [X, Y]).depth ≤ d)
    {τ : R} (hτρ : S.extendsRel τ E.ρ) {bX bY bZ : Bool}
    (hX : S.leaves τ (E.tree X) = [(τ, bX)]) (hY : S.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : S.leaves τ (E.tree (DMFormula.mkAnd [X, Y])) = [(τ, bZ)]) :
    bZ = (bX && bY) := by
  have hZneg : S.leaves τ (E.tree (DMFormula.mkOr [X.neg, Y.neg])) = [(τ, !bZ)] := by
    have h1 := E.eval_neg_iff hZ; simpa [DMFormula.mkAnd] using h1
  have hSneg : DMFormula.mkOr [X.neg, Y.neg] ∈ 𝒮 := by
    have := hneg _ hZS; simpa [DMFormula.mkAnd] using this
  have hDneg : (DMFormula.mkOr [X.neg, Y.neg]).depth ≤ d := by
    have := hZd; simpa [DMFormula.mkAnd] using this
  have hor := E.eval_mkOr_two hXn.neg hYn.neg (hneg X hXS) (hneg Y hYS) hSneg
    (by simpa using hXd) (by simpa using hYd) hDneg hτρ
    (E.eval_neg_iff hX) (E.eval_neg_iff hY) hZneg
  cases bX <;> cases bY <;> cases bZ <;> simp at hor ⊢

private theorem isValid_andIntro {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hEfree : 32 * s ≤ S.freeCount E.ρ)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {fs gs : List (DMFormula V)}
    (hconclS : DMFormula.or (.and gs :: fs) ∈ 𝒮)
    (hpremS : ∀ g ∈ gs, DMFormula.or (g :: fs) ∈ 𝒮)
    (hpremVal : ∀ g ∈ gs, S.IsValid E.ρ (E.tree (.or (g :: fs)))) :
    S.IsValid E.ρ (E.tree (.or (.and gs :: fs))) := by
  intro π b hleaf
  have handS := hchildS _ hconclS (.and gs) (List.mem_cons_self ..)
  obtain ⟨τ, ba, hτπ, hτρ, hτfree, hdet, hba⟩ :=
    E.extendFromLeaf1 hEfree hdepS hconclS handS hleaf
  by_cases hbaT : ba = true
  · subst hbaT
    exact (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr
      ⟨.and gs, List.mem_cons_self .., hba⟩
  · have hbaF : ba = false := Bool.eq_false_iff.mpr hbaT
    subst hbaF
    have horNegS : DMFormula.or (gs.map DMFormula.neg) ∈ 𝒮 :=
      DMFormula.neg_and gs ▸ hnegS _ handS
    have hnegTrue : S.leaves τ (E.tree (.or (gs.map DMFormula.neg))) = [(τ, true)] :=
      DMFormula.neg_and gs ▸ E.eval_neg_iff hba
    obtain ⟨gn, hgn, hgnleaf⟩ :=
      (E.evalOrIff _ horNegS (hdepS _ horNegS) _ rfl τ hτρ true hnegTrue).mp rfl
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgn
    have hgFalse : S.leaves τ (E.tree g) = [(τ, false)] :=
      DMFormula.neg_neg g ▸ E.eval_neg_iff hgnleaf
    have hpgS := hpremS g hg
    obtain ⟨τ', hτ'τ, -, hdec'⟩ := E.extendByList (π := τ) (fs := [.or (g :: fs)])
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨hpgS, hdepS _ hpgS⟩)
      (by simp; omega)
    obtain ⟨bp, hbp⟩ := hdec' _ (List.mem_cons_self ..)
    obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hpgS (hdepS _ hpgS)
      (hpremVal g hg) (S.extends_trans hτ'τ hτρ) hbp
    rcases List.mem_cons.mp hx with rfl | hxfs
    · have hdetg := S.leaves_of_extends_mem_leaves (hgFalse ▸ List.mem_cons_self ..) hτ'τ
      rw [hxleaf] at hdetg
      simp at hdetg
    · have hdet' := S.leaves_of_extends_mem_leaves hleaf (S.extends_trans hτ'τ hτπ)
      exact (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ' (S.extends_trans hτ'τ hτρ)
        b hdet').mpr ⟨x, List.mem_cons_of_mem _ hxfs, hxleaf⟩

private theorem isValid_cut {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hEfree : 32 * s ≤ S.freeCount E.ρ)
    (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {fs gs : List (DMFormula V)} {a : DMFormula V}
    (hconclS : DMFormula.or (fs ++ gs) ∈ 𝒮)
    (h1S : DMFormula.or (a :: fs) ∈ 𝒮) (h2S : DMFormula.or (a.neg :: gs) ∈ 𝒮)
    (hval1 : S.IsValid E.ρ (E.tree (.or (a :: fs))))
    (hval2 : S.IsValid E.ρ (E.tree (.or (a.neg :: gs)))) :
    S.IsValid E.ρ (E.tree (.or (fs ++ gs))) := by
  intro π b hleaf
  have haS := hchildS _ h1S a (List.mem_cons_self ..)
  obtain ⟨τ, ba, b1, b2, hτρ, hdet, hba, hb1, hb2⟩ :=
    E.extendFromLeaf3 hEfree hdepS hconclS haS h1S h2S hleaf
  refine (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr ?_
  have cutSide {g : DMFormula V} {xs : List (DMFormula V)} {bx : Bool}
      (hgS : DMFormula.or (g :: xs) ∈ 𝒮) (hval : S.IsValid E.ρ (E.tree (.or (g :: xs))))
      (hbx : S.leaves τ (E.tree (.or (g :: xs))) = [(τ, bx)])
      (hgfalse : S.leaves τ (E.tree g) = [(τ, false)])
      (hsub : ∀ x ∈ xs, x ∈ fs ++ gs) :
      ∃ x ∈ fs ++ gs, S.leaves τ (E.tree x) = [(τ, true)] := by
    obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hgS (hdepS _ hgS) hval hτρ hbx
    rcases List.mem_cons.mp hx with rfl | hxxs
    · simp [hgfalse] at hxleaf
    · exact ⟨x, hsub x hxxs, hxleaf⟩
  cases ba with
  | false =>
    exact cutSide h1S hval1 hb1 hba (fun _ h => List.mem_append_left _ h)
  | true =>
    exact cutSide h2S hval2 hb2 (E.eval_neg_iff hba) (fun _ h => List.mem_append_right _ h)

end TreeKEval

/-! ### Soundness of `TreeKEval` for `DMFrege` and canonical Hilbert `Frege` -/

private theorem card_filter_biUnion_toFinset_le {α V : Type*} [DecidableEq α] [DecidableEq V]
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

private theorem not_refutable_of_treeKEval_dm {V R T : Type*}
    {S : TreeSystem R T} {s d : ℕ}
    {Γ L : List (DMFormula V)} {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d)
    (hEfree : 32 * s ≤ S.freeCount E.ρ) (hmemS : ∀ f ∈ L, f ∈ 𝒮)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) (hproof : DMFrege.IsProof Γ L) (href : .or [] ∈ L)
    (hhyp : ∀ γ ∈ Γ, γ ∈ 𝒮 → S.IsValid E.ρ (E.tree γ)) : False := by
  have stepCons {a : DMFormula V} {L₀ : List (DMFormula V)}
      (ih : (∀ x ∈ L₀, x ∈ 𝒮) → ∀ x ∈ L₀, S.IsValid E.ρ (E.tree x))
      (ha : (∀ x ∈ L₀, x ∈ 𝒮) → (∀ x ∈ L₀, S.IsValid E.ρ (E.tree x)) → a ∈ 𝒮 →
        S.IsValid E.ρ (E.tree a))
      (hsub : ∀ x ∈ a :: L₀, x ∈ 𝒮) : ∀ x ∈ a :: L₀, S.IsValid E.ρ (E.tree x) :=
    let hsub₀ : ∀ x ∈ L₀, x ∈ 𝒮 := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    List.forall_mem_cons.mpr ⟨ha hsub₀ (ih hsub₀) (hsub a (List.mem_cons_self ..)), ih hsub₀⟩
  have hvalid : ∀ L', DMFrege.IsProof Γ L' → (∀ f ∈ L', f ∈ 𝒮) →
      ∀ f ∈ L', S.IsValid E.ρ (E.tree f) := by
    intro L' hp
    induction hp with
    | nil =>
      intro _ _ hm
      cases hm
    | hyp _ hγ ih => exact stepCons ih fun _ _ haS => hhyp _ hγ haS
    | excludedMiddle g _ ih =>
      refine stepCons ih fun _ _ horS π b hleaf => ?_
      obtain ⟨τ, bg, -, hτρ, -, hdet, hbg⟩ :=
        E.extendFromLeaf1 hEfree hdepS horS (hchildS _ horS g (List.mem_cons_self ..)) hleaf
      refine (E.evalOrIff _ horS (hdepS _ horS) _ rfl τ hτρ b hdet).mpr ?_
      cases bg with
      | true => exact ⟨g, List.mem_cons_self .., hbg⟩
      | false => exact ⟨g.neg, List.mem_cons_of_mem _ (List.mem_cons_self ..), E.eval_neg_iff hbg⟩
    | weaken _ hmem hsublist ih =>
      refine stepCons ih fun hsub₀ ih₀ hgsS π b hleaf => ?_
      have hfsS := hsub₀ _ hmem
      obtain ⟨τ, bf, -, hτρ, -, hdet, hbf⟩ := E.extendFromLeaf1 hEfree hdepS hgsS hfsS hleaf
      obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hfsS (hdepS _ hfsS) (ih₀ _ hmem)
        hτρ hbf
      exact (E.evalOrIff _ hgsS (hdepS _ hgsS) _ rfl τ hτρ b hdet).mpr ⟨x, hsublist x hx, hxleaf⟩
    | @orMerge _ fs₁ fs₂ fs₃ _ hmem ih =>
      refine stepCons ih fun hsub₀ ih₀ hconclS π b hleaf => ?_
      have hpremS := hsub₀ _ hmem
      have hfs₂S := hchildS _ hpremS (.or fs₂) (by simp)
      obtain ⟨τ, bp, -, hτρ, -, hdet, hbp⟩ := E.extendFromLeaf1 hEfree hdepS hconclS hpremS hleaf
      obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hpremS (hdepS _ hpremS)
        (ih₀ _ hmem) hτρ hbp
      refine (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr ?_
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (h1 | rfl) | h3
      · exact ⟨x, by simp [h1], hxleaf⟩
      · obtain ⟨y, hy, hyleaf⟩ :=
          (E.evalOrIff _ hfs₂S (hdepS _ hfs₂S) fs₂ rfl τ hτρ true hxleaf).mp rfl
        exact ⟨y, by simp [hy], hyleaf⟩
      · exact ⟨x, by simp [h3], hxleaf⟩
    | @orUnmerge _ fs₁ fs₂ fs₃ _ hmem ih =>
      refine stepCons ih fun hsub₀ ih₀ hconclS π b hleaf => ?_
      have hpremS := hsub₀ _ hmem
      have hfs₂S := hchildS _ hconclS (.or fs₂) (by simp)
      obtain ⟨τ, bp, b2, hτρ, hdet, hbp, hb2⟩ :=
        E.extendFromLeaf2 hEfree hdepS hconclS hpremS hfs₂S hleaf
      obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hpremS (hdepS _ hpremS)
        (ih₀ _ hmem) hτρ hbp
      refine (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr ?_
      simp only [List.mem_append] at hx
      rcases hx with (h1 | h2) | h3
      · exact ⟨x, by simp [h1], hxleaf⟩
      · have hb2True := (E.evalOrIff _ hfs₂S (hdepS _ hfs₂S) fs₂ rfl τ hτρ b2 hb2).mpr
          ⟨x, h2, hxleaf⟩
        subst hb2True
        exact ⟨.or fs₂, by simp, hb2⟩
      · exact ⟨x, by simp [h3], hxleaf⟩
    | @andIntro _ fs gs _ hprem ih =>
      exact stepCons ih fun hsub₀ ih₀ hconclS =>
        E.isValid_andIntro hEfree hnegS hchildS hdepS hconclS
          (fun g hg => hsub₀ _ (hprem g hg)) (fun g hg => ih₀ _ (hprem g hg))
    | @cut _ fs gs a _ h1 h2 ih =>
      exact stepCons ih fun hsub₀ ih₀ hconclS =>
        E.isValid_cut hEfree hchildS hdepS hconclS (hsub₀ _ h1) (hsub₀ _ h2) (ih₀ _ h1) (ih₀ _ h2)
  have hbot : S.IsValid E.ρ (E.tree (.or [])) := hvalid L hproof hmemS (.or []) href
  rw [E.treeOrNil] at hbot
  exact S.not_isValid_leaf_false E.ρ hbot

/-- **Parametric `DMFrege` size lower bound from a `TreeKEval` builder:** if every negation- and
child-closed finite set `𝒮` of depth-`≤ d` De Morgan formulas containing `< 2 ^ s` non-empty
disjunctions admits a `TreeKEval S s 𝒮 d` leaving `≥ 32 * s` free coordinates on which every
hypothesis `γ ∈ Γ ∩ 𝒮` is `S.IsValid`, then every depth-`≤ d` `DMFrege` refutation `L` of `Γ` has
`2 ^ s ≤ DMFrege.proofSize L`. -/
theorem two_pow_le_dmProofSize_of_treeKEval {V R T : Type*}
    {S : TreeSystem R T} {s d : ℕ} {Γ L : List (DMFormula V)}
    (hproof : DMFrege.IsProof Γ L) (href : .or [] ∈ L) (hdepth : ∀ f ∈ L, f.depth ≤ d)
    (hbuild : ∀ 𝒮 : Finset (DMFormula V),
      (∀ f ∈ 𝒮, f.neg ∈ 𝒮) →
      (∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮) →
      (∀ f ∈ 𝒮, f.depth ≤ d) →
      (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s →
      ∃ E : TreeKEval S s 𝒮 d,
        32 * s ≤ S.freeCount E.ρ ∧
        ∀ γ ∈ Γ, γ ∈ 𝒮 → S.IsValid E.ρ (E.tree γ)) :
    2 ^ s ≤ DMFrege.proofSize L := by
  classical
  by_contra hlt
  push Not at hlt
  set 𝒮 := L.toFinset.biUnion DMFormula.closure
  have hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮 := fun f hf =>
    let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
    Finset.mem_biUnion.mpr ⟨a, ha, DMFormula.neg_mem_closure_of_mem hfa⟩
  have hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮 := fun fs hfs x hx =>
    let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hfs
    Finset.mem_biUnion.mpr ⟨a, ha, DMFormula.child_mem_closure hfa hx⟩
  have hdepS : ∀ f ∈ 𝒮, f.depth ≤ d := fun f hf =>
    let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
    (DMFormula.depth_le_of_mem_closure hfa).trans (hdepth a (List.mem_toFinset.mp ha))
  have hcardS : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s :=
    (card_filter_biUnion_toFinset_le DMFormula.closure DMFormula.subSize
      DMFormula.card_filter_isNonemptyOr_closure_le L).trans_lt hlt
  obtain ⟨E, hEfree, hhyp⟩ := hbuild 𝒮 hnegS hchildS hdepS hcardS
  exact not_refutable_of_treeKEval_dm E hEfree
    (fun f hf => Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf, DMFormula.self_mem_closure f⟩)
    hnegS hchildS hdepS hproof href hhyp

private def env3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

private def subList {α : Type*} : Proposition α → List (Proposition α)
  | .atom x => [.atom x]
  | .falsum => [.falsum]
  | .and x y => .and x y :: (subList x ++ subList y)
  | .or x y => .or x y :: (subList x ++ subList y)
  | .imp x y => .imp x y :: (subList x ++ subList y)

private theorem dmClosure_subst_subset_of_mem_subList {α V : Type*} [DecidableEq V]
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

private theorem eval_toDM_subst_tree {α V R T : Type*} [DecidableEq V]
    {S : TreeSystem R T} {s d : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 d) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    {σ : α → Formula V} {τ : R} (hτρ : S.extendsRel τ E.ρ) {val : α → Bool}
    (hval : ∀ i, (∃ v, S.leaves τ (E.tree (Formula.toDM (σ i))) = [(τ, v)]) →
      S.leaves τ (E.tree (Formula.toDM (σ i))) = [(τ, val i)])
    {P : Proposition α} (hsub : Formula.dmClosure (P.subst σ) ⊆ 𝒮)
    (hdec : ∀ U ∈ subList P, ∃ v, S.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) :
    S.leaves τ (E.tree (Formula.toDM (P.subst σ))) = [(τ, P.eval val)] := by
  have binStep {x y : Proposition α} {Z : Formula V} {op : Bool → Bool → Bool}
      (hsubZ : DMFormula.insertPair (Formula.toDM Z)
        (Formula.dmClosure (x.subst σ) ∪ Formula.dmClosure (y.subst σ)) ⊆ 𝒮)
      (ihx : Formula.dmClosure (x.subst σ) ⊆ 𝒮 →
        (∀ U ∈ subList x, ∃ v, S.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) →
        S.leaves τ (E.tree (Formula.toDM (x.subst σ))) = [(τ, x.eval val)])
      (ihy : Formula.dmClosure (y.subst σ) ⊆ 𝒮 →
        (∀ U ∈ subList y, ∃ v, S.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) →
        S.leaves τ (E.tree (Formula.toDM (y.subst σ))) = [(τ, y.eval val)])
      (hvZ : ∃ v, S.leaves τ (E.tree (Formula.toDM Z)) = [(τ, v)])
      (hdecXY : ∀ U ∈ subList x ++ subList y,
        ∃ v, S.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)])
      (hop : ∀ {vZ},
        Formula.toDM (x.subst σ) ∈ 𝒮 → Formula.toDM (y.subst σ) ∈ 𝒮 → Formula.toDM Z ∈ 𝒮 →
        S.leaves τ (E.tree (Formula.toDM (x.subst σ))) = [(τ, x.eval val)] →
        S.leaves τ (E.tree (Formula.toDM (y.subst σ))) = [(τ, y.eval val)] →
        S.leaves τ (E.tree (Formula.toDM Z)) = [(τ, vZ)] → vZ = op (x.eval val) (y.eval val)) :
      S.leaves τ (E.tree (Formula.toDM Z)) = [(τ, op (x.eval val) (y.eval val))] := by
    obtain ⟨vZ, hvZ⟩ := hvZ
    have hsubX := Formula.subset_insertPair_union.1.trans hsubZ
    have hsubY := Formula.subset_insertPair_union.2.trans hsubZ
    rw [← hop (hsubX (Formula.toDM_mem_dmClosure _)) (hsubY (Formula.toDM_mem_dmClosure _))
      (hsubZ (Finset.mem_insert_self _ _))
      (ihx hsubX fun U hU => hdecXY U (List.mem_append_left _ hU))
      (ihy hsubY fun U hU => hdecXY U (List.mem_append_right _ hU)) hvZ]
    exact hvZ
  induction P with
  | atom i => exact hval i (hdec (.atom i) (List.mem_cons_self ..))
  | falsum => simp [Proposition.subst, Formula.toDM, E.treeOrNil, S.leaves_leaf]
  | and x y ihx ihy =>
    rw [Proposition.eval_and_bool]
    exact binStep hsub ihx ihy (hdec (.and x y) (List.mem_cons_self ..))
      (fun U hU => hdec U (List.mem_cons_of_mem _ hU)) fun hX hY hZ hx hy hvZ =>
      E.eval_mkAnd_two (Formula.isNormal_toDM _) (Formula.isNormal_toDM _) hneg hX hY hZ
        (hdepS _ hX) (hdepS _ hY) (hdepS _ hZ) hτρ hx hy hvZ
  | or x y ihx ihy =>
    rw [Proposition.eval_or_bool]
    exact binStep hsub ihx ihy (hdec (.or x y) (List.mem_cons_self ..))
      (fun U hU => hdec U (List.mem_cons_of_mem _ hU)) fun hX hY hZ hx hy hvZ =>
      E.eval_mkOr_two (Formula.isNormal_toDM _) (Formula.isNormal_toDM _) hX hY hZ
        (hdepS _ hX) (hdepS _ hY) (hdepS _ hZ) hτρ hx hy hvZ
  | imp x y ihx ihy =>
    rw [Proposition.eval_imp_bool]
    exact binStep (op := fun a b => !a || b) hsub ihx ihy (hdec (.imp x y) (List.mem_cons_self ..))
      (fun U hU => hdec U (List.mem_cons_of_mem _ hU)) fun hX hY hZ hx hy hvZ =>
      E.eval_mkImp (Formula.isNormal_toDM _) (Formula.isNormal_toDM _) hneg hX hY hZ
        (hdepS _ hX) (hdepS _ hY) (hdepS _ hZ) hτρ hx hy hvZ

private theorem isValid_toDM_of_schema_tree {V R T : Type*} [DecidableEq V]
    {S : TreeSystem R T} {s d : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    (P : Proposition (Fin 3)) (hlen : (subList P).length ≤ 14)
    (htaut : ∀ a b c : Bool, P.eval (env3 a b c) = true) (A B C : Formula V)
    (hsub : Formula.dmClosure (P.subst (env3 A B C)) ⊆ 𝒮) :
    S.IsValid E.ρ (E.tree (Formula.toDM (P.subst (env3 A B C)))) := by
  classical
  intro π b hleaf
  have hS := hsub (Formula.toDM_mem_dmClosure _)
  have hlist : ∀ x ∈ (subList P).map fun U => Formula.toDM (U.subst (env3 A B C)),
      x ∈ 𝒮 ∧ x.depth ≤ d := by
    intro x hx
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hx
    have hUS := hsub (dmClosure_subst_subset_of_mem_subList hU (Formula.toDM_mem_dmClosure _))
    exact ⟨hUS, hdepS _ hUS⟩
  obtain ⟨τ, -, hτρ, -, htop, hdec⟩ := E.extendFromLeaf hfree hS (hdepS _ hS) hleaf
    _ ((List.length_map _).trans_le hlen) hlist
  let val (i : Fin 3) : Bool :=
    if h : ∃ v, S.leaves τ (E.tree (Formula.toDM (env3 A B C i))) = [(τ, v)] then h.choose
    else false
  have hev := eval_toDM_subst_tree E hneg hdepS hτρ (val := val)
    (fun i h => by
      dsimp only [val]
      rw [dite_eq_left h]
      exact h.choose_spec)
    hsub (fun U hU => hdec _ (List.mem_map.mpr ⟨U, hU, rfl⟩))
  have hvalEq : val = env3 (val 0) (val 1) (val 2) := funext fun | 0 | 1 | 2 => rfl
  rw [hvalEq, htaut, htop] at hev
  exact (Prod.mk.inj (List.cons.inj hev).1).2

private theorem isAxiom_exists_schema {V : Type*} {φ : Formula V} (hax : IsAxiom φ) :
    ∃ (P : Proposition (Fin 3)) (A B C : Formula V),
      φ = P.subst (env3 A B C) ∧ (subList P).length ≤ 14 ∧
        (∀ a b c : Bool, P.eval (env3 a b c) = true) ∧
        (∀ i : Fin 3, ∃ j : Fin 3, .atom j ∈ subList P ∧ env3 A B C i = env3 A B C j) := by
  cases hax with
  | k A B =>
    exact ⟨.imp (.atom 0) (.imp (.atom 1) (.atom 0)), A, B, A, rfl, by decide, by decide,
      fun | 0 => ⟨0, by decide, rfl⟩ | 1 => ⟨1, by decide, rfl⟩ | 2 => ⟨0, by decide, rfl⟩⟩
  | s A B C =>
    exact ⟨.imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 0) (.atom 1)) (.imp (.atom 0) (.atom 2))),
      A, B, C, rfl, by decide, by decide,
      fun | 0 => ⟨0, by decide, rfl⟩ | 1 => ⟨1, by decide, rfl⟩ | 2 => ⟨2, by decide, rfl⟩⟩
  | dne A =>
    exact ⟨.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0),
      A, A, A, rfl, by decide, by decide,
      fun | 0 => ⟨0, by decide, rfl⟩ | 1 => ⟨0, by decide, rfl⟩ | 2 => ⟨0, by decide, rfl⟩⟩
  | andElimL A B =>
    exact ⟨.imp (.and (.atom 0) (.atom 1)) (.atom 0), A, B, A, rfl, by decide, by decide,
      fun | 0 => ⟨0, by decide, rfl⟩ | 1 => ⟨1, by decide, rfl⟩ | 2 => ⟨0, by decide, rfl⟩⟩
  | andElimR A B =>
    exact ⟨.imp (.and (.atom 0) (.atom 1)) (.atom 1), A, B, A, rfl, by decide, by decide,
      fun | 0 => ⟨0, by decide, rfl⟩ | 1 => ⟨1, by decide, rfl⟩ | 2 => ⟨0, by decide, rfl⟩⟩
  | andIntro A B =>
    exact ⟨.imp (.atom 0) (.imp (.atom 1) (.and (.atom 0) (.atom 1))),
      A, B, A, rfl, by decide, by decide,
      fun | 0 => ⟨0, by decide, rfl⟩ | 1 => ⟨1, by decide, rfl⟩ | 2 => ⟨0, by decide, rfl⟩⟩
  | orIntroL A B =>
    exact ⟨.imp (.atom 0) (.or (.atom 0) (.atom 1)), A, B, A, rfl, by decide, by decide,
      fun | 0 => ⟨0, by decide, rfl⟩ | 1 => ⟨1, by decide, rfl⟩ | 2 => ⟨0, by decide, rfl⟩⟩
  | orIntroR A B =>
    exact ⟨.imp (.atom 1) (.or (.atom 0) (.atom 1)), A, B, A, rfl, by decide, by decide,
      fun | 0 => ⟨0, by decide, rfl⟩ | 1 => ⟨1, by decide, rfl⟩ | 2 => ⟨0, by decide, rfl⟩⟩
  | orElim A B C =>
    exact ⟨.imp (.imp (.atom 0) (.atom 2))
      (.imp (.imp (.atom 1) (.atom 2)) (.imp (.or (.atom 0) (.atom 1)) (.atom 2))),
      A, B, C, rfl, by decide, by decide,
      fun | 0 => ⟨0, by decide, rfl⟩ | 1 => ⟨1, by decide, rfl⟩ | 2 => ⟨2, by decide, rfl⟩⟩

private theorem isValid_toDM_of_isAxiom_tree {V R T : Type*} [DecidableEq V]
    {S : TreeSystem R T} {s d : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    {φ : Formula V} (hax : IsAxiom φ) (hsub : Formula.dmClosure φ ⊆ 𝒮) :
    S.IsValid E.ρ (E.tree (Formula.toDM φ)) := by
  obtain ⟨P, A, B, C, rfl, hlen, htaut, -⟩ := isAxiom_exists_schema hax
  exact isValid_toDM_of_schema_tree E hfree hneg hdepS P hlen htaut A B C hsub

private theorem isValid_toDM_mp_tree {V R T : Type*}
    {S : TreeSystem R T} {s d : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 d) (hEfree : 32 * s ≤ S.freeCount E.ρ)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {A B : Formula V}
    (hAS : Formula.toDM A ∈ 𝒮) (hBS : Formula.toDM B ∈ 𝒮) (hABS : Formula.toDM (.imp A B) ∈ 𝒮)
    (hvalA : S.IsValid E.ρ (E.tree (Formula.toDM A)))
    (hvalAB : S.IsValid E.ρ (E.tree (Formula.toDM (.imp A B)))) :
    S.IsValid E.ρ (E.tree (Formula.toDM B)) := by
  intro π b hleaf
  obtain ⟨τ, bA, bAB, hτρ, hdet, hbA, hbAB⟩ :=
    E.extendFromLeaf2 hEfree hdepS hBS hAS hABS hleaf
  have hbATrue := E.eval_eq_true_of_isValid hvalA hτρ hbA
  have hbABTrue := E.eval_eq_true_of_isValid hvalAB hτρ hbAB
  subst hbATrue
  subst hbABTrue
  simpa using (E.eval_mkImp (Formula.isNormal_toDM A) (Formula.isNormal_toDM B) hnegS
    hAS hBS hABS (hdepS _ hAS) (hdepS _ hBS) (hdepS _ hABS) hτρ hbA hdet hbAB).symm

private theorem not_refutable_of_treeKEval_frege {V R T : Type*} [DecidableEq V]
    {S : TreeSystem R T} {s d : ℕ}
    {Γ L : List (Formula V)} {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d)
    (hEfree : 32 * s ≤ S.freeCount E.ρ)
    (hsubS : ∀ φ ∈ L, Formula.dmClosure φ ⊆ 𝒮)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    (hproof : IsProof Γ L) (href : (⊥ : Formula V) ∈ L)
    (hhyp : ∀ γ ∈ Γ, Formula.toDM γ ∈ 𝒮 → S.IsValid E.ρ (E.tree (Formula.toDM γ))) : False := by
  have hvalid : ∀ L', IsProof Γ L' → (∀ φ ∈ L', Formula.dmClosure φ ⊆ 𝒮) →
      ∀ φ ∈ L', S.IsValid E.ρ (E.tree (Formula.toDM φ)) := by
    intro L' hp
    induction hp with
    | nil =>
      intro _ _ hm
      cases hm
    | hyp _ hγ ih =>
      intro hsub
      exact List.forall_mem_cons.mpr
        ⟨hhyp _ hγ (hsub _ (List.mem_cons_self ..) (Formula.toDM_mem_dmClosure _)),
         ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)⟩
    | ax _ hax ih =>
      intro hsub
      exact List.forall_mem_cons.mpr
        ⟨isValid_toDM_of_isAxiom_tree E hEfree hnegS hdepS hax (hsub _ (List.mem_cons_self ..)),
         ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)⟩
    | @mp L₀ A B _ hA hAB ih =>
      intro hsub
      have hsub₀ : ∀ x ∈ L₀, Formula.dmClosure x ⊆ 𝒮 :=
        fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      exact List.forall_mem_cons.mpr
        ⟨isValid_toDM_mp_tree E hEfree hnegS hdepS
          (hsub₀ A hA (Formula.toDM_mem_dmClosure A))
          (hsub B (List.mem_cons_self ..) (Formula.toDM_mem_dmClosure B))
          (hsub₀ (.imp A B) hAB (Formula.toDM_mem_dmClosure _))
          (ih hsub₀ A hA) (ih hsub₀ (.imp A B) hAB),
         ih hsub₀⟩
  have hbot : S.IsValid E.ρ (E.tree (Formula.toDM (⊥ : Formula V))) :=
    hvalid L hproof hsubS ⊥ href
  change S.IsValid E.ρ (E.tree (.or [])) at hbot
  rw [E.treeOrNil] at hbot
  exact S.not_isValid_leaf_false E.ρ hbot

/-- **Parametric Hilbert `Frege` symbol-size lower bound from a `TreeKEval` builder:** if every
negation- and child-closed finite set `𝒮` of depth-`≤ d` De Morgan formulas containing `< 2 ^ s`
non-empty disjunctions admits a `TreeKEval S s 𝒮 d` leaving `≥ 32 * s` free coordinates on which
every translated hypothesis `Formula.toDM γ ∈ 𝒮` is `S.IsValid`, then every alternation-depth-`≤ d`
Hilbert `Frege` refutation `L` of `Γ` has `2 ^ s ≤ Frege.proofSize L`. -/
theorem two_pow_le_fregeProofSize_of_treeKEval {V R T : Type*}
    {S : TreeSystem R T} {s d : ℕ} {Γ L : List (Formula V)}
    (hproof : IsProof Γ L) (href : (⊥ : Formula V) ∈ L)
    (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d)
    (hbuild : ∀ 𝒮 : Finset (DMFormula V),
      (∀ f ∈ 𝒮, f.neg ∈ 𝒮) →
      (∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮) →
      (∀ f ∈ 𝒮, f.depth ≤ d) →
      (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s →
      ∃ E : TreeKEval S s 𝒮 d,
        32 * s ≤ S.freeCount E.ρ ∧
        ∀ γ ∈ Γ, Formula.toDM γ ∈ 𝒮 → S.IsValid E.ρ (E.tree (Formula.toDM γ))) :
    2 ^ s ≤ proofSize L := by
  classical
  by_contra hlt
  push Not at hlt
  set 𝒮 := L.toFinset.biUnion Formula.dmClosure
  have hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮 := fun f hf =>
    let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
    Finset.mem_biUnion.mpr ⟨a, ha, Formula.neg_mem_dmClosure_of_mem hfa⟩
  have hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮 := fun fs hfs x hx =>
    let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hfs
    Finset.mem_biUnion.mpr ⟨a, ha, Formula.child_mem_dmClosure hfa hx⟩
  have hdepS : ∀ f ∈ 𝒮, f.depth ≤ d := fun f hf =>
    let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
    (Formula.depth_le_altDepth_of_mem_dmClosure hfa).trans (hdepth a (List.mem_toFinset.mp ha))
  have hcardS : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s :=
    (card_filter_biUnion_toFinset_le Formula.dmClosure Proposition.size
      Formula.card_filter_isNonemptyOr_dmClosure_le L).trans_lt hlt
  obtain ⟨E, hEfree, hhyp⟩ := hbuild 𝒮 hnegS hchildS hdepS hcardS
  exact not_refutable_of_treeKEval_frege E hEfree
    (fun φ hφ _ hx => Finset.mem_biUnion.mpr ⟨φ, List.mem_toFinset.mpr hφ, hx⟩)
    hnegS hdepS hproof href hhyp

/-! ### Depth-preserving, quadratic-size `Frege → DMFrege` simulation -/

private theorem altDepth_left_le_or {V : Type*} (a b : Formula V) :
    Formula.altDepth a ≤ Formula.altDepth (.or a b) :=
  DMFormula.depth_le_mkOr (Formula.isNormal_toDM a) List.mem_cons_self

private theorem altDepth_right_le_or {V : Type*} (a b : Formula V) :
    Formula.altDepth b ≤ Formula.altDepth (.or a b) :=
  DMFormula.depth_le_mkOr (Formula.isNormal_toDM b) (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem altDepth_left_le_imp {V : Type*} (a b : Formula V) :
    Formula.altDepth a ≤ Formula.altDepth (.imp a b) := by
  simpa only [Formula.altDepth, Formula.toDM, DMFormula.mkImp, DMFormula.depth_neg] using
    DMFormula.depth_le_mkOr (Formula.isNormal_toDM a).neg
      (fs := [(Formula.toDM a).neg, Formula.toDM b]) List.mem_cons_self

private theorem altDepth_right_le_imp {V : Type*} (a b : Formula V) :
    Formula.altDepth b ≤ Formula.altDepth (.imp a b) :=
  DMFormula.depth_le_mkOr (Formula.isNormal_toDM b) (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem altDepth_left_le_and {V : Type*} (a b : Formula V) :
    Formula.altDepth a ≤ Formula.altDepth (.and a b) := by
  simpa only [Formula.altDepth, Formula.toDM, DMFormula.mkAnd, List.map_cons, List.map_nil,
    DMFormula.depth_neg] using
    DMFormula.depth_le_mkOr (Formula.isNormal_toDM a).neg
      (fs := [(Formula.toDM a).neg, (Formula.toDM b).neg]) List.mem_cons_self

private theorem altDepth_right_le_and {V : Type*} (a b : Formula V) :
    Formula.altDepth b ≤ Formula.altDepth (.and a b) := by
  simpa only [Formula.altDepth, Formula.toDM, DMFormula.mkAnd, List.map_cons, List.map_nil,
    DMFormula.depth_neg] using
    DMFormula.depth_le_mkOr (Formula.isNormal_toDM b).neg
      (fs := [(Formula.toDM a).neg, (Formula.toDM b).neg])
      (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem length_subList {α : Type*} : ∀ P : Proposition α, (subList P).length = P.size
  | .atom _ | .falsum => rfl
  | .and x y | .or x y | .imp x y => by
    simp only [subList, List.length_cons, List.length_append, Proposition.size,
      length_subList x, length_subList y]

private theorem size_and_altDepth_le_of_mem_subList {α V : Type*} {σ : α → Formula V}
    {P U : Proposition α} (hU : U ∈ subList P) :
    (U.subst σ).size ≤ (P.subst σ).size ∧
      Formula.altDepth (U.subst σ) ≤ Formula.altDepth (P.subst σ) := by
  have bin {x y : Proposition α} {Z : Formula V}
      (hx_s : (x.subst σ).size ≤ Z.size) (hy_s : (y.subst σ).size ≤ Z.size)
      (hx_d : Formula.altDepth (x.subst σ) ≤ Formula.altDepth Z)
      (hy_d : Formula.altDepth (y.subst σ) ≤ Formula.altDepth Z)
      (ihx : U ∈ subList x → (U.subst σ).size ≤ (x.subst σ).size ∧
        Formula.altDepth (U.subst σ) ≤ Formula.altDepth (x.subst σ))
      (ihy : U ∈ subList y → (U.subst σ).size ≤ (y.subst σ).size ∧
        Formula.altDepth (U.subst σ) ≤ Formula.altDepth (y.subst σ))
      (h : U ∈ subList x ++ subList y) :
      (U.subst σ).size ≤ Z.size ∧ Formula.altDepth (U.subst σ) ≤ Formula.altDepth Z :=
    (List.mem_append.mp h).elim
      (fun hm => ⟨(ihx hm).1.trans hx_s, (ihx hm).2.trans hx_d⟩)
      (fun hm => ⟨(ihy hm).1.trans hy_s, (ihy hm).2.trans hy_d⟩)
  induction P with
  | atom _ | falsum =>
    simp only [subList, List.mem_singleton] at hU
    subst hU
    exact ⟨le_rfl, le_rfl⟩
  | and x y ihx ihy =>
    rcases List.mem_cons.mp hU with rfl | hxy
    · exact ⟨le_rfl, le_rfl⟩
    · exact bin (by rw [subst_and, Proposition.size]; omega)
        (by rw [subst_and, Proposition.size]; omega)
        (altDepth_left_le_and _ _) (altDepth_right_le_and _ _) ihx ihy hxy
  | or x y ihx ihy =>
    rcases List.mem_cons.mp hU with rfl | hxy
    · exact ⟨le_rfl, le_rfl⟩
    · exact bin (by rw [subst_or, Proposition.size]; omega)
        (by rw [subst_or, Proposition.size]; omega)
        (altDepth_left_le_or _ _) (altDepth_right_le_or _ _) ihx ihy hxy
  | imp x y ihx ihy =>
    rcases List.mem_cons.mp hU with rfl | hxy
    · exact ⟨le_rfl, le_rfl⟩
    · exact bin (by rw [subst_imp, Proposition.size]; omega)
        (by rw [subst_imp, Proposition.size]; omega)
        (altDepth_left_le_imp _ _) (altDepth_right_le_imp _ _) ihx ihy hxy

private theorem eq_of_disjuncts_eq_singleton {V : Type*} {f z : DMFormula V}
    (hf : f.IsNormal) (h : f.disjuncts = [z]) : z = f := by
  cases f with
  | lit _ _ | and _ =>
    simp only [DMFormula.disjuncts, List.cons.injEq, and_true] at h
    exact h.symm
  | or fs =>
    cases hf with
    | or hlen _ _ => exact absurd (congrArg List.length h) hlen

private theorem mem_two_of_flattenOr_eq_singleton {V : Type*} {x y z : DMFormula V}
    (hx : x.IsNormal) (hy : y.IsNormal) (h : DMFormula.flattenOr [x, y] = [z]) :
    z = x ∨ z = y := by
  simp only [DMFormula.flattenOr, List.append_nil] at h
  rcases List.append_eq_singleton_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inr (eq_of_disjuncts_eq_singleton hy h2)
  · exact Or.inl (eq_of_disjuncts_eq_singleton hx h1)

private theorem depth_le_of_mem_disjuncts {V : Type*} {f u : DMFormula V}
    (hu : u ∈ f.disjuncts) : u.depth ≤ f.depth := by
  cases f with
  | lit _ _ | and _ =>
    simp only [DMFormula.disjuncts, List.mem_singleton] at hu
    exact hu ▸ le_rfl
  | or _ => exact (DMFormula.depth_lt_of_mem_or hu).le

/-- Depth-`≤ d`, line-width-`≤ W`, line-count-`≤ n` `DMFrege` derivability of `f` from `Γ`. -/
private def DMDerives {V : Type*} (Γ : List (DMFormula V)) (d W n : ℕ) (f : DMFormula V) : Prop :=
  ∃ L, DMFrege.IsProof Γ L ∧ f ∈ L ∧ (∀ g ∈ L, g.depth ≤ d ∧ g.subSize ≤ W) ∧ L.length ≤ n

private theorem dmProofSize_le_mul {V : Type*} {L : List (DMFormula V)} {W : ℕ}
    (hW : ∀ f ∈ L, f.subSize ≤ W) : DMFrege.proofSize L ≤ L.length * W := by
  induction L with
  | nil => simp [DMFrege.proofSize]
  | cons f fs ih =>
    have hf := hW f List.mem_cons_self
    have hfs := ih fun g hg => hW g (List.mem_cons_of_mem _ hg)
    simp only [DMFrege.proofSize_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem DMDerives.mono {V : Type*} {Γ : List (DMFormula V)} {d W n n' : ℕ}
    {f : DMFormula V} (h : DMDerives Γ d W n f) (hn : n ≤ n') : DMDerives Γ d W n' f :=
  let ⟨L, hL, hm, hd, hl⟩ := h
  ⟨L, hL, hm, hd, hl.trans hn⟩

private theorem DMDerives.weaken {V : Type*} {Γ : List (DMFormula V)} {fs gs : List (DMFormula V)}
    {d W n : ℕ} (h : DMDerives Γ (d + 1) W n (.or fs)) (hsub : ∀ x ∈ fs, x ∈ gs)
    (hgs : ∀ g ∈ gs, g.depth ≤ d) (hsz : 1 + (gs.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W (n + 1) (.or gs) := by
  obtain ⟨L, hL, hm, hd, hl⟩ := h
  exact ⟨.or gs :: L, hL.weaken hm hsub, List.mem_cons_self,
    List.forall_mem_cons.mpr ⟨⟨DMFormula.depth_or_le hgs, by simpa using hsz⟩, hd⟩,
    by simpa using Nat.succ_le_succ hl⟩

private theorem DMDerives.exMid {V : Type*} {Γ : List (DMFormula V)} {x : DMFormula V}
    {fs : List (DMFormula V)} {d W : ℕ} (hx : x ∈ fs) (hxn : x.neg ∈ fs)
    (hfs : ∀ f ∈ fs, f.depth ≤ d) (hxW : 1 + 2 * x.subSize ≤ W)
    (hfsW : 1 + (fs.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W 2 (.or fs) := by
  have hxd : x.depth ≤ d := hfs x hx
  have hbase : DMDerives Γ (d + 1) W 1 (.or [x, x.neg]) := by
    refine ⟨[.or [x, x.neg]], DMFrege.IsProof.nil.excludedMiddle x, List.mem_cons_self,
      List.forall_mem_cons.mpr ⟨⟨DMFormula.depth_or_le fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simpa using hxd,
        by simp; omega⟩, fun _ h => by cases h⟩, le_rfl⟩
  exact hbase.weaken (fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> assumption) hfs hfsW

private theorem DMDerives.mergeHead {V : Type*} {Γ : List (DMFormula V)}
    {pre post : List (DMFormula V)} {x : DMFormula V} {d W n : ℕ}
    (h : DMDerives Γ (d + 1) W n (.or (pre ++ [x] ++ post)))
    (hpre : ∀ u ∈ pre, u.depth ≤ d) (hx : x.depth ≤ d) (hpost : ∀ u ∈ post, u.depth ≤ d)
    (hW : 1 + (pre.map DMFormula.subSize).sum + x.subSize + (post.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W (n + 1) (.or (pre ++ x.disjuncts ++ post)) := by
  cases x with
  | lit _ _ | and _ => exact h.mono (Nat.le_succ n)
  | or xs =>
    obtain ⟨L, hL, hm, hd, hl⟩ := h
    refine ⟨.or (pre ++ xs ++ post) :: L, hL.orMerge hm, List.mem_cons_self,
      List.forall_mem_cons.mpr ⟨⟨DMFormula.depth_or_le fun u hu => ?_, ?_⟩, hd⟩,
      by simpa using Nat.succ_le_succ hl⟩
    · simp only [List.mem_append] at hu
      rcases hu with (h1 | h2) | h3
      · exact hpre u h1
      · exact (DMFormula.depth_lt_of_mem_or h2).le.trans hx
      · exact hpost u h3
    · simp only [DMFormula.subSize_or, List.map_append, List.sum_append] at hW ⊢
      omega

private theorem DMDerives.intro_mkOr {V : Type*} {Γ : List (DMFormula V)} {x y : DMFormula V}
    {fs : List (DMFormula V)} {d W n : ℕ} (h : DMDerives Γ (d + 1) W n (.or (x :: y :: fs)))
    (hxd : x.depth ≤ d) (hyd : y.depth ≤ d)
    (hmd : (DMFormula.mkOr [x, y]).depth ≤ d) (hfs : ∀ f ∈ fs, f.depth ≤ d)
    (hW : 2 + x.subSize + y.subSize + (fs.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W (n + 3) (.or (DMFormula.mkOr [x, y] :: fs)) := by
  have hxsum := Formula.sum_subSize_disjuncts_le x
  have h1 := h.mergeHead (pre := []) (x := x) (post := y :: fs)
    (fun _ h => by cases h) hxd (List.forall_mem_cons.mpr ⟨hyd, hfs⟩) (by simp; omega)
  have hxdisj : ∀ u ∈ x.disjuncts, u.depth ≤ d :=
    fun u hu => (depth_le_of_mem_disjuncts hu).trans hxd
  have h2 := (by simpa [List.append_assoc] using h1 :
      DMDerives Γ (d + 1) W _ (.or (x.disjuncts ++ [y] ++ fs))).mergeHead hxdisj hyd hfs (by omega)
  have hfl_eq : x.disjuncts ++ y.disjuncts = DMFormula.flattenOr [x, y] := by
    simp [DMFormula.flattenOr]
  rw [hfl_eq] at h2
  have hmsz := Formula.subSize_mkOr_two_le x y
  unfold DMFormula.mkOr at hmd hmsz ⊢
  cases hfl : DMFormula.flattenOr [x, y] with
  | nil =>
    rw [hfl, List.nil_append] at h2
    rw [hfl] at hmd
    exact h2.weaken (fun u hu => List.mem_cons_of_mem _ hu)
      (List.forall_mem_cons.mpr ⟨hmd, hfs⟩) (by simp; omega)
  | cons a l =>
    rw [hfl] at h2 hmd hmsz
    cases l with
    | nil => exact h2.mono (by omega)
    | cons b l' =>
      obtain ⟨L, hL, hm, hd, hl⟩ := h2
      refine ⟨.or (.or (a :: b :: l') :: fs) :: L,
        hL.orUnmerge (fs₁ := []) (fs₂ := a :: b :: l') (fs₃ := fs) hm, List.mem_cons_self,
        List.forall_mem_cons.mpr ⟨⟨DMFormula.depth_or_le (List.forall_mem_cons.mpr ⟨hmd, hfs⟩),
          by
            simp only [DMFormula.subSize_or, List.map_cons, List.sum_cons] at hmsz ⊢
            omega⟩, hd⟩,
        by simpa using Nat.succ_le_succ hl⟩

private theorem dm_elim_neg_disjunct {V : Type*} {Γ L : List (DMFormula V)} {u z : DMFormula V}
    {fs : List (DMFormula V)} {d W : ℕ}
    (hL : DMFrege.IsProof Γ L) (hdep : ∀ f ∈ L, f.depth ≤ d + 1 ∧ f.subSize ≤ W)
    (hm : .or (u.neg :: fs) ∈ L) (hz : z ∈ u.disjuncts) (hud : u.depth ≤ d)
    (hfs : ∀ f ∈ fs, f.depth ≤ d) (huW : 1 + 2 * u.subSize ≤ W)
    (hfsW : 1 + u.subSize + (fs.map DMFormula.subSize).sum ≤ W) :
    ∃ L', DMFrege.IsProof Γ L' ∧ (∀ w ∈ L, w ∈ L') ∧
      (∀ f ∈ L', f.depth ≤ d + 1 ∧ f.subSize ≤ W) ∧
      L'.length ≤ L.length + 4 ∧ .or (z.neg :: fs) ∈ L' := by
  cases u with
  | lit _ _ | and _ =>
    simp only [DMFormula.disjuncts, List.mem_singleton] at hz
    subst hz
    exact ⟨L, hL, fun _ h => h, hdep, Nat.le_add_right _ _, hm⟩
  | or us =>
    have hzd : z.depth ≤ d := (DMFormula.depth_lt_of_mem_or hz).le.trans hud
    have hzs : z.subSize ≤ (us.map DMFormula.subSize).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hz)
    have hL1 := hL.excludedMiddle z
    have hL2 := hL1.weaken (gs := us ++ [z.neg]) List.mem_cons_self fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_append_left _ hz
      · exact List.mem_append_right _ List.mem_cons_self
    have hL3 := hL2.orUnmerge (fs₁ := []) (fs₂ := us) (fs₃ := [z.neg]) List.mem_cons_self
    have hL4 := hL3.cut (a := .or us) (fs := [z.neg]) (gs := fs) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    have h1 : (DMFormula.or [z, z.neg]).depth ≤ d + 1 ∧ (DMFormula.or [z, z.neg]).subSize ≤ W :=
      ⟨DMFormula.depth_or_le fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simpa using hzd, by simp at huW ⊢; omega⟩
    have h2 : (DMFormula.or (us ++ [z.neg])).depth ≤ d + 1 ∧
        (DMFormula.or (us ++ [z.neg])).subSize ≤ W :=
      ⟨DMFormula.depth_or_le fun g hg =>
        (List.mem_append.mp hg).elim (fun h => (DMFormula.depth_lt_of_mem_or h).le.trans hud)
          (fun h => (List.mem_singleton.mp h) ▸ by simpa using hzd),
        by simp at huW ⊢; omega⟩
    have h3 : (DMFormula.or ([] ++ [.or us] ++ [z.neg])).depth ≤ d + 1 ∧
        (DMFormula.or ([] ++ [.or us] ++ [z.neg])).subSize ≤ W :=
      ⟨DMFormula.depth_or_le fun g hg => by
        simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
          or_false] at hg
        rcases hg with rfl | rfl
        · exact hud
        · simpa using hzd, by simp at huW ⊢; omega⟩
    have h4 : (DMFormula.or ([z.neg] ++ fs)).depth ≤ d + 1 ∧
        (DMFormula.or ([z.neg] ++ fs)).subSize ≤ W :=
      ⟨DMFormula.depth_or_le (List.forall_mem_cons.mpr ⟨by simpa using hzd, hfs⟩),
        by simp at hfsW ⊢; omega⟩
    exact ⟨_, hL4, fun _ hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))),
      List.forall_mem_cons.mpr ⟨h4, List.forall_mem_cons.mpr ⟨h3,
        List.forall_mem_cons.mpr ⟨h2, List.forall_mem_cons.mpr ⟨h1, hdep⟩⟩⟩⟩,
      by simp, List.mem_cons_self⟩

private theorem DMDerives.intro_neg_mkOr {V : Type*} {Γ : List (DMFormula V)} {x y : DMFormula V}
    {fs : List (DMFormula V)} {d W n₁ n₂ : ℕ}
    (hxn : x.IsNormal) (hyn : y.IsNormal)
    (hx : DMDerives Γ (d + 1) W n₁ (.or (x.neg :: fs)))
    (hy : DMDerives Γ (d + 1) W n₂ (.or (y.neg :: fs)))
    (hxd : x.depth ≤ d) (hyd : y.depth ≤ d)
    (hmd : (DMFormula.mkOr [x, y]).depth ≤ d) (hfs : ∀ f ∈ fs, f.depth ≤ d)
    (hxW : 1 + 2 * x.subSize ≤ W) (hyW : 1 + 2 * y.subSize ≤ W)
    (hW : 2 + x.subSize + y.subSize + (fs.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W (n₁ + n₂ + 4 * (x.subSize + y.subSize) + 1)
      (.or ((DMFormula.mkOr [x, y]).neg :: fs)) := by
  have hmsz := Formula.subSize_mkOr_two_le x y
  unfold DMFormula.mkOr at hmd hmsz ⊢
  cases hfl : DMFormula.flattenOr [x, y] with
  | nil =>
    rw [DMFormula.neg_or, List.map_nil]
    refine ⟨[.or (.and [] :: fs)],
      DMFrege.IsProof.nil.andIntro (gs := []) (fs := fs) (fun _ h => by cases h),
      List.mem_cons_self, List.forall_mem_cons.mpr ⟨⟨DMFormula.depth_or_le
        (List.forall_mem_cons.mpr ⟨by simp, hfs⟩), by simp; omega⟩, fun _ h => by cases h⟩,
      by simp⟩
  | cons a l =>
    rw [hfl] at hmd hmsz
    cases l with
    | nil =>
      rcases mem_two_of_flattenOr_eq_singleton hxn hyn hfl with rfl | rfl
      · exact hx.mono (by omega)
      · exact hy.mono (by omega)
    | cons b l' =>
      rw [DMFormula.neg_or]
      obtain ⟨Lx, hLx, hmx, hdx, hlx⟩ := hx
      obtain ⟨Ly, hLy, hmy, hdy, hly⟩ := hy
      have hloop : ∀ ws : List (DMFormula V), (∀ z ∈ ws, z ∈ x.disjuncts ∨ z ∈ y.disjuncts) →
          ∃ L₁, DMFrege.IsProof Γ L₁ ∧ (∀ w ∈ Lx ++ Ly, w ∈ L₁) ∧
            (∀ f ∈ L₁, f.depth ≤ d + 1 ∧ f.subSize ≤ W) ∧
            L₁.length ≤ (Lx ++ Ly).length + 4 * ws.length ∧
            ∀ z ∈ ws, .or (z.neg :: fs) ∈ L₁ := by
        intro ws hws
        induction ws with
        | nil =>
          exact ⟨Lx ++ Ly, hLx.append hLy, fun _ h => h,
            fun f hf => (List.mem_append.mp hf).elim (hdx f) (hdy f), by simp,
            fun _ h => by cases h⟩
        | cons z ws ih =>
          obtain ⟨L₁, hL₁, hsub₁, hd₁, hl₁, hmem₁⟩ :=
            ih fun w hw => hws w (List.mem_cons_of_mem _ hw)
          obtain ⟨L₂, hL₂, hsub₂, hd₂, hl₂, hm₂⟩ := (hws z List.mem_cons_self).elim
            (fun hzx => dm_elim_neg_disjunct hL₁ hd₁ (hsub₁ _ (List.mem_append_left _ hmx))
              hzx hxd hfs hxW (by omega))
            (fun hzy => dm_elim_neg_disjunct hL₁ hd₁ (hsub₁ _ (List.mem_append_right _ hmy))
              hzy hyd hfs hyW (by omega))
          refine ⟨L₂, hL₂, fun w hw => hsub₂ _ (hsub₁ _ hw), hd₂,
            by simp only [List.length_cons]; omega,
            fun w hw => (List.mem_cons.mp hw).elim (· ▸ hm₂) fun hw' => hsub₂ _ (hmem₁ w hw')⟩
      set zs := a :: b :: l'
      obtain ⟨L₁, hL₁, _, hd₁, hl₁, hmem₁⟩ := hloop zs fun z hz => by
        simpa [DMFormula.flattenOr] using (hfl ▸ hz : z ∈ DMFormula.flattenOr [x, y])
      have hlen_zs : zs.length ≤ x.subSize + y.subSize := by
        have hle : ∀ ws : List (DMFormula V), ws.length ≤ (ws.map DMFormula.subSize).sum := by
          intro ws
          induction ws with
          | nil => exact le_rfl
          | cons u us ihu =>
            have := DMFormula.subSize_pos u
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
        have hflsum : (zs.map DMFormula.subSize).sum ≤ x.subSize + y.subSize := by
          rw [show zs = DMFormula.flattenOr [x, y] from hfl.symm]
          simp only [DMFormula.flattenOr, List.append_nil, List.map_append, List.sum_append]
          exact Nat.add_le_add (Formula.sum_subSize_disjuncts_le x)
            (Formula.sum_subSize_disjuncts_le y)
        exact (hle zs).trans hflsum
      have hsz_and : (DMFormula.and (zs.map DMFormula.neg)).subSize ≤ 1 + x.subSize + y.subSize :=
        DMFormula.neg_or zs ▸ (DMFormula.subSize_neg _).trans_le hmsz
      have hdep_and : (DMFormula.and (zs.map DMFormula.neg)).depth ≤ d :=
        DMFormula.neg_or zs ▸ (DMFormula.depth_neg _).trans_le hmd
      refine ⟨.or (.and (zs.map DMFormula.neg) :: fs) :: L₁,
        hL₁.andIntro fun g hg => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hg
          exact hmem₁ z hz,
        List.mem_cons_self, List.forall_mem_cons.mpr ⟨⟨DMFormula.depth_or_le
          (List.forall_mem_cons.mpr ⟨hdep_and, hfs⟩), by
            simp only [DMFormula.subSize_or, List.map_cons, List.sum_cons]
            omega⟩, hd₁⟩, ?_⟩
      simp only [List.length_cons, List.length_append] at hl₁ ⊢
      omega

private def dmSigned {V : Type*} (b : Bool) (f : DMFormula V) : DMFormula V :=
  if b then f else f.neg

private theorem dmSigned_depth {V : Type*} (b : Bool) (f : DMFormula V) :
    (dmSigned b f).depth = f.depth := by
  cases b <;> simp [dmSigned]

private theorem dmSigned_subSize {V : Type*} (b : Bool) (f : DMFormula V) :
    (dmSigned b f).subSize = f.subSize := by
  cases b <;> simp [dmSigned]

private theorem dmSigned_not_neg {V : Type*} (b : Bool) (f : DMFormula V) :
    dmSigned (!b) f.neg = dmSigned b f := by
  cases b <;> simp [dmSigned]

private theorem DMDerives.eval_mkOr {V : Type*} {Γ : List (DMFormula V)} {x y : DMFormula V}
    {fs : List (DMFormula V)} {bx by_ : Bool} {d W n₁ n₂ : ℕ}
    (hxn : x.IsNormal) (hyn : y.IsNormal)
    (hx : DMDerives Γ (d + 1) W n₁ (.or (dmSigned bx x :: fs)))
    (hy : DMDerives Γ (d + 1) W n₂ (.or (dmSigned by_ y :: fs)))
    (hxd : x.depth ≤ d) (hyd : y.depth ≤ d)
    (hmd : (DMFormula.mkOr [x, y]).depth ≤ d) (hfs : ∀ f ∈ fs, f.depth ≤ d)
    (hxW : 1 + 2 * x.subSize ≤ W) (hyW : 1 + 2 * y.subSize ≤ W)
    (hW : 2 + x.subSize + y.subSize + (fs.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W (n₁ + n₂ + 4 * (x.subSize + y.subSize) + 1)
      (.or (dmSigned (bx || by_) (DMFormula.mkOr [x, y]) :: fs)) := by
  have hxyfs : ∀ u ∈ x :: y :: fs, u.depth ≤ d :=
    List.forall_mem_cons.mpr ⟨hxd, List.forall_mem_cons.mpr ⟨hyd, hfs⟩⟩
  have hpos : 1 ≤ x.subSize ∧ 1 ≤ y.subSize := ⟨DMFormula.subSize_pos x, DMFormula.subSize_pos y⟩
  cases bx with
  | true =>
    exact ((hx.weaken (gs := x :: y :: fs) (fun u hu =>
        (List.mem_cons.mp hu).elim (· ▸ List.mem_cons_self)
          fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hxyfs
      (by simp; omega)).intro_mkOr hxd hyd hmd hfs hW).mono (by omega)
  | false =>
    cases by_ with
    | true =>
      exact ((hy.weaken (gs := x :: y :: fs) (fun u hu =>
          (List.mem_cons.mp hu).elim (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hxyfs
        (by simp; omega)).intro_mkOr hxd hyd hmd hfs hW).mono (by omega)
    | false => exact DMDerives.intro_neg_mkOr hxn hyn hx hy hxd hyd hmd hfs hxW hyW hW

private theorem dm_eval_subst {V : Type*} {Γ : List (DMFormula V)}
    {σ : Fin 3 → Formula V} {val : Fin 3 → Bool} {fs : List (DMFormula V)} {d S : ℕ}
    (hctx : ∀ i : Fin 3, dmSigned (!val i) (Formula.toDM (σ i)) ∈ fs)
    (hfs_d : ∀ u ∈ fs, u.depth ≤ d) (hfs_s : (fs.map DMFormula.subSize).sum ≤ 3 * S)
    (P : Proposition (Fin 3)) (hPd : Formula.altDepth (P.subst σ) ≤ d)
    (hPs : (P.subst σ).size ≤ S) :
    DMDerives Γ (d + 1) (7 * S) (9 * P.size * S)
      (.or (dmSigned (P.eval val) (Formula.toDM (P.subst σ)) :: fs)) := by
  have hS1 : 1 ≤ S := (DMFormula.subSize_pos _).trans ((Formula.subSize_toDM_le _).trans hPs)
  have bin {c d_ : ℕ} {x y : DMFormula V} {bx by_ : Bool} (hx : x.IsNormal) (hy : y.IsNormal)
      (hxs : x.subSize ≤ S) (hys : y.subSize ≤ S) (hxd : x.depth ≤ d) (hyd : y.depth ≤ d)
      (hmd : (DMFormula.mkOr [x, y]).depth ≤ d)
      (hmx : DMDerives Γ (d + 1) (7 * S) (9 * c * S) (.or (dmSigned bx x :: fs)))
      (hmy : DMDerives Γ (d + 1) (7 * S) (9 * d_ * S) (.or (dmSigned by_ y :: fs))) :
      DMDerives Γ (d + 1) (7 * S) (9 * (c + d_ + 1) * S)
        (.or (dmSigned (bx || by_) (DMFormula.mkOr [x, y]) :: fs)) := by
    refine (DMDerives.eval_mkOr hx hy hmx hmy hxd hyd hmd hfs_d (by omega) (by omega)
      (by omega)).mono ?_
    have hdist : 9 * (c + d_ + 1) * S = 9 * c * S + 9 * d_ * S + 9 * S := by ring
    omega
  induction P with
  | atom i =>
    have hsi : (Formula.toDM (σ i)).subSize ≤ S := (Formula.subSize_toDM_le (σ i)).trans hPs
    have hmem_other : dmSigned (!val i) (Formula.toDM (σ i)) ∈ fs := hctx i
    refine (DMDerives.exMid (x := Formula.toDM (σ i))
      (by cases hv : val i
          · rw [hv] at hmem_other
            exact List.mem_cons_of_mem _ hmem_other
          · simp only [Proposition.eval, hv, dmSigned, ↓reduceIte, Proposition.subst]
            exact List.mem_cons_self)
      (by cases hv : val i
          · simp only [Proposition.eval, hv, dmSigned, Bool.false_eq_true, ↓reduceIte,
              Proposition.subst]
            exact List.mem_cons_self
          · rw [hv] at hmem_other
            exact List.mem_cons_of_mem _ hmem_other)
      (List.forall_mem_cons.mpr ⟨(dmSigned_depth _ _).trans_le hPd, hfs_d⟩) (by omega)
      (by
        simp only [Proposition.subst, List.map_cons, List.sum_cons, dmSigned_subSize]
        omega)).mono (by
        simp only [Proposition.size]
        omega)
  | falsum =>
    exact ⟨[.or (.and [] :: fs)],
      DMFrege.IsProof.nil.andIntro (gs := []) (fs := fs) (fun _ h => by cases h),
      List.mem_cons_self, List.forall_mem_cons.mpr ⟨⟨DMFormula.depth_or_le
        (List.forall_mem_cons.mpr ⟨by simp, hfs_d⟩), by simp; omega⟩, fun _ h => by cases h⟩,
      by simp [Proposition.size]; omega⟩
  | or P₁ P₂ ih1 ih2 =>
    rw [subst_or, Proposition.size] at hPs
    have h1d := (altDepth_left_le_or (P₁.subst σ) (P₂.subst σ)).trans hPd
    have h2d := (altDepth_right_le_or (P₁.subst σ) (P₂.subst σ)).trans hPd
    exact bin (Formula.isNormal_toDM _) (Formula.isNormal_toDM _)
      ((Formula.subSize_toDM_le _).trans (by omega)) ((Formula.subSize_toDM_le _).trans (by omega))
      h1d h2d hPd (ih1 h1d (by omega)) (ih2 h2d (by omega))
  | imp P₁ P₂ ih1 ih2 =>
    rw [subst_imp, Proposition.size] at hPs
    have h1d := (altDepth_left_le_imp (P₁.subst σ) (P₂.subst σ)).trans hPd
    have h2d := (altDepth_right_le_imp (P₁.subst σ) (P₂.subst σ)).trans hPd
    rw [subst_imp] at hPd ⊢
    rw [Proposition.eval_imp_bool]
    exact bin (bx := !P₁.eval val) (by_ := P₂.eval val)
      (Formula.isNormal_toDM _).neg (Formula.isNormal_toDM _)
      ((DMFormula.subSize_neg _).trans_le ((Formula.subSize_toDM_le _).trans (by omega)))
      ((Formula.subSize_toDM_le _).trans (by omega))
      ((DMFormula.depth_neg _).trans_le h1d) h2d hPd
      ((dmSigned_not_neg _ _).symm ▸ ih1 h1d (by omega)) (ih2 h2d (by omega))
  | and P₁ P₂ ih1 ih2 =>
    rw [subst_and, Proposition.size] at hPs
    have h1d := (altDepth_left_le_and (P₁.subst σ) (P₂.subst σ)).trans hPd
    have h2d := (altDepth_right_le_and (P₁.subst σ) (P₂.subst σ)).trans hPd
    rw [subst_and] at hPd
    have hmd : (DMFormula.mkOr [(Formula.toDM (P₁.subst σ)).neg,
        (Formula.toDM (P₂.subst σ)).neg]).depth ≤ d := by
      simpa [Formula.altDepth, Formula.toDM, DMFormula.mkAnd] using hPd
    have hbool : (P₁.eval val && P₂.eval val) = !(!P₁.eval val || !P₂.eval val) := by
      cases P₁.eval val <;> cases P₂.eval val <;> rfl
    rw [Proposition.eval_and_bool, hbool, subst_and, Formula.toDM, DMFormula.mkAnd,
      List.map_cons, List.map_cons, List.map_nil, dmSigned_not_neg]
    exact bin (bx := !P₁.eval val) (by_ := !P₂.eval val)
      (Formula.isNormal_toDM _).neg (Formula.isNormal_toDM _).neg
      ((DMFormula.subSize_neg _).trans_le ((Formula.subSize_toDM_le _).trans (by omega)))
      ((DMFormula.subSize_neg _).trans_le ((Formula.subSize_toDM_le _).trans (by omega)))
      ((DMFormula.depth_neg _).trans_le h1d) ((DMFormula.depth_neg _).trans_le h2d) hmd
      ((dmSigned_not_neg _ _).symm ▸ ih1 h1d (by omega))
      ((dmSigned_not_neg _ _).symm ▸ ih2 h2d (by omega))

private theorem DMDerives.cut_bool {V : Type*} {Γ : List (DMFormula V)} {head x : DMFormula V}
    {tail : List (DMFormula V)} {d W n : ℕ}
    (hhead : head.depth ≤ d) (hx : x.depth ≤ d) (htail : ∀ u ∈ tail, u.depth ≤ d)
    (hW1 : 1 + x.subSize + head.subSize + (tail.map DMFormula.subSize).sum ≤ W)
    (hW2 : 1 + 2 * (head.subSize + (tail.map DMFormula.subSize).sum) ≤ W)
    (hfalse : DMDerives Γ (d + 1) W n (.or (head :: x :: tail)))
    (htrue : DMDerives Γ (d + 1) W n (.or (head :: x.neg :: tail))) :
    DMDerives Γ (d + 1) W (2 * n + 4) (.or (head :: tail)) := by
  have hht : ∀ u ∈ head :: tail, u.depth ≤ d := List.forall_mem_cons.mpr ⟨hhead, htail⟩
  obtain ⟨L1, hL1, m1, hd1, hl1⟩ := hfalse.weaken (gs := x :: head :: tail)
    (fun u hu => by
      simp only [List.mem_cons] at hu ⊢
      tauto)
    (List.forall_mem_cons.mpr ⟨hx, hht⟩) (by simp; omega)
  obtain ⟨L2, hL2, m2, hd2, hl2⟩ := htrue.weaken (gs := x.neg :: head :: tail)
    (fun u hu => by
      simp only [List.mem_cons] at hu ⊢
      tauto)
    (List.forall_mem_cons.mpr ⟨by simpa using hx, hht⟩) (by simp; omega)
  have hL3 := (hL1.append hL2).cut (a := x) (fs := head :: tail) (gs := head :: tail)
    (List.mem_append_left _ m1) (List.mem_append_right _ m2)
  have hL4 := hL3.weaken (gs := head :: tail) List.mem_cons_self
    (fun u hu => (List.mem_append.mp hu).elim id id)
  exact ⟨_, hL4, List.mem_cons_self,
    List.forall_mem_cons.mpr ⟨⟨DMFormula.depth_or_le hht, by simp; omega⟩,
      List.forall_mem_cons.mpr ⟨⟨DMFormula.depth_or_le fun u hu =>
          (List.mem_append.mp hu).elim (hht u) (hht u), by simp; omega⟩,
        fun f hf => (List.mem_append.mp hf).elim (hd1 f) (hd2 f)⟩⟩,
    by simp; omega⟩

private theorem dm_of_isAxiom {V : Type*} {Γ : List (DMFormula V)} {φ : Formula V} {d : ℕ}
    (hax : IsAxiom φ) (hφd : Formula.altDepth φ ≤ d) :
    ∃ L, DMFrege.IsProof Γ L ∧ .or [Formula.toDM φ] ∈ L ∧ (∀ g ∈ L, g.depth ≤ d + 1) ∧
      DMFrege.proofSize L ≤ 8192 * φ.size ^ 2 := by
  obtain ⟨P, A, B, C, rfl, hlen, htaut, hmem⟩ := isAxiom_exists_schema hax
  set σ := env3 A B C
  set S := (P.subst σ).size
  have hPsize : P.size ≤ 14 := length_subList P ▸ hlen
  have hS1 : 1 ≤ S := (DMFormula.subSize_pos _).trans (Formula.subSize_toDM_le _)
  have hσ : ∀ i : Fin 3, (Formula.toDM (σ i)).subSize ≤ S ∧ Formula.altDepth (σ i) ≤ d :=
    fun i => by
      obtain ⟨j, hj, hij⟩ := hmem i
      have hle := size_and_altDepth_le_of_mem_subList (σ := σ) hj
      exact hij ▸ ⟨(Formula.subSize_toDM_le _).trans hle.1, hle.2.trans hφd⟩
  have hφs : (Formula.toDM (P.subst σ)).subSize ≤ S := Formula.subSize_toDM_le _
  have hleaf (b0 b1 b2 : Bool) :
      DMDerives Γ (d + 1) (7 * S) (126 * S)
        (.or [Formula.toDM (P.subst σ), dmSigned (!b2) (Formula.toDM (σ 2)),
          dmSigned (!b1) (Formula.toDM (σ 1)), dmSigned (!b0) (Formula.toDM (σ 0))]) := by
    have h := dm_eval_subst (Γ := Γ) (σ := σ) (val := env3 b0 b1 b2)
      (fs := [dmSigned (!b2) (Formula.toDM (σ 2)),
        dmSigned (!b1) (Formula.toDM (σ 1)), dmSigned (!b0) (Formula.toDM (σ 0))])
      (fun | 0 => by simp [env3] | 1 => by simp [env3] | 2 => by simp [env3])
      (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> rw [dmSigned_depth]
        · exact (hσ 2).2
        · exact (hσ 1).2
        · exact (hσ 0).2)
      (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dmSigned_subSize,
          add_zero]
        have := (hσ 0).1
        have := (hσ 1).1
        have := (hσ 2).1
        omega)
      P hφd le_rfl
    rw [htaut b0 b1 b2] at h
    exact h.mono (Nat.mul_le_mul_right S (by omega))
  have hσ0 := (hσ 0).1
  have hσ1 := (hσ 1).1
  have hσ2 := (hσ 2).1
  have hstep2 (b0 b1 : Bool) := DMDerives.cut_bool hφd (hσ 2).2
    (List.forall_mem_cons.mpr ⟨(dmSigned_depth _ _).trans_le (hσ 1).2,
      List.forall_mem_cons.mpr ⟨(dmSigned_depth _ _).trans_le (hσ 0).2, fun _ h => by cases h⟩⟩)
    (by simp [dmSigned_subSize]; omega) (by simp [dmSigned_subSize]; omega)
    (hleaf b0 b1 false) (hleaf b0 b1 true)
  have hstep1 (b0 : Bool) := DMDerives.cut_bool hφd (hσ 1).2
    (List.forall_mem_cons.mpr ⟨(dmSigned_depth _ _).trans_le (hσ 0).2, fun _ h => by cases h⟩)
    (by simp [dmSigned_subSize]; omega) (by simp [dmSigned_subSize]; omega)
    (hstep2 b0 false) (hstep2 b0 true)
  obtain ⟨L, hL, hm, hd, hl⟩ := DMDerives.cut_bool hφd (hσ 0).2 (fun _ h => by cases h)
    (by simp; omega) (by simp; omega) (hstep1 false) (hstep1 true)
  refine ⟨L, hL, hm, fun g hg => (hd g hg).1,
    (dmProofSize_le_mul fun g hg => (hd g hg).2).trans ?_⟩
  have hmul : L.length * (7 * S) ≤ (1036 * S) * (7 * S) :=
    Nat.mul_le_mul_right (7 * S) (by omega)
  have heq : (1036 * S) * (7 * S) = 7252 * S ^ 2 := by ring
  omega

private theorem dm_unmerge_unit {V : Type*} {Γ L : List (DMFormula V)}
    {pre post : List (DMFormula V)} {x : DMFormula V} {d : ℕ}
    (hL : DMFrege.IsProof Γ L) (hdep : ∀ f ∈ L, f.depth ≤ d + 1)
    (hm : .or (pre ++ x.disjuncts ++ post) ∈ L)
    (hpre : ∀ u ∈ pre, u.depth ≤ d) (hx : x.depth ≤ d) (hpost : ∀ u ∈ post, u.depth ≤ d) :
    ∃ L', DMFrege.IsProof Γ L' ∧ (∀ w ∈ L, w ∈ L') ∧ (∀ f ∈ L', f.depth ≤ d + 1) ∧
      DMFrege.proofSize L' ≤ DMFrege.proofSize L +
        (1 + (pre.map DMFormula.subSize).sum + x.subSize + (post.map DMFormula.subSize).sum) ∧
      .or (pre ++ [x] ++ post) ∈ L' := by
  cases x with
  | lit _ _ | and _ => exact ⟨L, hL, fun _ h => h, hdep, Nat.le_add_right _ _, hm⟩
  | or xs =>
    refine ⟨.or (pre ++ [.or xs] ++ post) :: L, hL.orUnmerge hm,
      fun _ h => List.mem_cons_of_mem _ h,
      List.forall_mem_cons.mpr ⟨DMFormula.depth_or_le fun u hu => ?_, hdep⟩, ?_,
      List.mem_cons_self⟩
    · simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with (h1 | rfl) | h3
      · exact hpre u h1
      · exact hx
      · exact hpost u h3
    · simp only [DMFrege.proofSize_cons, DMFormula.subSize_or, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega

private theorem dm_elim_mkOr_unit {V : Type*} {Γ L : List (DMFormula V)} {x y : DMFormula V}
    {d : ℕ} (hL : DMFrege.IsProof Γ L) (hdep : ∀ f ∈ L, f.depth ≤ d + 1)
    (hxn : x.IsNormal) (hyn : y.IsNormal) (hm : .or [DMFormula.mkOr [x, y]] ∈ L)
    (hxd : x.depth ≤ d) (hyd : y.depth ≤ d) :
    ∃ L', DMFrege.IsProof Γ L' ∧ (∀ w ∈ L, w ∈ L') ∧ (∀ f ∈ L', f.depth ≤ d + 1) ∧
      DMFrege.proofSize L' ≤ DMFrege.proofSize L + (3 + 3 * (x.subSize + y.subSize)) ∧
      .or [x, y] ∈ L' := by
  have hxy : ∀ u ∈ [x, y], u.depth ≤ d :=
    List.forall_mem_cons.mpr ⟨hxd, List.forall_mem_cons.mpr ⟨hyd, fun _ h => by cases h⟩⟩
  have hxdisj : ∀ u ∈ x.disjuncts, u.depth ≤ d :=
    fun u hu => (depth_le_of_mem_disjuncts hu).trans hxd
  have hydisj : ∀ u ∈ y.disjuncts, u.depth ≤ d :=
    fun u hu => (depth_le_of_mem_disjuncts hu).trans hyd
  have hxsum := Formula.sum_subSize_disjuncts_le x
  have hysum := Formula.sum_subSize_disjuncts_le y
  unfold DMFormula.mkOr at hm
  cases hfl : DMFormula.flattenOr [x, y] with
  | nil =>
    rw [hfl] at hm
    have hL1 := hL.orMerge (fs₁ := []) (fs₂ := []) (fs₃ := []) hm
    have hL2 := hL1.weaken (gs := [x, y]) List.mem_cons_self fun _ h => by cases h
    refine ⟨_, hL2, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h),
      List.forall_mem_cons.mpr ⟨DMFormula.depth_or_le hxy,
        List.forall_mem_cons.mpr ⟨by simp, hdep⟩⟩, ?_, List.mem_cons_self⟩
    simp only [DMFrege.proofSize_cons, DMFormula.subSize_or, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  | cons a l =>
    rw [hfl] at hm
    cases l with
    | nil =>
      have hmem : a = x ∨ a = y := mem_two_of_flattenOr_eq_singleton hxn hyn hfl
      refine ⟨.or [x, y] :: L, hL.weaken hm fun u hu => by
          rw [List.mem_singleton.mp hu]
          rcases hmem with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self,
        fun _ h => List.mem_cons_of_mem _ h,
        List.forall_mem_cons.mpr ⟨DMFormula.depth_or_le hxy, hdep⟩, ?_, List.mem_cons_self⟩
      simp only [DMFrege.proofSize_cons, DMFormula.subSize_or, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      omega
    | cons b l' =>
      have hfl_eq : a :: b :: l' = x.disjuncts ++ y.disjuncts := by
        rw [← hfl]
        simp [DMFormula.flattenOr]
      have hL1 := hL.orMerge (fs₁ := []) (fs₂ := a :: b :: l') (fs₃ := []) hm
      have hd1 : ∀ f ∈ DMFormula.or ([] ++ a :: b :: l' ++ []) :: L, f.depth ≤ d + 1 :=
        List.forall_mem_cons.mpr ⟨DMFormula.depth_or_le fun u hu => by
          rw [List.nil_append, List.append_nil, hfl_eq] at hu
          exact (List.mem_append.mp hu).elim (hxdisj u) (hydisj u), hdep⟩
      have hm1 : DMFormula.or ([] ++ x.disjuncts ++ y.disjuncts) ∈
          DMFormula.or ([] ++ a :: b :: l' ++ []) :: L := by
        simpa only [List.nil_append, List.append_nil, hfl_eq] using List.mem_cons_self
      obtain ⟨L2, hL2, hsub2, hd2, hs2, hm2⟩ := dm_unmerge_unit hL1 hd1 hm1
        (fun _ h => by cases h) hxd hydisj
      obtain ⟨L3, hL3, hsub3, hd3, hs3, hm3⟩ := dm_unmerge_unit (pre := [x]) (x := y) (post := [])
        hL2 hd2 (by simpa only [List.nil_append, List.append_nil] using hm2)
        (fun u hu => List.mem_singleton.mp hu ▸ hxd) hyd (fun _ h => by cases h)
      refine ⟨L3, hL3, fun w hw => hsub3 _ (hsub2 _ (List.mem_cons_of_mem _ hw)), hd3, ?_,
        by simpa using hm3⟩
      simp only [DMFrege.proofSize_cons, DMFormula.subSize_or, List.nil_append, List.append_nil,
        hfl_eq, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at hs2 hs3 ⊢
      omega

/-- **Depth-preserving, quadratic-size `Frege → DMFrege` simulation:** every alternation-depth-`≤ d`
Hilbert `Frege` proof `L` from `Γ` translates into a `DMFrege` proof `L'` from
`Γ.map (fun γ => .or [Formula.toDM γ])` containing `.or [Formula.toDM φ]` for every `φ ∈ L`,
with every line of depth at most `d + 1` and total symbol size
`PHP.DMFrege.proofSize L' ≤ 8192 * (proofSize L) ^ 2`. -/
theorem IsProof.toDMFrege {V : Type*} {Γ L : List (Formula V)} {d : ℕ}
    (hproof : IsProof Γ L) (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d) :
    ∃ L', PHP.DMFrege.IsProof (Γ.map fun γ => .or [Formula.toDM γ]) L' ∧
      (∀ φ ∈ L, .or [Formula.toDM φ] ∈ L') ∧
      (∀ f ∈ L', f.depth ≤ d + 1) ∧
      PHP.DMFrege.proofSize L' ≤ 8192 * (proofSize L) ^ 2 := by
  induction hproof with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp [DMFrege.proofSize]⟩
  | @hyp L₀ φ _ hγ ih =>
    have hφd : Formula.altDepth φ ≤ d := hdepth φ List.mem_cons_self
    obtain ⟨L', hL', hmem', hdep', hsz'⟩ := ih fun ψ hψ => hdepth ψ (List.mem_cons_of_mem _ hψ)
    have hφs := Formula.subSize_toDM_le φ
    have hφpos : 1 ≤ φ.size := (DMFormula.subSize_pos _).trans hφs
    refine ⟨.or [Formula.toDM φ] :: L', hL'.hyp (List.mem_map_of_mem hγ),
      List.forall_mem_cons.mpr ⟨List.mem_cons_self, fun ψ hψ =>
        List.mem_cons_of_mem _ (hmem' ψ hψ)⟩,
      List.forall_mem_cons.mpr ⟨DMFormula.depth_or_le
        (List.forall_mem_cons.mpr ⟨hφd, fun _ h => by cases h⟩), hdep'⟩, ?_⟩
    have hsq : (φ.size + proofSize L₀) ^ 2 =
        φ.size ^ 2 + 2 * φ.size * proofSize L₀ + (proofSize L₀) ^ 2 := by ring
    simp only [proofSize_cons, DMFrege.proofSize_cons, DMFormula.subSize_or, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, hsq]
    nlinarith
  | @ax L₀ φ _ hax ih =>
    have hφd : Formula.altDepth φ ≤ d := hdepth φ List.mem_cons_self
    obtain ⟨L', hL', hmem', hdep', hsz'⟩ := ih fun ψ hψ => hdepth ψ (List.mem_cons_of_mem _ hψ)
    obtain ⟨Lax, hLax, hmax, hdax, hsax⟩ := dm_of_isAxiom (Γ := Γ.map fun γ => .or [Formula.toDM γ])
      hax hφd
    refine ⟨Lax ++ L', hLax.append hL',
      List.forall_mem_cons.mpr ⟨List.mem_append_left _ hmax,
        fun ψ hψ => List.mem_append_right _ (hmem' ψ hψ)⟩,
      fun f hf => (List.mem_append.mp hf).elim (hdax f) (hdep' f), ?_⟩
    have hsq : (φ.size + proofSize L₀) ^ 2 =
        φ.size ^ 2 + 2 * φ.size * proofSize L₀ + (proofSize L₀) ^ 2 := by ring
    simp only [proofSize_cons, DMFrege.proofSize_append, hsq]
    omega
  | @mp L₀ A B _ hA hAB ih =>
    have hAd : Formula.altDepth A ≤ d := hdepth A (List.mem_cons_of_mem _ hA)
    have hBd : Formula.altDepth B ≤ d := hdepth B List.mem_cons_self
    obtain ⟨L', hL', hmem', hdep', hsz'⟩ := ih fun ψ hψ => hdepth ψ (List.mem_cons_of_mem _ hψ)
    obtain ⟨L₁, hL₁, hsub₁, hd₁, hs₁, m1⟩ := dm_elim_mkOr_unit hL' hdep'
      (Formula.isNormal_toDM A).neg (Formula.isNormal_toDM B) (hmem' (.imp A B) hAB)
      (by simpa [Formula.altDepth] using hAd) hBd
    have hL₂ := hL₁.cut (a := Formula.toDM A) (fs := []) (gs := [Formula.toDM B])
      (hsub₁ _ (hmem' A hA)) m1
    have hAs := Formula.subSize_toDM_le A
    have hBs := Formula.subSize_toDM_le B
    have hBpos : 1 ≤ B.size := (DMFormula.subSize_pos _).trans hBs
    have hAle : A.size ≤ proofSize L₀ := List.le_sum_of_mem (List.mem_map_of_mem hA)
    refine ⟨_, hL₂, List.forall_mem_cons.mpr ⟨List.mem_cons_self, fun ψ hψ =>
        List.mem_cons_of_mem _ (hsub₁ _ (hmem' ψ hψ))⟩,
      List.forall_mem_cons.mpr ⟨DMFormula.depth_or_le
        (List.forall_mem_cons.mpr ⟨hBd, fun _ h => by cases h⟩), hd₁⟩, ?_⟩
    have hsq : (B.size + proofSize L₀) ^ 2 =
        B.size ^ 2 + 2 * B.size * proofSize L₀ + (proofSize L₀) ^ 2 := by ring
    simp only [proofSize_cons, DMFrege.proofSize_cons, List.nil_append, DMFormula.subSize_or,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, DMFormula.subSize_neg,
      add_zero, hsq] at hs₁ ⊢
    nlinarith

private theorem dmFrege_replaceHyps {V : Type*} {Γ Δ M : List (DMFormula V)} {d B : ℕ}
    (hM : PHP.DMFrege.IsProof Δ M) (hdepM : ∀ f ∈ M, f.depth ≤ d)
    (hδ : ∀ δ ∈ Δ, δ ∈ M → ∃ P, PHP.DMFrege.IsProof Γ P ∧ δ ∈ P ∧
      (∀ f ∈ P, f.depth ≤ d) ∧ PHP.DMFrege.proofSize P ≤ B) :
    ∃ M', PHP.DMFrege.IsProof Γ M' ∧ (∀ f ∈ M, f ∈ M') ∧
      (∀ f ∈ M', f.depth ≤ d) ∧ PHP.DMFrege.proofSize M' ≤ (B + 1) * PHP.DMFrege.proofSize M := by
  have stepCons {a : DMFormula V} {M₀ : List (DMFormula V)}
      (ih : (∀ f ∈ M₀, f.depth ≤ d) →
        (∀ δ ∈ Δ, δ ∈ M₀ → ∃ P, PHP.DMFrege.IsProof Γ P ∧ δ ∈ P ∧
          (∀ f ∈ P, f.depth ≤ d) ∧ PHP.DMFrege.proofSize P ≤ B) →
        ∃ M₀', PHP.DMFrege.IsProof Γ M₀' ∧ (∀ f ∈ M₀, f ∈ M₀') ∧ (∀ f ∈ M₀', f.depth ≤ d) ∧
          PHP.DMFrege.proofSize M₀' ≤ (B + 1) * PHP.DMFrege.proofSize M₀)
      (hdep : ∀ f ∈ a :: M₀, f.depth ≤ d)
      (hδ' : ∀ δ ∈ Δ, δ ∈ a :: M₀ → ∃ P, PHP.DMFrege.IsProof Γ P ∧ δ ∈ P ∧
        (∀ f ∈ P, f.depth ≤ d) ∧ PHP.DMFrege.proofSize P ≤ B)
      (hstep : ∀ {M₀'}, PHP.DMFrege.IsProof Γ M₀' → (∀ f ∈ M₀, f ∈ M₀') →
        PHP.DMFrege.IsProof Γ (a :: M₀')) :
      ∃ M', PHP.DMFrege.IsProof Γ M' ∧ (∀ f ∈ a :: M₀, f ∈ M') ∧
        (∀ f ∈ M', f.depth ≤ d) ∧
        PHP.DMFrege.proofSize M' ≤ (B + 1) * PHP.DMFrege.proofSize (a :: M₀) := by
    obtain ⟨M₀', hM₀', hsub₀, hdep₀, hsz₀⟩ := ih
      (fun f hf => hdep f (List.mem_cons_of_mem _ hf))
      (fun x hx hxm => hδ' x hx (List.mem_cons_of_mem _ hxm))
    refine ⟨a :: M₀', hstep hM₀' hsub₀,
      List.forall_mem_cons.mpr ⟨List.mem_cons_self,
        fun x hx => List.mem_cons_of_mem _ (hsub₀ x hx)⟩,
      List.forall_mem_cons.mpr ⟨hdep a List.mem_cons_self, hdep₀⟩, ?_⟩
    simp only [PHP.DMFrege.proofSize_cons]
    nlinarith
  induction hM with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp [DMFrege.proofSize]⟩
  | @hyp M₀ δ _ hmem ih =>
    obtain ⟨M₀', hM₀', hsub₀, hdep₀, hsz₀⟩ := ih
      (fun f hf => hdepM f (List.mem_cons_of_mem _ hf))
      (fun x hx hxm => hδ x hx (List.mem_cons_of_mem _ hxm))
    obtain ⟨P, hP, hδP, hdepP, hszP⟩ := hδ δ hmem List.mem_cons_self
    have hδpos : 1 ≤ δ.subSize := DMFormula.subSize_pos δ
    refine ⟨P ++ M₀', hP.append hM₀',
      List.forall_mem_cons.mpr ⟨List.mem_append_left _ hδP,
        fun x hx => List.mem_append_right _ (hsub₀ x hx)⟩,
      fun f hf => (List.mem_append.mp hf).elim (hdepP f) (hdep₀ f), ?_⟩
    rw [PHP.DMFrege.proofSize_append, PHP.DMFrege.proofSize_cons]
    nlinarith
  | excludedMiddle g _ ih => exact stepCons ih hdepM hδ fun h _ => h.excludedMiddle g
  | weaken _ hm hsub ih => exact stepCons ih hdepM hδ fun h hs => h.weaken (hs _ hm) hsub
  | orMerge _ hm ih => exact stepCons ih hdepM hδ fun h hs => h.orMerge (hs _ hm)
  | orUnmerge _ hm ih => exact stepCons ih hdepM hδ fun h hs => h.orUnmerge (hs _ hm)
  | andIntro _ hprem ih =>
    exact stepCons ih hdepM hδ fun h hs => h.andIntro fun g hg => hs _ (hprem g hg)
  | cut _ h1 h2 ih => exact stepCons ih hdepM hδ fun h hs => h.cut (hs _ h1) (hs _ h2)

private theorem dm_ofClause_to_toDM {V : Type*} [DecidableEq V] {Γ : CNF V} {c : Clause V}
    {d W : ℕ} (hc : c ∈ Γ) (hw : c.length ≤ W)
    (hdep : (DMFormula.or [Formula.toDM (Clause.toFormula c)]).depth ≤ d + 1) :
    ∃ P, PHP.DMFrege.IsProof (Γ.map DMFormula.ofClause) P ∧
      .or [Formula.toDM (Clause.toFormula c)] ∈ P ∧
      (∀ f ∈ P, f.depth ≤ d + 1) ∧ PHP.DMFrege.proofSize P ≤ 4 * (W + 1) := by
  have hdisj := Formula.disjuncts_toDM_clause c
  have hsub_lit : ∀ x ∈ c.map (fun l => DMFormula.lit l.1 l.2),
      x ∈ c.dedup.map (fun l => DMFormula.lit l.1 l.2) := fun x hx => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (List.mem_dedup.mpr hl)
  have hsz_lits (ls : List (Literal V)) :
      ((ls.map fun l => DMFormula.lit l.1 l.2).map DMFormula.subSize).sum = ls.length := by
    induction ls with
    | nil => rfl
    | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, DMFormula.subSize_lit, List.length_cons, ih]
      omega
  have hdedup_le : c.dedup.length ≤ c.length := (List.dedup_sublist c).length_le
  have hdep_cls : (DMFormula.ofClause c).depth ≤ d + 1 :=
    (DMFormula.depth_ofClause_le c).trans (by omega)
  have hhyp : PHP.DMFrege.IsProof (Γ.map DMFormula.ofClause) [DMFormula.ofClause c] :=
    PHP.DMFrege.IsProof.nil.hyp (List.mem_map_of_mem hc)
  cases hf : Formula.toDM (Clause.toFormula c) with
  | lit v pos =>
    rw [hf] at hdisj hdep
    simp only [DMFormula.disjuncts] at hdisj
    refine ⟨[.or [.lit v pos], DMFormula.ofClause c],
      hhyp.weaken List.mem_cons_self (fun x hx => hdisj ▸ hsub_lit x hx),
      List.mem_cons_self,
      List.forall_mem_cons.mpr ⟨hdep, List.forall_mem_cons.mpr ⟨hdep_cls, fun _ h => by cases h⟩⟩,
      ?_⟩
    simp only [PHP.DMFrege.proofSize_cons, PHP.DMFrege.proofSize_nil, DMFormula.ofClause,
      DMFormula.subSize_or, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      DMFormula.subSize_lit, hsz_lits, add_zero]
    omega
  | and gs =>
    rw [hf] at hdisj
    have hmem : DMFormula.and gs ∈ c.dedup.map fun l => DMFormula.lit l.1 l.2 :=
      hdisj ▸ List.mem_cons_self
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hmem
    cases hEq
  | or ds =>
    rw [hf] at hdisj hdep
    simp only [DMFormula.disjuncts] at hdisj
    subst hdisj
    have h1 := hhyp.weaken List.mem_cons_self hsub_lit
    have h2 := h1.orUnmerge (fs₁ := []) (fs₂ := c.dedup.map fun l => .lit l.1 l.2) (fs₃ := [])
      (by simp)
    have hdep_ds : (DMFormula.or (c.dedup.map fun l => DMFormula.lit l.1 l.2)).depth ≤ d + 1 :=
      (DMFormula.depth_ofClause_le c.dedup).trans (by omega)
    refine ⟨_, h2, by simp,
      List.forall_mem_cons.mpr ⟨by simpa using hdep, List.forall_mem_cons.mpr ⟨hdep_ds,
        List.forall_mem_cons.mpr ⟨hdep_cls, fun _ h => by cases h⟩⟩⟩, ?_⟩
    simp only [PHP.DMFrege.proofSize_cons, PHP.DMFrege.proofSize_nil, DMFormula.ofClause,
      DMFormula.subSize_or, List.nil_append, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hsz_lits, add_zero]
    omega

/-- **Depth-preserving, quadratic-size `Frege → DMFrege` simulation on bounded-width CNF
refutations:** given a depth-`≤ d` Hilbert `Frege` refutation `L` of `Γ.map Clause.toFormula`
where every clause of `Γ` has length at most `W`, produces a depth-`≤ d + 1` `DMFrege` refutation
`L'` of `Γ.map DMFormula.ofClause` with
`PHP.DMFrege.proofSize L' ≤ 65536 * (W + 1) * (proofSize L) ^ 2`.
The width bound `hw` is necessary because `Clause.toFormula` deduplicates repeated literals while
`DMFormula.ofClause` keeps every occurrence in `c`. -/
theorem IsProof.toDMFrege_of_cnf {V : Type*} [DecidableEq V] {Γ : CNF V}
    {L : List (Formula V)} {d W : ℕ}
    (hproof : IsProof (Γ.map Clause.toFormula) L)
    (hbot : (⊥ : Formula V) ∈ L)
    (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d)
    (hw : ∀ c ∈ Γ, c.length ≤ W) :
    ∃ L', PHP.DMFrege.IsProof (Γ.map PHP.DMFormula.ofClause) L' ∧
      .or [] ∈ L' ∧ (∀ f ∈ L', f.depth ≤ d + 1) ∧
      PHP.DMFrege.proofSize L' ≤ 65536 * (W + 1) * (proofSize L) ^ 2 := by
  obtain ⟨M, hM, hmemM, hdepM, hszM⟩ := hproof.toDMFrege hdepth
  obtain ⟨M', hM', hsubM', hdepM', hszM'⟩ := dmFrege_replaceHyps hM hdepM fun δ hδ hδM => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hδ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
    exact dm_ofClause_to_toDM hc (hw c hc) (hdepM _ hδM)
  have hbotM' : DMFormula.or [.or []] ∈ M' := hsubM' _ (hmemM ⊥ hbot)
  have hLpos : 1 ≤ proofSize L := by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Proposition.size) hbot)
    simp only [Formula.size_bot] at this
    exact this
  refine ⟨.or [] :: M', hM'.orMerge (fs₁ := []) (fs₂ := []) (fs₃ := []) hbotM',
    List.mem_cons_self, List.forall_mem_cons.mpr ⟨by simp, hdepM'⟩, ?_⟩
  simp only [PHP.DMFrege.proofSize_cons, DMFormula.subSize_or, List.map_nil, List.sum_nil, add_zero]
  have h1 : 1 ≤ (W + 1) * (proofSize L) ^ 2 := by nlinarith
  nlinarith

end Cslib.Logic.PL.Frege
