/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthPHP
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Logics.Propositional.Frege.ProofState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical `TC⁰`-Frege: soundness, completeness, and exponential separation from `AC⁰`-Frege

This module defines the canonical bounded-depth threshold Frege proof system **`TC⁰`-Frege**
(after [Maciel and Pitassi][MacielPitassi1998] and [Bonet, Pitassi, and Raz]
[BonetPitassiRaz2000]) directly over unbounded-fan-in De Morgan formulas augmented with exact
counting threshold gates `Th_k(f₁, …, fₘ)` (`Cslib.Logic.PL.TCFormula.atLeast`):

1. **Syntax, semantics, and `DMFormula` embedding (`TCFormula`):**
   `TCFormula V` has constructors `.lit`, `.or`, `.and`, and `.atLeast k fs`, with pushed-down
   negation `TCFormula.neg` satisfying `(atLeast k fs).neg = atLeast (fs.length + 1 - k) (fs.map
   neg)` and exact Boolean duality `f.neg.eval σ = !f.eval σ`, syntax-tree size `subSize`, and
   connective depth `depth`. Every `PHP.DMFormula V` embeds via `TCFormula.ofDM` preserving
   semantics, negation, size, and depth.
2. **Proof system (`TC0Frege.IsProof`), soundness, and completeness:**
   Extends `PHP.DMFrege.IsProof` (`excludedMiddle`, `weaken`, `orMerge`, `orUnmerge`, `andIntro`,
   `cut`) with the six standard recursive defining axioms for `atLeast`:
   - `atLeastZero`: `Th₀(fs)`
   - `atLeastNil`: `¬Th_{k+1}([])`
   - `atLeastConsIntroRight`: `Th_{k+1}(fs) → Th_{k+1}(a :: fs)`
   - `atLeastConsIntroLeft`: `a ∧ Th_k(fs) → Th_{k+1}(a :: fs)`
   - `atLeastConsElimHead`: `Th_{k+1}(a :: fs) → Th_{k+1}(fs) ∨ a`
   - `atLeastConsElimTail`: `Th_{k+1}(a :: fs) → Th_{k+1}(fs) ∨ Th_k(fs)`
   Proves soundness (`TC0Frege.IsProof.eval`, `CNF.not_satisfiable_of_tc0frege`), exact embedding
   of `PHP.DMFrege.IsProof` (`PHP.DMFrege.IsProof.toTC0Frege`), linear-line simulation of
   Resolution (`CNF.IsProof.tc0frege`), and completeness on unsatisfiable CNFs
   (`CNF.exists_tc0frege_refutation_iff_not_satisfiable`).
3. **Depth-`3`, polynomial-size `TC⁰`-Frege refutations of `PHP^{n+1}_n` and exponential
   separation `AC⁰-Frege < TC⁰-Frege`:**
   Defines hole-occupancy indicators `occ r j = ⋁_{i < r} p_{i, j}` and proves by induction on
   `r = 0, …, n + 1` that at least `r` holes are occupied (`Th_r(occ r 0, …, occ r (n-1))`),
   reaching a contradiction at `r = n + 1` in **depth `3`** and total symbol size
   `O((n + 1)^5)` (`TC0Frege.pigeonhole_refutableInDepthAndSize`). Combined with
   `PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` (`BoundedDepthPHP.lean`), this
   establishes an **unconditional exponential separation** between bounded-depth `AC⁰`-Frege and
   depth-`3` `TC⁰`-Frege on the exact same `PHP^{n+1}_n` hypotheses
   (`TC0Frege.exponential_separation_from_DMFrege`,
   `TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole`).

## Main definitions

* `Cslib.Logic.PL.TCFormula`: threshold De Morgan formulas with `eval`, `neg`, `subSize`, `depth`,
  `ofDM`, `ofClause`.
* `Cslib.Logic.PL.TC0Frege.IsProof`, `Cslib.Logic.PL.TC0Frege.proofSize`,
  `Cslib.Logic.PL.TC0Frege.RefutableInDepthAndSize`.
* `Cslib.Logic.PL.TC0Frege.phpHypotheses`, `Cslib.Logic.PL.TC0Frege.phpSizeBound`.

## Main results

* `Cslib.Logic.PL.TC0Frege.IsProof.eval`, `Cslib.Logic.PL.CNF.not_satisfiable_of_tc0frege`,
  `Cslib.Logic.PL.CNF.exists_tc0frege_refutation_iff_not_satisfiable`: soundness and completeness.
* `Cslib.Logic.PL.PHP.DMFrege.IsProof.toTC0Frege`: exact embedding of `AC⁰`-Frege into
  `TC⁰`-Frege preserving depth and total symbol size.
* `Cslib.Logic.PL.TC0Frege.pigeonhole_refutableInDepthAndSize`: explicit depth-`3`, `O((n + 1)^5)`
  `TC⁰`-Frege refutation of `PHP^{n+1}_n`.
* `Cslib.Logic.PL.TC0Frege.exponential_separation_from_DMFrege`,
  `Cslib.Logic.PL.TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole`:
  unconditional exponential separation of `TC⁰`-Frege over bounded-depth `AC⁰`-Frege.

## References

* [A. Maciel, T. Pitassi, *Towards lower bounds for bounded-depth Frege proofs with modular
  connectives*][MacielPitassi1998]
* [M. L. Bonet, T. Pitassi, R. Raz, *On interpolation and automatization for Frege systems*]
  [BonetPitassiRaz2000]
* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth
  Frege proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Logic.PL.PHP

/-! ### 1. Threshold De Morgan formulas (`TCFormula`) -/

/-- Unbounded-fan-in De Morgan formulas augmented with exact threshold gates `Th_k(fs)`.
The empty disjunction `.or []` represents `⊥` and the empty conjunction `.and []` represents `⊤`.
`atLeast k fs` holds iff at least `k` formulas in `fs` evaluate to `true`. -/
inductive TCFormula (V : Type*) where
  /-- A literal `(v, true)` (positive) or `(v, false)` (negated). -/
  | lit (v : V) (pos : Bool)
  /-- Unbounded-fan-in disjunction. -/
  | or (fs : List (TCFormula V))
  /-- Unbounded-fan-in conjunction. -/
  | and (fs : List (TCFormula V))
  /-- Threshold gate: at least `k` formulas in `fs` evaluate to `true`. -/
  | atLeast (k : ℕ) (fs : List (TCFormula V))

namespace TCFormula

variable {V : Type*}

mutual
  /-- Structural decidable equality for `TCFormula`. -/
  private def tcDecEq [DecidableEq V] : (a b : TCFormula V) → Decidable (a = b)
    | .lit v₁ p₁, .lit v₂ p₂ =>
      match decEq v₁ v₂, decEq p₁ p₂ with
      | isTrue hv, isTrue hp => isTrue (by subst hv; subst hp; rfl)
      | isFalse hv, _ => isFalse (by intro h; cases h; exact hv rfl)
      | _, isFalse hp => isFalse (by intro h; cases h; exact hp rfl)
    | .or fs₁, .or fs₂ =>
      match tcDecEqList fs₁ fs₂ with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro hEq; cases hEq; exact h rfl)
    | .and fs₁, .and fs₂ =>
      match tcDecEqList fs₁ fs₂ with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro hEq; cases hEq; exact h rfl)
    | .atLeast k₁ fs₁, .atLeast k₂ fs₂ =>
      match decEq k₁ k₂, tcDecEqList fs₁ fs₂ with
      | isTrue hk, isTrue hfs => isTrue (by subst hk; subst hfs; rfl)
      | isFalse hk, _ => isFalse (by intro hEq; cases hEq; exact hk rfl)
      | _, isFalse hfs => isFalse (by intro hEq; cases hEq; exact hfs rfl)
    | .lit _ _, .or _ => isFalse (by intro h; cases h)
    | .lit _ _, .and _ => isFalse (by intro h; cases h)
    | .lit _ _, .atLeast _ _ => isFalse (by intro h; cases h)
    | .or _, .lit _ _ => isFalse (by intro h; cases h)
    | .or _, .and _ => isFalse (by intro h; cases h)
    | .or _, .atLeast _ _ => isFalse (by intro h; cases h)
    | .and _, .lit _ _ => isFalse (by intro h; cases h)
    | .and _, .or _ => isFalse (by intro h; cases h)
    | .and _, .atLeast _ _ => isFalse (by intro h; cases h)
    | .atLeast _ _, .lit _ _ => isFalse (by intro h; cases h)
    | .atLeast _ _, .or _ => isFalse (by intro h; cases h)
    | .atLeast _ _, .and _ => isFalse (by intro h; cases h)

  /-- Structural decidable equality for lists of `TCFormula`s. -/
  private def tcDecEqList [DecidableEq V] : (as bs : List (TCFormula V)) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
      match tcDecEq a b, tcDecEqList as bs with
      | isTrue ha, isTrue has => isTrue (by subst ha; subst has; rfl)
      | isFalse ha, _ => isFalse (by intro h; cases h; exact ha rfl)
      | _, isFalse has => isFalse (by intro h; cases h; exact has rfl)
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
end

private instance [DecidableEq V] : DecidableEq (TCFormula V) := tcDecEq

mutual
  /-- Boolean evaluation of a threshold De Morgan formula. -/
  @[expose] def eval (σ : V → Bool) : TCFormula V → Bool
    | .lit v pos => if pos then σ v else !σ v
    | .or fs => evalAny σ fs
    | .and fs => evalAll σ fs
    | .atLeast k fs => decide (k ≤ countTrue σ fs)

  /-- Disjunctive evaluation of a list of `TCFormula`s. -/
  @[expose] def evalAny (σ : V → Bool) : List (TCFormula V) → Bool
    | [] => false
    | f :: fs => eval σ f || evalAny σ fs

  /-- Conjunctive evaluation of a list of `TCFormula`s. -/
  @[expose] def evalAll (σ : V → Bool) : List (TCFormula V) → Bool
    | [] => true
    | f :: fs => eval σ f && evalAll σ fs

  /-- Number of formulas in a list evaluating to `true` under `σ`. -/
  @[expose] def countTrue (σ : V → Bool) : List (TCFormula V) → ℕ
    | [] => 0
    | f :: fs => (if eval σ f then 1 else 0) + countTrue σ fs
end

@[simp] theorem eval_lit (σ : V → Bool) (v : V) (pos : Bool) :
    (TCFormula.lit v pos).eval σ = if pos then σ v else !σ v := rfl

theorem eval_or (σ : V → Bool) (fs : List (TCFormula V)) :
    (TCFormula.or fs).eval σ = fs.any fun f => f.eval σ := by
  change evalAny σ fs = fs.any (eval σ)
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [evalAny, List.any_cons, ih]

theorem eval_and (σ : V → Bool) (fs : List (TCFormula V)) :
    (TCFormula.and fs).eval σ = fs.all fun f => f.eval σ := by
  change evalAll σ fs = fs.all (eval σ)
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [evalAll, List.all_cons, ih]

theorem eval_atLeast (σ : V → Bool) (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).eval σ = decide (k ≤ countTrue σ fs) := rfl

@[simp] theorem countTrue_nil (σ : V → Bool) : countTrue σ ([] : List (TCFormula V)) = 0 := rfl

@[simp] theorem countTrue_cons (σ : V → Bool) (f : TCFormula V) (fs : List (TCFormula V)) :
    countTrue σ (f :: fs) = (if f.eval σ then 1 else 0) + countTrue σ fs := rfl

theorem countTrue_le_length (σ : V → Bool) (fs : List (TCFormula V)) :
    countTrue σ fs ≤ fs.length := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    simp only [countTrue_cons, List.length_cons]
    cases f.eval σ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

mutual
  /-- Negation pushed down to literals via De Morgan and threshold duality:
  `¬(Th_k(fs)) = Th_{|fs| + 1 - k}(fs.map neg)`. -/
  @[expose] def neg : TCFormula V → TCFormula V
    | .lit v pos => .lit v (!pos)
    | .or fs => .and (negList fs)
    | .and fs => .or (negList fs)
    | .atLeast k fs => .atLeast (fs.length + 1 - k) (negList fs)

  /-- Elementwise negation on a list of `TCFormula`s. -/
  @[expose] def negList : List (TCFormula V) → List (TCFormula V)
    | [] => []
    | f :: fs => neg f :: negList fs
end

private theorem negList_eq_map (fs : List (TCFormula V)) : negList fs = fs.map neg := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [negList, List.map_cons, ih]

@[simp] theorem neg_lit (v : V) (pos : Bool) : (lit v pos).neg = lit v (!pos) := rfl

theorem neg_or (fs : List (TCFormula V)) : (TCFormula.or fs).neg = .and (fs.map neg) :=
  congrArg TCFormula.and (negList_eq_map fs)

theorem neg_and (fs : List (TCFormula V)) : (TCFormula.and fs).neg = .or (fs.map neg) :=
  congrArg TCFormula.or (negList_eq_map fs)

theorem neg_atLeast (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).neg = .atLeast (fs.length + 1 - k) (fs.map neg) :=
  congrArg (TCFormula.atLeast _) (negList_eq_map fs)

mutual
  /-- Exact Boolean duality of `TCFormula.neg`, including all threshold parameters `k : ℕ`. -/
  @[simp] theorem eval_neg (σ : V → Bool) : ∀ f : TCFormula V, f.neg.eval σ = !f.eval σ
    | .lit v pos => by cases pos <;> cases σ v <;> simp [neg, eval]
    | .or fs => evalAll_negList σ fs
    | .and fs => evalAny_negList σ fs
    | .atLeast k fs => by
      have hsum := countTrue_negList_add σ fs
      have hle := countTrue_le_length σ fs
      change decide (fs.length + 1 - k ≤ countTrue σ (negList fs)) =
        !decide (k ≤ countTrue σ fs)
      by_cases hk : k ≤ countTrue σ fs
      · simp only [hk, decide_true, Bool.not_true, decide_eq_false_iff_not]
        omega
      · simp only [hk, decide_false, Bool.not_false, decide_eq_true_eq]
        omega

  private theorem evalAll_negList (σ : V → Bool) :
      ∀ fs : List (TCFormula V), evalAll σ (negList fs) = !evalAny σ fs
    | [] => rfl
    | f :: fs => by
      simp only [negList, evalAll, evalAny, eval_neg σ f, evalAll_negList σ fs, Bool.not_or]

  private theorem evalAny_negList (σ : V → Bool) :
      ∀ fs : List (TCFormula V), evalAny σ (negList fs) = !evalAll σ fs
    | [] => rfl
    | f :: fs => by
      simp only [negList, evalAll, evalAny, eval_neg σ f, evalAny_negList σ fs, Bool.not_and]

  private theorem countTrue_negList_add (σ : V → Bool) :
      ∀ fs : List (TCFormula V), countTrue σ (negList fs) + countTrue σ fs = fs.length
    | [] => rfl
    | f :: fs => by
      have ih := countTrue_negList_add σ fs
      simp only [negList, countTrue, eval_neg σ f, List.length_cons]
      cases f.eval σ <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte] <;> omega
end

mutual
  /-- Syntax-tree size (number of nodes) of a `TCFormula`. -/
  @[expose] def subSize : TCFormula V → ℕ
    | .lit _ _ => 1
    | .or fs => 1 + subSizeList fs
    | .and fs => 1 + subSizeList fs
    | .atLeast _ fs => 1 + subSizeList fs

  /-- Sum of syntax-tree sizes of a list of `TCFormula`s. -/
  @[expose] def subSizeList : List (TCFormula V) → ℕ
    | [] => 0
    | f :: fs => subSize f + subSizeList fs
end

private theorem subSizeList_eq (fs : List (TCFormula V)) :
    subSizeList fs = (fs.map subSize).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [subSizeList, List.map_cons, List.sum_cons, ih]

@[simp] theorem subSize_lit (v : V) (pos : Bool) : (TCFormula.lit v pos).subSize = 1 := rfl

theorem subSize_or (fs : List (TCFormula V)) :
    (TCFormula.or fs).subSize = 1 + (fs.map subSize).sum :=
  congrArg (1 + ·) (subSizeList_eq fs)

theorem subSize_and (fs : List (TCFormula V)) :
    (TCFormula.and fs).subSize = 1 + (fs.map subSize).sum :=
  congrArg (1 + ·) (subSizeList_eq fs)

theorem subSize_atLeast (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).subSize = 1 + (fs.map subSize).sum :=
  congrArg (1 + ·) (subSizeList_eq fs)

theorem subSize_pos (f : TCFormula V) : 0 < f.subSize := by
  cases f <;> simp only [subSize] <;> omega

mutual
  @[simp] theorem subSize_neg : ∀ f : TCFormula V, f.neg.subSize = f.subSize
    | .lit _ _ => rfl
    | .or fs => by simp only [neg, subSize, subSizeList_negList fs]
    | .and fs => by simp only [neg, subSize, subSizeList_negList fs]
    | .atLeast _ fs => by simp only [neg, subSize, subSizeList_negList fs]

  private theorem subSizeList_negList :
      ∀ fs : List (TCFormula V), subSizeList (negList fs) = subSizeList fs
    | [] => rfl
    | f :: fs => by simp only [negList, subSizeList, subSize_neg f, subSizeList_negList fs]
end

mutual
  /-- Connective depth of a `TCFormula` (literals and nullary constants have depth `0`). -/
  @[expose] def depth : TCFormula V → ℕ
    | .lit _ _ => 0
    | .or [] => 0
    | .or (f :: fs) => 1 + listDepth (f :: fs)
    | .and [] => 0
    | .and (f :: fs) => 1 + listDepth (f :: fs)
    | .atLeast _ [] => 0
    | .atLeast _ (f :: fs) => 1 + listDepth (f :: fs)

  /-- Maximum depth of a list of `TCFormula`s. -/
  @[expose] def listDepth : List (TCFormula V) → ℕ
    | [] => 0
    | f :: fs => max (depth f) (listDepth fs)
end

@[simp] theorem depth_lit (v : V) (pos : Bool) : (TCFormula.lit v pos).depth = 0 := rfl

@[simp] theorem depth_or_nil : (TCFormula.or ([] : List (TCFormula V))).depth = 0 := rfl

private theorem listDepth_le_iff {fs : List (TCFormula V)} {k : ℕ} :
    listDepth fs ≤ k ↔ ∀ f ∈ fs, f.depth ≤ k := by
  induction fs with
  | nil => simp [listDepth]
  | cons a l ih => simp [listDepth, ih]

theorem depth_or_le {fs : List (TCFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (TCFormula.or fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp [depth]
  | cons a l =>
    have hl : listDepth (a :: l) ≤ d := listDepth_le_iff.mpr h
    simp only [depth]
    omega

theorem depth_and_le {fs : List (TCFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (TCFormula.and fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp [depth]
  | cons a l =>
    have hl : listDepth (a :: l) ≤ d := listDepth_le_iff.mpr h
    simp only [depth]
    omega

theorem depth_atLeast_le {k : ℕ} {fs : List (TCFormula V)} {d : ℕ}
    (h : ∀ f ∈ fs, f.depth ≤ d) : (TCFormula.atLeast k fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp [depth]
  | cons a l =>
    have hl : listDepth (a :: l) ≤ d := listDepth_le_iff.mpr h
    simp only [depth]
    omega

mutual
  @[simp] theorem depth_neg : ∀ f : TCFormula V, f.neg.depth = f.depth
    | .lit _ _ => rfl
    | .or [] => rfl
    | .or (g :: gs) => by
      simp only [neg, negList, depth, listDepth, depth_neg g, listDepth_negList gs]
    | .and [] => rfl
    | .and (g :: gs) => by
      simp only [neg, negList, depth, listDepth, depth_neg g, listDepth_negList gs]
    | .atLeast _ [] => rfl
    | .atLeast _ (g :: gs) => by
      simp only [neg, negList, depth, listDepth, depth_neg g, listDepth_negList gs]

  private theorem listDepth_negList :
      ∀ fs : List (TCFormula V), listDepth (negList fs) = listDepth fs
    | [] => rfl
    | f :: fs => by simp only [negList, listDepth, depth_neg f, listDepth_negList fs]
end

/-! ### Exact embedding of `DMFormula` and CNF clauses -/

mutual
  /-- Exact embedding of an unbounded-fan-in De Morgan formula (`PHP.DMFormula`) into
  `TCFormula`. -/
  @[expose] def ofDM : DMFormula V → TCFormula V
    | .lit v pos => .lit v pos
    | .or fs => .or (ofDMList fs)
    | .and fs => .and (ofDMList fs)

  /-- Elementwise `ofDM` on a list of De Morgan formulas. -/
  @[expose] def ofDMList : List (DMFormula V) → List (TCFormula V)
    | [] => []
    | f :: fs => ofDM f :: ofDMList fs
end

private theorem ofDMList_eq_map (fs : List (DMFormula V)) : ofDMList fs = fs.map ofDM := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [ofDMList, List.map_cons, ih]

@[simp] theorem ofDM_lit (v : V) (pos : Bool) : ofDM (.lit v pos) = .lit v pos := rfl

theorem ofDM_or (fs : List (DMFormula V)) : ofDM (.or fs) = .or (fs.map ofDM) :=
  congrArg TCFormula.or (ofDMList_eq_map fs)

theorem ofDM_and (fs : List (DMFormula V)) : ofDM (.and fs) = .and (fs.map ofDM) :=
  congrArg TCFormula.and (ofDMList_eq_map fs)

mutual
  @[simp] theorem ofDM_neg : ∀ f : DMFormula V, ofDM f.neg = (ofDM f).neg
    | .lit _ _ => by rw [DMFormula.neg_lit, ofDM_lit, ofDM_lit, neg_lit]
    | .or fs => by
      rw [DMFormula.neg_or, ofDM_and, ofDM_or, neg_or, List.map_map, List.map_map]
      exact congrArg TCFormula.and (ofDM_neg_map fs)
    | .and fs => by
      rw [DMFormula.neg_and, ofDM_or, ofDM_and, neg_and, List.map_map, List.map_map]
      exact congrArg TCFormula.or (ofDM_neg_map fs)

  private theorem ofDM_neg_map :
      ∀ fs : List (DMFormula V), fs.map (ofDM ∘ DMFormula.neg) = fs.map (neg ∘ ofDM)
    | [] => rfl
    | f :: fs => by
      simp only [List.map_cons, Function.comp_apply, ofDM_neg f, ofDM_neg_map fs]
end

mutual
  @[simp] theorem eval_ofDM (σ : V → Bool) : ∀ f : DMFormula V, (ofDM f).eval σ = f.eval σ
    | .lit v pos => by rw [ofDM_lit, eval_lit, DMFormula.eval_lit]
    | .or fs => by
      rw [ofDM_or, eval_or, DMFormula.eval_or]
      exact eval_ofDM_any σ fs
    | .and fs => by
      rw [ofDM_and, eval_and, DMFormula.eval_and]
      exact eval_ofDM_all σ fs

  private theorem eval_ofDM_any (σ : V → Bool) :
      ∀ fs : List (DMFormula V), (fs.map ofDM).any (eval σ) = fs.any (DMFormula.eval σ)
    | [] => rfl
    | f :: fs => by
      simp only [List.map_cons, List.any_cons, eval_ofDM σ f, eval_ofDM_any σ fs]

  private theorem eval_ofDM_all (σ : V → Bool) :
      ∀ fs : List (DMFormula V), (fs.map ofDM).all (eval σ) = fs.all (DMFormula.eval σ)
    | [] => rfl
    | f :: fs => by
      simp only [List.map_cons, List.all_cons, eval_ofDM σ f, eval_ofDM_all σ fs]
end

mutual
  @[simp] theorem subSize_ofDM : ∀ f : DMFormula V, (ofDM f).subSize = f.subSize
    | .lit v pos => by rw [ofDM_lit, subSize_lit, DMFormula.subSize_lit]
    | .or fs => by
      rw [ofDM_or, subSize_or, DMFormula.subSize_or]
      exact congrArg (1 + ·) (subSize_ofDM_sum fs)
    | .and fs => by
      rw [ofDM_and, subSize_and, DMFormula.subSize_and]
      exact congrArg (1 + ·) (subSize_ofDM_sum fs)

  private theorem subSize_ofDM_sum :
      ∀ fs : List (DMFormula V), ((fs.map ofDM).map subSize).sum = (fs.map DMFormula.subSize).sum
    | [] => rfl
    | f :: fs => by
      simp only [List.map_cons, List.sum_cons, subSize_ofDM f, subSize_ofDM_sum fs]
end

mutual
  @[simp] theorem depth_ofDM : ∀ f : DMFormula V, (ofDM f).depth = f.depth
    | .lit v pos => by rw [ofDM_lit, depth_lit, DMFormula.depth_lit]
    | .or [] => by rw [ofDM_or, List.map_nil, depth_or_nil, DMFormula.depth_or_nil]
    | .or (g :: gs) => by
      rw [ofDM_or, List.map_cons, DMFormula.depth_or_cons]
      change 1 + listDepth (ofDM g :: gs.map ofDM) = 1 + DMFormula.listDepth (g :: gs)
      exact congrArg (1 + ·) (listDepth_ofDM (g :: gs))
    | .and [] => by
      rw [ofDM_and, List.map_nil, DMFormula.depth_and_nil]
      rfl
    | .and (g :: gs) => by
      rw [ofDM_and, List.map_cons, DMFormula.depth_and_cons]
      change 1 + listDepth (ofDM g :: gs.map ofDM) = 1 + DMFormula.listDepth (g :: gs)
      exact congrArg (1 + ·) (listDepth_ofDM (g :: gs))

  private theorem listDepth_ofDM :
      ∀ fs : List (DMFormula V), listDepth (fs.map ofDM) = DMFormula.listDepth fs
    | [] => le_antisymm (Nat.zero_le _) (DMFormula.listDepth_le_iff.mpr fun _ h => by cases h)
    | f :: fs =>
      have hdf : (ofDM f).depth = f.depth := depth_ofDM f
      have hdl : listDepth (fs.map ofDM) = DMFormula.listDepth fs := listDepth_ofDM fs
      le_antisymm
        (listDepth_le_iff.mpr fun g hg => by
          obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
          rcases List.mem_cons.mp hh with rfl | hh'
          · rw [hdf]; exact DMFormula.depth_le_listDepth List.mem_cons_self
          · have hsub : (ofDM h).depth ≤ listDepth (fs.map ofDM) :=
              listDepth_le_iff.mp le_rfl _ (List.mem_map_of_mem hh')
            rw [hdl] at hsub
            exact hsub.trans (DMFormula.listDepth_le_iff.mpr fun x hx =>
              DMFormula.depth_le_listDepth (List.mem_cons_of_mem _ hx)))
        (DMFormula.listDepth_le_iff.mpr fun h hh => by
          rcases List.mem_cons.mp hh with rfl | hh'
          · rw [← hdf]; exact listDepth_le_iff.mp le_rfl _ List.mem_cons_self
          · have hsub : h.depth ≤ DMFormula.listDepth fs := DMFormula.depth_le_listDepth hh'
            rw [← hdl] at hsub
            exact hsub.trans (listDepth_le_iff.mpr fun x hx =>
              listDepth_le_iff.mp le_rfl _ (List.mem_cons_of_mem _ hx)))
end

/-- A CNF clause encoded as a depth-`≤ 1` disjunction of `TCFormula` literals. -/
@[expose] def ofClause (c : Clause V) : TCFormula V :=
  .or (c.map fun l => .lit l.1 l.2)

@[simp] theorem eval_ofClause (σ : V → Bool) (c : Clause V) :
    (ofClause c).eval σ = c.eval σ := by
  rw [ofClause, eval_or, Clause.eval, List.any_map]
  congr 1
  funext ⟨v, b⟩
  cases b <;> rfl

theorem depth_ofClause_le (c : Clause V) : (ofClause c).depth ≤ 1 :=
  depth_or_le fun f hf => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hf
    exact le_rfl

theorem subSize_ofClause (c : Clause V) : (ofClause c).subSize = 1 + c.length := by
  rw [ofClause, subSize_or]
  have hsum : ((c.map fun l => (TCFormula.lit l.1 l.2)).map subSize).sum = c.length := by
    induction c with
    | nil => rfl
    | cons l c ih =>
      simp only [List.map_cons, List.sum_cons, subSize_lit, List.length_cons, ih]
      omega
  rw [hsum]

end TCFormula

/-! ### 2. The canonical `TC⁰`-Frege proof system (`TC0Frege`) -/

namespace TC0Frege

variable {V : Type*}

/-- Canonical **threshold Frege (`TC⁰`-Frege)** proof system
[MacielPitassi1998; BonetPitassiRaz2000], listed from the last line to the first.
Extends `PHP.DMFrege.IsProof` with the six recursive defining axioms for `TCFormula.atLeast`. -/
inductive IsProof (Γ : List (TCFormula V)) : List (TCFormula V) → Prop
  /-- The empty proof. -/
  | nil : IsProof Γ []
  /-- A hypothesis from `Γ`. -/
  | hyp {L : List (TCFormula V)} {f : TCFormula V} : IsProof Γ L → f ∈ Γ → IsProof Γ (f :: L)
  /-- Excluded middle axiom `f ∨ ¬f`. -/
  | excludedMiddle {L : List (TCFormula V)} (f : TCFormula V) :
      IsProof Γ L → IsProof Γ (.or [f, f.neg] :: L)
  /-- Arbitrary-arity weakening, permutation, and contraction of a disjunction. -/
  | weaken {L : List (TCFormula V)} {fs gs : List (TCFormula V)} :
      IsProof Γ L → .or fs ∈ L → (∀ x ∈ fs, x ∈ gs) → IsProof Γ (.or gs :: L)
  /-- Merging a nested disjunction `fs₁ ∨ (⋁ fs₂) ∨ fs₃ ⊢ fs₁ ∨ fs₂ ∨ fs₃`. -/
  | orMerge {L : List (TCFormula V)} {fs₁ fs₂ fs₃ : List (TCFormula V)} :
      IsProof Γ L → .or (fs₁ ++ [.or fs₂] ++ fs₃) ∈ L →
      IsProof Γ (.or (fs₁ ++ fs₂ ++ fs₃) :: L)
  /-- Unmerging a disjunction `fs₁ ∨ fs₂ ∨ fs₃ ⊢ fs₁ ∨ (⋁ fs₂) ∨ fs₃`. -/
  | orUnmerge {L : List (TCFormula V)} {fs₁ fs₂ fs₃ : List (TCFormula V)} :
      IsProof Γ L → .or (fs₁ ++ fs₂ ++ fs₃) ∈ L →
      IsProof Γ (.or (fs₁ ++ [.or fs₂] ++ fs₃) :: L)
  /-- Unbounded-fan-in conjunction introduction with arbitrary side disjuncts `fs`. -/
  | andIntro {L : List (TCFormula V)} {fs gs : List (TCFormula V)} :
      IsProof Γ L → (∀ g ∈ gs, .or (g :: fs) ∈ L) →
      IsProof Γ (.or (.and gs :: fs) :: L)
  /-- Cut rule: from `a ∨ fs` and `¬a ∨ gs`, infer `fs ∨ gs`. -/
  | cut {L : List (TCFormula V)} {fs gs : List (TCFormula V)} {a : TCFormula V} :
      IsProof Γ L → .or (a :: fs) ∈ L → .or (a.neg :: gs) ∈ L →
      IsProof Γ (.or (fs ++ gs) :: L)
  /-- Threshold base axiom: `Th₀(fs)` always holds. -/
  | atLeastZero {L : List (TCFormula V)} (fs : List (TCFormula V)) :
      IsProof Γ L → IsProof Γ (.or [.atLeast 0 fs] :: L)
  /-- Threshold base axiom: `¬Th_{k+1}([])` always holds. -/
  | atLeastNil {L : List (TCFormula V)} (k : ℕ) :
      IsProof Γ L → IsProof Γ (.or [(TCFormula.atLeast (k + 1) []).neg] :: L)
  /-- Threshold recursive intro: `Th_{k+1}(fs) → Th_{k+1}(a :: fs)`. -/
  | atLeastConsIntroRight {L : List (TCFormula V)} (k : ℕ) (a : TCFormula V)
      (fs : List (TCFormula V)) :
      IsProof Γ L →
      IsProof Γ (.or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)] :: L)
  /-- Threshold recursive intro: `a ∧ Th_k(fs) → Th_{k+1}(a :: fs)`. -/
  | atLeastConsIntroLeft {L : List (TCFormula V)} (k : ℕ) (a : TCFormula V)
      (fs : List (TCFormula V)) :
      IsProof Γ L →
      IsProof Γ (.or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)] :: L)
  /-- Threshold recursive elim (head): `Th_{k+1}(a :: fs) → Th_{k+1}(fs) ∨ a`. -/
  | atLeastConsElimHead {L : List (TCFormula V)} (k : ℕ) (a : TCFormula V)
      (fs : List (TCFormula V)) :
      IsProof Γ L →
      IsProof Γ (.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, a] :: L)
  /-- Threshold recursive elim (tail): `Th_{k+1}(a :: fs) → Th_{k+1}(fs) ∨ Th_k(fs)`. -/
  | atLeastConsElimTail {L : List (TCFormula V)} (k : ℕ) (a : TCFormula V)
      (fs : List (TCFormula V)) :
      IsProof Γ L →
      IsProof Γ
        (.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, .atLeast k fs] :: L)

/-- Total symbol size (sum of `TCFormula.subSize`) of a `TC0Frege` proof. -/
@[expose] def proofSize (L : List (TCFormula V)) : ℕ :=
  (L.map TCFormula.subSize).sum

@[simp] theorem proofSize_nil : proofSize ([] : List (TCFormula V)) = 0 := rfl

@[simp] theorem proofSize_cons (f : TCFormula V) (L : List (TCFormula V)) :
    proofSize (f :: L) = f.subSize + proofSize L := rfl

@[simp] theorem proofSize_append (L₁ L₂ : List (TCFormula V)) :
    proofSize (L₁ ++ L₂) = proofSize L₁ + proofSize L₂ := by
  simp [proofSize, List.map_append, List.sum_append]

/-- `Γ` has a `TC⁰`-Frege refutation of depth at most `d` and total symbol size at most `s`. -/
@[expose] def RefutableInDepthAndSize (Γ : List (TCFormula V)) (d s : ℕ) : Prop :=
  ∃ L, IsProof Γ L ∧ .or [] ∈ L ∧ (∀ f ∈ L, f.depth ≤ d) ∧ proofSize L ≤ s

theorem RefutableInDepthAndSize.mono {Γ : List (TCFormula V)} {d d' s s' : ℕ}
    (h : RefutableInDepthAndSize Γ d s) (hd : d ≤ d') (hs : s ≤ s') :
    RefutableInDepthAndSize Γ d' s' := by
  obtain ⟨L, hL, href, hdep, hsz⟩ := h
  exact ⟨L, hL, href, fun f hf => (hdep f hf).trans hd, hsz.trans hs⟩

private theorem eval_atLeastConsIntroRight (σ : V → Bool) (k : ℕ) (a : TCFormula V)
    (fs : List (TCFormula V)) :
    (TCFormula.or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)]).eval σ =
      true := by
  simp only [TCFormula.eval_or, List.any_cons, List.any_nil, Bool.or_false,
    TCFormula.eval_neg, TCFormula.eval_atLeast, TCFormula.countTrue_cons]
  by_cases h1 : k + 1 ≤ TCFormula.countTrue σ fs
  · have h2 : k + 1 ≤ (if a.eval σ then 1 else 0) + TCFormula.countTrue σ fs := by omega
    simp [h1, h2]
  · simp [h1]

private theorem eval_atLeastConsIntroLeft (σ : V → Bool) (k : ℕ) (a : TCFormula V)
    (fs : List (TCFormula V)) :
    (TCFormula.or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)]).eval σ =
      true := by
  simp only [TCFormula.eval_or, List.any_cons, List.any_nil, Bool.or_false,
    TCFormula.eval_neg, TCFormula.eval_atLeast, TCFormula.countTrue_cons]
  by_cases ha : a.eval σ = true
  · by_cases h1 : k ≤ TCFormula.countTrue σ fs
    · have h2 : k + 1 ≤ 1 + TCFormula.countTrue σ fs := by omega
      simp [ha, h1, h2]
    · simp [ha, h1]
  · simp [ha]

private theorem eval_atLeastConsElimHead (σ : V → Bool) (k : ℕ) (a : TCFormula V)
    (fs : List (TCFormula V)) :
    (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, a]).eval σ =
      true := by
  simp only [TCFormula.eval_or, List.any_cons, List.any_nil, Bool.or_false,
    TCFormula.eval_neg, TCFormula.eval_atLeast, TCFormula.countTrue_cons]
  by_cases ha : a.eval σ = true
  · simp [ha]
  · by_cases h1 : k + 1 ≤ TCFormula.countTrue σ fs <;> simp [ha, h1]

private theorem eval_atLeastConsElimTail (σ : V → Bool) (k : ℕ) (a : TCFormula V)
    (fs : List (TCFormula V)) :
    (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs,
      .atLeast k fs]).eval σ = true := by
  simp only [TCFormula.eval_or, List.any_cons, List.any_nil, Bool.or_false,
    TCFormula.eval_neg, TCFormula.eval_atLeast, TCFormula.countTrue_cons]
  by_cases h1 : k ≤ TCFormula.countTrue σ fs
  · simp [h1]
  · have h2 : ¬ (k + 1 ≤ (if a.eval σ then 1 else 0) + TCFormula.countTrue σ fs) := by
      cases a.eval σ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    simp [h1, h2]

/-- **Soundness of `TC⁰`-Frege**: under any assignment satisfying every hypothesis in `Γ`, every
line of a `TC0Frege.IsProof Γ L` evaluates to `true`. -/
theorem IsProof.eval {Γ L : List (TCFormula V)} (h : IsProof Γ L) {σ : V → Bool}
    (hσ : ∀ γ ∈ Γ, γ.eval σ = true) : ∀ f ∈ L, f.eval σ = true := by
  induction h with
  | nil =>
    intro _ hm
    cases hm
  | hyp _ hγ ih =>
    intro f hf
    exact (List.mem_cons.mp hf).elim (fun h => h ▸ hσ _ hγ) (ih f)
  | excludedMiddle g _ ih =>
    intro f hf
    refine (List.mem_cons.mp hf).elim (fun h => h ▸ ?_) (ih f)
    rw [TCFormula.eval_or]
    cases hg : g.eval σ <;> simp [hg]
  | weaken _ hmem hsub ih =>
    intro f hf
    refine (List.mem_cons.mp hf).elim (fun h => h ▸ ?_) (ih f)
    have hp := ih _ hmem
    rw [TCFormula.eval_or, List.any_eq_true] at hp ⊢
    obtain ⟨x, hx, hxe⟩ := hp
    exact ⟨x, hsub x hx, hxe⟩
  | orMerge _ hmem ih =>
    intro f hf
    refine (List.mem_cons.mp hf).elim (fun h => h ▸ ?_) (ih f)
    have hp := ih _ hmem
    rw [TCFormula.eval_or, List.any_eq_true] at hp ⊢
    obtain ⟨x, hx, hxe⟩ := hp
    simp only [List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with (h1 | rfl) | h3
    · exact ⟨x, Or.inl (Or.inl h1), hxe⟩
    · rw [TCFormula.eval_or, List.any_eq_true] at hxe
      obtain ⟨y, hy, hye⟩ := hxe
      exact ⟨y, Or.inl (Or.inr hy), hye⟩
    · exact ⟨x, Or.inr h3, hxe⟩
  | orUnmerge _ hmem ih =>
    intro f hf
    refine (List.mem_cons.mp hf).elim (fun h => h ▸ ?_) (ih f)
    have hp := ih _ hmem
    rw [TCFormula.eval_or, List.any_eq_true] at hp ⊢
    obtain ⟨x, hx, hxe⟩ := hp
    simp only [List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with (h1 | h2) | h3
    · exact ⟨x, Or.inl (Or.inl h1), hxe⟩
    · exact ⟨.or _, Or.inl (Or.inr rfl), by
        rw [TCFormula.eval_or, List.any_eq_true]
        exact ⟨x, h2, hxe⟩⟩
    · exact ⟨x, Or.inr h3, hxe⟩
  | @andIntro L₀ fs gs _ hprem ih =>
    intro f hf
    refine (List.mem_cons.mp hf).elim (fun h => h ▸ ?_) (ih f)
    rw [TCFormula.eval_or, List.any_eq_true]
    by_cases hfs : ∃ x ∈ fs, x.eval σ = true
    · obtain ⟨x, hx, hxe⟩ := hfs
      exact ⟨x, List.mem_cons_of_mem _ hx, hxe⟩
    · refine ⟨.and gs, List.mem_cons_self, ?_⟩
      rw [TCFormula.eval_and, List.all_eq_true]
      intro g hg
      have hp := ih _ (hprem g hg)
      rw [TCFormula.eval_or, List.any_eq_true] at hp
      obtain ⟨x, hx, hxe⟩ := hp
      exact (List.mem_cons.mp hx).elim (fun hx => hx ▸ hxe) fun hxfs => absurd ⟨x, hxfs, hxe⟩ hfs
  | @cut L₀ fs gs a _ h1 h2 ih =>
    intro f hf
    refine (List.mem_cons.mp hf).elim (fun h => h ▸ ?_) (ih f)
    have hp1 := ih _ h1
    have hp2 := ih _ h2
    rw [TCFormula.eval_or, List.any_eq_true] at hp1 hp2 ⊢
    cases ha : a.eval σ
    · obtain ⟨x, hx, hxe⟩ := hp1
      rcases List.mem_cons.mp hx with rfl | hxfs
      · simp [ha] at hxe
      · exact ⟨x, List.mem_append_left _ hxfs, hxe⟩
    · obtain ⟨x, hx, hxe⟩ := hp2
      rcases List.mem_cons.mp hx with rfl | hxgs
      · simp [ha] at hxe
      · exact ⟨x, List.mem_append_right _ hxgs, hxe⟩
  | atLeastZero fs _ ih =>
    intro f hf
    refine (List.mem_cons.mp hf).elim (fun h => h ▸ ?_) (ih f)
    simp [TCFormula.eval_or, TCFormula.eval_atLeast]
  | atLeastNil k _ ih =>
    intro f hf
    refine (List.mem_cons.mp hf).elim (fun h => h ▸ ?_) (ih f)
    simp [TCFormula.eval_or, TCFormula.eval_neg, TCFormula.eval_atLeast]
  | atLeastConsIntroRight k a fs _ ih =>
    intro f hf
    exact (List.mem_cons.mp hf).elim (fun h => h ▸ eval_atLeastConsIntroRight σ k a fs) (ih f)
  | atLeastConsIntroLeft k a fs _ ih =>
    intro f hf
    exact (List.mem_cons.mp hf).elim (fun h => h ▸ eval_atLeastConsIntroLeft σ k a fs) (ih f)
  | atLeastConsElimHead k a fs _ ih =>
    intro f hf
    exact (List.mem_cons.mp hf).elim (fun h => h ▸ eval_atLeastConsElimHead σ k a fs) (ih f)
  | atLeastConsElimTail k a fs _ ih =>
    intro f hf
    exact (List.mem_cons.mp hf).elim (fun h => h ▸ eval_atLeastConsElimTail σ k a fs) (ih f)

/-- A `TC⁰`-Frege refutation of `Γ` rules out any assignment satisfying every formula of `Γ`. -/
theorem RefutableInDepthAndSize.not_exists_eval {Γ : List (TCFormula V)} {d s : ℕ}
    (h : RefutableInDepthAndSize Γ d s) :
    ¬ ∃ σ : V → Bool, ∀ γ ∈ Γ, γ.eval σ = true := by
  rintro ⟨σ, hσ⟩
  obtain ⟨L, hL, hbot, -, -⟩ := h
  have := hL.eval hσ (.or []) hbot
  simp [TCFormula.eval_or] at this

/-- Two `TC0Frege` proofs from the same hypotheses can be stacked. -/
theorem IsProof.append {Γ L M : List (TCFormula V)} (hL : IsProof Γ L) (hM : IsProof Γ M) :
    IsProof Γ (M ++ L) := by
  induction hM with
  | nil => exact hL
  | hyp _ hγ ih => exact ih.hyp hγ
  | excludedMiddle f _ ih => exact ih.excludedMiddle f
  | weaken _ hmem hsub ih => exact ih.weaken (List.mem_append_left L hmem) hsub
  | orMerge _ hmem ih => exact ih.orMerge (List.mem_append_left L hmem)
  | orUnmerge _ hmem ih => exact ih.orUnmerge (List.mem_append_left L hmem)
  | andIntro _ hprem ih => exact ih.andIntro fun g hg => List.mem_append_left L (hprem g hg)
  | cut _ h1 h2 ih => exact ih.cut (List.mem_append_left L h1) (List.mem_append_left L h2)
  | atLeastZero fs _ ih => exact ih.atLeastZero fs
  | atLeastNil k _ ih => exact ih.atLeastNil k
  | atLeastConsIntroRight k a fs _ ih => exact ih.atLeastConsIntroRight k a fs
  | atLeastConsIntroLeft k a fs _ ih => exact ih.atLeastConsIntroLeft k a fs
  | atLeastConsElimHead k a fs _ ih => exact ih.atLeastConsElimHead k a fs
  | atLeastConsElimTail k a fs _ ih => exact ih.atLeastConsElimTail k a fs

/-- `TC0Frege` proofs are monotone in their hypotheses. -/
theorem IsProof.mono {Γ Γ' L : List (TCFormula V)} (h : IsProof Γ L) (hsub : Γ ⊆ Γ') :
    IsProof Γ' L := by
  induction h with
  | nil => exact .nil
  | hyp _ hγ ih => exact ih.hyp (hsub hγ)
  | excludedMiddle f _ ih => exact ih.excludedMiddle f
  | weaken _ hmem hsub' ih => exact ih.weaken hmem hsub'
  | orMerge _ hmem ih => exact ih.orMerge hmem
  | orUnmerge _ hmem ih => exact ih.orUnmerge hmem
  | andIntro _ hprem ih => exact ih.andIntro hprem
  | cut _ h1 h2 ih => exact ih.cut h1 h2
  | atLeastZero fs _ ih => exact ih.atLeastZero fs
  | atLeastNil k _ ih => exact ih.atLeastNil k
  | atLeastConsIntroRight k a fs _ ih => exact ih.atLeastConsIntroRight k a fs
  | atLeastConsIntroLeft k a fs _ ih => exact ih.atLeastConsIntroLeft k a fs
  | atLeastConsElimHead k a fs _ ih => exact ih.atLeastConsElimHead k a fs
  | atLeastConsElimTail k a fs _ ih => exact ih.atLeastConsElimTail k a fs

end TC0Frege

/-! ### Exact embedding of `AC⁰`-Frege (`PHP.DMFrege`) into `TC⁰`-Frege -/

/-- **Exact embedding `AC⁰-Frege ⊆ TC⁰-Frege`**: every unbounded-fan-in De Morgan `DMFrege` proof
embeds line-for-line into `TC0Frege` with identical depth and identical total symbol size. -/
theorem PHP.DMFrege.IsProof.toTC0Frege {V : Type*} {Γ L : List (DMFormula V)}
    (h : PHP.DMFrege.IsProof Γ L) :
    TC0Frege.IsProof (Γ.map TCFormula.ofDM) (L.map TCFormula.ofDM) := by
  induction h with
  | nil => exact .nil
  | hyp _ hγ ih => exact ih.hyp (List.mem_map_of_mem hγ)
  | excludedMiddle f _ ih =>
    simpa only [List.map_cons, TCFormula.ofDM_or, List.map_nil, TCFormula.ofDM_neg] using
      ih.excludedMiddle (TCFormula.ofDM f)
  | @weaken L₀ fs gs _ hmem hsub ih =>
    have hmem' : TCFormula.or (fs.map TCFormula.ofDM) ∈ L₀.map TCFormula.ofDM := by
      simpa only [TCFormula.ofDM_or] using List.mem_map_of_mem (f := TCFormula.ofDM) hmem
    have hsub' : ∀ x ∈ fs.map TCFormula.ofDM, x ∈ gs.map TCFormula.ofDM := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (hsub y hy)
    simpa only [List.map_cons, TCFormula.ofDM_or] using ih.weaken hmem' hsub'
  | @orMerge L₀ fs₁ fs₂ fs₃ _ hmem ih =>
    have hmem' :
        TCFormula.or (fs₁.map TCFormula.ofDM ++ [.or (fs₂.map TCFormula.ofDM)] ++
          fs₃.map TCFormula.ofDM) ∈ L₀.map TCFormula.ofDM := by
      simpa only [TCFormula.ofDM_or, List.map_append, List.map_cons, List.map_nil] using
        List.mem_map_of_mem (f := TCFormula.ofDM) hmem
    simpa only [List.map_cons, TCFormula.ofDM_or, List.map_append] using ih.orMerge hmem'
  | @orUnmerge L₀ fs₁ fs₂ fs₃ _ hmem ih =>
    have hmem' :
        TCFormula.or (fs₁.map TCFormula.ofDM ++ fs₂.map TCFormula.ofDM ++
          fs₃.map TCFormula.ofDM) ∈ L₀.map TCFormula.ofDM := by
      simpa only [TCFormula.ofDM_or, List.map_append] using
        List.mem_map_of_mem (f := TCFormula.ofDM) hmem
    simpa only [List.map_cons, TCFormula.ofDM_or, List.map_append, List.map_cons,
      List.map_nil] using ih.orUnmerge hmem'
  | @andIntro L₀ fs gs _ hprem ih =>
    have hprem' : ∀ g ∈ gs.map TCFormula.ofDM,
        TCFormula.or (g :: fs.map TCFormula.ofDM) ∈ L₀.map TCFormula.ofDM := fun g hg => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
      simpa only [TCFormula.ofDM_or, List.map_cons] using
        List.mem_map_of_mem (f := TCFormula.ofDM) (hprem y hy)
    simpa only [List.map_cons, TCFormula.ofDM_or, TCFormula.ofDM_and] using ih.andIntro hprem'
  | @cut L₀ fs gs a _ h1 h2 ih =>
    have h1' :
        TCFormula.or (TCFormula.ofDM a :: fs.map TCFormula.ofDM) ∈ L₀.map TCFormula.ofDM := by
      simpa only [TCFormula.ofDM_or, List.map_cons] using
        List.mem_map_of_mem (f := TCFormula.ofDM) h1
    have h2' :
        TCFormula.or ((TCFormula.ofDM a).neg :: gs.map TCFormula.ofDM) ∈ L₀.map TCFormula.ofDM := by
      simpa only [TCFormula.ofDM_or, List.map_cons, TCFormula.ofDM_neg] using
        List.mem_map_of_mem (f := TCFormula.ofDM) h2
    simpa only [List.map_cons, TCFormula.ofDM_or, List.map_append] using ih.cut h1' h2'

@[simp] theorem TC0Frege.proofSize_map_ofDM {V : Type*} (L : List (DMFormula V)) :
    TC0Frege.proofSize (L.map TCFormula.ofDM) = PHP.DMFrege.proofSize L := by
  simp [TC0Frege.proofSize, PHP.DMFrege.proofSize, List.map_map, Function.comp_def]

/-! ### CNF soundness, Resolution simulation, and completeness of `TC⁰`-Frege -/

section CNFCompleteness

variable {V : Type*}

/-- **CNF refutation soundness for `TC⁰`-Frege**: if `φ.map TCFormula.ofClause` is refutable in
`TC⁰`-Frege, then `φ` is unsatisfiable. -/
theorem CNF.not_satisfiable_of_tc0frege {φ : CNF V} {d s : ℕ}
    (h : TC0Frege.RefutableInDepthAndSize (φ.map TCFormula.ofClause) d s) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  refine h.not_exists_eval ⟨σ, fun γ hγ => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
  rw [TCFormula.eval_ofClause]
  exact (CNF.eval_eq_true_iff σ φ).1 hσ c hc

/-- **Depth-`1` simulation of Resolution in `TC⁰`-Frege**: every resolution proof `ls` from `φ`
compiles into a depth-`1` `TC⁰`-Frege proof containing `TCFormula.ofClause c` for every `c ∈ ls`. -/
theorem CNF.IsProof.tc0frege [DecidableEq V] {φ : CNF V} {ls : List (Clause V)} (h : φ.IsProof ls) :
    ∃ L, TC0Frege.IsProof (φ.map TCFormula.ofClause) L ∧
      (∀ c ∈ ls, TCFormula.ofClause c ∈ L) ∧ (∀ f ∈ L, f.depth ≤ 1) := by
  induction h with
  | nil =>
    refine ⟨[], .nil, ?_, ?_⟩
    · intro _ hc; cases hc
    · intro _ hf; cases hf
  | @mem ls c _ hc ih =>
    obtain ⟨L, hL, hmem, hdep⟩ := ih
    refine ⟨TCFormula.ofClause c :: L, hL.hyp (List.mem_map_of_mem hc), fun c' hc' => ?_,
      fun f hf => ?_⟩
    · rcases List.mem_cons.mp hc' with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem c' h')
    · rcases List.mem_cons.mp hf with rfl | h'
      · exact TCFormula.depth_ofClause_le c
      · exact hdep f h'
  | @resolvent ls c₁ c₂ v _ hc₁ hc₂ _ _ ih =>
    obtain ⟨L, hL, hmem, hdep⟩ := ih
    let R : List (TCFormula V) := (c₁.resolvent c₂ v).map fun l => .lit l.1 l.2
    have hRdep : ∀ x ∈ R, x.depth ≤ 0 := fun x hx => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
      exact le_rfl
    have hsub (b : Bool) {c : Clause V}
        (hmem_res : ∀ l ∈ c, l ≠ (v, b) → l ∈ c₁.resolvent c₂ v) :
        ∀ x ∈ c.map (fun l => TCFormula.lit l.1 l.2),
          x ∈ TCFormula.lit v b :: R := fun x hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      by_cases hlv : l = (v, b)
      · subst hlv; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hmem_res l hl hlv, rfl⟩)
    have hsub1 := hsub true fun l hl hlv => Clause.mem_resolvent.mpr (Or.inl ⟨hl, hlv⟩)
    have hsub2 := hsub false fun l hl hlv => Clause.mem_resolvent.mpr (Or.inr ⟨hl, hlv⟩)
    let L₁ : List (TCFormula V) := .or (.lit v true :: R) :: L
    have hL₁ : TC0Frege.IsProof (φ.map TCFormula.ofClause) L₁ :=
      hL.weaken (hmem c₁ hc₁) hsub1
    let L₂ : List (TCFormula V) := .or (.lit v false :: R) :: L₁
    have hL₂ : TC0Frege.IsProof (φ.map TCFormula.ofClause) L₂ :=
      hL₁.weaken (List.mem_cons_of_mem _ (hmem c₂ hc₂)) hsub2
    let L₃ : List (TCFormula V) := .or (R ++ R) :: L₂
    have hL₃ : TC0Frege.IsProof (φ.map TCFormula.ofClause) L₃ :=
      hL₂.cut (a := .lit v true) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    let L₄ : List (TCFormula V) := .or R :: L₃
    have hL₄ : TC0Frege.IsProof (φ.map TCFormula.ofClause) L₄ :=
      hL₃.weaken List.mem_cons_self fun x hx => by
        rcases List.mem_append.mp hx with h | h <;> exact h
    refine ⟨L₄, hL₄, fun c' hc' => ?_, fun f hf => ?_⟩
    · rcases List.mem_cons.mp hc' with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem c' h'))))
    · simp only [L₄, L₃, L₂, L₁, List.mem_cons] at hf
      rcases hf with rfl | rfl | rfl | rfl | hLmem
      · exact TCFormula.depth_or_le hRdep
      · exact TCFormula.depth_or_le fun x hx => by
          rcases List.mem_append.mp hx with h | h <;> exact hRdep x h
      · exact TCFormula.depth_or_le fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · exact le_rfl
          · exact hRdep x h
      · exact TCFormula.depth_or_le fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · exact le_rfl
          · exact hRdep x h
      · exact hdep f hLmem

/-- **Soundness and completeness of `TC⁰`-Frege on CNFs**: `φ.map TCFormula.ofClause` has a
`TC⁰`-Frege refutation (even of depth `1`) iff `φ` is unsatisfiable. -/
theorem CNF.exists_tc0frege_refutation_iff_not_satisfiable {φ : CNF V} :
    (∃ d s, TC0Frege.RefutableInDepthAndSize (φ.map TCFormula.ofClause) d s) ↔
      ¬ φ.Satisfiable := by
  classical
  refine ⟨fun ⟨_, _, h⟩ => CNF.not_satisfiable_of_tc0frege h, fun h => ?_⟩
  obtain ⟨s, ls, hls, hnil, -⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.mpr h
  obtain ⟨L, hL, hmem, hdep⟩ := hls.tc0frege
  exact ⟨1, TC0Frege.proofSize L, L, hL, hmem [] hnil, hdep, le_rfl⟩

end CNFCompleteness

/-! ### 3. Depth-`3`, polynomial-size `TC⁰`-Frege refutations of `PHP^{n+1}_n` -/

namespace TC0Frege

/-- Pigeonhole hypotheses `PHP^{n+1}_n` in `TCFormula`, matching
`(CNF.pigeonhole (n + 1) n).map DMFormula.ofClause` and
`(CNF.pigeonhole (n + 1) n).map TCFormula.ofClause`. -/
@[expose] def phpHypotheses (n : ℕ) : List (TCFormula (Fin (n + 1) × Fin n)) :=
  ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause).map TCFormula.ofDM

/-- Exact coincidence of `TC0Frege.phpHypotheses n` with the CNF clause encoding
`(CNF.pigeonhole (n + 1) n).map TCFormula.ofClause`. -/
theorem phpHypotheses_eq_map_ofClause (n : ℕ) :
    phpHypotheses n = (CNF.pigeonhole (n + 1) n).map TCFormula.ofClause := by
  simp only [phpHypotheses, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp [Function.comp_def, DMFormula.ofClause, TCFormula.ofDM_or, List.map_map, TCFormula.ofClause]

theorem mem_phpHypotheses {n : ℕ} {f : TCFormula (Fin (n + 1) × Fin n)} :
    f ∈ phpHypotheses n ↔
      (∃ i : Fin (n + 1), f = .or ((List.finRange n).map fun j => .lit (i, j) true)) ∨
      (∃ (i i' : Fin (n + 1)) (j : Fin n),
        i < i' ∧ f = .or [.lit (i, j) false, .lit (i', j) false]) := by
  rw [phpHypotheses_eq_map_ofClause, List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases CNF.mem_pigeonhole.mp hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
    · exact Or.inl ⟨i, by simp [TCFormula.ofClause, CNF.pigeonClause, List.map_map,
        Function.comp_def]⟩
    · exact Or.inr ⟨i, i', j, hii', by simp [TCFormula.ofClause, CNF.holeClause]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩)
    · refine ⟨CNF.pigeonClause n i, CNF.mem_pigeonhole.mpr (Or.inl ⟨i, rfl⟩), ?_⟩
      simp [TCFormula.ofClause, CNF.pigeonClause, List.map_map, Function.comp_def]
    · refine ⟨CNF.holeClause i i' j, CNF.mem_pigeonhole.mpr (Or.inr ⟨i, i', j, hii', rfl⟩), ?_⟩
      simp [TCFormula.ofClause, CNF.holeClause]

section PHPRefutation

variable {V : Type*}

/-- A tracked depth-bounded `TC0Frege` proof state for modular refutation construction. -/
private abbrev DepthProof (Γ : List (TCFormula V)) (d : ℕ) :=
  DepthProofState IsProof TCFormula.depth proofSize Γ d

/-- Helper: weaken a disjunction already in `st` to a target disjunction `gs`, adding one line. -/
private theorem step_weaken {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {fs gs : List (TCFormula V)} (hmem : .or fs ∈ st.lines) (hsub : ∀ x ∈ fs, x ∈ gs)
    (hd : (TCFormula.or gs).depth ≤ d) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or gs).subSize ∧ .or gs ∈ st'.lines :=
  let st' := st.push (.or gs) (st.proof.weaken hmem hsub) hd
  ⟨st', st.extends_push _ _ _ rfl, List.mem_cons_self⟩

/-- Helper: cut two disjunctions already in `st`, adding one line. -/
private theorem step_cut {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {a : TCFormula V} {fs gs : List (TCFormula V)}
    (h1 : .or (a :: fs) ∈ st.lines) (h2 : .or (a.neg :: gs) ∈ st.lines)
    (hd : (TCFormula.or (fs ++ gs)).depth ≤ d) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or (fs ++ gs)).subSize ∧
      .or (fs ++ gs) ∈ st'.lines :=
  let st' := st.push (.or (fs ++ gs)) (st.proof.cut h1 h2) hd
  ⟨st', st.extends_push _ _ _ rfl, List.mem_cons_self⟩

private theorem subSize_or_nil : (TCFormula.or ([] : List (TCFormula V))).subSize = 1 := rfl

private theorem subSize_or_cons (a : TCFormula V) (as : List (TCFormula V)) :
    (TCFormula.or (a :: as)).subSize = a.subSize + (TCFormula.or as).subSize := by
  simp only [TCFormula.subSize_or, List.map_cons, List.sum_cons]
  omega

private theorem subSize_atLeast_eq_or (m : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast m fs).subSize = (TCFormula.or fs).subSize := by
  simp only [TCFormula.subSize_atLeast, TCFormula.subSize_or]

private theorem subSize_atLeast_cons (m : ℕ) (a : TCFormula V) (as : List (TCFormula V)) :
    (TCFormula.atLeast m (a :: as)).subSize = a.subSize + (TCFormula.or as).subSize := by
  rw [subSize_atLeast_eq_or, subSize_or_cons]

private theorem depth_or_le_of_add_one_le {fs : List (TCFormula V)} {d : ℕ}
    (h : ∀ x ∈ fs, x.depth + 1 ≤ d) : (TCFormula.or fs).depth ≤ d := by
  cases d with
  | zero =>
    cases fs with
    | nil => exact le_rfl
    | cons x _ =>
      have := h x List.mem_cons_self
      omega
  | succ d' =>
    exact TCFormula.depth_or_le fun x hx => by
      have := h x hx
      omega

private theorem depth_atLeast_cons_le {m : ℕ} {a : TCFormula V} {as : List (TCFormula V)}
    (ha : a.depth ≤ 1) (has : ∀ x ∈ as, x.depth ≤ 1) :
    (TCFormula.atLeast m (a :: as)).depth ≤ 2 :=
  TCFormula.depth_atLeast_le fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact has x hx

private theorem step_atLeastZero {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {fs : List (TCFormula V)} (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (TCFormula.or [.atLeast 0 fs]).subSize ∧
      .or [.atLeast 0 fs] ∈ st'.lines := by
  have hd : (TCFormula.or [.atLeast 0 fs]).depth ≤ 3 :=
    TCFormula.depth_or_le fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact TCFormula.depth_atLeast_le hfs
  exact ⟨st.push _ (st.proof.atLeastZero fs) hd, st.extends_push _ _ _ rfl, List.mem_cons_self⟩

private theorem step_atLeastNil {Γ : List (TCFormula V)} (st : DepthProof Γ 3) (k : ℕ) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' 2 ∧ .or [(TCFormula.atLeast (k + 1) []).neg] ∈ st'.lines := by
  have hd : (TCFormula.or [(TCFormula.atLeast (k + 1) []).neg] : TCFormula V).depth ≤ 3 := by
    simp [TCFormula.depth, TCFormula.listDepth, TCFormula.depth_neg]
  have hsz : (TCFormula.or [(TCFormula.atLeast (k + 1) []).neg] : TCFormula V).subSize = 2 := by
    simp [TCFormula.subSize_or, TCFormula.subSize_atLeast]
  exact ⟨st.push _ (st.proof.atLeastNil k) hd,
    (st.extends_push _ _ _ rfl).mono (le_of_eq hsz), List.mem_cons_self⟩

private theorem step_atLeastConsIntroRight {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k : ℕ) {a : TCFormula V} {fs : List (TCFormula V)}
    (ha : a.depth ≤ 1) (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)] ∈ st'.lines := by
  have hd :
      (TCFormula.or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)]).depth ≤ 3 :=
    TCFormula.depth_or_le fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [TCFormula.depth_neg]
        exact TCFormula.depth_atLeast_le hfs
      · exact depth_atLeast_cons_le ha hfs
  exact ⟨st.push _ (st.proof.atLeastConsIntroRight k a fs) hd,
    st.extends_push _ _ _ rfl, List.mem_cons_self⟩

private theorem step_atLeastConsIntroLeft {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k : ℕ) {a : TCFormula V} {fs : List (TCFormula V)}
    (ha : a.depth ≤ 1) (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)]).subSize ∧
      .or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)] ∈ st'.lines := by
  have hd :
      (TCFormula.or [a.neg, (TCFormula.atLeast k fs).neg,
        .atLeast (k + 1) (a :: fs)]).depth ≤ 3 :=
    TCFormula.depth_or_le fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [TCFormula.depth_neg]
        omega
      · rw [TCFormula.depth_neg]
        exact TCFormula.depth_atLeast_le hfs
      · exact depth_atLeast_cons_le ha hfs
  exact ⟨st.push _ (st.proof.atLeastConsIntroLeft k a fs) hd,
    st.extends_push _ _ _ rfl, List.mem_cons_self⟩

private theorem step_atLeastConsElimHead {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k : ℕ) {a : TCFormula V} {fs : List (TCFormula V)}
    (ha : a.depth ≤ 1) (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
          .atLeast (k + 1) fs, a]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, a] ∈ st'.lines := by
  have hd :
      (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
        .atLeast (k + 1) fs, a]).depth ≤ 3 :=
    TCFormula.depth_or_le fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [TCFormula.depth_neg]
        exact depth_atLeast_cons_le ha hfs
      · exact TCFormula.depth_atLeast_le hfs
      · omega
  exact ⟨st.push _ (st.proof.atLeastConsElimHead k a fs) hd,
    st.extends_push _ _ _ rfl, List.mem_cons_self⟩

private theorem step_atLeastConsElimTail {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k : ℕ) {a : TCFormula V} {fs : List (TCFormula V)}
    (ha : a.depth ≤ 1) (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
          .atLeast (k + 1) fs, .atLeast k fs]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
        .atLeast (k + 1) fs, .atLeast k fs] ∈ st'.lines := by
  have hd :
      (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
        .atLeast (k + 1) fs, .atLeast k fs]).depth ≤ 3 :=
    TCFormula.depth_or_le fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [TCFormula.depth_neg]
        exact depth_atLeast_cons_le ha hfs
      · exact TCFormula.depth_atLeast_le hfs
      · exact TCFormula.depth_atLeast_le hfs
  exact ⟨st.push _ (st.proof.atLeastConsElimTail k a fs) hd,
    st.extends_push _ _ _ rfl, List.mem_cons_self⟩

/-- Helper: cut `a` out of `.or fs₁` (containing `a`) and `.or fs₂` (containing `a.neg`),
producing `.or target` containing all remaining elements, in 4 lines. -/
private theorem step_cut_to {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {a : TCFormula V} {fs₁ fs₂ target : List (TCFormula V)}
    (h1 : .or fs₁ ∈ st.lines) (h2 : .or fs₂ ∈ st.lines)
    (hsub1 : ∀ x ∈ fs₁, x = a ∨ x ∈ target)
    (hsub2 : ∀ x ∈ fs₂, x = a.neg ∨ x ∈ target)
    (ha_dep : a.depth + 1 ≤ d)
    (ht_dep : ∀ x ∈ target, x.depth + 1 ≤ d) :
    ∃ st' : DepthProof Γ d,
      st.Extends st' (2 * a.subSize + 5 * (TCFormula.or target).subSize) ∧
      .or target ∈ st'.lines := by
  have hd_t : (TCFormula.or target).depth ≤ d := depth_or_le_of_add_one_le ht_dep
  have hd_a : (TCFormula.or (a :: target)).depth ≤ d :=
    depth_or_le_of_add_one_le fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ ha_dep) (ht_dep x)
  have hd_na : (TCFormula.or (a.neg :: target)).depth ≤ d :=
    depth_or_le_of_add_one_le fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ by rw [TCFormula.depth_neg]; exact ha_dep) (ht_dep x)
  have hd_tt : (TCFormula.or (target ++ target)).depth ≤ d :=
    depth_or_le_of_add_one_le fun x hx =>
      (List.mem_append.mp hx).elim (ht_dep x) (ht_dep x)
  obtain ⟨st₁, e₁, hm₁⟩ := step_weaken st h1 (fun x hx =>
    (hsub1 x hx).elim (fun h => h ▸ List.mem_cons_self) (List.mem_cons_of_mem _)) hd_a
  obtain ⟨st₂, e₂, hm₂⟩ := step_weaken st₁ (e₁.1 h2) (fun x hx =>
    (hsub2 x hx).elim (fun h => h ▸ List.mem_cons_self) (List.mem_cons_of_mem _)) hd_na
  obtain ⟨st₃, e₃, hm₃⟩ := step_cut st₂ (e₂.1 hm₁) hm₂ hd_tt
  obtain ⟨st₄, e₄, hm₄⟩ := step_weaken st₃ hm₃ (fun x hx =>
    (List.mem_append.mp hx).elim id id) hd_t
  refine ⟨st₄, ((e₁.trans e₂).trans e₃ |>.trans e₄).mono ?_, hm₄⟩
  have hsz_a := subSize_or_cons a target
  have hsz_na : (TCFormula.or (a.neg :: target)).subSize =
      a.subSize + (TCFormula.or target).subSize := by
    rw [subSize_or_cons, TCFormula.subSize_neg]
  have hsz_tt : (TCFormula.or (target ++ target)).subSize ≤ 2 * (TCFormula.or target).subSize := by
    simp only [TCFormula.subSize_or, List.map_append, List.sum_append]
    omega
  omega

/-- Head-contributes branch of `step_atLeast_cons_mono`: derives
`¬Th_{k+1}(a :: as) ∨ ¬Th_l(bs) ∨ Th_{l+1}(b :: bs) ∨ ctx` in depth `≤ 3`. -/
private theorem step_atLeast_cons_head_branch {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {k l : ℕ} {a b : TCFormula V} {as bs ctx : List (TCFormula V)}
    (hab : .or [a.neg, b] ∈ st.lines)
    (h_hi : .or ((TCFormula.atLeast (k + 1) as).neg :: .atLeast (l + 1) bs :: ctx) ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1)
    (hctx_dep : ∀ x ∈ ctx, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (55 * B) ∧
      .or ((TCFormula.atLeast (k + 1) (a :: as)).neg :: (TCFormula.atLeast l bs).neg ::
        .atLeast (l + 1) (b :: bs) :: ctx) ∈ st'.lines := by
  intro B
  have hd_naas : (TCFormula.atLeast (k + 1) (a :: as)).neg.depth + 1 ≤ 3 :=
    (TCFormula.depth_neg _).symm ▸ Nat.succ_le_succ (depth_atLeast_cons_le ha_dep has_dep)
  have hd_bbs : (TCFormula.atLeast (l + 1) (b :: bs)).depth + 1 ≤ 3 :=
    Nat.succ_le_succ (depth_atLeast_cons_le hb_dep hbs_dep)
  have hd_as : (TCFormula.atLeast (k + 1) as).depth + 1 ≤ 3 :=
    Nat.succ_le_succ (TCFormula.depth_atLeast_le has_dep)
  have hd_bs : ∀ m, (TCFormula.atLeast m bs).depth + 1 ≤ 3 := fun _ =>
    Nat.succ_le_succ (TCFormula.depth_atLeast_le hbs_dep)
  have hd_nbs : (TCFormula.atLeast l bs).neg.depth + 1 ≤ 3 :=
    (TCFormula.depth_neg _).symm ▸ hd_bs l
  have hd_b : b.depth + 1 ≤ 3 := by omega
  have hd_ctx : ∀ x ∈ ctx, x.depth + 1 ≤ 3 := fun x hx =>
    (Nat.succ_le_succ (hctx_dep x hx)).trans (by omega)
  obtain ⟨st1, e1, hEH⟩ := step_atLeastConsElimHead st k ha_dep has_dep
  obtain ⟨st2, e2, hIR⟩ := step_atLeastConsIntroRight st1 l hb_dep hbs_dep
  obtain ⟨st3, e3, hIL⟩ := step_atLeastConsIntroLeft st2 l hb_dep hbs_dep
  have e03 := (e1.trans e2).trans e3
  let T1 := [(TCFormula.atLeast (k + 1) (a :: as)).neg, .atLeast (k + 1) as, b]
  obtain ⟨st4, e4, hm1⟩ := step_cut_to st3 (a := a) (target := T1) (e3.1 (e2.1 hEH)) (e03.1 hab)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [T1])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [T1])
    (by omega)
    (fun x hx => by
      simp only [T1, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx.elim (· ▸ hd_naas) fun h => h.elim (· ▸ hd_as) (· ▸ hd_b))
  let T2 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: b :: .atLeast (l + 1) bs :: ctx
  obtain ⟨st5, e5, hm2⟩ := step_cut_to st4 (a := .atLeast (k + 1) as) (target := T2)
    hm1 (e4.1 (e03.1 h_hi))
    (fun x hx => by
      simp only [T1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [T2])
    (fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx <;> simp [T2, *])
    hd_as
    (fun x hx => by
      simp only [T2, List.mem_cons] at hx
      exact hx.elim (· ▸ hd_naas) fun h =>
        h.elim (· ▸ hd_b) fun h => h.elim (· ▸ hd_bs (l + 1)) (hd_ctx x))
  let T3 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: b :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st6, e6, hm3⟩ := step_cut_to st5 (a := .atLeast (l + 1) bs) (target := T3)
    hm2 (e5.1 (e4.1 (e3.1 hIR)))
    (fun x hx => by
      simp only [T2, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx <;> simp [T3, *])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [T3])
    (hd_bs (l + 1))
    (fun x hx => by
      simp only [T3, List.mem_cons] at hx
      exact hx.elim (· ▸ hd_naas) fun h =>
        h.elim (· ▸ hd_b) fun h => h.elim (· ▸ hd_bbs) (hd_ctx x))
  let T4 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: (TCFormula.atLeast l bs).neg ::
    .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st7, e7, hm4⟩ := step_cut_to st6 (a := b) (target := T4)
    hm3 (e6.1 (e5.1 (e4.1 hIL)))
    (fun x hx => by
      simp only [T3, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx <;> simp [T4, *])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [T4])
    hd_b
    (fun x hx => by
      simp only [T4, List.mem_cons] at hx
      exact hx.elim (· ▸ hd_naas) fun h =>
        h.elim (· ▸ hd_nbs) fun h => h.elim (· ▸ hd_bbs) (hd_ctx x))
  refine ⟨st7, ((((e03.trans e4).trans e5).trans e6).trans e7).mono ?_, hm4⟩
  have hBpos : 4 ≤ B := by
    have := a.subSize_pos
    have := b.subSize_pos
    have := (TCFormula.or as).subSize_pos
    have := (TCFormula.or bs).subSize_pos
    omega
  simp only [T1, T2, T3, T4, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, B] at hBpos ⊢
  omega

/-- Tail-contributes branch of `step_atLeast_cons_mono`: derives
`¬Th_{k+1}(a :: as) ∨ Th_l(bs) ∨ Th_{l+1}(b :: bs) ∨ ctx` in depth `≤ 3`. -/
private theorem step_atLeast_cons_tail_branch {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {k l : ℕ} {a b : TCFormula V} {as bs ctx : List (TCFormula V)}
    (h_hi : .or ((TCFormula.atLeast (k + 1) as).neg :: .atLeast (l + 1) bs :: ctx) ∈ st.lines)
    (h_lo : .or ((TCFormula.atLeast k as).neg :: .atLeast l bs :: ctx) ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1)
    (hctx_dep : ∀ x ∈ ctx, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (45 * B) ∧
      .or ((TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast l bs ::
        .atLeast (l + 1) (b :: bs) :: ctx) ∈ st'.lines := by
  intro B
  have hd_naas : (TCFormula.atLeast (k + 1) (a :: as)).neg.depth + 1 ≤ 3 := by
    rw [TCFormula.depth_neg]
    exact Nat.succ_le_succ (depth_atLeast_cons_le ha_dep has_dep)
  have hd_bbs : ∀ m, (TCFormula.atLeast m (b :: bs)).depth + 1 ≤ 3 := fun _ =>
    Nat.succ_le_succ (depth_atLeast_cons_le hb_dep hbs_dep)
  have hd_as : ∀ m, (TCFormula.atLeast m as).depth + 1 ≤ 3 := fun _ =>
    Nat.succ_le_succ (TCFormula.depth_atLeast_le has_dep)
  have hd_bs : ∀ m, (TCFormula.atLeast m bs).depth + 1 ≤ 3 := fun _ =>
    Nat.succ_le_succ (TCFormula.depth_atLeast_le hbs_dep)
  have hd_ctx : ∀ x ∈ ctx, x.depth + 1 ≤ 3 := fun x hx =>
    (Nat.succ_le_succ (hctx_dep x hx)).trans (by omega)
  obtain ⟨st1, e1, hET⟩ := step_atLeastConsElimTail st k ha_dep has_dep
  obtain ⟨st2, e2, hIR⟩ := step_atLeastConsIntroRight st1 l hb_dep hbs_dep
  have e02 := e1.trans e2
  let T1 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast k as :: .atLeast (l + 1) bs :: ctx
  obtain ⟨st3, e3, hm1⟩ := step_cut_to st2 (a := .atLeast (k + 1) as) (target := T1)
    (e2.1 hET) (e02.1 h_hi)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [T1])
    (fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx <;> simp [T1, *])
    (hd_as (k + 1))
    (fun x hx => by
      simp only [T1, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact hd_naas
      · exact hd_as k
      · exact hd_bs (l + 1)
      · exact hd_ctx x hx)
  let T2 :=
    (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast k as :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st4, e4, hm2⟩ := step_cut_to st3 (a := .atLeast (l + 1) bs) (target := T2)
    hm1 (e3.1 hIR)
    (fun x hx => by
      simp only [T1, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx <;> simp [T2, *])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [T2])
    (hd_bs (l + 1))
    (fun x hx => by
      simp only [T2, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact hd_naas
      · exact hd_as k
      · exact hd_bbs (l + 1)
      · exact hd_ctx x hx)
  let T3 :=
    (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast l bs :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st5, e5, hm3⟩ := step_cut_to st4 (a := .atLeast k as) (target := T3)
    hm2 (e4.1 (e3.1 (e02.1 h_lo)))
    (fun x hx => by
      simp only [T2, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx <;> simp [T3, *])
    (fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx <;> simp [T3, *])
    (hd_as k)
    (fun x hx => by
      simp only [T3, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact hd_naas
      · exact hd_bs l
      · exact hd_bbs (l + 1)
      · exact hd_ctx x hx)
  refine ⟨st5, (((e02.trans e3).trans e4).trans e5).mono ?_, hm3⟩
  have hBpos : 4 ≤ B := by
    have := a.subSize_pos
    have := b.subSize_pos
    have := (TCFormula.or as).subSize_pos
    have := (TCFormula.or bs).subSize_pos
    omega
  simp only [T1, T2, T3, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, B] at hBpos ⊢
  omega

/-- Generic constant-step monotonicity lemma for `atLeast` under cons:
from `a → b`, `Th_{k+1}(as) → Th_{l+1}(bs) ∨ ctx`, and `Th_k(as) → Th_l(bs) ∨ ctx`,
derive `Th_{k+1}(a :: as) → Th_{l+1}(b :: bs) ∨ ctx` in depth `≤ 3`. -/
private theorem step_atLeast_cons_mono {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {k l : ℕ} {a b : TCFormula V} {as bs ctx : List (TCFormula V)}
    (hab : .or [a.neg, b] ∈ st.lines)
    (h_hi : .or ((TCFormula.atLeast (k + 1) as).neg :: .atLeast (l + 1) bs :: ctx) ∈ st.lines)
    (h_lo : .or ((TCFormula.atLeast k as).neg :: .atLeast l bs :: ctx) ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1)
    (hctx_dep : ∀ x ∈ ctx, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (120 * B) ∧
      .or ((TCFormula.atLeast (k + 1) (a :: as)).neg ::
        .atLeast (l + 1) (b :: bs) :: ctx) ∈ st'.lines := by
  intro B
  obtain ⟨st1, e1, hHead⟩ := step_atLeast_cons_head_branch st hab h_hi
    ha_dep hb_dep has_dep hbs_dep hctx_dep
  obtain ⟨st2, e2, hTail⟩ := step_atLeast_cons_tail_branch st1 (e1.1 h_hi) (e1.1 h_lo)
    ha_dep hb_dep has_dep hbs_dep hctx_dep
  let T := (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st3, e3, hm⟩ := step_cut_to st2 (a := .atLeast l bs) (target := T)
    hTail (e2.1 hHead)
    (fun x hx => by simp only [List.mem_cons] at hx
                    rcases hx with rfl | rfl | rfl | hx <;> simp [T, *])
    (fun x hx => by simp only [List.mem_cons] at hx
                    rcases hx with rfl | rfl | rfl | hx <;> simp [T, *])
    (by have := TCFormula.depth_atLeast_le (k := l) hbs_dep; omega)
    (fun x hx => by
      simp only [T, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · rw [TCFormula.depth_neg]
        have := depth_atLeast_cons_le (m := k + 1) ha_dep has_dep
        omega
      · have := depth_atLeast_cons_le (m := l + 1) hb_dep hbs_dep
        omega
      · have := hctx_dep x hx
        omega)
  refine ⟨st3, ((e1.trans e2).trans e3).mono ?_, hm⟩
  have hBpos : 4 ≤ B := by
    have := a.subSize_pos
    have := b.subSize_pos
    have := (TCFormula.or as).subSize_pos
    have := (TCFormula.or bs).subSize_pos
    omega
  simp only [T, subSize_or_cons, TCFormula.subSize_neg, subSize_atLeast_eq_or, B] at hBpos ⊢
  omega

/-- Hole-occupancy list for hole `j` among pigeons `0, …, r - 1`: `[p_{r-1, j}, …, p_{0, j}]`. -/
private def occList (n : ℕ) : (r : ℕ) → r ≤ n + 1 → Fin n → List (TCFormula (Fin (n + 1) × Fin n))
  | 0, _, _ => []
  | r + 1, hr, j => .lit (⟨r, hr⟩, j) true :: occList n r (Nat.le_of_succ_le hr) j

/-- Hole-occupancy indicator `occ n r hr j = ⋁_{i < r} p_{i, j}`. -/
private def occ (n r : ℕ) (hr : r ≤ n + 1) (j : Fin n) : TCFormula (Fin (n + 1) × Fin n) :=
  .or (occList n r hr j)

private theorem subSize_occ (n : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ n + 1) (j : Fin n), (occ n r hr j).subSize = 1 + r
  | 0, _, _ => rfl
  | r + 1, hr, j => by
    have ih := subSize_occ n r (Nat.le_of_succ_le hr) j
    simp only [occ, occList, TCFormula.subSize_or, List.map_cons, List.sum_cons,
      TCFormula.subSize_lit] at ih ⊢
    omega

private theorem depth_occ_le (n : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ n + 1) (j : Fin n), (occ n r hr j).depth ≤ 1 := by
  intro r hr j
  refine TCFormula.depth_or_le fun f hf => ?_
  induction r with
  | zero => cases hf
  | succ r ih =>
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact le_rfl
    · exact ih (Nat.le_of_succ_le hr) hf'

private theorem mem_occList_iff {n : ℕ} :
    ∀ {r : ℕ} {hr : r ≤ n + 1} {j : Fin n} {f : TCFormula (Fin (n + 1) × Fin n)},
      f ∈ occList n r hr j ↔ ∃ (i : Fin (n + 1)), i.val < r ∧ f = .lit (i, j) true
  | 0, _, _, _ => by simp [occList]
  | r + 1, hr, j, f => by
    simp only [occList, List.mem_cons, mem_occList_iff]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact Or.inr ⟨i, hlt, rfl⟩
      · exact Or.inl (by congr 2; exact Fin.ext heq)

/-- Suffix of hole-occupancy indicators for holes `t, t + 1, …, n - 1`. -/
private def occRowFrom (n r : ℕ) (hr : r ≤ n + 1) (t : ℕ) :
    List (TCFormula (Fin (n + 1) × Fin n)) :=
  ((List.finRange n).drop t).map (occ n r hr)

private theorem occRowFrom_eq_nil (n r : ℕ) (hr : r ≤ n + 1) :
    occRowFrom n r hr n = [] := by
  simp [occRowFrom]

private theorem occRowFrom_cons {n r t : ℕ} (hr : r ≤ n + 1) (ht : t < n) :
    occRowFrom n r hr t = occ n r hr ⟨t, ht⟩ :: occRowFrom n r hr (t + 1) := by
  unfold occRowFrom
  have hdrop : (List.finRange n).drop t = ⟨t, ht⟩ :: (List.finRange n).drop (t + 1) := by
    have hget : (List.finRange n)[t]'(by simp [ht]) = ⟨t, ht⟩ := by simp
    rw [← hget, List.drop_eq_getElem_cons]
  rw [hdrop, List.map_cons]

private theorem depth_mem_occRowFrom {n r t : ℕ} {hr : r ≤ n + 1}
    {f : TCFormula (Fin (n + 1) × Fin n)} (hf : f ∈ occRowFrom n r hr t) : f.depth ≤ 1 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
  exact depth_occ_le n r hr j

private theorem subSize_or_occRowFrom_le (n r : ℕ) (hr : r ≤ n + 1) (t : ℕ) :
    (TCFormula.or (occRowFrom n r hr t)).subSize ≤ 1 + n * (n + 2) := by
  rw [TCFormula.subSize_or]
  have hlen : (occRowFrom n r hr t).length ≤ n := by
    simp only [occRowFrom, List.length_map, List.length_drop, List.length_finRange]; omega
  have hsum : ∀ ls : List (TCFormula (Fin (n + 1) × Fin n)),
      (∀ f ∈ ls, f.subSize ≤ n + 2) → (ls.map TCFormula.subSize).sum ≤ ls.length * (n + 2) := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons a l ih =>
      have ha := hls a List.mem_cons_self
      have hl := ih fun x hx => hls x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have hall : ∀ f ∈ occRowFrom n r hr t, f.subSize ≤ n + 2 := fun f hf => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
    rw [subSize_occ]; omega
  exact Nat.add_le_add_left ((hsum _ hall).trans (Nat.mul_le_mul_right _ hlen)) 1

/-- Prefix of pigeon `i`'s positive literals for holes `0, …, t - 1`. -/
private def pigeonPrefix (n : ℕ) (i : Fin (n + 1)) (t : ℕ) :
    List (TCFormula (Fin (n + 1) × Fin n)) :=
  ((List.finRange n).take t).map fun j => .lit (i, j) true

private theorem pigeonPrefix_zero (n : ℕ) (i : Fin (n + 1)) :
    pigeonPrefix n i 0 = [] := rfl

private theorem pigeonPrefix_full (n : ℕ) (i : Fin (n + 1)) :
    pigeonPrefix n i n = (List.finRange n).map fun j => .lit (i, j) true := by
  simp [pigeonPrefix]

private theorem pigeonPrefix_succ {n t : ℕ} (i : Fin (n + 1)) (ht : t < n) :
    pigeonPrefix n i (t + 1) = pigeonPrefix n i t ++ [.lit (i, ⟨t, ht⟩) true] := by
  unfold pigeonPrefix
  have htake : (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht⟩] := by
    rw [List.take_add_one]
    simp [ht]
  rw [htake, List.map_append, List.map_cons, List.map_nil]

private theorem depth_mem_pigeonPrefix {n t : ℕ} {i : Fin (n + 1)}
    {f : TCFormula (Fin (n + 1) × Fin n)} (hf : f ∈ pigeonPrefix n i t) : f.depth ≤ 1 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
  exact Nat.zero_le 1

private theorem subSize_or_pigeonPrefix_le (n : ℕ) (i : Fin (n + 1)) (t : ℕ) :
    (TCFormula.or (pigeonPrefix n i t)).subSize ≤ n + 1 := by
  rw [TCFormula.subSize_or]
  have hsum : ∀ ls : List (Fin n),
      ((ls.map fun j => (TCFormula.lit (i, j) true)).map TCFormula.subSize).sum = ls.length := by
    intro ls
    induction ls with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, TCFormula.subSize_lit, List.length_cons, ih]; omega
  rw [pigeonPrefix, hsum, List.length_take, List.length_finRange]
  omega

/-- From hole clauses, derive `¬occ(r, j) ∨ ¬p_{r, j}` in depth `≤ 2` and size `O(r)`. -/
private theorem derive_not_occ_of_pLit {n r : ℕ} (hr : r < n + 1) (j : Fin n)
    (st : DepthProof (phpHypotheses n) 3) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (4 * n + 8) ∧
      .or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] ∈ st'.lines := by
  -- Add all `r` hole clauses `[¬p_{i, j}, ¬p_{r, j}]` for `i < r`
  have hadd : ∀ (m : ℕ) (hm : m ≤ r) (s0 : DepthProof (phpHypotheses n) 3),
      ∃ s1 : DepthProof (phpHypotheses n) 3,
        s0.Extends s1 (3 * m) ∧
        ∀ i : Fin (n + 1), i.val < m →
          .or [.lit (i, j) false, .lit (⟨r, hr⟩, j) false] ∈ s1.lines := by
    intro m
    induction m with
    | zero => intro _ s0; exact ⟨s0, .refl s0, fun _ hi => by omega⟩
    | succ m ih =>
      intro hm s0
      obtain ⟨s1, e1, h1⟩ := ih (Nat.le_of_succ_le hm) s0
      let i₀ : Fin (n + 1) := ⟨m, by omega⟩
      have hlt : i₀ < ⟨r, hr⟩ := by change m < r; omega
      let cl : TCFormula (Fin (n + 1) × Fin n) := .or [.lit (i₀, j) false, .lit (⟨r, hr⟩, j) false]
      have hcl : cl ∈ phpHypotheses n := mem_phpHypotheses.mpr (Or.inr ⟨i₀, ⟨r, hr⟩, j, hlt, rfl⟩)
      have hdcl : cl.depth ≤ 3 :=
        TCFormula.depth_or_le fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp
      let s2 := s1.push cl (s1.proof.hyp hcl) hdcl
      have e2 := s1.extends_push cl (s1.proof.hyp hcl) hdcl rfl
      have hszcl : cl.subSize = 3 := rfl
      refine ⟨s2, (e1.trans e2).mono (by omega), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq
      · exact e2.1 (h1 i hlt')
      · have : i = i₀ := Fin.ext heq
        subst this
        exact List.mem_cons_self
  obtain ⟨st1, e1, hholes⟩ := hadd r le_rfl st
  let concl := TCFormula.or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false]
  have hconcl_eq : concl = .or (.and ((occList n r (Nat.le_of_lt hr) j).map TCFormula.neg) ::
      [.lit (⟨r, hr⟩, j) false]) := by
    simp only [concl, occ, TCFormula.neg_or]
  have hprem : ∀ g ∈ (occList n r (Nat.le_of_lt hr) j).map TCFormula.neg,
      TCFormula.or (g :: [.lit (⟨r, hr⟩, j) false]) ∈ st1.lines := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i, hi, rfl⟩ := mem_occList_iff.mp hx
    exact hholes i hi
  have hd_concl : concl.depth ≤ 3 := TCFormula.depth_or_le fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [TCFormula.depth_neg]; exact (depth_occ_le n r _ j).trans (by omega)
    · simp
  let st2 := st1.push concl (by rw [hconcl_eq]; exact st1.proof.andIntro hprem) hd_concl
  have e2 := st1.extends_push concl (by rw [hconcl_eq]; exact st1.proof.andIntro hprem) hd_concl rfl
  have hsz : concl.subSize = r + 3 := by
    simp only [concl, TCFormula.subSize_or, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, TCFormula.subSize_neg, subSize_occ, TCFormula.subSize_lit]
    omega
  exact ⟨st2, (e1.trans e2).mono (by omega), List.mem_cons_self⟩

/-- A binary disjunction of depth-`≤ 2` formulas has depth `≤ 3`. -/
private theorem depth_or_pair_le_three {V : Type*} (x y : TCFormula V)
    (hx : x.depth ≤ 2) (hy : y.depth ≤ 2) : (TCFormula.or [x, y]).depth ≤ 3 :=
  TCFormula.depth_or_le fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption

/-- Derive `¬occ(r, j) ∨ occ(r + 1, j)` in 5 lines of depth `≤ 2`. -/
private theorem derive_occ_imp_succ {n r : ℕ} (hr : r < n + 1) (j : Fin n)
    (st : DepthProof (phpHypotheses n) 3) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (12 * (n + 4)) ∧
      .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ st'.lines := by
  let a := occ n r (Nat.le_of_lt hr) j
  let b := occ n (r + 1) hr j
  have hda : a.depth ≤ 1 := depth_occ_le n r (Nat.le_of_lt hr) j
  have hdb : b.depth ≤ 1 := depth_occ_le n (r + 1) hr j
  have hd_lit : ∀ (r' : ℕ) (hr' : r' ≤ n + 1), ∀ x ∈ occList n r' hr' j, x.depth ≤ 2 :=
    fun r' hr' x hx => by
      obtain ⟨_, -, rfl⟩ := mem_occList_iff.mp hx
      exact Nat.zero_le 2
  let f1 := TCFormula.or [a, a.neg]
  let f2 := TCFormula.or (occList n r (Nat.le_of_lt hr) j ++ [a.neg])
  let f3 := TCFormula.or (occList n (r + 1) hr j ++ [a.neg])
  let f4 := TCFormula.or [b, a.neg]
  let f5 := TCFormula.or [a.neg, b]
  have hd_na : a.neg.depth ≤ 2 := by rw [TCFormula.depth_neg]; omega
  have hd2 : f2.depth ≤ 3 := TCFormula.depth_or_le fun x hx =>
    (List.mem_append.mp hx).elim (hd_lit r _ x) fun h =>
      (List.mem_singleton.mp h) ▸ hd_na
  have hd3 : f3.depth ≤ 3 := TCFormula.depth_or_le fun x hx =>
    (List.mem_append.mp hx).elim (hd_lit (r + 1) _ x) fun h =>
      (List.mem_singleton.mp h) ▸ hd_na
  let s1 := st.push f1 (st.proof.excludedMiddle a) (depth_or_pair_le_three a a.neg (by omega) hd_na)
  have e1 := st.extends_push f1 (st.proof.excludedMiddle a)
    (depth_or_pair_le_three a a.neg (by omega) hd_na) rfl
  have hp2 : IsProof (phpHypotheses n) (f2 :: s1.lines) :=
    s1.proof.orMerge (fs₁ := []) (fs₂ := occList n r (Nat.le_of_lt hr) j) (fs₃ := [a.neg])
      List.mem_cons_self
  let s2 := s1.push f2 hp2 hd2
  have e2 := s1.extends_push f2 hp2 hd2 rfl
  obtain ⟨s3, e3, hm3⟩ := step_weaken s2 List.mem_cons_self (fun x hx =>
    (List.mem_append.mp hx).elim
      (fun h => List.mem_append_left _ (List.mem_cons_of_mem _ h))
      (List.mem_append_right _)) hd3
  have hp4 : IsProof (phpHypotheses n) (f4 :: s3.lines) :=
    s3.proof.orUnmerge (fs₁ := []) (fs₂ := occList n (r + 1) hr j) (fs₃ := [a.neg]) hm3
  let s4 := s3.push f4 hp4 (depth_or_pair_le_three b a.neg (by omega) hd_na)
  have e4 := s3.extends_push f4 hp4 (depth_or_pair_le_three b a.neg (by omega) hd_na) rfl
  obtain ⟨s5, e5, hm5⟩ := step_weaken s4 List.mem_cons_self (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto) (depth_or_pair_le_three a.neg b hd_na (by omega))
  refine ⟨s5, (((e1.trans e2).trans e3).trans e4 |>.trans e5).mono ?_, hm5⟩
  have hsa : a.subSize = 1 + r := subSize_occ n r (Nat.le_of_lt hr) j
  have hsb : b.subSize = 2 + r := by
    simpa [Nat.add_comm, Nat.add_left_comm] using subSize_occ n (r + 1) hr j
  have hsum_occ : ∀ (r' : ℕ) (hr' : r' ≤ n + 1),
      ((occList n r' hr' j).map TCFormula.subSize).sum = r' := fun r' hr' => by
    have h := subSize_occ n r' hr' j
    simp only [occ, TCFormula.subSize_or] at h
    omega
  simp only [f1, f2, f4, TCFormula.subSize_or, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, TCFormula.subSize_neg,
    TCFormula.subSize_lit, hsum_occ, hsa, hsb]
  omega

/-- Derive `¬p_{r, j} ∨ occ(r + 1, j)` in 4 lines of depth `≤ 2`. -/
private theorem derive_pLit_imp_occ_succ {n r : ℕ} (hr : r < n + 1) (j : Fin n)
    (st : DepthProof (phpHypotheses n) 3) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (6 * (n + 4)) ∧
      .or [.lit (⟨r, hr⟩, j) false, occ n (r + 1) hr j] ∈ st'.lines := by
  let p : TCFormula (Fin (n + 1) × Fin n) := .lit (⟨r, hr⟩, j) true
  let b := occ n (r + 1) hr j
  have hdb : b.depth ≤ 1 := depth_occ_le n (r + 1) hr j
  let f1 := TCFormula.or [p, p.neg]
  let f2 := TCFormula.or (occList n (r + 1) hr j ++ [p.neg])
  let f3 := TCFormula.or [b, p.neg]
  let f4 := TCFormula.or [p.neg, b]
  have hd2 : f2.depth ≤ 3 := TCFormula.depth_or_le fun x hx =>
    (List.mem_append.mp hx).elim
      (fun h => by obtain ⟨_, -, rfl⟩ := mem_occList_iff.mp h; exact Nat.zero_le 2)
      (fun h => (List.mem_singleton.mp h) ▸ Nat.zero_le 2)
  let s1 := st.push f1 (st.proof.excludedMiddle p)
    (depth_or_pair_le_three p p.neg (by simp [p]) (by simp [p]))
  have e1 := st.extends_push f1 (st.proof.excludedMiddle p)
    (depth_or_pair_le_three p p.neg (by simp [p]) (by simp [p])) rfl
  obtain ⟨s2, e2, hm2⟩ := step_weaken s1 List.mem_cons_self (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ List.mem_cons_self) hd2
  have hp3 : IsProof (phpHypotheses n) (f3 :: s2.lines) :=
    s2.proof.orUnmerge (fs₁ := []) (fs₂ := occList n (r + 1) hr j) (fs₃ := [p.neg]) hm2
  let s3 := s2.push f3 hp3 (depth_or_pair_le_three b p.neg (by omega) (by simp [p]))
  have e3 := s2.extends_push f3 hp3 (depth_or_pair_le_three b p.neg (by omega) (by simp [p])) rfl
  obtain ⟨s4, e4, hm4⟩ := step_weaken s3 List.mem_cons_self (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto) (depth_or_pair_le_three p.neg b (by simp [p]) (by omega))
  refine ⟨s4, ((e1.trans e2).trans e3 |>.trans e4).mono ?_, hm4⟩
  have hsb : b.subSize = 2 + r := by
    simpa [Nat.add_comm, Nat.add_left_comm] using subSize_occ n (r + 1) hr j
  have hsum_occ : ((occList n (r + 1) hr j).map TCFormula.subSize).sum = r + 1 := by
    have h := subSize_occ n (r + 1) hr j
    simp only [occ, TCFormula.subSize_or] at h
    omega
  simp only [f1, f3, p, TCFormula.neg_lit, TCFormula.subSize_or, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    TCFormula.subSize_lit, hsum_occ, hsb]
  omega

/-- Precompute all local hole-transition clauses for pigeon `r < n + 1`:
`¬occ(r, j) ∨ ¬p_{r, j}`, `¬occ(r, j) ∨ occ(r + 1, j)`, and `¬p_{r, j} ∨ occ(r + 1, j)`
for every `j : Fin n`. -/
private theorem derive_row_local {n r : ℕ} (hr : r < n + 1)
    (st : DepthProof (phpHypotheses n) 3) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (n * (22 * n + 80)) ∧
      ∀ j : Fin n,
        .or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] ∈ st'.lines ∧
        .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ st'.lines ∧
        .or [.lit (⟨r, hr⟩, j) false, occ n (r + 1) hr j] ∈ st'.lines := by
  have haux : ∀ (m : ℕ) (hm : m ≤ n) (s0 : DepthProof (phpHypotheses n) 3),
      ∃ s1 : DepthProof (phpHypotheses n) 3,
        s0.Extends s1 (m * (22 * n + 80)) ∧
        ∀ j : Fin n, j.val < m →
          .or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] ∈ s1.lines ∧
          .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ s1.lines ∧
          .or [.lit (⟨r, hr⟩, j) false, occ n (r + 1) hr j] ∈ s1.lines := by
    intro m
    induction m with
    | zero =>
      intro _ s0
      exact ⟨s0, by simpa using DepthProofState.Extends.refl s0, fun _ h => by omega⟩
    | succ m ih =>
      intro hm s0
      obtain ⟨s1, e1, h1⟩ := ih (Nat.le_of_succ_le hm) s0
      let j₀ : Fin n := ⟨m, hm⟩
      obtain ⟨s2, e2, hm2⟩ := derive_not_occ_of_pLit hr j₀ s1
      obtain ⟨s3, e3, hm3⟩ := derive_occ_imp_succ hr j₀ s2
      obtain ⟨s4, e4, hm4⟩ := derive_pLit_imp_occ_succ hr j₀ s3
      refine ⟨s4, (((e1.trans e2).trans e3).trans e4).mono ?_, fun j hj => ?_⟩
      · simp only [Nat.succ_mul]; omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · obtain ⟨a1, a2, a3⟩ := h1 j hlt
          exact ⟨e4.1 (e3.1 (e2.1 a1)), e4.1 (e3.1 (e2.1 a2)), e4.1 (e3.1 (e2.1 a3))⟩
        · have : j = j₀ := Fin.ext heq
          subst this
          exact ⟨e4.1 (e3.1 hm2), e4.1 hm3, hm4⟩
  obtain ⟨st', e, hall⟩ := haux n le_rfl st
  exact ⟨st', e, fun j => hall j j.isLt⟩

private theorem subSize_atLeast_occRowFrom_le (n r : ℕ) (hr : r ≤ n + 1) (t m : ℕ) :
    (TCFormula.atLeast m (occRowFrom n r hr t)).subSize ≤ 3 * (n + 1) ^ 2 + 10 := by
  rw [subSize_atLeast_eq_or]
  have hsub := subSize_or_occRowFrom_le n r hr t
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  nlinarith

private theorem derive_empty_atLeast_refl (n K : ℕ) (st : DepthProof (phpHypotheses n) 3) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * 6) ∧
      ∀ k < K, .or [(TCFormula.atLeast k []).neg, .atLeast k []] ∈ st'.lines := by
  induction K with
  | zero =>
    exact ⟨st, by simpa using DepthProofState.Extends.refl st, fun _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih
    have hdD : ∀ m,
        (TCFormula.or [(TCFormula.atLeast m []).neg, .atLeast m []] :
          TCFormula (Fin (n + 1) × Fin n)).depth ≤ 3 := fun _ => by
      simp [TCFormula.depth, TCFormula.listDepth, TCFormula.depth_neg]
    cases K with
    | zero =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastZero sB (fs := []) (fun _ h => by cases h)
      obtain ⟨sD, eD, hmD⟩ := step_weaken sC hmC
        (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          simp) (hdD 0)
      refine ⟨sD, (eB.trans (eC.trans eD)).mono (by
        simp only [TCFormula.subSize, TCFormula.subSizeList, TCFormula.subSize_neg]
        omega), fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      exact hmD
    | succ k' =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastNil sB k'
      obtain ⟨sD, eD, hmD⟩ := step_weaken sC hmC
        (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          simp) (hdD (k' + 1))
      refine ⟨sD, (eB.trans (eC.trans eD)).mono (by
        simp only [TCFormula.subSize, TCFormula.subSizeList, TCFormula.subSize_neg]
        omega), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact eD.1 (eC.1 (hB k hlt))
      · exact hmD

private theorem derive_suffix_mono_row {n r t₀ K : ℕ} (hr : r < n + 1) (ht₀ : t₀ < n)
    (hK : K ≤ n + 1) (st : DepthProof (phpHypotheses n) 3)
    (hab : .or [(occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩).neg, occ n (r + 1) hr ⟨t₀, ht₀⟩] ∈ st.lines)
    (hprev : ∀ k ≤ n,
      .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1))).neg,
           .atLeast k (occRowFrom n (r + 1) hr (t₀ + 1))] ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * (120 * B)) ∧
      ∀ k < K,
        .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t₀)).neg,
             .atLeast k (occRowFrom n (r + 1) hr t₀)] ∈ st'.lines := by
  intro B
  let a := occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩
  let b := occ n (r + 1) hr ⟨t₀, ht₀⟩
  let as := occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1)
  let bs := occRowFrom n (r + 1) hr (t₀ + 1)
  have ha_eq : occRowFrom n r (Nat.le_of_lt hr) t₀ = a :: as := occRowFrom_cons _ ht₀
  have hb_eq : occRowFrom n (r + 1) hr t₀ = b :: bs := occRowFrom_cons _ ht₀
  have hB_ge : a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ([] : List (TCFormula (Fin (n + 1) × Fin n)))).subSize ≤ B := by
    have := subSize_occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩
    have := subSize_occ n (r + 1) hr ⟨t₀, ht₀⟩
    have := subSize_or_occRowFrom_le n r (Nat.le_of_lt hr) (t₀ + 1)
    have := subSize_or_occRowFrom_le n (r + 1) hr (t₀ + 1)
    have h5s : (TCFormula.or ([] : List (TCFormula (Fin (n + 1) × Fin n)))).subSize = 1 := rfl
    have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    dsimp only [B]
    nlinarith
  induction K with
  | zero =>
    exact ⟨st, by simpa using DepthProofState.Extends.refl st, fun _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih (Nat.le_of_succ_le hK)
    cases K with
    | zero =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastZero sB (fs := b :: bs) fun y hy => by
        rw [← hb_eq] at hy
        exact depth_mem_occRowFrom hy
      have hd0' :
          (TCFormula.or [(TCFormula.atLeast 0 (a :: as)).neg, .atLeast 0 (b :: bs)]).depth ≤ 3 :=
        TCFormula.depth_or_le fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rw [TCFormula.depth_neg]
            exact TCFormula.depth_atLeast_le fun y hy => by
              rw [← ha_eq] at hy
              exact depth_mem_occRowFrom hy
          · exact TCFormula.depth_atLeast_le fun y hy => by
              rw [← hb_eq] at hy
              exact depth_mem_occRowFrom hy
      obtain ⟨sD, eD, hmD⟩ := step_weaken sC hmC
        (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          simp) hd0'
      refine ⟨sD, (eB.trans (eC.trans eD)).mono ?_, fun k hk => ?_⟩
      · have hs_nil :
            (TCFormula.or ([] : List (TCFormula (Fin (n + 1) × Fin n)))).subSize = 1 := rfl
        simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, subSize_or_cons, TCFormula.subSize_neg,
          subSize_atLeast_cons, hs_nil] at hB_ge ⊢
        omega
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [ha_eq, hb_eq]
        exact hmD
    | succ k' =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeast_cons_mono sB (ctx := []) (eB.1 hab)
        (eB.1 (hprev (k' + 1) (by omega))) (eB.1 (hprev k' (by omega)))
        (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        (fun x hx => depth_mem_occRowFrom hx) (fun x hx => depth_mem_occRowFrom hx)
        (fun _ hx => by cases hx)
      refine ⟨sC, (eB.trans eC).mono ?_, fun k hk => ?_⟩
      · rw [Nat.succ_mul (k' + 1)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 120 hB_ge) _
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact eC.1 (hB k hlt)
        · rw [ha_eq, hb_eq]
          exact hmC

/-- Suffix monotonicity table for pigeon `r`: derives
`.or [(TCFormula.atLeast k (occRowFrom n r _ t)).neg, .atLeast k (occRowFrom n (r + 1) _ t)]`
for every suffix `t ≤ n` and every `k ≤ n`. -/
private theorem derive_suffix_mono {n r : ℕ} (hr : r < n + 1)
    (st : DepthProof (phpHypotheses n) 3)
    (himp : ∀ j : Fin n, .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' ((n + 1) * (n + 1) * (120 * B)) ∧
      ∀ t ≤ n, ∀ k ≤ n,
        .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t)).neg,
             .atLeast k (occRowFrom n (r + 1) hr t)] ∈ st'.lines := by
  intro B
  have haux : ∀ (len : ℕ) (hlen : len ≤ n),
      ∃ s1 : DepthProof (phpHypotheses n) 3,
        st.Extends s1 ((len + 1) * (n + 1) * (120 * B)) ∧
        ∀ t, n - len ≤ t → t ≤ n → ∀ k ≤ n,
          .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t)).neg,
               .atLeast k (occRowFrom n (r + 1) hr t)] ∈ s1.lines := by
    intro len
    induction len with
    | zero =>
      intro _
      obtain ⟨s1, e1, h1⟩ := derive_empty_atLeast_refl n (n + 1) st
      refine ⟨s1, e1.mono (by dsimp only [B]; nlinarith), fun t ht1 ht2 k hk => ?_⟩
      have htn : t = n := by omega
      subst htn
      rw [occRowFrom_eq_nil, occRowFrom_eq_nil]
      exact h1 k (Nat.lt_succ_of_le hk)
    | succ len ih =>
      intro hlen
      obtain ⟨s1, e1, h1⟩ := ih (Nat.le_of_succ_le hlen)
      let t₀ : ℕ := n - (len + 1)
      have ht₀ : t₀ < n := by omega
      have hprev : ∀ k ≤ n,
          .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1))).neg,
               .atLeast k (occRowFrom n (r + 1) hr (t₀ + 1))] ∈ s1.lines := fun k hk =>
        h1 (t₀ + 1) (by omega) (by omega) k hk
      obtain ⟨s2, e2, h2⟩ :=
        derive_suffix_mono_row hr ht₀ le_rfl s1 (e1.1 (himp ⟨t₀, ht₀⟩)) hprev
      refine ⟨s2, (e1.trans e2).mono (le_of_eq (by ring)), fun t ht1 ht2 k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
      · exact h2 k (Nat.lt_succ_of_le hk)
      · exact e2.1 (h1 t (by omega) ht2 k hk)
  obtain ⟨st', e, hall⟩ := haux n le_rfl
  exact ⟨st', e, fun t ht k hk => hall t (by omega) ht k hk⟩

/-- Shared step for shifted thresholds: from `pLit → b` and `Th_m(as) → Th_m(bs)`,
derive `¬pLit ∨ ¬Th_m(as) ∨ Th_{m+1}(b :: bs)` in depth `≤ 3`. -/
private theorem step_pLit_atLeast_cons {Γ : List (TCFormula V)} (st : DepthProof Γ 3) (m : ℕ)
    {a b pLit : TCFormula V} {as bs ps : List (TCFormula V)}
    (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (h_mono : .or [(TCFormula.atLeast m as).neg, .atLeast m bs] ∈ st.lines)
    (hp_dep : pLit.depth = 0) (hp_sz : pLit.subSize = 1)
    (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or (pLit :: ps)).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (28 * B) ∧
      .or [pLit.neg, (TCFormula.atLeast m as).neg, .atLeast (m + 1) (b :: bs)] ∈ st'.lines := by
  intro B
  have hd_bbs : (TCFormula.atLeast (m + 1) (b :: bs)).depth ≤ 2 :=
    depth_atLeast_cons_le hb_dep hbs_dep
  have hd_as : (TCFormula.atLeast m as).depth ≤ 2 := TCFormula.depth_atLeast_le has_dep
  have hd_bs : (TCFormula.atLeast m bs).depth ≤ 2 := TCFormula.depth_atLeast_le hbs_dep
  obtain ⟨sC1, eC1, hIL⟩ := step_atLeastConsIntroLeft st m hb_dep hbs_dep
  let U1 := [pLit.neg, (TCFormula.atLeast m bs).neg, .atLeast (m + 1) (b :: bs)]
  obtain ⟨sC2, eC2, hmU1⟩ := step_cut_to sC1 (a := b) (target := U1) (eC1.1 h_p_b) hIL
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl <;> simp [U1])
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl <;> simp [U1])
    (by omega)
    (fun x hx => by
      simp only [U1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [TCFormula.depth_neg]
        omega
      · rw [TCFormula.depth_neg]
        omega
      · omega)
  let U2 := [pLit.neg, (TCFormula.atLeast m as).neg, .atLeast (m + 1) (b :: bs)]
  obtain ⟨sC3, eC3, hmU2⟩ := step_cut_to sC2 (a := .atLeast m bs) (target := U2)
    (eC2.1 (eC1.1 h_mono)) hmU1
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl <;> simp [U2])
    (fun x hx => by simp only [U1, List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl <;> simp [U2])
    (by omega)
    (fun x hx => by
      simp only [U2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [TCFormula.depth_neg]
        omega
      · rw [TCFormula.depth_neg]
        omega
      · omega)
  refine ⟨sC3, ((eC1.trans eC2).trans eC3).mono ?_, hmU2⟩
  have hBpos : 4 ≤ B := by
    have := a.subSize_pos
    have := b.subSize_pos
    have := (TCFormula.or as).subSize_pos
    have := (TCFormula.or bs).subSize_pos
    omega
  simp only [U1, U2, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, hp_sz, B] at hBpos ⊢
  omega

/-- Helper for the `K = 0` shifted-threshold step in `derive_level_step`. -/
private theorem step_shift_zero {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {a b pLit : TCFormula V} {as bs ps : List (TCFormula V)}
    (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (h_mono : .or [(TCFormula.atLeast 0 as).neg, .atLeast 0 bs] ∈ st.lines)
    (hH0 : .or ((TCFormula.atLeast 0 as).neg :: .atLeast 1 bs :: (ps ++ [pLit])) ∈ st.lines)
    (hp_dep : pLit.depth = 0) (hp_sz : pLit.subSize = 1)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1)
    (hps_dep : ∀ x ∈ ps, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or (pLit :: ps)).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (240 * B) ∧
      .or ((TCFormula.atLeast 0 (a :: as)).neg :: .atLeast 1 (b :: bs) :: ps) ∈ st'.lines := by
  intro B
  have hd_aas : (TCFormula.atLeast 0 (a :: as)).depth ≤ 2 := depth_atLeast_cons_le ha_dep has_dep
  have hd_bbs : (TCFormula.atLeast 1 (b :: bs)).depth ≤ 2 := depth_atLeast_cons_le hb_dep hbs_dep
  have hd_as : (TCFormula.atLeast 0 as).depth ≤ 2 := TCFormula.depth_atLeast_le has_dep
  have hd_bs : (TCFormula.atLeast 1 bs).depth ≤ 2 := TCFormula.depth_atLeast_le hbs_dep
  obtain ⟨sC, eC, hmU2⟩ := step_pLit_atLeast_cons st 0 (a := a) (ps := ps)
    h_p_b h_mono hp_dep hp_sz hb_dep has_dep hbs_dep
  obtain ⟨sT1, eT1, hZ⟩ := step_atLeastZero sC has_dep
  let UT := [pLit.neg, (TCFormula.atLeast 0 (a :: as)).neg, .atLeast 1 (b :: bs)]
  obtain ⟨sT2, eT2, hmUT⟩ := step_cut_to sT1 (a := .atLeast 0 as) (target := UT) hZ (eT1.1 hmU2)
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl <;> simp [UT])
    (by omega)
    (fun x hx => by
      simp only [UT, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [TCFormula.depth_neg]
        omega
      · rw [TCFormula.depth_neg]
        omega
      · omega)
  let UF1 := .atLeast 1 bs :: pLit :: ps
  obtain ⟨sF1, eF1, hmUF1⟩ := step_cut_to sT2 (a := .atLeast 0 as) (target := UF1)
    (eT2.1 hZ) (eT2.1 (eT1.1 (eC.1 hH0)))
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun x hx => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | (hx | rfl) <;> simp [UF1, *])
    (by omega)
    (fun x hx => by
      simp only [UF1, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · have := hps_dep x hx
        omega)
  obtain ⟨sF2, eF2, hIR0⟩ := step_atLeastConsIntroRight sF1 0 hb_dep hbs_dep
  let UF := (TCFormula.atLeast 0 (a :: as)).neg :: .atLeast 1 (b :: bs) :: pLit :: ps
  obtain ⟨sF3, eF3, hmUF⟩ := step_cut_to sF2 (a := .atLeast 1 bs) (target := UF) (eF2.1 hmUF1) hIR0
    (fun x hx => by simp only [UF1, List.mem_cons] at hx
                    rcases hx with rfl | rfl | hx <;> simp [UF, *])
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl <;> simp [UF])
    (by omega)
    (fun x hx => by
      simp only [UF, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · rw [TCFormula.depth_neg]
        omega
      · omega
      · omega
      · have := hps_dep x hx
        omega)
  let UFin := (TCFormula.atLeast 0 (a :: as)).neg :: .atLeast 1 (b :: bs) :: ps
  obtain ⟨sFin, eFin, hmFin⟩ := step_cut_to sF3 (a := pLit) (target := UFin)
    hmUF (eF3.1 (eF2.1 (eF1.1 hmUT)))
    (fun x hx => by simp only [UF, List.mem_cons] at hx
                    rcases hx with rfl | rfl | rfl | hx <;> simp [UFin, *])
    (fun x hx => by simp only [UT, List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl <;> simp [UFin])
    (by omega)
    (fun x hx => by
      simp only [UFin, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · rw [TCFormula.depth_neg]
        omega
      · omega
      · have := hps_dep x hx
        omega)
  refine ⟨sFin, ((((((eC.trans eT1).trans eT2).trans eF1).trans eF2).trans eF3).trans eFin).mono ?_,
    hmFin⟩
  have hps_le : (TCFormula.or ps).subSize + 1 = (TCFormula.or (pLit :: ps)).subSize := by
    rw [subSize_or_cons, hp_sz]
    omega
  have hBpos : 4 ≤ B := by
    have := a.subSize_pos
    have := b.subSize_pos
    have := (TCFormula.or as).subSize_pos
    have := (TCFormula.or bs).subSize_pos
    omega
  simp only [UT, UF1, UF, UFin, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, hp_sz, B] at hps_le hBpos ⊢
  omega

/-- Helper for the `K = k' + 1` shifted-threshold step in `derive_level_step`. -/
private theorem step_shift_succ {Γ : List (TCFormula V)} (st : DepthProof Γ 3) (k' : ℕ)
    {a b pLit : TCFormula V} {as bs ps : List (TCFormula V)}
    (h_not_a : .or [a.neg, pLit.neg] ∈ st.lines)
    (h_a_b : .or [a.neg, b] ∈ st.lines)
    (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (h_mono : .or [(TCFormula.atLeast (k' + 1) as).neg, .atLeast (k' + 1) bs] ∈ st.lines)
    (hH_hi : .or ((TCFormula.atLeast (k' + 1) as).neg :: .atLeast (k' + 2) bs :: (ps ++ [pLit])) ∈
      st.lines)
    (hH_lo : .or ((TCFormula.atLeast k' as).neg :: .atLeast (k' + 1) bs :: (ps ++ [pLit])) ∈
      st.lines)
    (hp_dep : pLit.depth = 0) (hp_sz : pLit.subSize = 1)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1)
    (hps_dep : ∀ x ∈ ps, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or (pLit :: ps)).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (240 * B) ∧
      .or ((TCFormula.atLeast (k' + 1) (a :: as)).neg ::
        .atLeast (k' + 2) (b :: bs) :: ps) ∈ st'.lines := by
  intro B
  have hd_naas : (TCFormula.atLeast (k' + 1) (a :: as)).neg.depth + 1 ≤ 3 :=
    (TCFormula.depth_neg _).symm ▸ Nat.succ_le_succ (depth_atLeast_cons_le ha_dep has_dep)
  have hd_bbs : (TCFormula.atLeast (k' + 2) (b :: bs)).depth + 1 ≤ 3 :=
    Nat.succ_le_succ (depth_atLeast_cons_le hb_dep hbs_dep)
  have hd_as : (TCFormula.atLeast (k' + 1) as).depth + 1 ≤ 3 :=
    Nat.succ_le_succ (TCFormula.depth_atLeast_le has_dep)
  have hd_bs : ∀ m, (TCFormula.atLeast m bs).depth ≤ 2 := fun _ =>
    TCFormula.depth_atLeast_le hbs_dep
  have hd_np : pLit.neg.depth + 1 ≤ 3 := by
    rw [TCFormula.depth_neg, hp_dep]
    decide
  have hd_ps : ∀ x ∈ ps, x.depth + 1 ≤ 3 := fun x hx =>
    (Nat.succ_le_succ (hps_dep x hx)).trans (by omega)
  obtain ⟨sC, eC, hmU2⟩ := step_pLit_atLeast_cons st (k' + 1) (a := a) (ps := ps)
    h_p_b h_mono hp_dep hp_sz hb_dep has_dep hbs_dep
  obtain ⟨sT1, eT1, hEH⟩ := step_atLeastConsElimHead sC k' ha_dep has_dep
  let UT1 := [pLit.neg, (TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast (k' + 1) as]
  obtain ⟨sT2, eT2, hmUT1⟩ := step_cut_to sT1 (a := a) (target := UT1) hEH (eT1.1 (eC.1 h_not_a))
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [UT1])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [UT1])
    (by omega)
    (fun x hx => by
      simp only [UT1, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx.elim (· ▸ hd_np) fun h => h.elim (· ▸ hd_naas) (· ▸ hd_as))
  let UT := [pLit.neg, (TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast (k' + 2) (b :: bs)]
  obtain ⟨sT3, eT3, hmUT⟩ := step_cut_to sT2 (a := .atLeast (k' + 1) as) (target := UT)
    hmUT1 (eT2.1 (eT1.1 hmU2))
    (fun x hx => by
      simp only [UT1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [UT])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [UT])
    hd_as
    (fun x hx => by
      simp only [UT, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx.elim (· ▸ hd_np) fun h => h.elim (· ▸ hd_naas) (· ▸ hd_bbs))
  have e0T := ((eC.trans eT1).trans eT2).trans eT3
  have hd_w : ∀ m₁ m₂, (TCFormula.or ((TCFormula.atLeast m₁ as).neg ::
      .atLeast m₂ bs :: pLit :: ps)).depth ≤ 3 := fun m₁ m₂ =>
    TCFormula.depth_or_le fun x hx => by
      simp only [List.mem_cons] at hx
      exact hx.elim (· ▸ ((TCFormula.depth_neg _).symm ▸ TCFormula.depth_atLeast_le has_dep))
        fun h => h.elim (· ▸ hd_bs m₂) fun h =>
          h.elim (fun h => h ▸ (by omega : pLit.depth ≤ 2)) fun hx =>
            (hps_dep x hx).trans (by omega)
  obtain ⟨sF1, eF1, hm_hi⟩ := step_weaken sT3 (e0T.1 hH_hi) (fun x hx => by
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    tauto) (hd_w (k' + 1) (k' + 2))
  obtain ⟨sF2, eF2, hm_lo⟩ := step_weaken sF1 (eF1.1 (e0T.1 hH_lo)) (fun x hx => by
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    tauto) (hd_w k' (k' + 1))
  obtain ⟨sF3, eF3, hmUF⟩ := step_atLeast_cons_mono sF2 (ctx := pLit :: ps)
    (eF2.1 (eF1.1 (e0T.1 h_a_b))) (eF2.1 hm_hi) hm_lo ha_dep hb_dep has_dep hbs_dep
    (fun x hx => (List.mem_cons.mp hx).elim (fun h => by subst h; omega) (hps_dep x))
  let UFin := (TCFormula.atLeast (k' + 1) (a :: as)).neg :: .atLeast (k' + 2) (b :: bs) :: ps
  obtain ⟨sFin, eFin, hmFin⟩ := step_cut_to sF3 (a := pLit) (target := UFin)
    hmUF (eF3.1 (eF2.1 (eF1.1 hmUT)))
    (fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx <;> simp [UFin, *])
    (fun x hx => by
      simp only [UT, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [UFin])
    (by omega)
    (fun x hx => by
      simp only [UFin, List.mem_cons] at hx
      exact hx.elim (· ▸ hd_naas) fun h => h.elim (· ▸ hd_bbs) (hd_ps x))
  refine ⟨sFin, ((((e0T.trans eF1).trans eF2).trans eF3).trans eFin).mono ?_, hmFin⟩
  have hps_le : (TCFormula.or ps).subSize + 1 = (TCFormula.or (pLit :: ps)).subSize := by
    rw [subSize_or_cons, hp_sz]
    omega
  have hBpos : 4 ≤ B := by
    have := a.subSize_pos
    have := b.subSize_pos
    have := (TCFormula.or as).subSize_pos
    have := (TCFormula.or bs).subSize_pos
    omega
  simp only [UT1, UT, UFin, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, hp_sz, B] at hps_le hBpos ⊢
  omega

private theorem derive_shift_base_row {n r : ℕ} (hr : r < n + 1) (K : ℕ)
    (st : DepthProof (phpHypotheses n) 3)
    (hpig : .or (pigeonPrefix n ⟨r, hr⟩ n) ∈ st.lines) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * (n + 5)) ∧
      ∀ k < K, .or ((TCFormula.atLeast k []).neg :: .atLeast (k + 1) [] ::
        pigeonPrefix n ⟨r, hr⟩ n) ∈ st'.lines := by
  induction K with
  | zero =>
    exact ⟨st, by simpa using DepthProofState.Extends.refl st, fun _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih
    have hd_tgt : (TCFormula.or ((TCFormula.atLeast K []).neg :: .atLeast (K + 1) [] ::
        pigeonPrefix n ⟨r, hr⟩ n)).depth ≤ 3 :=
      TCFormula.depth_or_le fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp [TCFormula.depth_neg, TCFormula.depth]
        · simp [TCFormula.depth]
        · exact (depth_mem_pigeonPrefix hx).trans (by omega)
    obtain ⟨sC, eC, hmC⟩ := step_weaken sB (eB.1 hpig)
      (fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hd_tgt
    have hsz : (TCFormula.or ((TCFormula.atLeast K []).neg :: .atLeast (K + 1) [] ::
        pigeonPrefix n ⟨r, hr⟩ n)).subSize ≤ n + 5 := by
      have hp := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ n
      simp only [subSize_or_cons, TCFormula.subSize_neg, TCFormula.subSize_atLeast,
        List.map_nil, List.sum_nil]
      omega
    refine ⟨sC, (eB.trans eC).mono (by simp only [Nat.succ_mul]; omega), fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact eC.1 (hB k hlt)
    · exact hmC

private theorem derive_shift_row {n r t₀ K : ℕ} (hr : r < n + 1) (ht₀ : t₀ < n) (hK : K ≤ n + 1)
    (st : DepthProof (phpHypotheses n) 3)
    (hloc1 : .or [(occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩).neg,
      .lit (⟨r, hr⟩, ⟨t₀, ht₀⟩) false] ∈ st.lines)
    (hloc2 : .or [(occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩).neg,
      occ n (r + 1) hr ⟨t₀, ht₀⟩] ∈ st.lines)
    (hloc3 : .or [.lit (⟨r, hr⟩, ⟨t₀, ht₀⟩) false, occ n (r + 1) hr ⟨t₀, ht₀⟩] ∈ st.lines)
    (hmono : ∀ k ≤ n,
      .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1))).neg,
           .atLeast k (occRowFrom n (r + 1) hr (t₀ + 1))] ∈ st.lines)
    (hprev : ∀ k ≤ n,
      .or ((TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1))).neg ::
           .atLeast (k + 1) (occRowFrom n (r + 1) hr (t₀ + 1)) ::
           pigeonPrefix n ⟨r, hr⟩ (t₀ + 1)) ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * (240 * B)) ∧
      ∀ k < K,
        .or ((TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t₀)).neg ::
             .atLeast (k + 1) (occRowFrom n (r + 1) hr t₀) ::
             pigeonPrefix n ⟨r, hr⟩ t₀) ∈ st'.lines := by
  intro B
  let j₀ : Fin n := ⟨t₀, ht₀⟩
  let pLit : TCFormula (Fin (n + 1) × Fin n) := .lit (⟨r, hr⟩, j₀) true
  let a := occ n r (Nat.le_of_lt hr) j₀
  let b := occ n (r + 1) hr j₀
  let as := occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1)
  let bs := occRowFrom n (r + 1) hr (t₀ + 1)
  let ps := pigeonPrefix n ⟨r, hr⟩ t₀
  have ha_eq : occRowFrom n r (Nat.le_of_lt hr) t₀ = a :: as := occRowFrom_cons _ ht₀
  have hb_eq : occRowFrom n (r + 1) hr t₀ = b :: bs := occRowFrom_cons _ ht₀
  have hps_eq : pigeonPrefix n ⟨r, hr⟩ (t₀ + 1) = ps ++ [pLit] := pigeonPrefix_succ _ ht₀
  have hB_ge : a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or (pLit :: ps)).subSize ≤ B := by
    have := subSize_occ n r (Nat.le_of_lt hr) j₀
    have := subSize_occ n (r + 1) hr j₀
    have := subSize_or_occRowFrom_le n r (Nat.le_of_lt hr) (t₀ + 1)
    have := subSize_or_occRowFrom_le n (r + 1) hr (t₀ + 1)
    have := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ t₀
    have h6s : (TCFormula.or (pLit :: ps)).subSize = 1 + (TCFormula.or ps).subSize := by
      rw [subSize_or_cons]
      rfl
    have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    dsimp only [B]
    nlinarith
  induction K with
  | zero =>
    exact ⟨st, by simpa using DepthProofState.Extends.refl st, fun _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih (Nat.le_of_succ_le hK)
    cases K with
    | zero =>
      have hH0 :
          .or ((TCFormula.atLeast 0 as).neg :: .atLeast 1 bs :: (ps ++ [pLit])) ∈ sB.lines := by
        have hm := hprev 0 (Nat.zero_le n)
        rw [hps_eq] at hm
        exact eB.1 hm
      obtain ⟨sFin, eFin, hmFin⟩ := step_shift_zero sB (a := a) (b := b) (pLit := pLit)
        (eB.1 hloc3) (eB.1 (hmono 0 (Nat.zero_le n))) hH0 rfl rfl
        (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        (fun x hx => depth_mem_occRowFrom hx) (fun x hx => depth_mem_occRowFrom hx)
        (fun x hx => depth_mem_pigeonPrefix hx)
      refine ⟨sFin, (eB.trans eFin).mono (by
        rw [Nat.zero_mul, Nat.one_mul, Nat.zero_add]
        exact Nat.mul_le_mul_left 240 hB_ge), fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      rw [ha_eq, hb_eq]
      exact hmFin
    | succ k' =>
      have hH_hi : .or ((TCFormula.atLeast (k' + 1) as).neg :: .atLeast (k' + 2) bs ::
          (ps ++ [pLit])) ∈ sB.lines := by
        have hm := hprev (k' + 1) (by omega)
        rw [hps_eq] at hm
        exact eB.1 hm
      have hH_lo : .or ((TCFormula.atLeast k' as).neg :: .atLeast (k' + 1) bs ::
          (ps ++ [pLit])) ∈ sB.lines := by
        have hm := hprev k' (by omega)
        rw [hps_eq] at hm
        exact eB.1 hm
      obtain ⟨sFin, eFin, hmFin⟩ := step_shift_succ sB k' (a := a) (b := b) (pLit := pLit)
        (eB.1 hloc1) (eB.1 hloc2) (eB.1 hloc3) (eB.1 (hmono (k' + 1) (by omega))) hH_hi hH_lo
        rfl rfl (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        (fun x hx => depth_mem_occRowFrom hx) (fun x hx => depth_mem_occRowFrom hx)
        (fun x hx => depth_mem_pigeonPrefix hx)
      refine ⟨sFin, (eB.trans eFin).mono (by
        rw [Nat.succ_mul (k' + 1)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 240 hB_ge) _), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact eFin.1 (hB k hlt)
      · rw [ha_eq, hb_eq]
        exact hmFin

/-- Inductive step `I(r) ⊢ I(r + 1)` for pigeon `r < n + 1`:
builds the shifted table
`H(r, t, k) := ¬Th_k(occRowFrom r t) ∨ Th_{k+1}(occRowFrom (r + 1) t) ∨ pigeonPrefix r t`
for `t = n, n - 1, …, 0` and `k = 0, …, n`, then cuts `H(r, 0, r)` with `I(r)`. -/
private theorem derive_level_step {n r : ℕ} (hr : r < n + 1)
    (st : DepthProof (phpHypotheses n) 3)
    (hIr : .or [.atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0)] ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (3 * (n + 1) * (n + 1) * (120 * B) + n * (22 * n + 80) + 20 * B) ∧
      .or [.atLeast (r + 1) (occRowFrom n (r + 1) hr 0)] ∈ st'.lines := by
  intro B
  obtain ⟨st1, e1, hloc⟩ := derive_row_local hr st
  obtain ⟨st2, e2, hmono⟩ := derive_suffix_mono hr st1 (fun j => let ⟨_, h2, _⟩ := hloc j; h2)
  let pigCl := TCFormula.or (pigeonPrefix n ⟨r, hr⟩ n)
  have hpig_mem : pigCl ∈ phpHypotheses n := by
    rw [show pigCl = .or ((List.finRange n).map fun j => .lit (⟨r, hr⟩, j) true) by
      simp [pigCl, pigeonPrefix_full]]
    exact mem_phpHypotheses.mpr (Or.inl ⟨⟨r, hr⟩, rfl⟩)
  have hpig_dep : pigCl.depth ≤ 3 :=
    (TCFormula.depth_or_le fun x hx => depth_mem_pigeonPrefix hx).trans (by omega)
  let st3 := st2.push pigCl (st2.proof.hyp hpig_mem) hpig_dep
  have e3 := st2.extends_push pigCl (st2.proof.hyp hpig_mem) hpig_dep rfl
  have hshift : ∀ (len : ℕ) (hlen : len ≤ n),
      ∃ s1 : DepthProof (phpHypotheses n) 3,
        st3.Extends s1 ((len + 1) * (n + 1) * (240 * B)) ∧
        ∀ t, n - len ≤ t → t ≤ n → ∀ k ≤ n,
          .or ((TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t)).neg ::
               .atLeast (k + 1) (occRowFrom n (r + 1) hr t) ::
               pigeonPrefix n ⟨r, hr⟩ t) ∈ s1.lines := by
    intro len
    induction len with
    | zero =>
      intro _
      obtain ⟨s1, e1', h1'⟩ := derive_shift_base_row hr (n + 1) st3 List.mem_cons_self
      refine ⟨s1, e1'.mono (by dsimp only [B]; nlinarith), fun t ht1 ht2 k hk => ?_⟩
      have htn : t = n := by omega
      subst htn
      rw [occRowFrom_eq_nil, occRowFrom_eq_nil]
      exact h1' k (Nat.lt_succ_of_le hk)
    | succ len ih =>
      intro hlen
      obtain ⟨s1, e1', h1'⟩ := ih (Nat.le_of_succ_le hlen)
      let t₀ : ℕ := n - (len + 1)
      have ht₀ : t₀ < n := by omega
      obtain ⟨hloc1, hloc2, hloc3⟩ := hloc ⟨t₀, ht₀⟩
      have hs1_1 : st1.lines ⊆ s1.lines := fun x hx => e1'.1 (e3.1 (e2.1 hx))
      have hs1_2 : st2.lines ⊆ s1.lines := fun x hx => e1'.1 (e3.1 hx)
      obtain ⟨s2, e2', h2'⟩ := derive_shift_row hr ht₀ le_rfl s1
        (hs1_1 hloc1) (hs1_1 hloc2) (hs1_1 hloc3)
        (fun k hk => hs1_2 (hmono (t₀ + 1) (by omega) k hk))
        (fun k hk => h1' (t₀ + 1) (by omega) (by omega) k hk)
      refine ⟨s2, (e1'.trans e2').mono (le_of_eq (by ring)), fun t ht1 ht2 k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
      · exact h2' k (Nat.lt_succ_of_le hk)
      · exact e2'.1 (h1' t (by omega) ht2 k hk)
  obtain ⟨st4, e4, h4⟩ := hshift n le_rfl
  have hH_final : .or [(TCFormula.atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0)).neg,
      .atLeast (r + 1) (occRowFrom n (r + 1) hr 0)] ∈ st4.lines := by
    have h := h4 0 (by omega) (Nat.zero_le n) r (Nat.le_of_lt_succ hr)
    rwa [pigeonPrefix_zero] at h
  obtain ⟨st5, e5, hm5⟩ := step_cut_to st4
    (a := .atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0))
    (target := [.atLeast (r + 1) (occRowFrom n (r + 1) hr 0)])
    (e4.1 (e3.1 (e2.1 (e1.1 hIr)))) hH_final
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl <;> simp)
    (by have := TCFormula.depth_atLeast_le (k := r) (fun x hx => depth_mem_occRowFrom (n := n)
          (r := r) (t := 0) (hr := Nat.le_of_lt hr) hx); omega)
    (fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      have := TCFormula.depth_atLeast_le (k := r + 1) (fun x hx => depth_mem_occRowFrom (n := n)
        (r := r + 1) (t := 0) (hr := hr) hx)
      omega)
  refine ⟨st5, (((e1.trans e2).trans e3).trans e4 |>.trans e5).mono ?_, hm5⟩
  have hsz_pig : pigCl.subSize ≤ n + 1 := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ n
  have hsz_a := subSize_atLeast_occRowFrom_le n r (Nat.le_of_lt hr) 0 r
  have hsz_b : (TCFormula.or [.atLeast (r + 1) (occRowFrom n (r + 1) hr 0)]).subSize ≤ B := by
    rw [subSize_or_cons, subSize_or_nil, subSize_atLeast_eq_or]
    have := subSize_or_occRowFrom_le n (r + 1) hr 0
    have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    dsimp only [B]
    nlinarith
  have hB1 : n + 1 ≤ B := by dsimp only [B]; nlinarith
  dsimp only [B] at hsz_a hsz_b hB1 ⊢
  nlinarith

private theorem derive_atLeast_nil_neg_all (n K : ℕ) (st : DepthProof (phpHypotheses n) 3) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * 2) ∧
      ∀ k, 0 < k → k < K → .or [(TCFormula.atLeast k []).neg] ∈ st'.lines := by
  induction K with
  | zero =>
    exact ⟨st, by simpa using DepthProofState.Extends.refl st, fun _ _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih
    cases K with
    | zero => exact ⟨sB, eB.mono (by omega), fun _ _ _ => by omega⟩
    | succ k' =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastNil sB k'
      refine ⟨sC, (eB.trans eC).mono (by omega), fun k h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
      · exact eC.1 (hB k h1 hlt)
      · exact hmC

private theorem step_top_contradiction_cons {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k' : ℕ) {a : TCFormula V} {as : List (TCFormula V)}
    (h_hi : .or [(TCFormula.atLeast (k' + 1) as).neg] ∈ st.lines)
    (h_lo : .or [(TCFormula.atLeast k' as).neg] ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (has_dep : ∀ x ∈ as, x.depth ≤ 1)
    {B : ℕ} (hB6 : 6 ≤ B)
    (hsz_as : (TCFormula.or as).subSize ≤ B)
    (hsz_aas : (TCFormula.or (a :: as)).subSize ≤ B) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (24 * B) ∧
      .or [(TCFormula.atLeast (k' + 1) (a :: as)).neg] ∈ st'.lines := by
  have hd_as : ∀ m, (TCFormula.atLeast m as).depth ≤ 2 := fun _ =>
    TCFormula.depth_atLeast_le has_dep
  have hd_aas : (TCFormula.atLeast (k' + 1) (a :: as)).depth ≤ 2 :=
    depth_atLeast_cons_le ha_dep has_dep
  obtain ⟨sC, eC, hET⟩ := step_atLeastConsElimTail st k' ha_dep has_dep
  let U1 := [(TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast k' as]
  obtain ⟨sD, eD, hmU1⟩ := step_cut_to sC (a := .atLeast (k' + 1) as) (target := U1) hET (eC.1 h_hi)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl <;> simp [U1])
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (by have := hd_as (k' + 1); omega)
    (fun x hx => by
      simp only [U1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [TCFormula.depth_neg]; omega
      · have := hd_as k'; omega)
  let U2 := [(TCFormula.atLeast (k' + 1) (a :: as)).neg]
  obtain ⟨sE, eE, hmU2⟩ := step_cut_to sD (a := .atLeast k' as) (target := U2)
    hmU1 (eD.1 (eC.1 h_lo))
    (fun x hx => by simp only [U1, List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl <;> simp [U2])
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (by have := hd_as k'; omega)
    (fun x hx => by
      simp only [U2, List.mem_singleton] at hx
      subst hx
      rw [TCFormula.depth_neg]
      omega)
  refine ⟨sE, ((eC.trans eD).trans eE).mono ?_, hmU2⟩
  simp only [U1, U2, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or] at hsz_as hsz_aas ⊢
  omega

private theorem derive_top_contradiction_row {n len K : ℕ} (hlen : len + 1 ≤ n) (hK : K ≤ n + 2)
    (st : DepthProof (phpHypotheses n) 3)
    (hprev : ∀ k, len < k → k ≤ n + 1 →
      .or [(TCFormula.atLeast k (occRowFrom n (n + 1) le_rfl (n - len))).neg] ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * (24 * B)) ∧
      ∀ k, len + 1 < k → k < K →
        .or [(TCFormula.atLeast k (occRowFrom n (n + 1) le_rfl (n - (len + 1)))).neg] ∈
          st'.lines := by
  intro B
  let t₀ := n - (len + 1)
  have ht₀ : t₀ < n := by omega
  have ht₀_succ : t₀ + 1 = n - len := by omega
  let a := occ n (n + 1) le_rfl ⟨t₀, ht₀⟩
  let as := occRowFrom n (n + 1) le_rfl (t₀ + 1)
  have ha_eq : occRowFrom n (n + 1) le_rfl t₀ = a :: as := occRowFrom_cons _ ht₀
  have hsz_as : (TCFormula.or as).subSize ≤ B := by
    simpa only [subSize_atLeast_eq_or] using
      subSize_atLeast_occRowFrom_le n (n + 1) le_rfl (t₀ + 1) 0
  have hsz_aas : (TCFormula.or (a :: as)).subSize ≤ B := by
    rw [← ha_eq]
    simpa only [subSize_atLeast_eq_or] using subSize_atLeast_occRowFrom_le n (n + 1) le_rfl t₀ 0
  induction K with
  | zero =>
    exact ⟨st, by simpa using DepthProofState.Extends.refl st, fun _ _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih (Nat.le_of_succ_le hK)
    by_cases hgt : len + 1 < K
    · obtain ⟨k', rfl⟩ : ∃ k', K = k' + 1 := ⟨K - 1, by omega⟩
      have h_hi : .or [(TCFormula.atLeast (k' + 1) as).neg] ∈ sB.lines := by
        have hm := hprev (k' + 1) (by omega) (by omega)
        rw [← ht₀_succ] at hm
        exact eB.1 hm
      have h_lo : .or [(TCFormula.atLeast k' as).neg] ∈ sB.lines := by
        have hm := hprev k' (by omega) (by omega)
        rw [← ht₀_succ] at hm
        exact eB.1 hm
      obtain ⟨sE, eE, hmE⟩ := step_top_contradiction_cons sB k' h_hi h_lo
        (depth_occ_le _ _ _ _) (fun x hx => depth_mem_occRowFrom hx) (by omega) hsz_as hsz_aas
      refine ⟨sE, (eB.trans eE).mono (le_of_eq (by ring)), fun k hk1 hk2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
      · exact eE.1 (hB k hk1 hlt)
      · change .or [(TCFormula.atLeast (k' + 1) (occRowFrom n (n + 1) le_rfl t₀)).neg] ∈ sE.lines
        rw [ha_eq]
        exact hmE
    · exact ⟨sB, eB.mono (by simp only [Nat.succ_mul]; omega), fun k hk1 hk2 => hB k hk1 (by omega)⟩

/-- Derive `¬Th_{n + 1}(occRowFrom n (n + 1) le_rfl 0)` (threshold exceeds list length `n`)
in depth `≤ 3` and size `O(n^4)`. -/
private theorem derive_top_contradiction (n : ℕ) (st : DepthProof (phpHypotheses n) 3) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' ((n + 1) * (n + 2) * (24 * B)) ∧
      .or [(TCFormula.atLeast (n + 1) (occRowFrom n (n + 1) le_rfl 0)).neg] ∈ st'.lines := by
  intro B
  have haux : ∀ (len : ℕ) (hlen : len ≤ n),
      ∃ s1 : DepthProof (phpHypotheses n) 3,
        st.Extends s1 ((len + 1) * (n + 2) * (24 * B)) ∧
        ∀ k, len < k → k ≤ n + 1 →
          .or [(TCFormula.atLeast k (occRowFrom n (n + 1) le_rfl (n - len))).neg] ∈ s1.lines := by
    intro len
    induction len with
    | zero =>
      intro _
      obtain ⟨s1, e1, h1⟩ := derive_atLeast_nil_neg_all n (n + 2) st
      refine ⟨s1, e1.mono (by dsimp only [B]; nlinarith), fun k hk1 hk2 => ?_⟩
      simp only [Nat.sub_zero, occRowFrom_eq_nil]
      exact h1 k hk1 (Nat.lt_succ_of_le hk2)
    | succ len ih =>
      intro hlen
      obtain ⟨s1, e1, h1⟩ := ih (Nat.le_of_succ_le hlen)
      obtain ⟨s2, e2, h2⟩ := derive_top_contradiction_row hlen le_rfl s1 h1
      exact ⟨s2, (e1.trans e2).mono (le_of_eq (by ring)),
        fun k hk1 hk2 => h2 k hk1 (Nat.lt_succ_of_le hk2)⟩
  obtain ⟨st', e, h⟩ := haux n le_rfl
  refine ⟨st', e, ?_⟩
  simpa using h (n + 1) (Nat.lt_succ_self n) le_rfl

end PHPRefutation

/-- Explicit polynomial `O((n + 1)^5)` symbol-size upper bound for our depth-`3` `TC⁰`-Frege
refutation of `PHP^{n+1}_n`. -/
@[expose] def phpSizeBound (n : ℕ) : ℕ :=
  2000 * (n + 2) ^ 5

/-- **Constant-depth, polynomial-size `TC⁰`-Frege refutation of `PHP^{n+1}_n`**
[MacielPitassi1998; BonetPitassiRaz2000]: for every `n : ℕ`, `PHP^{n+1}_n` has a `TC⁰`-Frege
refutation of **depth `≤ 3`** and total symbol size at most
`phpSizeBound n = 2000 * (n + 2) ^ 5`. -/
theorem pigeonhole_refutableInDepthAndSize (n : ℕ) :
    RefutableInDepthAndSize (phpHypotheses n) 3 (phpSizeBound n) := by
  let B := 3 * (n + 1) ^ 2 + 10
  let st0 : DepthProof (phpHypotheses n) 3 := DepthProofState.empty .nil
  obtain ⟨st1, e1, hm1⟩ := step_atLeastZero st0 (fs := occRowFrom n 0 (Nat.zero_le _) 0)
    fun y hy => depth_mem_occRowFrom hy
  have hloop : ∀ (r : ℕ) (hr : r ≤ n + 1),
      ∃ st : DepthProof (phpHypotheses n) 3,
        st1.Extends st (r * (3 * (n + 1) * (n + 1) * (120 * B) + n * (22 * n + 80) + 20 * B)) ∧
        .or [.atLeast r (occRowFrom n r hr 0)] ∈ st.lines := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨st1, by simpa using DepthProofState.Extends.refl st1, hm1⟩
    | succ r ih =>
      intro hr
      obtain ⟨stA, eA, hmA⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨stB, eB, hmB⟩ := derive_level_step hr stA hmA
      exact ⟨stB, (eA.trans eB).mono (by dsimp only [B]; exact le_of_eq (by ring)), hmB⟩
  obtain ⟨st2, e2, hm2⟩ := hloop (n + 1) le_rfl
  obtain ⟨st3, e3, hm3⟩ := derive_top_contradiction n st2
  obtain ⟨st4, e4, hm4⟩ := step_cut_to st3
    (a := .atLeast (n + 1) (occRowFrom n (n + 1) le_rfl 0)) (target := [])
    (e3.1 hm2) hm3
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (by have := TCFormula.depth_atLeast_le (k := n + 1)
          (fun x hx => depth_mem_occRowFrom (n := n) (r := n + 1) (t := 0) (hr := le_rfl) hx)
        omega)
    (fun _ hx => by cases hx)
  refine ⟨st4.lines, st4.proof, hm4, st4.depth_le, ?_⟩
  have htot := (((e1.trans e2).trans e3).trans e4).2
  have hsz0 : proofSize st0.lines = 0 := rfl
  have hsz_i0 : (TCFormula.or [.atLeast 0 (occRowFrom n 0 (Nat.zero_le _) 0)]).subSize ≤ B := by
    rw [subSize_or_cons, subSize_or_nil, subSize_atLeast_eq_or]
    have := subSize_or_occRowFrom_le n 0 (Nat.zero_le _) 0
    have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    dsimp only [B]
    nlinarith
  have hsz_top := subSize_atLeast_occRowFrom_le n (n + 1) le_rfl 0 (n + 1)
  have hsz_nil : (TCFormula.or ([] : List (TCFormula (Fin (n + 1) × Fin n)))).subSize = 1 := rfl
  have hbound :
      B + (n + 1) * (3 * (n + 1) * (n + 1) * (120 * B) + n * (22 * n + 80) + 20 * B) +
        (n + 1) * (n + 2) * (24 * B) + (2 * B + 5) ≤ phpSizeBound n := by
    dsimp only [phpSizeBound, B]
    have h1 : (n + 2) ^ 5 = n ^ 5 + 10 * n ^ 4 + 40 * n ^ 3 + 80 * n ^ 2 + 80 * n + 32 := by ring
    have h2 :
        (3 * (n + 1) ^ 2 + 10) +
          (n + 1) * (3 * (n + 1) * (n + 1) * (120 * (3 * (n + 1) ^ 2 + 10)) +
            n * (22 * n + 80) + 20 * (3 * (n + 1) ^ 2 + 10)) +
          (n + 1) * (n + 2) * (24 * (3 * (n + 1) ^ 2 + 10)) +
          (2 * (3 * (n + 1) ^ 2 + 10) + 5)
        = 1080 * n ^ 5 + 5472 * n ^ 4 + 14842 * n ^ 3 + 22779 * n ^ 2 + 17902 * n + 5608 := by
      ring
    rw [h1, h2]
    omega
  rw [hsz0, hsz_nil] at htot
  dsimp only [B] at htot hsz_i0 hsz_top hbound
  omega

/-- `phpSizeBound` is polynomially bounded. -/
theorem polynomiallyBounded_phpSizeBound : Cslib.PolynomiallyBounded phpSizeBound := by
  rw [Cslib.polynomiallyBounded_iff_le]
  refine ⟨2000 * 2 ^ 5, 5, fun n => ?_⟩
  simp only [phpSizeBound]
  have h : n + 2 ≤ 2 * (n + 1) := by omega
  calc 2000 * (n + 2) ^ 5
      ≤ 2000 * (2 * (n + 1)) ^ 5 := Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left h 5)
    _ = 2000 * 2 ^ 5 * (n + 1) ^ 5 := by ring

/-- **Unconditional exponential separation `AC⁰-Frege < TC⁰-Frege` on `PHP^{n+1}_n`**
[PitassiBeameImpagliazzo1993; KrajicekPudlakWoods1995; MacielPitassi1998; BonetPitassiRaz2000]:
for every fixed `AC⁰`-Frege depth `d` and every `n : ℕ`, `PHP^{n+1}_n` has a depth-`3`
`TC⁰`-Frege refutation of polynomial size `phpSizeBound n = 2000 * (n + 2) ^ 5`, while every
depth-`d` unbounded-fan-in `AC⁰`-Frege (`DMFrege`) refutation of the exact same `PHP^{n+1}_n`
hypotheses requires symbol size at least `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)` (which grows
stretched-exponentially once `n ≥ 64 ^ (2 * 4 ^ d)`). -/
theorem exponential_separation_from_DMFrege (d n : ℕ) :
    RefutableInDepthAndSize (phpHypotheses n) 3 (phpSizeBound n) ∧
    ∀ L : List (DMFormula (Fin (n + 1) × Fin n)),
      PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L →
      .or [] ∈ L →
      (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ PHP.DMFrege.proofSize L :=
  ⟨pigeonhole_refutableInDepthAndSize n, fun _ hproof href hdepth =>
    PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdepth⟩

/-- **Bounded-depth `AC⁰`-Frege does not polynomially simulate depth-`3` `TC⁰`-Frege**: for every
fixed `AC⁰`-Frege depth `d`, no polynomially bounded function `f` maps the symbol size of a
depth-`3` `TC⁰`-Frege refutation of `PHP^{n+1}_n` to an upper bound on depth-`d` `AC⁰`-Frege
refutation size. -/
theorem not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧
      ∀ n, ∀ s, RefutableInDepthAndSize (phpHypotheses n) 3 s →
        ∃ L : List (DMFormula (Fin (n + 1) × Fin n)),
          PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L ∧
          .or [] ∈ L ∧ (∀ g ∈ L, g.depth ≤ d) ∧ PHP.DMFrege.proofSize L ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨c, k, hfk⟩ := Cslib.polynomiallyBounded_iff_le.mp hf
  -- `f (phpSizeBound n) ≤ c * (2000 * (n + 2)^5 + 1)^k ≤ n^(6 * k + 1)` for `n ≥ c + 64002`.
  let e : ℕ := 6 * k + 1
  obtain ⟨n₀, hn₀⟩ := PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation d e
  let N : ℕ := max n₀ (c + 64002)
  obtain ⟨L, hL, href, hdep, hsz⟩ := hsim N (phpSizeBound N) (pigeonhole_refutableInDepthAndSize N)
  have hlb : N ^ e < PHP.DMFrege.proofSize L := hn₀ N (le_max_left _ _) L hL href hdep
  have hNc : c + 64002 ≤ N := le_max_right _ _
  have hpb : phpSizeBound N + 1 ≤ N ^ 6 := by
    have hN2 : N + 2 ≤ 2 * N := by omega
    have hN5 : 1 ≤ N ^ 5 := Nat.one_le_pow 5 N (by omega)
    calc phpSizeBound N + 1
        = 2000 * (N + 2) ^ 5 + 1 := rfl
      _ ≤ 2000 * (2 * N) ^ 5 + 1 := by
          have := Nat.pow_le_pow_left hN2 5; omega
      _ = 64000 * N ^ 5 + 1 := by ring
      _ ≤ 64001 * N ^ 5 := by omega
      _ ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ 6 := by ring
  have hub : f (phpSizeBound N) ≤ N ^ e := by
    calc f (phpSizeBound N)
        ≤ c * (phpSizeBound N + 1) ^ k := hfk (phpSizeBound N)
      _ ≤ N * (N ^ 6) ^ k := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hpb k)
      _ = N ^ e := by rw [← pow_mul, ← pow_succ']
  omega

end TC0Frege

end Cslib.Logic.PL
