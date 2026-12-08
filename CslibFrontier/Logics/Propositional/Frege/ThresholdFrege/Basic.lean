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
public import CslibFrontier.Logics.Propositional.LineProof
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided Tait-style `TC⁰`-Frege: soundness, completeness, and separation from `AC⁰`-Frege

This module defines a one-sided Tait-style bounded-depth threshold Frege proof system
(`Cslib.Logic.PL.TCFormula` / `Cslib.Logic.PL.TC0Frege`) over unbounded-fan-in De Morgan formulas
with **ordered** input lists, **pushed-down negation**, and exact counting threshold gates
`Th_k(f₁, …, fₘ)` (`Cslib.Logic.PL.TCFormula.atLeast`), together with an explicit depth-`3`,
polynomial-size refutation of the pigeonhole principle `PHP^{n+1}_n` and an unconditional
exponential separation from bounded-depth `AC⁰`-Frege (`PHP.DMFrege`).

## Model, resource conventions, and source attribution

* **Syntax and semantics (`TCFormula`):** `TCFormula V` has constructors `.lit`, `.or`, `.and`, and
  `.atLeast k fs` over ordered lists `fs : List (TCFormula V)` (so duplicate inputs are counted
  with multiplicity). Negation `TCFormula.neg` is pushed down to literals via De Morgan's laws and
  threshold duality `(atLeast k fs).neg = atLeast (fs.length + 1 - k) (fs.map neg)`. Boolean
  duality `f.neg.eval σ = !f.eval σ` holds for every `k : ℕ`; syntactic involution holds when
  `k ≤ fs.length + 1` and truncates above arity (for instance, `(atLeast 2 []).neg.neg =
  atLeast 1 []`).
* **Resource conventions:** `TCFormula.subSize` counts syntax-tree nodes, treating each indexed
  threshold gate `atLeast k fs` as a **single symbol** (cost `1 + (fs.map subSize).sum`), and
  `TC0Frege.proofSize` sums `TCFormula.subSize` over all lines of a proof. `TCFormula.depth`
  counts nesting of non-empty connectives (`.or`, `.and`, `.atLeast`), with literals and nullary
  connectives at depth `0`.
* **Proof system (`TC0Frege.IsProof` / `TC0Frege.rules`):** One-sided Tait-style disjunction
  calculus extending `PHP.DMFrege.IsProof` (`excludedMiddle`, `weaken`, `orMerge`, `orUnmerge`,
  `andIntro`, `cut`) with six one-sided recursive threshold axiom schemata (`atLeastZero`,
  `atLeastNil`, `atLeastConsIntroRight`, `atLeastConsIntroLeft`, `atLeastConsElimHead`,
  `atLeastConsElimTail`). Wired onto `Cslib.Logic.PL.LineProof` via
  `TC0Frege.isProof_iff_lineProof`, which supplies soundness (`TC0Frege.IsProof.eval`), linear-line
  depth-`1` simulation of Resolution (`CNF.IsProof.tc0frege`), and depth-`1` completeness on
  unsatisfiable CNFs (`CNF.exists_tc0frege_refutation_iff_not_satisfiable`).
* **Source attribution:** The threshold-Frege calculus, its recursive threshold axiomatization, and
  the existence of polynomial-size constant-depth PHP refutations are inspired by
  [Bonet, Pitassi, and Raz][BonetPitassiRaz2000] (§2, Definitions 2.1–2.2, pp. 1944–1945; Claim
  7.41, p. 1964). Bonet–Pitassi–Raz §2 defines a two-sided calculus with unordered multiset gate
  inputs, separate negation and parity (`Mod_q`) connectives, and left/right threshold inference
  rules, and Claim 7.41 does not supply this explicit construction or its depth/size constants.
  The explicit depth-`3`, `2000 * (n + 2)^5` tree-node-count refutation
  (`TC0Frege.pigeonhole_refutableInDepthAndSize`) and the combined separation theorems
  (`TC0Frege.exponential_separation_from_DMFrege`,
  `TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole`) are library-original
  results for the stated one-sided Tait-style `TC0Frege` calculus, directly depending on the
  existing Lean `PHP.DMFrege` lower bound in
  `CslibFrontier/Logics/Propositional/Frege/BoundedDepthPHP.lean`
  (`PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` and
  `PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`, whose background sources
  [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993] and
  [Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] use different proof systems, PHP variants,
  and depth/size conventions).

## Main definitions

* `Cslib.Logic.PL.TCFormula`: threshold De Morgan formulas with `eval`, `neg`, `subSize`, `depth`,
  `ofDM`, `ofClause`.
* `Cslib.Logic.PL.TC0Frege.IsProof`, `Cslib.Logic.PL.TC0Frege.IsRule`,
  `Cslib.Logic.PL.TC0Frege.rules`, `Cslib.Logic.PL.TC0Frege.proofSize`,
  `Cslib.Logic.PL.TC0Frege.RefutableInDepthAndSize`.
* `Cslib.Logic.PL.TC0Frege.phpHypotheses`, `Cslib.Logic.PL.TC0Frege.phpSizeBound`.

## Main results

* `Cslib.Logic.PL.TC0Frege.isProof_iff_lineProof`: `TC0Frege` proofs as `LineProof` derivations.
* `Cslib.Logic.PL.TC0Frege.IsProof.eval`, `Cslib.Logic.PL.CNF.not_satisfiable_of_tc0frege`,
  `Cslib.Logic.PL.CNF.IsProof.tc0frege`,
  `Cslib.Logic.PL.CNF.exists_tc0frege_refutation_iff_not_satisfiable`: soundness, depth-`1`
  linear-line simulation of Resolution, and depth-`1` completeness on CNFs.
* `Cslib.Logic.PL.PHP.DMFrege.IsProof.toTC0Frege`: exact embedding of `AC⁰`-Frege into
  `TC⁰`-Frege preserving depth and total tree-node size.
* `Cslib.Logic.PL.TC0Frege.pigeonhole_refutableInDepthAndSize`: explicit depth-`3`,
  `2000 * (n + 2)^5` tree-node-count `TC0Frege` refutation of `PHP^{n+1}_n`.
* `Cslib.Logic.PL.TC0Frege.exponential_separation_from_DMFrege`,
  `Cslib.Logic.PL.TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole`:
  unconditional exponential separation of depth-`3` `TC0Frege` over bounded-depth `PHP.DMFrege`
  on `PHP^{n+1}_n` under tree-node-count size.

## References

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

/-- Unbounded-fan-in De Morgan formulas over ordered input lists augmented with exact threshold
gates `Th_k(fs)`. The empty disjunction `.or []` represents `⊥` and the empty conjunction
`.and []` represents `⊤`. `atLeast k fs` holds iff at least `k` formulas in `fs` (counted with
multiplicity) evaluate to `true`. -/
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

private theorem map_attach_eq_map {α β : Type*} (l : List α) (g : α → β) :
    (l.attach.map fun ⟨x, _⟩ => g x) = l.map g := by
  have h : (fun x : {y // y ∈ l} => match x with | ⟨y, _⟩ => g y) = g ∘ Subtype.val :=
    funext fun ⟨_, _⟩ => rfl
  simp [h, ← List.map_map]

private theorem any_attach_eq_any {α : Type*} (l : List α) (p : α → Bool) :
    (l.attach.any fun ⟨x, _⟩ => p x) = l.any p := by
  have h : (fun x : {y // y ∈ l} => match x with | ⟨y, _⟩ => p y) = p ∘ Subtype.val :=
    funext fun ⟨_, _⟩ => rfl
  simp [h, ← List.any_map]

private theorem all_attach_eq_all {α : Type*} (l : List α) (p : α → Bool) :
    (l.attach.all fun ⟨x, _⟩ => p x) = l.all p := by
  have h : (fun x : {y // y ∈ l} => match x with | ⟨y, _⟩ => p y) = p ∘ Subtype.val :=
    funext fun ⟨_, _⟩ => rfl
  simp [h, ← List.all_map]

private theorem countP_attach_eq_countP {α : Type*} (l : List α) (p : α → Bool) :
    (l.attach.countP fun ⟨x, _⟩ => p x) = l.countP p := by
  have h : (fun x : {y // y ∈ l} => match x with | ⟨y, _⟩ => p y) = p ∘ Subtype.val :=
    funext fun ⟨_, _⟩ => rfl
  simp [h, ← List.countP_map]

/-- Boolean evaluation of a threshold De Morgan formula. -/
def eval (σ : V → Bool) : TCFormula V → Bool
  | .lit v pos => if pos then σ v else !σ v
  | .or fs => fs.attach.any fun ⟨f, _⟩ => f.eval σ
  | .and fs => fs.attach.all fun ⟨f, _⟩ => f.eval σ
  | .atLeast k fs => decide (k ≤ fs.attach.countP fun ⟨f, _⟩ => f.eval σ)

@[simp] theorem eval_lit (σ : V → Bool) (v : V) (pos : Bool) :
    (TCFormula.lit v pos).eval σ = if pos then σ v else !σ v := by
  rw [eval]

@[simp] theorem eval_or (σ : V → Bool) (fs : List (TCFormula V)) :
    (TCFormula.or fs).eval σ = fs.any (eval σ) := by
  rw [eval, any_attach_eq_any]

@[simp] theorem eval_and (σ : V → Bool) (fs : List (TCFormula V)) :
    (TCFormula.and fs).eval σ = fs.all (eval σ) := by
  rw [eval, all_attach_eq_all]

@[simp] theorem eval_atLeast (σ : V → Bool) (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).eval σ = decide (k ≤ fs.countP (eval σ)) := by
  rw [eval, countP_attach_eq_countP]

/-- Negation pushed down to literals via De Morgan's laws and threshold duality:
`¬(Th_k(fs)) = Th_{|fs| + 1 - k}(fs.map neg)`.

Exact Boolean duality (`TCFormula.eval_neg`) holds for every threshold `k : ℕ`. Syntactic
involution `f.neg.neg = f` holds when every threshold satisfies `k ≤ fs.length + 1`; above arity,
truncated `ℕ` subtraction clamps the dual threshold to `0` and double negation normalizes it to
`fs.length + 1` (for example, `(TCFormula.atLeast 2 []).neg.neg = TCFormula.atLeast 1 []`),
preserving Boolean equivalence. -/
def neg : TCFormula V → TCFormula V
  | .lit v pos => .lit v (!pos)
  | .or fs => .and (fs.attach.map fun ⟨f, _⟩ => f.neg)
  | .and fs => .or (fs.attach.map fun ⟨f, _⟩ => f.neg)
  | .atLeast k fs => .atLeast (fs.length + 1 - k) (fs.attach.map fun ⟨f, _⟩ => f.neg)

@[simp] theorem neg_lit (v : V) (pos : Bool) : (lit v pos).neg = lit v (!pos) := by
  rw [neg]

@[simp] theorem neg_or (fs : List (TCFormula V)) : (TCFormula.or fs).neg = .and (fs.map neg) := by
  rw [neg, map_attach_eq_map]

@[simp] theorem neg_and (fs : List (TCFormula V)) : (TCFormula.and fs).neg = .or (fs.map neg) := by
  rw [neg, map_attach_eq_map]

@[simp] theorem neg_atLeast (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).neg = .atLeast (fs.length + 1 - k) (fs.map neg) := by
  rw [neg, map_attach_eq_map]

/-- Exact Boolean duality of `TCFormula.neg`, including all threshold parameters `k : ℕ`. -/
@[simp] theorem eval_neg (σ : V → Bool) : ∀ f : TCFormula V, f.neg.eval σ = !f.eval σ
  | .lit v pos => by cases pos <;> cases σ v <;> simp
  | .or fs => by
    rw [neg_or, eval_and, eval_or, List.all_map, Bool.eq_iff_iff]
    simp only [List.all_eq_true, Function.comp_apply, Bool.not_eq_true', List.any_eq_false]
    exact forall_congr' fun g => imp_congr_right fun hg => by rw [eval_neg σ g]; simp
  | .and fs => by
    rw [neg_and, eval_or, eval_and, List.any_map, Bool.eq_iff_iff]
    simp only [List.any_eq_true, Function.comp_apply, Bool.not_eq_true', List.all_eq_false]
    exact exists_congr fun g => and_congr_right fun hg => by rw [eval_neg σ g]; simp
  | .atLeast k fs => by
    rw [neg_atLeast, eval_atLeast, eval_atLeast, List.countP_map]
    have hcongr : fs.countP (eval σ ∘ neg) = fs.countP (fun a => !eval σ a) :=
      List.countP_congr fun g _ => by rw [Function.comp_apply, eval_neg σ g]
    have hsum : fs.length = fs.countP (eval σ) + fs.countP (fun a => !eval σ a) := by
      simpa [Bool.not_eq_true'] using List.length_eq_countP_add_countP (eval σ) (l := fs)
    have hle : fs.countP (eval σ) ≤ fs.length := List.countP_le_length
    rw [hcongr]
    by_cases hk : k ≤ fs.countP (eval σ) <;> simp [hk] <;> omega

/-- Syntax-tree size (number of nodes) of a `TCFormula`, counting each indexed threshold gate
`atLeast k fs` as a single symbol. -/
def subSize : TCFormula V → ℕ
  | .lit _ _ => 1
  | .or fs => 1 + (fs.attach.map fun ⟨f, _⟩ => f.subSize).sum
  | .and fs => 1 + (fs.attach.map fun ⟨f, _⟩ => f.subSize).sum
  | .atLeast _ fs => 1 + (fs.attach.map fun ⟨f, _⟩ => f.subSize).sum

@[simp] theorem subSize_lit (v : V) (pos : Bool) : (TCFormula.lit v pos).subSize = 1 := by
  rw [subSize]

@[simp] theorem subSize_or (fs : List (TCFormula V)) :
    (TCFormula.or fs).subSize = 1 + (fs.map subSize).sum := by
  rw [subSize, map_attach_eq_map]

@[simp] theorem subSize_and (fs : List (TCFormula V)) :
    (TCFormula.and fs).subSize = 1 + (fs.map subSize).sum := by
  rw [subSize, map_attach_eq_map]

@[simp] theorem subSize_atLeast (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).subSize = 1 + (fs.map subSize).sum := by
  rw [subSize, map_attach_eq_map]

theorem subSize_pos (f : TCFormula V) : 0 < f.subSize := by
  cases f <;> simp

@[simp] theorem subSize_neg : ∀ f : TCFormula V, f.neg.subSize = f.subSize
  | .lit _ _ => by simp
  | .or fs => by
    rw [neg_or, subSize_and, subSize_or, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left fun g _ => subSize_neg g)
  | .and fs => by
    rw [neg_and, subSize_or, subSize_and, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left fun g _ => subSize_neg g)
  | .atLeast k fs => by
    rw [neg_atLeast, subSize_atLeast, subSize_atLeast, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left fun g _ => subSize_neg g)

/-- Connective depth of a `TCFormula` (literals and nullary connectives have depth `0`). -/
def depth : TCFormula V → ℕ
  | .lit _ _ => 0
  | .or [] => 0
  | .or (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => g.depth).foldr max 0
  | .and [] => 0
  | .and (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => g.depth).foldr max 0
  | .atLeast _ [] => 0
  | .atLeast _ (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => g.depth).foldr max 0

/-- Maximum connective depth across a list of `TCFormula`s (`0` for `[]`). -/
private def listDepth (fs : List (TCFormula V)) : ℕ :=
  (fs.map depth).foldr max 0

@[simp] theorem depth_lit (v : V) (pos : Bool) : (TCFormula.lit v pos).depth = 0 := by
  rw [depth]

@[simp] theorem depth_or_nil : (TCFormula.or ([] : List (TCFormula V))).depth = 0 := by
  rw [depth]

@[simp] theorem depth_and_nil : (TCFormula.and ([] : List (TCFormula V))).depth = 0 := by
  rw [depth]

@[simp] theorem depth_atLeast_nil (k : ℕ) :
    (TCFormula.atLeast k ([] : List (TCFormula V))).depth = 0 := by
  rw [depth]

@[simp] theorem depth_or_cons (f : TCFormula V) (fs : List (TCFormula V)) :
    (TCFormula.or (f :: fs)).depth = 1 + ((f :: fs).map depth).foldr max 0 := by
  rw [depth, map_attach_eq_map]

@[simp] theorem depth_and_cons (f : TCFormula V) (fs : List (TCFormula V)) :
    (TCFormula.and (f :: fs)).depth = 1 + ((f :: fs).map depth).foldr max 0 := by
  rw [depth, map_attach_eq_map]

@[simp] theorem depth_atLeast_cons (k : ℕ) (f : TCFormula V) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k (f :: fs)).depth = 1 + ((f :: fs).map depth).foldr max 0 := by
  rw [depth, map_attach_eq_map]

private theorem listDepth_le_iff {fs : List (TCFormula V)} {k : ℕ} :
    listDepth fs ≤ k ↔ ∀ f ∈ fs, f.depth ≤ k := by
  induction fs with
  | nil => simp [listDepth]
  | cons a l ih =>
    simp only [listDepth, List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ => ih

theorem depth_or_le {fs : List (TCFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (TCFormula.or fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp
  | cons a l =>
    rw [depth_or_cons]
    have : listDepth (a :: l) ≤ d := listDepth_le_iff.mpr h
    unfold listDepth at this
    omega

theorem depth_and_le {fs : List (TCFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (TCFormula.and fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp
  | cons a l =>
    rw [depth_and_cons]
    have : listDepth (a :: l) ≤ d := listDepth_le_iff.mpr h
    unfold listDepth at this
    omega

theorem depth_atLeast_le {k : ℕ} {fs : List (TCFormula V)} {d : ℕ}
    (h : ∀ f ∈ fs, f.depth ≤ d) : (TCFormula.atLeast k fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp
  | cons a l =>
    rw [depth_atLeast_cons]
    have : listDepth (a :: l) ≤ d := listDepth_le_iff.mpr h
    unfold listDepth at this
    omega

theorem depth_lt_of_mem_or {f : TCFormula V} {fs : List (TCFormula V)} (h : f ∈ fs) :
    f.depth < (TCFormula.or fs).depth := by
  cases fs with
  | nil => cases h
  | cons a l =>
    rw [depth_or_cons]
    have := listDepth_le_iff.mp le_rfl f h
    unfold listDepth at this
    omega

@[simp] theorem depth_neg : ∀ f : TCFormula V, f.neg.depth = f.depth
  | .lit _ _ => by simp
  | .or [] => by simp
  | .or (g :: gs) => by
    rw [neg_or, List.map_cons, depth_and_cons, depth_or_cons]
    simp only [List.map_cons, List.map_map]
    rw [depth_neg g, List.map_congr_left (f := depth ∘ neg) fun h _ => depth_neg h]
  | .and [] => by simp
  | .and (g :: gs) => by
    rw [neg_and, List.map_cons, depth_or_cons, depth_and_cons]
    simp only [List.map_cons, List.map_map]
    rw [depth_neg g, List.map_congr_left (f := depth ∘ neg) fun h _ => depth_neg h]
  | .atLeast k [] => by simp
  | .atLeast k (g :: gs) => by
    rw [neg_atLeast, List.map_cons, depth_atLeast_cons, depth_atLeast_cons]
    simp only [List.map_cons, List.map_map]
    rw [depth_neg g, List.map_congr_left (f := depth ∘ neg) fun h _ => depth_neg h]

/-! ### Exact embedding of `DMFormula` and CNF clauses -/

/-- Exact embedding of an unbounded-fan-in De Morgan formula (`PHP.DMFormula`) into
`TCFormula`. -/
def ofDM : DMFormula V → TCFormula V
  | .lit v pos => .lit v pos
  | .or fs => .or (fs.attach.map fun ⟨f, _⟩ => ofDM f)
  | .and fs => .and (fs.attach.map fun ⟨f, _⟩ => ofDM f)

@[simp] theorem ofDM_lit (v : V) (pos : Bool) : ofDM (.lit v pos) = .lit v pos := by
  rw [ofDM]

@[simp] theorem ofDM_or (fs : List (DMFormula V)) : ofDM (.or fs) = .or (fs.map ofDM) := by
  rw [ofDM, map_attach_eq_map]

@[simp] theorem ofDM_and (fs : List (DMFormula V)) : ofDM (.and fs) = .and (fs.map ofDM) := by
  rw [ofDM, map_attach_eq_map]

@[simp] theorem ofDM_neg : ∀ f : DMFormula V, ofDM f.neg = (ofDM f).neg
  | .lit _ _ => by simp
  | .or fs => by
    rw [DMFormula.neg_or, ofDM_and, ofDM_or, neg_or, List.map_map, List.map_map]
    exact congrArg TCFormula.and (List.map_congr_left fun g _ => ofDM_neg g)
  | .and fs => by
    rw [DMFormula.neg_and, ofDM_or, ofDM_and, neg_and, List.map_map, List.map_map]
    exact congrArg TCFormula.or (List.map_congr_left fun g _ => ofDM_neg g)

@[simp] theorem eval_ofDM (σ : V → Bool) : ∀ f : DMFormula V, (ofDM f).eval σ = f.eval σ
  | .lit v pos => by simp
  | .or fs => by
    rw [ofDM_or, eval_or, DMFormula.eval_or, List.any_map, Bool.eq_iff_iff]
    simp only [List.any_eq_true, Function.comp_apply]
    exact exists_congr fun g => and_congr_right fun hg => by rw [eval_ofDM σ g]
  | .and fs => by
    rw [ofDM_and, eval_and, DMFormula.eval_and, List.all_map, Bool.eq_iff_iff]
    simp only [List.all_eq_true, Function.comp_apply]
    exact forall_congr' fun g => imp_congr_right fun hg => by rw [eval_ofDM σ g]

@[simp] theorem subSize_ofDM : ∀ f : DMFormula V, (ofDM f).subSize = f.subSize
  | .lit _ _ => by simp
  | .or fs => by
    rw [ofDM_or, subSize_or, DMFormula.subSize_or, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left fun g _ => subSize_ofDM g)
  | .and fs => by
    rw [ofDM_and, subSize_and, DMFormula.subSize_and, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left fun g _ => subSize_ofDM g)

private theorem listDepth_map_ofDM_eq {fs : List (DMFormula V)}
    (ih : ∀ h ∈ fs, (ofDM h).depth = h.depth) :
    listDepth (fs.map ofDM) = DMFormula.listDepth fs :=
  le_antisymm
    (listDepth_le_iff.mpr fun _ hx => by
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
      rw [ih h hh]
      exact DMFormula.depth_le_listDepth hh)
    (DMFormula.listDepth_le_iff.mpr fun h hh => by
      rw [← ih h hh]
      exact listDepth_le_iff.mp le_rfl _ (List.mem_map_of_mem hh))

@[simp] theorem depth_ofDM : ∀ f : DMFormula V, (ofDM f).depth = f.depth
  | .lit _ _ => by simp
  | .or [] => by simp
  | .or (g :: gs) => by
    rw [ofDM_or, List.map_cons, depth_or_cons, DMFormula.depth_or_cons, ← List.map_cons]
    exact congrArg (1 + ·) (listDepth_map_ofDM_eq fun h hh => depth_ofDM h)
  | .and [] => by simp
  | .and (g :: gs) => by
    rw [ofDM_and, List.map_cons, depth_and_cons, DMFormula.depth_and_cons, ← List.map_cons]
    exact congrArg (1 + ·) (listDepth_map_ofDM_eq fun h hh => depth_ofDM h)

/-- A CNF clause encoded as a depth-`≤ 1` disjunction of `TCFormula` literals via
`TCFormula.ofDM ∘ DMFormula.ofClause`. -/
@[expose] def ofClause (c : Clause V) : TCFormula V :=
  ofDM (DMFormula.ofClause c)

theorem ofClause_eq_or (c : Clause V) :
    ofClause c = .or (c.map fun l => .lit l.1 l.2) := by
  simp [ofClause, DMFormula.ofClause, List.map_map, Function.comp_def]

@[simp] theorem eval_ofClause (σ : V → Bool) (c : Clause V) :
    (ofClause c).eval σ = c.eval σ := by
  rw [ofClause, eval_ofDM, DMFormula.eval_ofClause]

theorem depth_ofClause_le (c : Clause V) : (ofClause c).depth ≤ 1 := by
  rw [ofClause, depth_ofDM]
  exact DMFormula.depth_ofClause_le c

theorem subSize_ofClause (c : Clause V) : (ofClause c).subSize = 1 + c.length := by
  rw [ofClause_eq_or, subSize_or, List.map_map]
  have hconst : (subSize ∘ fun l : Literal V => TCFormula.lit l.1 l.2) = fun _ => 1 :=
    funext fun _ => subSize_lit _ _
  rw [hconst, List.map_const', List.sum_replicate_nat, Nat.mul_one]

end TCFormula

/-! ### 2. One-sided Tait-style `TC⁰`-Frege (`TC0Frege`) and `LineProof` bridge -/

namespace TC0Frege

variable {V : Type*}

/-- One-sided Tait-style **threshold Frege (`TC⁰`-Frege)** proof system, listed from the last line
to the first. Extends `PHP.DMFrege.IsProof` with six one-sided recursive defining axiom schemata
for `TCFormula.atLeast`, inspired by the recursive threshold axiomatization in
[Bonet, Pitassi, and Raz][BonetPitassiRaz2000] (§2, Definitions 2.1–2.2; see the module docstring
for the differences from their two-sided unordered-multiset calculus with separate negation and
parity). -/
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

/-- Inference rules and zero-premise axiom schemata of `TC0Frege` presented as
`Cslib.Logic.PL.LineRule`s. -/
inductive IsRule : LineRule (TCFormula V) → Prop
  /-- Excluded middle axiom `f ∨ ¬f`. -/
  | excludedMiddle (f : TCFormula V) : IsRule ⟨[], .or [f, f.neg]⟩
  /-- Weakening, permutation, and contraction of a disjunction. -/
  | weaken {fs gs : List (TCFormula V)} (hsub : ∀ x ∈ fs, x ∈ gs) : IsRule ⟨[.or fs], .or gs⟩
  /-- Disjunction merge. -/
  | orMerge (fs₁ fs₂ fs₃ : List (TCFormula V)) :
      IsRule ⟨[.or (fs₁ ++ [.or fs₂] ++ fs₃)], .or (fs₁ ++ fs₂ ++ fs₃)⟩
  /-- Disjunction unmerge. -/
  | orUnmerge (fs₁ fs₂ fs₃ : List (TCFormula V)) :
      IsRule ⟨[.or (fs₁ ++ fs₂ ++ fs₃)], .or (fs₁ ++ [.or fs₂] ++ fs₃)⟩
  /-- Conjunction introduction with side disjuncts `fs`. -/
  | andIntro (fs gs : List (TCFormula V)) :
      IsRule ⟨gs.map fun g => .or (g :: fs), .or (.and gs :: fs)⟩
  /-- Cut rule. -/
  | cut (fs gs : List (TCFormula V)) (a : TCFormula V) :
      IsRule ⟨[.or (a :: fs), .or (a.neg :: gs)], .or (fs ++ gs)⟩
  /-- Threshold base axiom `Th₀(fs)`. -/
  | atLeastZero (fs : List (TCFormula V)) : IsRule ⟨[], .or [.atLeast 0 fs]⟩
  /-- Threshold base axiom `¬Th_{k+1}([])`. -/
  | atLeastNil (k : ℕ) : IsRule ⟨[], .or [(TCFormula.atLeast (k + 1) []).neg]⟩
  /-- Threshold recursive intro (right). -/
  | atLeastConsIntroRight (k : ℕ) (a : TCFormula V) (fs : List (TCFormula V)) :
      IsRule ⟨[], .or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)]⟩
  /-- Threshold recursive intro (left). -/
  | atLeastConsIntroLeft (k : ℕ) (a : TCFormula V) (fs : List (TCFormula V)) :
      IsRule ⟨[], .or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)]⟩
  /-- Threshold recursive elim (head). -/
  | atLeastConsElimHead (k : ℕ) (a : TCFormula V) (fs : List (TCFormula V)) :
      IsRule ⟨[], .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, a]⟩
  /-- Threshold recursive elim (tail). -/
  | atLeastConsElimTail (k : ℕ) (a : TCFormula V) (fs : List (TCFormula V)) :
      IsRule ⟨[],
        .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, .atLeast k fs]⟩

/-- The rule set of `TC0Frege` as a `Set (LineRule (TCFormula V))`. -/
@[expose] def rules (V : Type*) : Set (LineRule (TCFormula V)) :=
  {r | IsRule r}

/-- Merging or unmerging a nested disjunction preserves Boolean evaluation. -/
private theorem eval_or_merge_eq (σ : V → Bool) (fs₁ fs₂ fs₃ : List (TCFormula V)) :
    (TCFormula.or (fs₁ ++ [.or fs₂] ++ fs₃)).eval σ =
      (TCFormula.or (fs₁ ++ fs₂ ++ fs₃)).eval σ := by
  simp [TCFormula.eval_or]

/-- Every `TC0Frege` rule preserves truth under every Boolean assignment. -/
theorem rules_sound {r : LineRule (TCFormula V)} (hr : r ∈ rules V) {σ : V → Bool}
    (hp : ∀ f ∈ r.premises, f.eval σ = true) : r.concl.eval σ = true := by
  cases hr with
  | excludedMiddle g => cases hg : g.eval σ <;> simp [hg]
  | weaken hsub =>
    have h1 := hp (.or _) List.mem_cons_self
    rw [TCFormula.eval_or, List.any_eq_true] at h1 ⊢
    obtain ⟨x, hx, hxe⟩ := h1
    exact ⟨x, hsub x hx, hxe⟩
  | orMerge fs₁ fs₂ fs₃ =>
    rw [← eval_or_merge_eq]
    exact hp _ List.mem_cons_self
  | orUnmerge fs₁ fs₂ fs₃ =>
    rw [eval_or_merge_eq]
    exact hp _ List.mem_cons_self
  | andIntro fs gs =>
    rw [TCFormula.eval_or, List.any_cons, TCFormula.eval_and]
    by_cases hfs : fs.any (TCFormula.eval σ) = true
    · simp [hfs]
    · simp only [Bool.not_eq_true] at hfs
      simp only [hfs, Bool.or_false, List.all_eq_true]
      intro g hg
      have h1 := hp (.or (g :: fs)) (List.mem_map_of_mem hg)
      simpa [TCFormula.eval_or, hfs] using h1
  | cut fs gs a =>
    have h1 := hp (.or (a :: fs)) List.mem_cons_self
    have h2 := hp (.or (a.neg :: gs)) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [TCFormula.eval_or, List.any_cons, List.any_append, TCFormula.eval_neg] at h1 h2 ⊢
    cases ha : a.eval σ <;> simp_all
  | atLeastZero fs => simp
  | atLeastNil k => simp
  | atLeastConsIntroRight k a fs =>
    simp only [TCFormula.eval_or, List.any_cons, List.any_nil, Bool.or_false,
      TCFormula.eval_neg, TCFormula.eval_atLeast, List.countP_cons]
    cases a.eval σ <;> by_cases h : k + 1 ≤ fs.countP (TCFormula.eval σ) <;> simp [h]
    omega
  | atLeastConsIntroLeft k a fs =>
    simp only [TCFormula.eval_or, List.any_cons, List.any_nil, Bool.or_false,
      TCFormula.eval_neg, TCFormula.eval_atLeast, List.countP_cons]
    cases a.eval σ <;> by_cases h : k ≤ fs.countP (TCFormula.eval σ) <;> simp [h]
  | atLeastConsElimHead k a fs =>
    simp only [TCFormula.eval_or, List.any_cons, List.any_nil, Bool.or_false,
      TCFormula.eval_neg, TCFormula.eval_atLeast, List.countP_cons]
    cases a.eval σ <;> by_cases h : k + 1 ≤ fs.countP (TCFormula.eval σ) <;> simp [h]
  | atLeastConsElimTail k a fs =>
    simp only [TCFormula.eval_or, List.any_cons, List.any_nil, Bool.or_false,
      TCFormula.eval_neg, TCFormula.eval_atLeast, List.countP_cons]
    cases a.eval σ <;> by_cases h : k ≤ fs.countP (TCFormula.eval σ) <;> simp [h]

/-- **`TC0Frege` proofs as `LineProof` derivations.** -/
theorem isProof_iff_lineProof {Γ L : List (TCFormula V)} :
    IsProof Γ L ↔ LineProof (rules V) {f | f ∈ Γ} L := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | hyp _ hγ ih => exact ih.hyp hγ
    | excludedMiddle f _ ih => exact ih.step (.excludedMiddle f) (by simp)
    | weaken _ hmem hsub ih => exact ih.step (.weaken hsub) (by simp [hmem])
    | orMerge _ hmem ih =>
      exact ih.step (.orMerge _ _ _) fun _ hp => (List.mem_singleton.mp hp) ▸ hmem
    | orUnmerge _ hmem ih =>
      exact ih.step (.orUnmerge _ _ _) fun _ hp => (List.mem_singleton.mp hp) ▸ hmem
    | andIntro _ hprem ih =>
      exact ih.step (.andIntro _ _) fun p hp => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
        exact hprem g hg
    | @cut _ fs gs a _ h1 h2 ih => exact ih.step (.cut fs gs a) (by simp [h1, h2])
    | atLeastZero fs _ ih => exact ih.step (.atLeastZero fs) (by simp)
    | atLeastNil k _ ih => exact ih.step (.atLeastNil k) (by simp)
    | atLeastConsIntroRight k a fs _ ih => exact ih.step (.atLeastConsIntroRight k a fs) (by simp)
    | atLeastConsIntroLeft k a fs _ ih => exact ih.step (.atLeastConsIntroLeft k a fs) (by simp)
    | atLeastConsElimHead k a fs _ ih => exact ih.step (.atLeastConsElimHead k a fs) (by simp)
    | atLeastConsElimTail k a fs _ ih => exact ih.step (.atLeastConsElimTail k a fs) (by simp)
  · intro h
    induction h with
    | nil => exact .nil
    | hyp _ hγ ih => exact ih.hyp hγ
    | step _ hr hp ih =>
      cases hr with
      | excludedMiddle f => exact ih.excludedMiddle f
      | weaken hsub => exact ih.weaken (hp _ List.mem_cons_self) hsub
      | orMerge => exact ih.orMerge (hp _ List.mem_cons_self)
      | orUnmerge => exact ih.orUnmerge (hp _ List.mem_cons_self)
      | andIntro fs gs => exact ih.andIntro fun g hg => hp _ (List.mem_map_of_mem hg)
      | cut =>
        exact ih.cut (hp _ List.mem_cons_self) (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
      | atLeastZero fs => exact ih.atLeastZero fs
      | atLeastNil k => exact ih.atLeastNil k
      | atLeastConsIntroRight k a fs => exact ih.atLeastConsIntroRight k a fs
      | atLeastConsIntroLeft k a fs => exact ih.atLeastConsIntroLeft k a fs
      | atLeastConsElimHead k a fs => exact ih.atLeastConsElimHead k a fs
      | atLeastConsElimTail k a fs => exact ih.atLeastConsElimTail k a fs

/-- Total tree-node size (sum of `TCFormula.subSize`, counting each indexed threshold gate as a
single symbol) of a `TC0Frege` proof. -/
@[expose] def proofSize (L : List (TCFormula V)) : ℕ :=
  (L.map TCFormula.subSize).sum

@[simp] theorem proofSize_nil : proofSize ([] : List (TCFormula V)) = 0 := rfl

@[simp] theorem proofSize_cons (f : TCFormula V) (L : List (TCFormula V)) :
    proofSize (f :: L) = f.subSize + proofSize L := rfl

@[simp] theorem proofSize_append (L₁ L₂ : List (TCFormula V)) :
    proofSize (L₁ ++ L₂) = proofSize L₁ + proofSize L₂ := by
  simp [proofSize, List.map_append, List.sum_append]

/-- `Γ` has a `TC0Frege` refutation of depth at most `d` and total tree-node size at most `s`. -/
@[expose] def RefutableInDepthAndSize (Γ : List (TCFormula V)) (d s : ℕ) : Prop :=
  ∃ L, IsProof Γ L ∧ .or [] ∈ L ∧ (∀ f ∈ L, f.depth ≤ d) ∧ proofSize L ≤ s

theorem RefutableInDepthAndSize.mono {Γ : List (TCFormula V)} {d d' s s' : ℕ}
    (h : RefutableInDepthAndSize Γ d s) (hd : d ≤ d') (hs : s ≤ s') :
    RefutableInDepthAndSize Γ d' s' := by
  obtain ⟨L, hL, href, hdep, hsz⟩ := h
  exact ⟨L, hL, href, fun f hf => (hdep f hf).trans hd, hsz.trans hs⟩

/-- **Soundness of `TC0Frege`**: under any assignment satisfying every hypothesis in `Γ`, every
line of a `TC0Frege.IsProof Γ L` evaluates to `true`. -/
theorem IsProof.eval {Γ L : List (TCFormula V)} (h : IsProof Γ L) {σ : V → Bool}
    (hσ : ∀ γ ∈ Γ, γ.eval σ = true) : ∀ f ∈ L, f.eval σ = true :=
  (isProof_iff_lineProof.1 h).holds hσ fun _ hr => rules_sound hr

/-- A `TC0Frege` refutation of `Γ` rules out any assignment satisfying every formula of `Γ`. -/
theorem RefutableInDepthAndSize.not_exists_eval {Γ : List (TCFormula V)} {d s : ℕ}
    (h : RefutableInDepthAndSize Γ d s) :
    ¬ ∃ σ : V → Bool, ∀ γ ∈ Γ, γ.eval σ = true := by
  rintro ⟨σ, hσ⟩
  obtain ⟨L, hL, hbot, -, -⟩ := h
  have := hL.eval hσ (.or []) hbot
  simp at this

end TC0Frege

/-! ### Exact embedding of `AC⁰`-Frege (`PHP.DMFrege`) into `TC⁰`-Frege -/

/-- **Exact embedding `AC⁰-Frege ⊆ TC⁰-Frege`**: every unbounded-fan-in De Morgan `DMFrege` proof
embeds line-for-line into `TC0Frege` with identical depth and identical total tree-node size. -/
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

/-! ### CNF soundness, linear-line Resolution simulation, and depth-`1` completeness -/

section CNFCompleteness

variable {V : Type*}

/-- **CNF refutation soundness for `TC0Frege`**: if `φ.map TCFormula.ofClause` is refutable in
`TC0Frege`, then `φ` is unsatisfiable. -/
theorem CNF.not_satisfiable_of_tc0frege {φ : CNF V} {d s : ℕ}
    (h : TC0Frege.RefutableInDepthAndSize (φ.map TCFormula.ofClause) d s) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  refine h.not_exists_eval ⟨σ, fun γ hγ => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
  rw [TCFormula.eval_ofClause]
  exact (CNF.eval_eq_true_iff σ φ).1 hσ c hc

/-- **Depth-`1`, linear-line simulation of Resolution in `TC0Frege`**: every resolution proof `ls`
from `φ` compiles into a depth-`1` `TC0Frege` proof containing `TCFormula.ofClause c` for every
`c ∈ ls`, with at most `4 * ls.length` lines (1 line per hypothesis step and 4 per resolution
step). -/
theorem CNF.IsProof.tc0frege [DecidableEq V] {φ : CNF V} {ls : List (Clause V)} (h : φ.IsProof ls) :
    ∃ L, TC0Frege.IsProof (φ.map TCFormula.ofClause) L ∧
      (∀ c ∈ ls, TCFormula.ofClause c ∈ L) ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      L.length ≤ 4 * ls.length := by
  let R₁ : Set (LineRule (TCFormula V)) := {r ∈ TC0Frege.rules V | r.concl.depth ≤ 1}
  let Γ : Set (TCFormula V) := {f | f ∈ φ.map TCFormula.ofClause}
  obtain ⟨L, g, hmem⟩ := LineProof.Grows.simulate (R₂ := R₁) (Γ₂ := Γ) TCFormula.ofClause 4
    (CNF.isProof_iff_lineProof.1 h) LineProof.nil
    (fun h' c hc _ =>
      ⟨TCFormula.ofClause c :: _, (LineProof.Grows.hyp h' (List.mem_map_of_mem hc)).mono (by omega),
        List.mem_cons_self⟩)
    (fun h' r hr _ hp => by
      obtain ⟨c₁, c₂, v, -, -, rfl⟩ := hr
      let R : List (TCFormula V) := (c₁.resolvent c₂ v).map fun l => .lit l.1 l.2
      have hR : TCFormula.ofClause (c₁.resolvent c₂ v) = .or R := TCFormula.ofClause_eq_or _
      have hRdep : ∀ x ∈ R, x.depth ≤ 0 := fun x hx => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
        simp
      have hsub (b : Bool) {c : Clause V}
          (hmem_res : ∀ l ∈ c, l ≠ (v, b) → l ∈ c₁.resolvent c₂ v) :
          ∀ x ∈ c.map (fun l => TCFormula.lit l.1 l.2), x ∈ TCFormula.lit v b :: R := fun x hx => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        by_cases hlv : l = (v, b)
        · subst hlv; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hmem_res l hl hlv, rfl⟩)
      have hd_cons (b : Bool) : (TCFormula.or (TCFormula.lit v b :: R)).depth ≤ 1 :=
        TCFormula.depth_or_le fun x hx =>
          (List.mem_cons.mp hx).elim (fun h => h ▸ by simp) (hRdep x)
      have hc₁ : TCFormula.or (c₁.map fun l => .lit l.1 l.2) ∈ _ :=
        (TCFormula.ofClause_eq_or c₁) ▸ (hp c₁ List.mem_cons_self).2
      have hc₂ : TCFormula.or (c₂.map fun l => .lit l.1 l.2) ∈ _ :=
        (TCFormula.ofClause_eq_or c₂) ▸ (hp c₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2
      have g₁ := LineProof.Grows.step h'
        ⟨TC0Frege.IsRule.weaken
          (hsub true fun _ hl hlv => Clause.mem_resolvent.mpr (.inl ⟨hl, hlv⟩)),
          hd_cons true⟩ (by simp [hc₁])
      have g₂ := LineProof.Grows.step g₁.lineProof
        ⟨TC0Frege.IsRule.weaken
          (hsub false fun _ hl hlv => Clause.mem_resolvent.mpr (.inr ⟨hl, hlv⟩)),
          hd_cons false⟩ (by simp [hc₂])
      have g₃ := LineProof.Grows.step g₂.lineProof
        ⟨TC0Frege.IsRule.cut R R (.lit v true), TCFormula.depth_or_le fun x hx =>
          (List.mem_append.mp hx).elim (hRdep x) (hRdep x)⟩ (by simp)
      have g₄ := LineProof.Grows.step g₃.lineProof
        ⟨TC0Frege.IsRule.weaken (gs := R) fun x hx => (List.mem_append.mp hx).elim id id,
          TCFormula.depth_or_le hRdep⟩ (by simp)
      exact ⟨_, ((g₁.trans g₂).trans g₃).trans g₄, hR ▸ List.mem_cons_self⟩)
  have hdep : ∀ f ∈ L, f.depth ≤ 1 := g.lineProof.holds
    (fun γ hγ => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hγ; exact TCFormula.depth_ofClause_le c)
    (fun _ hr _ => hr.2)
  exact ⟨L, TC0Frege.isProof_iff_lineProof.2 (g.lineProof.mono_rules fun _ hr => hr.1),
    hmem, hdep, g.length_of_nil⟩

/-- **Depth-`1` soundness and completeness of `TC0Frege` on CNFs**: `φ.map TCFormula.ofClause` has
a depth-`1` `TC0Frege` refutation iff `φ` is unsatisfiable. -/
theorem CNF.exists_tc0frege_refutation_iff_not_satisfiable {φ : CNF V} :
    (∃ s, TC0Frege.RefutableInDepthAndSize (φ.map TCFormula.ofClause) 1 s) ↔
      ¬ φ.Satisfiable := by
  classical
  refine ⟨fun ⟨_, h⟩ => CNF.not_satisfiable_of_tc0frege h, fun h => ?_⟩
  obtain ⟨_, ls, hls, hnil, -⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.mpr h
  obtain ⟨L, hL, hmem, hdep, -⟩ := hls.tc0frege
  have hbot : TCFormula.or [] ∈ L := by
    simpa [TCFormula.ofClause_eq_or] using hmem [] hnil
  exact ⟨TC0Frege.proofSize L, L, hL, hbot, hdep, le_rfl⟩

end CNFCompleteness

/-! ### 3. Depth-`3`, polynomial-size `TC0Frege` refutations of `PHP^{n+1}_n` -/

namespace TC0Frege

/-- Pigeonhole hypotheses `PHP^{n+1}_n` in `TCFormula`, matching
`((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause).map TCFormula.ofDM` via `List.map_map`. -/
@[expose] def phpHypotheses (n : ℕ) : List (TCFormula (Fin (n + 1) × Fin n)) :=
  (CNF.pigeonhole (n + 1) n).map TCFormula.ofClause

private theorem mem_phpHypotheses {n : ℕ} {f : TCFormula (Fin (n + 1) × Fin n)} :
    f ∈ phpHypotheses n ↔
      (∃ i : Fin (n + 1), f = .or ((List.finRange n).map fun j => .lit (i, j) true)) ∨
      (∃ (i i' : Fin (n + 1)) (j : Fin n),
        i < i' ∧ f = .or [.lit (i, j) false, .lit (i', j) false]) := by
  rw [phpHypotheses, List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases CNF.mem_pigeonhole.mp hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
    · exact Or.inl ⟨i, by simp [TCFormula.ofClause_eq_or, CNF.pigeonClause, List.map_map,
        Function.comp_def]⟩
    · exact Or.inr ⟨i, i', j, hii', by simp [TCFormula.ofClause_eq_or, CNF.holeClause]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩)
    · refine ⟨CNF.pigeonClause n i, CNF.mem_pigeonhole.mpr (Or.inl ⟨i, rfl⟩), ?_⟩
      simp [TCFormula.ofClause_eq_or, CNF.pigeonClause, List.map_map, Function.comp_def]
    · refine ⟨CNF.holeClause i i' j, CNF.mem_pigeonhole.mpr (Or.inr ⟨i, i', j, hii', rfl⟩), ?_⟩
      simp [TCFormula.ofClause_eq_or, CNF.holeClause]

section PHPRefutation

variable {V : Type*}

/-- Local depth-bounded `TC0Frege` proof state backed by `LineProof.Grows`. -/
private structure DepthProof (Γ : List (TCFormula V)) (d : ℕ) where
  /-- Accumulated proof lines in reverse derivation order. -/
  lines : List (TCFormula V)
  /-- Proof validity certificate for `lines` from hypotheses `Γ`. -/
  proof : IsProof Γ lines
  /-- Depth bound `f.depth ≤ d` for every formula `f` in `lines`. -/
  depth_le : ∀ f ∈ lines, f.depth ≤ d

/-- Empty depth-bounded proof state. -/
private def DepthProof.empty {Γ : List (TCFormula V)} {d : ℕ} : DepthProof Γ d :=
  ⟨[], .nil, fun _ h => by cases h⟩

/-- Push one depth-bounded formula onto a `DepthProof`. -/
private def DepthProof.push {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    (f : TCFormula V) (hp : IsProof Γ (f :: st.lines)) (hd : f.depth ≤ d) : DepthProof Γ d :=
  ⟨f :: st.lines, hp, fun g hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hd) (st.depth_le g)⟩

/-- Monotonic prefix extension of a `DepthProof` backed by `LineProof.Grows`, bounding the added
tree-node size `proofSize t.lines ≤ proofSize s.lines + budget`. -/
private structure DepthProof.Extends {Γ : List (TCFormula V)} {d : ℕ}
    (s t : DepthProof Γ d) (budget : ℕ) : Prop where
  /-- True prepended-prefix derivation growth witnessed by `LineProof.Grows`. -/
  grows : ∃ n, LineProof.Grows (rules V) {f | f ∈ Γ} s.lines t.lines n
  /-- Added tree-node size bound. -/
  size_le : proofSize t.lines ≤ proofSize s.lines + budget

private theorem DepthProof.Extends.subset {Γ : List (TCFormula V)} {d : ℕ}
    {s t : DepthProof Γ d} {b : ℕ} (e : s.Extends t b) : s.lines ⊆ t.lines :=
  let ⟨_, g⟩ := e.grows
  g.subset

private theorem DepthProof.Extends.mem {Γ : List (TCFormula V)} {d : ℕ}
    {s t : DepthProof Γ d} {b : ℕ} (e : s.Extends t b) {f : TCFormula V}
    (hf : f ∈ s.lines) : f ∈ t.lines :=
  e.subset hf

private theorem DepthProof.Extends.refl {Γ : List (TCFormula V)} {d : ℕ} (s : DepthProof Γ d) :
    s.Extends s 0 :=
  ⟨⟨0, LineProof.Grows.refl (isProof_iff_lineProof.1 s.proof)⟩, by omega⟩

private theorem DepthProof.Extends.trans {Γ : List (TCFormula V)} {d : ℕ}
    {s t u : DepthProof Γ d} {b₁ b₂ : ℕ} (h₁ : s.Extends t b₁) (h₂ : t.Extends u b₂) :
    s.Extends u (b₁ + b₂) :=
  ⟨let ⟨_, g₁⟩ := h₁.grows; let ⟨_, g₂⟩ := h₂.grows; ⟨_, g₁.trans g₂⟩,
    by have := h₁.size_le; have := h₂.size_le; omega⟩

private theorem DepthProof.Extends.mono {Γ : List (TCFormula V)} {d : ℕ}
    {s t : DepthProof Γ d} {b₁ b₂ : ℕ} (h : s.Extends t b₁) (hb : b₁ ≤ b₂) : s.Extends t b₂ :=
  ⟨h.grows, h.size_le.trans (Nat.add_le_add_left hb _)⟩

private theorem DepthProof.extends_push {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    (f : TCFormula V) (hp : IsProof Γ (f :: st.lines)) (hd : f.depth ≤ d) :
    st.Extends (st.push f hp hd) f.subSize :=
  ⟨⟨1, LineProof.Grows.of_append (m₁ := [f]) (isProof_iff_lineProof.1 hp) le_rfl⟩,
    by simp [DepthProof.push]; omega⟩

/-- Every disjunct of a disjunction already in `st` satisfies `x.depth + 1 ≤ d`. -/
private theorem DepthProof.mem_or_depth_le {Γ : List (TCFormula V)} {d : ℕ}
    {st : DepthProof Γ d} {fs : List (TCFormula V)} {x : TCFormula V}
    (hmem : .or fs ∈ st.lines) (hx : x ∈ fs) : x.depth + 1 ≤ d :=
  (TCFormula.depth_lt_of_mem_or hx).trans_le (st.depth_le (.or fs) hmem)

private theorem depth_or_le_of_add_one_le {fs : List (TCFormula V)} {d : ℕ}
    (h : ∀ x ∈ fs, x.depth + 1 ≤ d) : (TCFormula.or fs).depth ≤ d := by
  cases d with
  | zero =>
    cases fs with
    | nil => simp
    | cons x _ => have := h x List.mem_cons_self; omega
  | succ d' => exact TCFormula.depth_or_le fun x hx => by have := h x hx; omega

/-- Helper: weaken a disjunction already in `st` to a target disjunction `gs`, adding one line. -/
private theorem step_weaken {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {fs gs : List (TCFormula V)} (hmem : .or fs ∈ st.lines) (hsub : ∀ x ∈ fs, x ∈ gs)
    (hd : (TCFormula.or gs).depth ≤ d) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or gs).subSize ∧ .or gs ∈ st'.lines :=
  ⟨st.push (.or gs) (st.proof.weaken hmem hsub) hd, st.extends_push _ _ _, List.mem_cons_self⟩

/-- Helper: reorder or contract a disjunction already in `st`, extracting the depth bound
automatically from `st`. -/
private theorem step_weaken_sub {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {fs gs : List (TCFormula V)} (hmem : .or fs ∈ st.lines)
    (hsub : ∀ x ∈ fs, x ∈ gs) (hrev : ∀ x ∈ gs, x ∈ fs) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or gs).subSize ∧ .or gs ∈ st'.lines :=
  step_weaken st hmem hsub
    (depth_or_le_of_add_one_le fun _ hx => st.mem_or_depth_le hmem (hrev _ hx))

/-- Helper: cut two disjunctions already in `st`, adding one line. -/
private theorem step_cut {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {a : TCFormula V} {fs gs : List (TCFormula V)}
    (h1 : .or (a :: fs) ∈ st.lines) (h2 : .or (a.neg :: gs) ∈ st.lines)
    (hd : (TCFormula.or (fs ++ gs)).depth ≤ d) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or (fs ++ gs)).subSize ∧
      .or (fs ++ gs) ∈ st'.lines :=
  ⟨st.push (.or (fs ++ gs)) (st.proof.cut h1 h2) hd, st.extends_push _ _ _, List.mem_cons_self⟩

private theorem subSize_or_nil : (TCFormula.or ([] : List (TCFormula V))).subSize = 1 := by simp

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

private theorem four_le_step_budget (a b : TCFormula V) (as bs ctx : List (TCFormula V)) :
    4 ≤ a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize := by
  have := a.subSize_pos; have := b.subSize_pos
  have := (TCFormula.or as).subSize_pos; have := (TCFormula.or bs).subSize_pos
  omega

private theorem depth_atLeast_cons_le {m : ℕ} {a : TCFormula V} {as : List (TCFormula V)}
    (ha : a.depth ≤ 1) (has : ∀ x ∈ as, x.depth ≤ 1) :
    (TCFormula.atLeast m (a :: as)).depth ≤ 2 :=
  TCFormula.depth_atLeast_le fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha) (has x)

private theorem step_atLeastZero {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {fs : List (TCFormula V)} (hfs : ∀ x ∈ fs, x.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (TCFormula.or [.atLeast 0 fs]).subSize ∧
      .or [.atLeast 0 fs] ∈ st'.lines := by
  have hd : (TCFormula.or [.atLeast 0 fs]).depth ≤ 3 :=
    TCFormula.depth_or_le fun x hx => (List.mem_singleton.mp hx) ▸ TCFormula.depth_atLeast_le hfs
  exact ⟨st.push _ (st.proof.atLeastZero fs) hd, st.extends_push _ _ _, List.mem_cons_self⟩

private theorem step_atLeastNil {Γ : List (TCFormula V)} (st : DepthProof Γ 3) (k : ℕ) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' 2 ∧ .or [(TCFormula.atLeast (k + 1) []).neg] ∈ st'.lines := by
  have hd : (TCFormula.or [(TCFormula.atLeast (k + 1) []).neg] : TCFormula V).depth ≤ 3 :=
    TCFormula.depth_or_le fun x hx => by
      rw [List.mem_singleton.mp hx, TCFormula.depth_neg, TCFormula.depth_atLeast_nil]
      exact Nat.zero_le 2
  have hsz : (TCFormula.or [(TCFormula.atLeast (k + 1) []).neg] : TCFormula V).subSize = 2 := by
    simp
  exact ⟨st.push _ (st.proof.atLeastNil k) hd,
    (st.extends_push _ _ _).mono (le_of_eq hsz), List.mem_cons_self⟩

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
      · rw [TCFormula.depth_neg]; exact TCFormula.depth_atLeast_le hfs
      · exact depth_atLeast_cons_le ha hfs
  exact ⟨st.push _ (st.proof.atLeastConsIntroRight k a fs) hd,
    st.extends_push _ _ _, List.mem_cons_self⟩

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
      · rw [TCFormula.depth_neg]; omega
      · rw [TCFormula.depth_neg]; exact TCFormula.depth_atLeast_le hfs
      · exact depth_atLeast_cons_le ha hfs
  exact ⟨st.push _ (st.proof.atLeastConsIntroLeft k a fs) hd,
    st.extends_push _ _ _, List.mem_cons_self⟩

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
      · rw [TCFormula.depth_neg]; exact depth_atLeast_cons_le ha hfs
      · exact TCFormula.depth_atLeast_le hfs
      · omega
  exact ⟨st.push _ (st.proof.atLeastConsElimHead k a fs) hd,
    st.extends_push _ _ _, List.mem_cons_self⟩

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
      · rw [TCFormula.depth_neg]; exact depth_atLeast_cons_le ha hfs
      · exact TCFormula.depth_atLeast_le hfs
      · exact TCFormula.depth_atLeast_le hfs
  exact ⟨st.push _ (st.proof.atLeastConsElimTail k a fs) hd,
    st.extends_push _ _ _, List.mem_cons_self⟩

/-- Cut `a` out of `.or fs₁` (containing `a`) and `.or fs₂` (containing `a.neg`), producing
`.or target` in 4 lines whenever every disjunct of `target` comes from `fs₁` or `fs₂`. All depth
bounds are derived automatically from `st`. -/
private theorem step_cut_sub {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {a : TCFormula V} {fs₁ fs₂ target : List (TCFormula V)}
    (h1 : .or fs₁ ∈ st.lines) (h2 : .or fs₂ ∈ st.lines)
    (ha : a ∈ fs₁)
    (hsub1 : ∀ x ∈ fs₁, x = a ∨ x ∈ target)
    (hsub2 : ∀ x ∈ fs₂, x = a.neg ∨ x ∈ target)
    (ht : ∀ x ∈ target, x ∈ fs₁ ∨ x ∈ fs₂) :
    ∃ st' : DepthProof Γ d,
      st.Extends st' (2 * a.subSize + 5 * (TCFormula.or target).subSize) ∧
      .or target ∈ st'.lines := by
  have ha_dep : a.depth + 1 ≤ d := st.mem_or_depth_le h1 ha
  have ht_dep : ∀ x ∈ target, x.depth + 1 ≤ d := fun x hx =>
    (ht x hx).elim (st.mem_or_depth_le h1) (st.mem_or_depth_le h2)
  have hd_t : (TCFormula.or target).depth ≤ d := depth_or_le_of_add_one_le ht_dep
  have hd_a : (TCFormula.or (a :: target)).depth ≤ d :=
    depth_or_le_of_add_one_le fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha_dep) (ht_dep x)
  have hd_na : (TCFormula.or (a.neg :: target)).depth ≤ d :=
    depth_or_le_of_add_one_le fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ by rw [TCFormula.depth_neg]; exact ha_dep) (ht_dep x)
  have hd_tt : (TCFormula.or (target ++ target)).depth ≤ d :=
    depth_or_le_of_add_one_le fun x hx => (List.mem_append.mp hx).elim (ht_dep x) (ht_dep x)
  obtain ⟨st₁, e₁, hm₁⟩ := step_weaken st h1 (fun x hx =>
    (hsub1 x hx).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _)) hd_a
  obtain ⟨st₂, e₂, hm₂⟩ := step_weaken st₁ (e₁.mem h2) (fun x hx =>
    (hsub2 x hx).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _)) hd_na
  obtain ⟨st₃, e₃, hm₃⟩ := step_cut st₂ (e₂.mem hm₁) hm₂ hd_tt
  obtain ⟨st₄, e₄, hm₄⟩ := step_weaken st₃ hm₃ (fun x hx => (List.mem_append.mp hx).elim id id) hd_t
  refine ⟨st₄, ((e₁.trans e₂).trans e₃ |>.trans e₄).mono ?_, hm₄⟩
  have hsz_a := subSize_or_cons a target
  have hsz_na : (TCFormula.or (a.neg :: target)).subSize =
      a.subSize + (TCFormula.or target).subSize := by rw [subSize_or_cons, TCFormula.subSize_neg]
  have hsz_tt : (TCFormula.or (target ++ target)).subSize ≤ 2 * (TCFormula.or target).subSize := by
    simp only [TCFormula.subSize_or, List.map_append, List.sum_append]; omega
  omega

/-- Head-contributes branch of `step_atLeast_cons_mono`: derives
`¬Th_{k+1}(a :: as) ∨ ¬Th_l(bs) ∨ Th_{l+1}(b :: bs) ∨ ctx` in depth `≤ 3`. -/
private theorem step_atLeast_cons_head_branch {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {k l : ℕ} {a b : TCFormula V} {as bs ctx : List (TCFormula V)}
    (hab : .or [a.neg, b] ∈ st.lines)
    (h_hi : .or ((TCFormula.atLeast (k + 1) as).neg :: .atLeast (l + 1) bs :: ctx) ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (55 * B) ∧
      .or ((TCFormula.atLeast (k + 1) (a :: as)).neg :: (TCFormula.atLeast l bs).neg ::
        .atLeast (l + 1) (b :: bs) :: ctx) ∈ st'.lines := by
  intro B
  obtain ⟨st1, e1, hEH⟩ := step_atLeastConsElimHead st k ha_dep has_dep
  obtain ⟨st2, e2, hIR⟩ := step_atLeastConsIntroRight st1 l hb_dep hbs_dep
  obtain ⟨st3, e3, hIL⟩ := step_atLeastConsIntroLeft st2 l hb_dep hbs_dep
  have e03 := (e1.trans e2).trans e3
  let T1 := [(TCFormula.atLeast (k + 1) (a :: as)).neg, .atLeast (k + 1) as, b]
  obtain ⟨st4, e4, hm1⟩ := step_cut_sub st3 (a := a) (target := T1)
    (e3.mem (e2.mem hEH)) (e03.mem hab) (by simp) (by grind) (by grind) (by grind)
  let T2 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: b :: .atLeast (l + 1) bs :: ctx
  obtain ⟨st5, e5, hm2⟩ := step_cut_sub st4 (a := .atLeast (k + 1) as) (target := T2)
    hm1 (e4.mem (e03.mem h_hi)) (by simp [T1]) (by grind) (by grind) (by grind)
  let T3 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: b :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st6, e6, hm3⟩ := step_cut_sub st5 (a := .atLeast (l + 1) bs) (target := T3)
    hm2 (e5.mem (e4.mem (e3.mem hIR))) (by simp [T2]) (by grind) (by grind) (by grind)
  let T4 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: (TCFormula.atLeast l bs).neg ::
    .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st7, e7, hm4⟩ := step_cut_sub st6 (a := b) (target := T4)
    hm3 (e6.mem (e5.mem (e4.mem hIL))) (by simp [T3]) (by grind) (by grind) (by grind)
  refine ⟨st7, ((((e03.trans e4).trans e5).trans e6).trans e7).mono ?_, hm4⟩
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs ctx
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
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (45 * B) ∧
      .or ((TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast l bs ::
        .atLeast (l + 1) (b :: bs) :: ctx) ∈ st'.lines := by
  intro B
  obtain ⟨st1, e1, hET⟩ := step_atLeastConsElimTail st k ha_dep has_dep
  obtain ⟨st2, e2, hIR⟩ := step_atLeastConsIntroRight st1 l hb_dep hbs_dep
  have e02 := e1.trans e2
  let T1 := (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast k as :: .atLeast (l + 1) bs :: ctx
  obtain ⟨st3, e3, hm1⟩ := step_cut_sub st2 (a := .atLeast (k + 1) as) (target := T1)
    (e2.mem hET) (e02.mem h_hi) (by simp) (by grind) (by grind) (by grind)
  let T2 :=
    (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast k as :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st4, e4, hm2⟩ := step_cut_sub st3 (a := .atLeast (l + 1) bs) (target := T2)
    hm1 (e3.mem hIR) (by simp [T1]) (by grind) (by grind) (by grind)
  let T3 :=
    (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast l bs :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st5, e5, hm3⟩ := step_cut_sub st4 (a := .atLeast k as) (target := T3)
    hm2 (e4.mem (e3.mem (e02.mem h_lo))) (by simp [T2]) (by grind) (by grind) (by grind)
  refine ⟨st5, (((e02.trans e3).trans e4).trans e5).mono ?_, hm3⟩
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs ctx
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
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ctx).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (120 * B) ∧
      .or ((TCFormula.atLeast (k + 1) (a :: as)).neg ::
        .atLeast (l + 1) (b :: bs) :: ctx) ∈ st'.lines := by
  intro B
  obtain ⟨st1, e1, hHead⟩ := step_atLeast_cons_head_branch st hab h_hi
    ha_dep hb_dep has_dep hbs_dep
  obtain ⟨st2, e2, hTail⟩ := step_atLeast_cons_tail_branch st1 (e1.mem h_hi) (e1.mem h_lo)
    ha_dep hb_dep has_dep hbs_dep
  let T := (TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast (l + 1) (b :: bs) :: ctx
  obtain ⟨st3, e3, hm⟩ := step_cut_sub st2 (a := .atLeast l bs) (target := T)
    hTail (e2.mem hHead) (by simp) (by grind) (by grind) (by grind)
  refine ⟨st3, ((e1.trans e2).trans e3).mono ?_, hm⟩
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs ctx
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
  | 0, _, _ => by simp [occ, occList]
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
    · simp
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
  have hsum : ((occRowFrom n r hr t).map TCFormula.subSize).sum ≤
      (occRowFrom n r hr t).length * (n + 2) := by
    simpa [List.length_map, smul_eq_mul] using
      List.sum_le_length_nsmul ((occRowFrom n r hr t).map TCFormula.subSize) (n + 2) fun s hs => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
        rw [subSize_occ]; omega
  have hlen : (occRowFrom n r hr t).length ≤ n := by
    simp only [occRowFrom, List.length_map, List.length_drop, List.length_finRange]; omega
  exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right _ hlen)) 1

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
  simp

private theorem subSize_or_pigeonPrefix_le (n : ℕ) (i : Fin (n + 1)) (t : ℕ) :
    (TCFormula.or (pigeonPrefix n i t)).subSize ≤ n + 1 := by
  rw [TCFormula.subSize_or, pigeonPrefix, List.map_map]
  have hconst : (TCFormula.subSize ∘ fun j : Fin n => TCFormula.lit (i, j) true) = fun _ => 1 :=
    funext fun _ => TCFormula.subSize_lit _ _
  rw [hconst, List.map_const', List.sum_replicate_nat, Nat.mul_one, List.length_take,
    List.length_finRange]
  omega

/-- Shared size bound on the per-step budget `B` used by suffix monotonicity and shifted rows. -/
private theorem subSize_occ_step_le {n r t₀ : ℕ} (hr : r < n + 1) (ht₀ : t₀ < n)
    {ctx : List (TCFormula (Fin (n + 1) × Fin n))} (hctx : (TCFormula.or ctx).subSize ≤ n + 2) :
    (occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩).subSize + (occ n (r + 1) hr ⟨t₀, ht₀⟩).subSize +
      (TCFormula.or (occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1))).subSize +
      (TCFormula.or (occRowFrom n (r + 1) hr (t₀ + 1))).subSize + (TCFormula.or ctx).subSize ≤
      3 * (n + 1) ^ 2 + 10 := by
  have := subSize_occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩
  have := subSize_occ n (r + 1) hr ⟨t₀, ht₀⟩
  have := subSize_or_occRowFrom_le n r (Nat.le_of_lt hr) (t₀ + 1)
  have := subSize_or_occRowFrom_le n (r + 1) hr (t₀ + 1)
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  nlinarith

/-- From hole clauses, derive `¬occ(r, j) ∨ ¬p_{r, j}` in depth `≤ 2` and size `O(r)`. -/
private theorem derive_not_occ_of_pLit {n r : ℕ} (hr : r < n + 1) (j : Fin n)
    (st : DepthProof (phpHypotheses n) 3) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (4 * n + 8) ∧
      .or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] ∈ st'.lines := by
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
      have e2 := s1.extends_push cl (s1.proof.hyp hcl) hdcl
      have hszcl : cl.subSize = 3 := by simp [cl]
      refine ⟨s2, (e1.trans e2).mono (by omega), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq
      · exact e2.mem (h1 i hlt')
      · exact (Fin.ext heq : i = i₀) ▸ List.mem_cons_self
  obtain ⟨st1, e1, hholes⟩ := hadd r le_rfl st
  let concl := TCFormula.or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false]
  have hconcl_eq : concl = .or (.and ((occList n r (Nat.le_of_lt hr) j).map TCFormula.neg) ::
      [.lit (⟨r, hr⟩, j) false]) := by simp only [concl, occ, TCFormula.neg_or]
  have hprem : ∀ g ∈ (occList n r (Nat.le_of_lt hr) j).map TCFormula.neg,
      TCFormula.or (g :: [.lit (⟨r, hr⟩, j) false]) ∈ st1.lines := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i, hi, rfl⟩ := mem_occList_iff.mp hx
    simpa only [TCFormula.neg_lit, Bool.not_true] using hholes i hi
  have hd_concl : concl.depth ≤ 3 := TCFormula.depth_or_le fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [TCFormula.depth_neg]; exact (depth_occ_le n r _ j).trans (by omega)
    · simp
  let st2 := st1.push concl (by rw [hconcl_eq]; exact st1.proof.andIntro hprem) hd_concl
  have e2 := st1.extends_push concl (by rw [hconcl_eq]; exact st1.proof.andIntro hprem) hd_concl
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
    fun r' hr' x hx => by obtain ⟨_, -, rfl⟩ := mem_occList_iff.mp hx; simp
  let f1 := TCFormula.or [a, a.neg]
  let f2 := TCFormula.or (occList n r (Nat.le_of_lt hr) j ++ [a.neg])
  let f3 := TCFormula.or (occList n (r + 1) hr j ++ [a.neg])
  let f4 := TCFormula.or [b, a.neg]
  have hd_na : a.neg.depth ≤ 2 := by rw [TCFormula.depth_neg]; omega
  have hd2 : f2.depth ≤ 3 := TCFormula.depth_or_le fun x hx =>
    (List.mem_append.mp hx).elim (hd_lit r _ x) fun h => (List.mem_singleton.mp h) ▸ hd_na
  have hd3 : f3.depth ≤ 3 := TCFormula.depth_or_le fun x hx =>
    (List.mem_append.mp hx).elim (hd_lit (r + 1) _ x) fun h => (List.mem_singleton.mp h) ▸ hd_na
  let s1 := st.push f1 (st.proof.excludedMiddle a) (depth_or_pair_le_three a a.neg (by omega) hd_na)
  have e1 := st.extends_push f1 (st.proof.excludedMiddle a)
    (depth_or_pair_le_three a a.neg (by omega) hd_na)
  have hp2 : IsProof (phpHypotheses n) (f2 :: s1.lines) :=
    s1.proof.orMerge (fs₁ := []) (fs₂ := occList n r (Nat.le_of_lt hr) j) (fs₃ := [a.neg])
      List.mem_cons_self
  let s2 := s1.push f2 hp2 hd2
  have e2 := s1.extends_push f2 hp2 hd2
  obtain ⟨s3, e3, hm3⟩ := step_weaken s2 List.mem_cons_self (fun x hx =>
    (List.mem_append.mp hx).elim
      (fun h => List.mem_append_left _ (List.mem_cons_of_mem _ h))
      (List.mem_append_right _)) hd3
  have hp4 : IsProof (phpHypotheses n) (f4 :: s3.lines) :=
    s3.proof.orUnmerge (fs₁ := []) (fs₂ := occList n (r + 1) hr j) (fs₃ := [a.neg]) hm3
  let s4 := s3.push f4 hp4 (depth_or_pair_le_three b a.neg (by omega) hd_na)
  have e4 := s3.extends_push f4 hp4 (depth_or_pair_le_three b a.neg (by omega) hd_na)
  obtain ⟨s5, e5, hm5⟩ := step_weaken_sub s4 (gs := [a.neg, b]) List.mem_cons_self
    (by grind) (by grind)
  refine ⟨s5, (((e1.trans e2).trans e3).trans e4 |>.trans e5).mono ?_, hm5⟩
  have hsa : a.subSize = 1 + r := subSize_occ n r (Nat.le_of_lt hr) j
  have hsb : b.subSize = 2 + r := by
    simpa [Nat.add_comm, Nat.add_left_comm] using subSize_occ n (r + 1) hr j
  have hsum_occ : ∀ (r' : ℕ) (hr' : r' ≤ n + 1),
      ((occList n r' hr' j).map TCFormula.subSize).sum = r' := fun r' hr' => by
    have h := subSize_occ n r' hr' j; simp only [occ, TCFormula.subSize_or] at h; omega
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
  have hd2 : f2.depth ≤ 3 := TCFormula.depth_or_le fun x hx =>
    (List.mem_append.mp hx).elim
      (fun h => by obtain ⟨_, -, rfl⟩ := mem_occList_iff.mp h; simp)
      (fun h => by rw [List.mem_singleton.mp h]; simp [p])
  let s1 := st.push f1 (st.proof.excludedMiddle p)
    (depth_or_pair_le_three p p.neg (by simp [p]) (by simp [p]))
  have e1 := st.extends_push f1 (st.proof.excludedMiddle p)
    (depth_or_pair_le_three p p.neg (by simp [p]) (by simp [p]))
  obtain ⟨s2, e2, hm2⟩ := step_weaken s1 List.mem_cons_self (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ List.mem_cons_self) hd2
  have hp3 : IsProof (phpHypotheses n) (f3 :: s2.lines) :=
    s2.proof.orUnmerge (fs₁ := []) (fs₂ := occList n (r + 1) hr j) (fs₃ := [p.neg]) hm2
  let s3 := s2.push f3 hp3 (depth_or_pair_le_three b p.neg (by omega) (by simp [p]))
  have e3 := s2.extends_push f3 hp3 (depth_or_pair_le_three b p.neg (by omega) (by simp [p]))
  obtain ⟨s4, e4, hm4⟩ := step_weaken_sub s3 (gs := [p.neg, b]) List.mem_cons_self
    (by grind) (by grind)
  refine ⟨s4, ((e1.trans e2).trans e3 |>.trans e4).mono ?_, by simpa [p] using hm4⟩
  have hsb : b.subSize = 2 + r := by
    simpa [Nat.add_comm, Nat.add_left_comm] using subSize_occ n (r + 1) hr j
  have hsum_occ : ((occList n (r + 1) hr j).map TCFormula.subSize).sum = r + 1 := by
    have h := subSize_occ n (r + 1) hr j; simp only [occ, TCFormula.subSize_or] at h; omega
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
      exact ⟨s0, by simpa using DepthProof.Extends.refl s0, fun _ h => by omega⟩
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
          exact ⟨e4.mem (e3.mem (e2.mem a1)), e4.mem (e3.mem (e2.mem a2)),
            e4.mem (e3.mem (e2.mem a3))⟩
        · have : j = j₀ := Fin.ext heq
          subst this
          exact ⟨e4.mem (e3.mem hm2), e4.mem hm3, hm4⟩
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
    exact ⟨st, by simpa using DepthProof.Extends.refl st, fun _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih
    have hdD : ∀ m,
        (TCFormula.or [(TCFormula.atLeast m []).neg, .atLeast m []] :
          TCFormula (Fin (n + 1) × Fin n)).depth ≤ 3 := fun m =>
      depth_or_pair_le_three _ _ (by simp) (by simp)
    cases K with
    | zero =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastZero sB (fs := []) (fun _ h => by cases h)
      obtain ⟨sD, eD, hmD⟩ := step_weaken sC hmC (fun x hx => by simp_all) (hdD 0)
      refine ⟨sD, (eB.trans (eC.trans eD)).mono (by simp), fun k hk => ?_⟩
      exact (show k = 0 by omega) ▸ hmD
    | succ k' =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastNil sB k'
      obtain ⟨sD, eD, hmD⟩ := step_weaken sC hmC (fun x hx => by simp_all) (hdD (k' + 1))
      refine ⟨sD, (eB.trans (eC.trans eD)).mono (by simp; omega), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact eD.mem (eC.mem (hB k hlt))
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
      (TCFormula.or ([] : List (TCFormula (Fin (n + 1) × Fin n)))).subSize ≤ B :=
    subSize_occ_step_le hr ht₀ (by simp)
  induction K with
  | zero => exact ⟨st, by simpa using DepthProof.Extends.refl st, fun _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih (Nat.le_of_succ_le hK)
    cases K with
    | zero =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastZero sB (fs := b :: bs) fun _ hy =>
        depth_mem_occRowFrom (hb_eq.symm ▸ hy)
      have hd0' :
          (TCFormula.or [(TCFormula.atLeast 0 (a :: as)).neg, .atLeast 0 (b :: bs)]).depth ≤ 3 :=
        depth_or_pair_le_three _ _
          (by rw [TCFormula.depth_neg]; exact TCFormula.depth_atLeast_le fun _ hy =>
            depth_mem_occRowFrom (ha_eq.symm ▸ hy))
          (TCFormula.depth_atLeast_le fun _ hy => depth_mem_occRowFrom (hb_eq.symm ▸ hy))
      obtain ⟨sD, eD, hmD⟩ := step_weaken sC hmC (fun x hx => by simp_all) hd0'
      refine ⟨sD, (eB.trans (eC.trans eD)).mono ?_, fun k hk => ?_⟩
      · simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, subSize_or_cons, subSize_or_nil,
          TCFormula.subSize_neg, subSize_atLeast_cons] at hB_ge ⊢
        omega
      · exact (show k = 0 by omega) ▸ (by rw [ha_eq, hb_eq]; exact hmD)
    | succ k' =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeast_cons_mono sB (ctx := []) (eB.mem hab)
        (eB.mem (hprev (k' + 1) (by omega))) (eB.mem (hprev k' (by omega)))
        (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        (fun _ hx => depth_mem_occRowFrom hx) (fun _ hx => depth_mem_occRowFrom hx)
      refine ⟨sC, (eB.trans eC).mono ?_, fun k hk => ?_⟩
      · rw [Nat.succ_mul (k' + 1)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 120 hB_ge) _
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact eC.mem (hB k hlt)
        · rw [ha_eq, hb_eq]; exact hmC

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
      obtain ⟨s2, e2, h2⟩ := derive_suffix_mono_row hr ht₀ le_rfl s1
        (e1.mem (himp ⟨t₀, ht₀⟩)) (fun k hk => h1 (t₀ + 1) (by omega) (by omega) k hk)
      refine ⟨s2, (e1.trans e2).mono (le_of_eq (by ring)), fun t ht1 ht2 k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
      · exact h2 k (Nat.lt_succ_of_le hk)
      · exact e2.mem (h1 t (by omega) ht2 k hk)
  obtain ⟨st', e, hall⟩ := haux n le_rfl
  exact ⟨st', e, fun t ht k hk => hall t (by omega) ht k hk⟩

/-- Shared step for shifted thresholds: from `pLit → b` and `Th_m(as) → Th_m(bs)`,
derive `¬pLit ∨ ¬Th_m(as) ∨ Th_{m+1}(b :: bs)` in depth `≤ 3`. -/
private theorem step_pLit_atLeast_cons {Γ : List (TCFormula V)} (st : DepthProof Γ 3) (m : ℕ)
    {a b pLit : TCFormula V} {as bs ps : List (TCFormula V)}
    (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (h_mono : .or [(TCFormula.atLeast m as).neg, .atLeast m bs] ∈ st.lines)
    (hp_sz : pLit.subSize = 1) (hb_dep : b.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or (pLit :: ps)).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (28 * B) ∧
      .or [pLit.neg, (TCFormula.atLeast m as).neg, .atLeast (m + 1) (b :: bs)] ∈ st'.lines := by
  intro B
  obtain ⟨sC1, eC1, hIL⟩ := step_atLeastConsIntroLeft st m hb_dep hbs_dep
  let U1 := [pLit.neg, (TCFormula.atLeast m bs).neg, .atLeast (m + 1) (b :: bs)]
  obtain ⟨sC2, eC2, hmU1⟩ := step_cut_sub sC1 (a := b) (target := U1) (eC1.mem h_p_b) hIL (by simp)
    (by grind) (by grind) (by grind)
  let U2 := [pLit.neg, (TCFormula.atLeast m as).neg, .atLeast (m + 1) (b :: bs)]
  obtain ⟨sC3, eC3, hmU2⟩ := step_cut_sub sC2 (a := .atLeast m bs) (target := U2)
    (eC2.mem (eC1.mem h_mono)) hmU1 (by simp) (by grind) (by grind) (by grind)
  refine ⟨sC3, ((eC1.trans eC2).trans eC3).mono ?_, hmU2⟩
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs (pLit :: ps)
  simp only [U1, U2, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or, hp_sz, B] at hBpos ⊢
  omega

/-- Helper for the `K = 0` shifted-threshold step in `derive_level_step`. -/
private theorem step_shift_zero {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    {a b pLit : TCFormula V} {as bs ps : List (TCFormula V)}
    (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (h_mono : .or [(TCFormula.atLeast 0 as).neg, .atLeast 0 bs] ∈ st.lines)
    (hH0 : .or ((TCFormula.atLeast 0 as).neg :: .atLeast 1 bs :: (ps ++ [pLit])) ∈ st.lines)
    (hp_sz : pLit.subSize = 1) (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or (pLit :: ps)).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (240 * B) ∧
      .or ((TCFormula.atLeast 0 (a :: as)).neg :: .atLeast 1 (b :: bs) :: ps) ∈ st'.lines := by
  intro B
  obtain ⟨sC, eC, hmU2⟩ := step_pLit_atLeast_cons st 0 (a := a) (ps := ps)
    h_p_b h_mono hp_sz hb_dep hbs_dep
  obtain ⟨sT1, eT1, hZ⟩ := step_atLeastZero sC has_dep
  let UT := [pLit.neg, .atLeast 1 (b :: bs)]
  obtain ⟨sT2, eT2, hmUT⟩ := step_cut_sub sT1 (a := .atLeast 0 as) (target := UT)
    hZ (eT1.mem hmU2) (by simp) (by grind) (by grind) (by grind)
  let UF1 := .atLeast 1 bs :: pLit :: ps
  obtain ⟨sF1, eF1, hmUF1⟩ := step_cut_sub sT2 (a := .atLeast 0 as) (target := UF1)
    (eT2.mem hZ) (eT2.mem (eT1.mem (eC.mem hH0))) (by simp) (by grind) (by grind) (by grind)
  obtain ⟨sF2, eF2, hIR0⟩ := step_atLeastConsIntroRight sF1 0 hb_dep hbs_dep
  let UF := .atLeast 1 (b :: bs) :: pLit :: ps
  obtain ⟨sF3, eF3, hmUF⟩ := step_cut_sub sF2 (a := .atLeast 1 bs) (target := UF)
    (eF2.mem hmUF1) hIR0 (by simp [UF1]) (by grind) (by grind) (by grind)
  let UPre := .atLeast 1 (b :: bs) :: ps
  obtain ⟨sPre, ePre, hmPre⟩ := step_cut_sub sF3 (a := pLit) (target := UPre)
    hmUF (eF3.mem (eF2.mem (eF1.mem hmUT))) (by simp [UF]) (by grind) (by grind) (by grind)
  have hdFin : (TCFormula.or ((TCFormula.atLeast 0 (a :: as)).neg :: UPre)).depth ≤ 3 :=
    depth_or_le_of_add_one_le fun x hx => (List.mem_cons.mp hx).elim
      (fun h => h ▸ by
        rw [TCFormula.depth_neg]
        exact Nat.succ_le_succ (depth_atLeast_cons_le ha_dep has_dep))
      (sPre.mem_or_depth_le hmPre)
  obtain ⟨sFin, eFin, hmFin⟩ := step_weaken sPre hmPre (fun _ => List.mem_cons_of_mem _) hdFin
  have eAll := (((((eC.trans eT1).trans eT2).trans eF1).trans eF2).trans eF3).trans ePre
  refine ⟨sFin, (eAll.trans eFin).mono ?_, hmFin⟩
  have hps_le : (TCFormula.or ps).subSize + 1 = (TCFormula.or (pLit :: ps)).subSize := by
    rw [subSize_or_cons, hp_sz]; omega
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs (pLit :: ps)
  simp only [UT, UF1, UF, UPre, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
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
    (hp_sz : pLit.subSize = 1) (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1)
    (has_dep : ∀ x ∈ as, x.depth ≤ 1) (hbs_dep : ∀ x ∈ bs, x.depth ≤ 1) :
    let B := a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or (pLit :: ps)).subSize
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (240 * B) ∧
      .or ((TCFormula.atLeast (k' + 1) (a :: as)).neg ::
        .atLeast (k' + 2) (b :: bs) :: ps) ∈ st'.lines := by
  intro B
  obtain ⟨sC, eC, hmU2⟩ := step_pLit_atLeast_cons st (k' + 1) (a := a) (ps := ps)
    h_p_b h_mono hp_sz hb_dep hbs_dep
  obtain ⟨sT1, eT1, hEH⟩ := step_atLeastConsElimHead sC k' ha_dep has_dep
  let UT1 := [pLit.neg, (TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast (k' + 1) as]
  obtain ⟨sT2, eT2, hmUT1⟩ := step_cut_sub sT1 (a := a) (target := UT1)
    hEH (eT1.mem (eC.mem h_not_a)) (by simp) (by grind) (by grind) (by grind)
  let UT := [pLit.neg, (TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast (k' + 2) (b :: bs)]
  obtain ⟨sT3, eT3, hmUT⟩ := step_cut_sub sT2 (a := .atLeast (k' + 1) as) (target := UT)
    hmUT1 (eT2.mem (eT1.mem hmU2)) (by simp [UT1]) (by grind) (by grind) (by grind)
  have e0T := ((eC.trans eT1).trans eT2).trans eT3
  obtain ⟨sF1, eF1, hm_hi⟩ := step_weaken_sub sT3 (e0T.mem hH_hi)
    (gs := (TCFormula.atLeast (k' + 1) as).neg :: .atLeast (k' + 2) bs :: pLit :: ps)
    (by grind) (by grind)
  obtain ⟨sF2, eF2, hm_lo⟩ := step_weaken_sub sF1 (eF1.mem (e0T.mem hH_lo))
    (gs := (TCFormula.atLeast k' as).neg :: .atLeast (k' + 1) bs :: pLit :: ps)
    (by grind) (by grind)
  obtain ⟨sF3, eF3, hmUF⟩ := step_atLeast_cons_mono sF2 (ctx := pLit :: ps)
    (eF2.mem (eF1.mem (e0T.mem h_a_b))) (eF2.mem hm_hi) hm_lo ha_dep hb_dep has_dep hbs_dep
  let UFin := (TCFormula.atLeast (k' + 1) (a :: as)).neg :: .atLeast (k' + 2) (b :: bs) :: ps
  obtain ⟨sFin, eFin, hmFin⟩ := step_cut_sub sF3 (a := pLit) (target := UFin)
    hmUF (eF3.mem (eF2.mem (eF1.mem hmUT))) (by simp) (by grind) (by grind) (by grind)
  refine ⟨sFin, ((((e0T.trans eF1).trans eF2).trans eF3).trans eFin).mono ?_, hmFin⟩
  have hps_le : (TCFormula.or ps).subSize + 1 = (TCFormula.or (pLit :: ps)).subSize := by
    rw [subSize_or_cons, hp_sz]; omega
  have hBpos : 4 ≤ B := four_le_step_budget a b as bs (pLit :: ps)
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
    exact ⟨st, by simpa using DepthProof.Extends.refl st, fun _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih
    have hd_tgt : (TCFormula.or ((TCFormula.atLeast K []).neg :: .atLeast (K + 1) [] ::
        pigeonPrefix n ⟨r, hr⟩ n)).depth ≤ 3 :=
      TCFormula.depth_or_le fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp
        · simp
        · exact (depth_mem_pigeonPrefix hx).trans (by omega)
    obtain ⟨sC, eC, hmC⟩ := step_weaken sB (eB.mem hpig)
      (fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hd_tgt
    have hsz : (TCFormula.or ((TCFormula.atLeast K []).neg :: .atLeast (K + 1) [] ::
        pigeonPrefix n ⟨r, hr⟩ n)).subSize ≤ n + 5 := by
      have hp := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ n
      simp only [subSize_or_cons, TCFormula.subSize_neg, TCFormula.subSize_atLeast,
        List.map_nil, List.sum_nil]
      omega
    refine ⟨sC, (eB.trans eC).mono (by simp only [Nat.succ_mul]; omega), fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact eC.mem (hB k hlt)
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
      (TCFormula.or (pLit :: ps)).subSize ≤ B :=
    subSize_occ_step_le hr ht₀ (by
      have hps : (TCFormula.or ps).subSize ≤ n + 1 := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ t₀
      rw [subSize_or_cons, TCFormula.subSize_lit]; omega)
  induction K with
  | zero => exact ⟨st, by simpa using DepthProof.Extends.refl st, fun _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih (Nat.le_of_succ_le hK)
    cases K with
    | zero =>
      obtain ⟨sFin, eFin, hmFin⟩ := step_shift_zero sB (a := a) (b := b) (pLit := pLit)
        (eB.mem (by simpa [pLit] using hloc3)) (eB.mem (hmono 0 (Nat.zero_le n)))
        (eB.mem (hps_eq ▸ hprev 0 (Nat.zero_le n))) (TCFormula.subSize_lit _ _)
        (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        (fun _ hx => depth_mem_occRowFrom hx) (fun _ hx => depth_mem_occRowFrom hx)
      refine ⟨sFin, (eB.trans eFin).mono (by
        rw [Nat.zero_mul, Nat.one_mul, Nat.zero_add]; exact Nat.mul_le_mul_left 240 hB_ge),
        fun k hk => (show k = 0 by omega) ▸ (by rw [ha_eq, hb_eq]; exact hmFin)⟩
    | succ k' =>
      obtain ⟨sFin, eFin, hmFin⟩ := step_shift_succ sB k' (a := a) (b := b) (pLit := pLit)
        (eB.mem (by simpa [pLit] using hloc1)) (eB.mem hloc2) (eB.mem (by simpa [pLit] using hloc3))
        (eB.mem (hmono (k' + 1) (by omega))) (eB.mem (hps_eq ▸ hprev (k' + 1) (by omega)))
        (eB.mem (hps_eq ▸ hprev k' (by omega))) (TCFormula.subSize_lit _ _)
        (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        (fun _ hx => depth_mem_occRowFrom hx) (fun _ hx => depth_mem_occRowFrom hx)
      refine ⟨sFin, (eB.trans eFin).mono (by
        rw [Nat.succ_mul (k' + 1)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 240 hB_ge) _), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact eFin.mem (hB k hlt)
      · rw [ha_eq, hb_eq]; exact hmFin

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
  obtain ⟨st2, e2, hmono⟩ := derive_suffix_mono hr st1 (fun j => (hloc j).2.1)
  let pigCl := TCFormula.or (pigeonPrefix n ⟨r, hr⟩ n)
  have hpig_mem : pigCl ∈ phpHypotheses n :=
    mem_phpHypotheses.mpr (Or.inl ⟨⟨r, hr⟩, by simp [pigCl, pigeonPrefix_full]⟩)
  have hpig_dep : pigCl.depth ≤ 3 :=
    (TCFormula.depth_or_le fun _ hx => depth_mem_pigeonPrefix hx).trans (by omega)
  let st3 := st2.push pigCl (st2.proof.hyp hpig_mem) hpig_dep
  have e3 := st2.extends_push pigCl (st2.proof.hyp hpig_mem) hpig_dep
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
      rcases show t = n by omega with rfl
      rw [occRowFrom_eq_nil, occRowFrom_eq_nil]
      exact h1' k (Nat.lt_succ_of_le hk)
    | succ len ih =>
      intro hlen
      obtain ⟨s1, e1', h1'⟩ := ih (Nat.le_of_succ_le hlen)
      let t₀ : ℕ := n - (len + 1)
      have ht₀ : t₀ < n := by omega
      obtain ⟨hloc1, hloc2, hloc3⟩ := hloc ⟨t₀, ht₀⟩
      obtain ⟨s2, e2', h2'⟩ := derive_shift_row hr ht₀ le_rfl s1
        (e1'.mem (e3.mem (e2.mem hloc1))) (e1'.mem (e3.mem (e2.mem hloc2)))
        (e1'.mem (e3.mem (e2.mem hloc3)))
        (fun k hk => e1'.mem (e3.mem (hmono (t₀ + 1) (by omega) k hk)))
        (fun k hk => h1' (t₀ + 1) (by omega) (by omega) k hk)
      refine ⟨s2, (e1'.trans e2').mono (le_of_eq (by ring)), fun t ht1 ht2 k hk => ?_⟩
      exact (Nat.eq_or_lt_of_le ht1).elim (· ▸ h2' k (Nat.lt_succ_of_le hk))
        fun _ => e2'.mem (h1' t (by omega) ht2 k hk)
  obtain ⟨st4, e4, h4⟩ := hshift n le_rfl
  have hH_final : .or [(TCFormula.atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0)).neg,
      .atLeast (r + 1) (occRowFrom n (r + 1) hr 0)] ∈ st4.lines := by
    simpa [pigeonPrefix_zero] using h4 0 (by omega) (Nat.zero_le n) r (Nat.le_of_lt_succ hr)
  obtain ⟨st5, e5, hm5⟩ := step_cut_sub st4
    (a := .atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0))
    (target := [.atLeast (r + 1) (occRowFrom n (r + 1) hr 0)])
    (e4.mem (e3.mem (e2.mem (e1.mem hIr)))) hH_final (by simp)
    (by grind) (by grind) (by grind)
  refine ⟨st5, (((e1.trans e2).trans e3).trans e4 |>.trans e5).mono ?_, hm5⟩
  have hsz_pig : pigCl.subSize ≤ n + 1 := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ n
  have hsz_a := subSize_atLeast_occRowFrom_le n r (Nat.le_of_lt hr) 0 r
  have hsz_b : (TCFormula.or [.atLeast (r + 1) (occRowFrom n (r + 1) hr 0)]).subSize ≤ B := by
    rw [subSize_or_cons, subSize_or_nil, subSize_atLeast_eq_or]
    have := subSize_or_occRowFrom_le n (r + 1) hr 0
    have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    dsimp only [B]; nlinarith
  dsimp only [B] at hsz_a hsz_b ⊢
  nlinarith

private theorem derive_atLeast_nil_neg_all (n K : ℕ) (st : DepthProof (phpHypotheses n) 3) :
    ∃ st' : DepthProof (phpHypotheses n) 3,
      st.Extends st' (K * 2) ∧
      ∀ k, 0 < k → k < K → .or [(TCFormula.atLeast k []).neg] ∈ st'.lines := by
  induction K with
  | zero =>
    exact ⟨st, by simpa using DepthProof.Extends.refl st, fun _ _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih
    cases K with
    | zero => exact ⟨sB, eB.mono (by omega), fun _ _ _ => by omega⟩
    | succ k' =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastNil sB k'
      refine ⟨sC, (eB.trans eC).mono (by omega), fun k h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
      · exact eC.mem (hB k h1 hlt)
      · exact hmC

private theorem step_top_contradiction_cons {Γ : List (TCFormula V)} (st : DepthProof Γ 3)
    (k' : ℕ) {a : TCFormula V} {as : List (TCFormula V)}
    (h_hi : .or [(TCFormula.atLeast (k' + 1) as).neg] ∈ st.lines)
    (h_lo : .or [(TCFormula.atLeast k' as).neg] ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (has_dep : ∀ x ∈ as, x.depth ≤ 1)
    {B : ℕ} (hB6 : 6 ≤ B)
    (hsz_aas : (TCFormula.or (a :: as)).subSize ≤ B) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (24 * B) ∧
      .or [(TCFormula.atLeast (k' + 1) (a :: as)).neg] ∈ st'.lines := by
  obtain ⟨sC, eC, hET⟩ := step_atLeastConsElimTail st k' ha_dep has_dep
  let U1 := [(TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast k' as]
  obtain ⟨sD, eD, hmU1⟩ := step_cut_sub sC (a := .atLeast (k' + 1) as) (target := U1)
    hET (eC.mem h_hi) (by simp) (by grind) (by grind) (by grind)
  let U2 := [(TCFormula.atLeast (k' + 1) (a :: as)).neg]
  obtain ⟨sE, eE, hmU2⟩ := step_cut_sub sD (a := .atLeast k' as) (target := U2)
    hmU1 (eD.mem (eC.mem h_lo)) (by simp [U1]) (by grind) (by grind) (by grind)
  refine ⟨sE, ((eC.trans eD).trans eE).mono ?_, hmU2⟩
  simp only [U1, U2, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or] at hsz_aas ⊢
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
  have hsz_aas : (TCFormula.or (a :: as)).subSize ≤ B := by
    rw [← ha_eq]
    simpa only [subSize_atLeast_eq_or] using subSize_atLeast_occRowFrom_le n (n + 1) le_rfl t₀ 0
  induction K with
  | zero =>
    exact ⟨st, by simpa using DepthProof.Extends.refl st, fun _ _ h => by omega⟩
  | succ K ih =>
    obtain ⟨sB, eB, hB⟩ := ih (Nat.le_of_succ_le hK)
    by_cases hgt : len + 1 < K
    · obtain ⟨k', rfl⟩ : ∃ k', K = k' + 1 := ⟨K - 1, by omega⟩
      have h_hi : .or [(TCFormula.atLeast (k' + 1) as).neg] ∈ sB.lines := by
        have hm := hprev (k' + 1) (by omega) (by omega)
        rw [← ht₀_succ] at hm
        exact eB.mem hm
      have h_lo : .or [(TCFormula.atLeast k' as).neg] ∈ sB.lines := by
        have hm := hprev k' (by omega) (by omega)
        rw [← ht₀_succ] at hm
        exact eB.mem hm
      obtain ⟨sE, eE, hmE⟩ := step_top_contradiction_cons sB k' h_hi h_lo
        (depth_occ_le _ _ _ _) (fun _ hx => depth_mem_occRowFrom hx) (by omega) hsz_aas
      refine ⟨sE, (eB.trans eE).mono (le_of_eq (by ring)), fun k hk1 hk2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
      · exact eE.mem (hB k hk1 hlt)
      · change .or [(TCFormula.atLeast (k' + 1) (occRowFrom n (n + 1) le_rfl t₀)).neg] ∈ sE.lines
        rw [ha_eq]; exact hmE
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
  exact ⟨st', e, by simpa using h (n + 1) (Nat.lt_succ_self n) le_rfl⟩

end PHPRefutation

/-- Explicit polynomial `O((n + 1)^5)` tree-node-count size upper bound for our depth-`3`
one-sided Tait-style `TC0Frege` refutation of `PHP^{n+1}_n`. -/
@[expose] def phpSizeBound (n : ℕ) : ℕ :=
  2000 * (n + 2) ^ 5

/-- **Constant-depth, polynomial-size one-sided Tait-style `TC0Frege` refutation of `PHP^{n+1}_n`**:
for every `n : ℕ`, `phpHypotheses n = (CNF.pigeonhole (n + 1) n).map TCFormula.ofClause` has a
`TC0Frege` refutation (ordered inputs, pushed-down negation, six one-sided threshold axiom
schemata) of **depth `≤ 3`** and total tree-node-count size (`proofSize`, treating each indexed
threshold gate as one symbol) at most `phpSizeBound n = 2000 * (n + 2) ^ 5`.

Inspired by the polynomial-size constant-depth threshold-Frege PHP upper bound noted in
[Bonet, Pitassi, and Raz][BonetPitassiRaz2000] (§2, Definitions 2.1–2.2, pp. 1944–1945; Claim
7.41, p. 1964), which uses a two-sided unordered-multiset calculus with separate negation and
parity connectives and does not supply this explicit construction or its depth/size constants. -/
theorem pigeonhole_refutableInDepthAndSize (n : ℕ) :
    RefutableInDepthAndSize (phpHypotheses n) 3 (phpSizeBound n) := by
  let B := 3 * (n + 1) ^ 2 + 10
  let st0 : DepthProof (phpHypotheses n) 3 := DepthProof.empty
  obtain ⟨st1, e1, hm1⟩ := step_atLeastZero st0 (fs := occRowFrom n 0 (Nat.zero_le _) 0)
    fun _ hy => depth_mem_occRowFrom hy
  have hloop : ∀ (r : ℕ) (hr : r ≤ n + 1),
      ∃ st : DepthProof (phpHypotheses n) 3,
        st1.Extends st (r * (3 * (n + 1) * (n + 1) * (120 * B) + n * (22 * n + 80) + 20 * B)) ∧
        .or [.atLeast r (occRowFrom n r hr 0)] ∈ st.lines := by
    intro r
    induction r with
    | zero => intro _; exact ⟨st1, by simpa using DepthProof.Extends.refl st1, hm1⟩
    | succ r ih =>
      intro hr
      obtain ⟨stA, eA, hmA⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨stB, eB, hmB⟩ := derive_level_step hr stA hmA
      exact ⟨stB, (eA.trans eB).mono (by dsimp only [B]; exact le_of_eq (by ring)), hmB⟩
  obtain ⟨st2, e2, hm2⟩ := hloop (n + 1) le_rfl
  obtain ⟨st3, e3, hm3⟩ := derive_top_contradiction n st2
  obtain ⟨st4, e4, hm4⟩ := step_cut_sub st3
    (a := .atLeast (n + 1) (occRowFrom n (n + 1) le_rfl 0)) (target := [])
    (e3.mem hm2) hm3 (by simp)
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun _ hx => by cases hx)
  refine ⟨st4.lines, st4.proof, hm4, st4.depth_le, ?_⟩
  have htot := (((e1.trans e2).trans e3).trans e4).size_le
  have hsz0 : proofSize st0.lines = 0 := rfl
  have hsz_i0 : (TCFormula.or [.atLeast 0 (occRowFrom n 0 (Nat.zero_le _) 0)]).subSize ≤ B := by
    rw [subSize_or_cons, subSize_or_nil, subSize_atLeast_eq_or]
    have := subSize_or_occRowFrom_le n 0 (Nat.zero_le _) 0
    have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    dsimp only [B]; nlinarith
  have hsz_top := subSize_atLeast_occRowFrom_le n (n + 1) le_rfl 0 (n + 1)
  have hsz_nil : (TCFormula.or ([] : List (TCFormula (Fin (n + 1) × Fin n)))).subSize = 1 :=
    subSize_or_nil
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
    rw [h1, h2]; omega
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

/-- **Unconditional exponential separation between depth-`3` one-sided Tait-style `TC0Frege` and
bounded-depth `PHP.DMFrege` on `PHP^{n+1}_n`**: for every fixed `DMFrege` depth `d` and every
`n : ℕ`, `PHP^{n+1}_n` has a depth-`3` `TC0Frege` refutation of tree-node-count size at most
`phpSizeBound n = 2000 * (n + 2) ^ 5` (counting each indexed threshold gate as a single symbol),
while every depth-`d` unbounded-fan-in `PHP.DMFrege` refutation of the exact same `PHP^{n+1}_n`
clauses has tree-node-count size at least `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)` (which exceeds `1`
and grows stretched-exponentially once `n ≥ 64 ^ (2 * 4 ^ d)`).

Combines `pigeonhole_refutableInDepthAndSize` (inspired by
[Bonet, Pitassi, and Raz][BonetPitassiRaz2000], §2 Defs. 2.1–2.2 and Claim 7.41) directly with
the existing Lean `PHP.DMFrege` lower bound
`PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` in `BoundedDepthPHP.lean` (whose
background sources [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993] and
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] use different proof systems, PHP variants,
and depth/size conventions). -/
theorem exponential_separation_from_DMFrege (d n : ℕ) :
    RefutableInDepthAndSize (phpHypotheses n) 3 (phpSizeBound n) ∧
    ∀ L : List (DMFormula (Fin (n + 1) × Fin n)),
      PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L →
      .or [] ∈ L →
      (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ PHP.DMFrege.proofSize L :=
  ⟨pigeonhole_refutableInDepthAndSize n, fun _ hproof href hdepth =>
    PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdepth⟩

/-- **Bounded-depth `PHP.DMFrege` does not polynomially simulate depth-`3` one-sided Tait-style
`TC0Frege` on `PHP^{n+1}_n`**: for every fixed `DMFrege` depth `d`, no polynomially bounded
function `f` maps the tree-node-count size (treating each indexed threshold gate as one symbol) of
a depth-`3` `TC0Frege` refutation of `PHP^{n+1}_n` to an upper bound on depth-`d` `PHP.DMFrege`
refutation size. Directly combines `pigeonhole_refutableInDepthAndSize` with
`PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation` in `BoundedDepthPHP.lean`. -/
theorem not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧
      ∀ n, ∀ s, RefutableInDepthAndSize (phpHypotheses n) 3 s →
        ∃ L : List (DMFormula (Fin (n + 1) × Fin n)),
          PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L ∧
          .or [] ∈ L ∧ (∀ g ∈ L, g.depth ≤ d) ∧ PHP.DMFrege.proofSize L ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨c, k, hfk⟩ := Cslib.polynomiallyBounded_iff_le.mp hf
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
      _ ≤ 2000 * (2 * N) ^ 5 + 1 := by have := Nat.pow_le_pow_left hN2 5; omega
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
