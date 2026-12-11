/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.B2Equivalence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Normalized `B₂` Formula Trees (`B2Core`), 1-Hole Contexts, and Centroid Splits

Shared leaf-nonempty binary-tree normal form (`B2Core`), constant/degenerate-gate folding
(`mkB2Node`, `toB2Core`), 1-hole evaluation contexts (`B2Frame`, `plugFrames`), centroid
decomposition (`findCentroid`), De Morgan multiplexer/postcomposition gadgets (`dmMux`, `dmPost`),
and convexity secant bound (`rpow_le_convex_endpoints`) used by Pratt's `L ^ (log₃ 10)`
compiler (`CslibFrontier/Computability/Circuit/Boolean/Formula/PrattB2ToDeMorganCompiler.lean`).

## Main definitions

* `Cslib.Circuits.Boolean.B2Core`: leaf-nonempty binary tree over the full binary basis `B₂`.
* `Cslib.Circuits.Boolean.mkB2Node`, `Cslib.Circuits.Boolean.toB2Core`: constant-folding and
  degenerate-gate-eliminating constructors into `Bool ⊕ B2Core n`.
* `Cslib.Circuits.Boolean.IsCleanCore`, `Cslib.Circuits.Boolean.IsCleanRes`: cleanliness invariant
  forbidding unary/constant binary gates and identical-variable leaf twins.
* `Cslib.Circuits.Boolean.B2Frame`, `Cslib.Circuits.Boolean.plugFrames`,
  `Cslib.Circuits.Boolean.findCentroid`: 1-hole `B₂` contexts and balanced centroid splitting.
* `Cslib.Circuits.Boolean.dmMux`, `Cslib.Circuits.Boolean.dmPost`: De Morgan selector and unary
  postcomposition gadgets.

## Main results

* `Cslib.Circuits.Boolean.eval_toB2Core`, `Cslib.Circuits.Boolean.resLeafSize_toB2Core_le`,
  `Cslib.Circuits.Boolean.isCleanRes_toB2Core`: normalization correctness, leaf-size contraction,
  and cleanliness preservation.
* `Cslib.Circuits.Boolean.findCentroid_spec`, `Cslib.Circuits.Boolean.findCentroid_isClean`:
  balanced centroid size bounds, semantic preservation, and cleanliness preservation.
* `Cslib.Circuits.Boolean.rpow_le_convex_endpoints`: secant upper bound for `x ↦ x ^ α` (`α ≥ 1`).
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula

variable {n : ℕ}

/-- Leaf-nonempty binary tree normal form for `B₂` formulas, shared by the Pratt compiler and the
greedy affine-twig reduction. -/
inductive B2Core (n : ℕ) : Type
  | leaf (i : Fin n) (neg : Bool) : B2Core n
  | node (op : (Fin 2 → Bool) → Bool) (l r : B2Core n) : B2Core n

/-- Evaluation of a `B2Core` tree on an `n`-bit input. -/
@[expose] def B2Core.eval : B2Core n → BitString n → Bool
  | .leaf i neg, x => x i ^^ neg
  | .node op l r, x => op ![l.eval x, r.eval x]

/-- Number of variable-input leaves in a `B2Core` tree. -/
@[expose] def B2Core.leafSize : B2Core n → ℕ
  | .leaf _ _ => 1
  | .node _ l r => l.leafSize + r.leafSize

/-- Every `B2Core` tree has at least one variable-input leaf. -/
theorem B2Core.one_le_leafSize : ∀ t : B2Core n, 1 ≤ t.leafSize
  | .leaf _ _ => le_rfl
  | .node _ l _ => (l.one_le_leafSize).trans (Nat.le_add_right _ _)

/-- Zero-cost root negation of a `B2Core` tree. -/
@[expose] def B2Core.negate : B2Core n → B2Core n
  | .leaf i neg => .leaf i (!neg)
  | .node op l r => .node (fun v => !op v) l r

/-- `B2Core.negate` flips the evaluated Boolean value. -/
theorem B2Core.eval_negate (t : B2Core n) (x : BitString n) :
    t.negate.eval x = !t.eval x := by
  cases t with
  | leaf i neg => simp only [negate, eval]; cases x i <;> cases neg <;> rfl
  | node op l r => rfl

/-- `B2Core.negate` preserves leaf size. -/
theorem B2Core.leafSize_negate (t : B2Core n) : t.negate.leafSize = t.leafSize := by
  cases t <;> rfl

/-- Evaluation of a folded `B₂` result (`Bool ⊕ B2Core n`). -/
@[expose] def resEval : Bool ⊕ B2Core n → BitString n → Bool
  | .inl c, _ => c
  | .inr t, x => t.eval x

/-- Evaluation of a constant folded `B₂` result. -/
@[simp] theorem resEval_inl (c : Bool) (x : BitString n) : resEval (.inl c) x = c := rfl

/-- Evaluation of a tree folded `B₂` result. -/
@[simp] theorem resEval_inr (t : B2Core n) (x : BitString n) : resEval (.inr t) x = t.eval x := rfl

/-- Leaf size of a folded `B₂` result (`0` for constants). -/
@[expose] def resLeafSize : Bool ⊕ B2Core n → ℕ
  | .inl _ => 0
  | .inr t => t.leafSize

/-- Leaf size of a constant folded `B₂` result is zero. -/
@[simp] theorem resLeafSize_inl (c : Bool) : resLeafSize (.inl c : Bool ⊕ B2Core n) = 0 := rfl

/-- Leaf size of a tree folded `B₂` result is the tree's leaf size. -/
@[simp] theorem resLeafSize_inr (t : B2Core n) : resLeafSize (.inr t) = t.leafSize := rfl

/-- Postcompose a `B2Core` tree with the unary Boolean function sending `false ↦ f0`,
`true ↦ f1`. -/
@[expose] def postcompCore (t : B2Core n) (f0 f1 : Bool) : Bool ⊕ B2Core n :=
  if f0 = f1 then .inl f0 else if f1 then .inr t else .inr t.negate

/-- `postcompCore` evaluates to `if t.eval x then f1 else f0`. -/
theorem resEval_postcompCore (t : B2Core n) (f0 f1 : Bool) (x : BitString n) :
    resEval (postcompCore t f0 f1) x = if t.eval x then f1 else f0 := by
  unfold postcompCore
  cases f0 <;> cases f1 <;> cases ht : t.eval x <;>
    simp [resEval, B2Core.eval_negate, ht]

/-- `postcompCore` never increases leaf size. -/
theorem resLeafSize_postcompCore_le (t : B2Core n) (f0 f1 : Bool) :
    resLeafSize (postcompCore t f0 f1) ≤ t.leafSize := by
  unfold postcompCore
  split_ifs <;> simp [resLeafSize, B2Core.leafSize_negate]

/-- Decidable test for whether a binary Boolean operation is independent of its second argument. -/
@[expose] def depOnly0 (op : (Fin 2 → Bool) → Bool) : Bool :=
  (op ![false, false] == op ![false, true]) && (op ![true, false] == op ![true, true])

/-- Decidable test for whether a binary Boolean operation is independent of its first argument. -/
@[expose] def depOnly1 (op : (Fin 2 → Bool) → Bool) : Bool :=
  (op ![false, false] == op ![true, false]) && (op ![false, true] == op ![true, true])

/-- Negating a binary operation preserves `depOnly0`. -/
theorem depOnly0_not (op : (Fin 2 → Bool) → Bool) :
    depOnly0 (fun v => !op v) = depOnly0 op := by
  simp only [depOnly0]
  cases op ![false, false] <;> cases op ![false, true] <;>
    cases op ![true, false] <;> cases op ![true, true] <;> rfl

/-- Negating a binary operation preserves `depOnly1`. -/
theorem depOnly1_not (op : (Fin 2 → Bool) → Bool) :
    depOnly1 (fun v => !op v) = depOnly1 op := by
  simp only [depOnly1]
  cases op ![false, false] <;> cases op ![false, true] <;>
    cases op ![true, false] <;> cases op ![true, true] <;> rfl

/-- Constant-folding, degenerate-gate-eliminating binary gate constructor for `Bool ⊕ B2Core n`. -/
@[expose] def mkB2Node (op : (Fin 2 → Bool) → Bool) :
    Bool ⊕ B2Core n → Bool ⊕ B2Core n → Bool ⊕ B2Core n
  | .inl a, .inl b => .inl (op ![a, b])
  | .inl a, .inr r => postcompCore r (op ![a, false]) (op ![a, true])
  | .inr l, .inl b => postcompCore l (op ![false, b]) (op ![true, b])
  | .inr l, .inr r =>
    if depOnly0 op then postcompCore l (op ![false, false]) (op ![true, false])
    else if depOnly1 op then postcompCore r (op ![false, false]) (op ![false, true])
    else match l, r with
      | .leaf i a, .leaf j b =>
        if i = j then
          postcompCore (.leaf i false) (op ![false ^^ a, false ^^ b]) (op ![true ^^ a, true ^^ b])
        else .inr (.node op (.leaf i a) (.leaf j b))
      | l, r => .inr (.node op l r)

/-- `mkB2Node` preserves the semantics of `op`. -/
theorem resEval_mkB2Node (op : (Fin 2 → Bool) → Bool)
    (l r : Bool ⊕ B2Core n) (x : BitString n) :
    resEval (mkB2Node op l r) x = op ![resEval l x, resEval r x] := by
  cases l with
  | inl a =>
    cases r with
    | inl b => rfl
    | inr r =>
      rw [mkB2Node, resEval_postcompCore]
      simp only [resEval]
      cases r.eval x <;> rfl
  | inr l =>
    cases r with
    | inl b =>
      rw [mkB2Node, resEval_postcompCore]
      simp only [resEval]
      cases l.eval x <;> rfl
    | inr r =>
      dsimp only [mkB2Node]
      split_ifs with h0 h1
      · simp only [depOnly0, Bool.and_eq_true, beq_iff_eq] at h0
        rw [resEval_postcompCore]
        simp only [resEval]
        cases l.eval x <;> cases r.eval x <;> simp [h0]
      · simp only [depOnly1, Bool.and_eq_true, beq_iff_eq] at h1
        rw [resEval_postcompCore]
        simp only [resEval]
        cases l.eval x <;> cases r.eval x <;> simp [h1]
      · cases l with
        | leaf i a =>
          cases r with
          | leaf j b =>
            dsimp only
            split_ifs with hij
            · subst hij
              rw [resEval_postcompCore]
              simp only [resEval, B2Core.eval, Bool.xor_false]
              cases x i <;> rfl
            · rfl
          | node _ _ _ => rfl
        | node _ _ _ => rfl

/-- `mkB2Node` has leaf size at most the sum of its operands' leaf sizes. -/
theorem resLeafSize_mkB2Node_le (op : (Fin 2 → Bool) → Bool)
    (l r : Bool ⊕ B2Core n) :
    resLeafSize (mkB2Node op l r) ≤ resLeafSize l + resLeafSize r := by
  cases l with
  | inl _ =>
    cases r with
    | inl _ => simp [mkB2Node, resLeafSize]
    | inr r => simpa [mkB2Node, resLeafSize] using resLeafSize_postcompCore_le r _ _
  | inr l =>
    cases r with
    | inl _ => simpa [mkB2Node, resLeafSize] using resLeafSize_postcompCore_le l _ _
    | inr r =>
      dsimp only [mkB2Node]
      split_ifs
      · exact (resLeafSize_postcompCore_le l _ _).trans (Nat.le_add_right _ _)
      · exact (resLeafSize_postcompCore_le r _ _).trans (Nat.le_add_left _ _)
      · cases l with
        | leaf i a =>
          cases r with
          | leaf j b =>
            dsimp only
            split_ifs
            · exact (resLeafSize_postcompCore_le (.leaf i false) _ _).trans
                (by simp [resLeafSize, B2Core.leafSize])
            · simp [resLeafSize, B2Core.leafSize]
          | node _ _ _ => simp [resLeafSize, B2Core.leafSize]
        | node _ _ _ => simp [resLeafSize, B2Core.leafSize]

/-- Normalize an arbitrary `B₂` formula into either a constant or a clean `B2Core` tree. -/
@[expose] def toB2Core : Formula (fullSignature 2 Bool) n → Bool ⊕ B2Core n
  | .input i => .inr (.leaf i false)
  | .gate (.con c) _ => .inl c
  | .gate (.fn op) args =>
    mkB2Node op (toB2Core (args ⟨0, Nat.zero_lt_two⟩)) (toB2Core (args ⟨1, Nat.one_lt_two⟩))

/-- `toB2Core` preserves Boolean evaluation. -/
theorem eval_toB2Core (F : Formula (fullSignature 2 Bool) n) (x : BitString n) :
    resEval (toB2Core F) x = F.eval fullInterpretation x := by
  induction F with
  | input i => simp [toB2Core, resEval, B2Core.eval]
  | gate op args ih =>
    cases op with
    | con c => rfl
    | fn op =>
      simp only [toB2Core, resEval_mkB2Node, ih]
      change op ![(args ⟨0, Nat.zero_lt_two⟩).eval fullInterpretation x,
          (args ⟨1, Nat.one_lt_two⟩).eval fullInterpretation x] =
        op fun j => (args j).eval fullInterpretation x
      congr 1; funext j; fin_cases j <;> rfl

/-- The leaf size of a binary `B₂` gate is the sum of its two children's leaf sizes. -/
theorem leafSize_b2Fn_gate (op : (Fin 2 → Bool) → Bool)
    (args : Fin ((fullSignature 2 Bool).Arity (.fn op)) → Formula (fullSignature 2 Bool) n) :
    (Formula.gate (σ := fullSignature 2 Bool) (.fn op) args).leafSize =
      (args ⟨0, Nat.zero_lt_two⟩).leafSize + (args ⟨1, Nat.one_lt_two⟩).leafSize :=
  (Formula.leafSize_gate _ args).trans (Fin.sum_univ_two _)

/-- `toB2Core` never increases leaf size. -/
theorem resLeafSize_toB2Core_le (F : Formula (fullSignature 2 Bool) n) :
    resLeafSize (toB2Core F) ≤ F.leafSize := by
  induction F with
  | input _ => simp [toB2Core, resLeafSize, B2Core.leafSize]
  | gate op args ih =>
    cases op with
    | con _ => simp [toB2Core, resLeafSize]
    | fn op =>
      rw [toB2Core, leafSize_b2Fn_gate]
      exact (resLeafSize_mkB2Node_le op _ _).trans (Nat.add_le_add (ih _) (ih _))

/-- Cleanliness invariant for a `B2Core` tree: every internal gate depends genuinely on both
inputs (`depOnly0 = false`, `depOnly1 = false`) and no gate joins two leaves on the same input. -/
@[expose] def IsCleanCore : B2Core n → Prop
  | .leaf _ _ => True
  | .node op l r =>
    depOnly0 op = false ∧ depOnly1 op = false ∧
    (∀ i a b, l = .leaf i a → r = .leaf i b → False) ∧
    IsCleanCore l ∧ IsCleanCore r

/-- Cleanliness invariant for a folded result `Bool ⊕ B2Core n`. -/
@[expose] def IsCleanRes : Bool ⊕ B2Core n → Prop
  | .inl _ => True
  | .inr t => IsCleanCore t

/-- `B2Core.negate` preserves cleanliness. -/
theorem isCleanCore_negate {t : B2Core n} (hc : IsCleanCore t) :
    IsCleanCore t.negate := by
  cases t with
  | leaf _ _ => trivial
  | node op l r =>
    obtain ⟨h0, h1, hneq, hcl, hcr⟩ := hc
    exact ⟨(depOnly0_not op).trans h0, (depOnly1_not op).trans h1, hneq, hcl, hcr⟩

/-- `postcompCore` preserves cleanliness. -/
theorem isCleanRes_postcompCore {t : B2Core n} (hc : IsCleanCore t) (f0 f1 : Bool) :
    IsCleanRes (postcompCore t f0 f1) := by
  unfold postcompCore
  split_ifs
  · trivial
  · exact hc
  · exact isCleanCore_negate hc

/-- `mkB2Node` preserves cleanliness. -/
theorem isCleanRes_mkB2Node (op : (Fin 2 → Bool) → Bool) {l r : Bool ⊕ B2Core n}
    (hl : IsCleanRes l) (hr : IsCleanRes r) : IsCleanRes (mkB2Node op l r) := by
  cases l with
  | inl _ =>
    cases r with
    | inl _ => trivial
    | inr r => exact isCleanRes_postcompCore hr _ _
  | inr l =>
    cases r with
    | inl _ => exact isCleanRes_postcompCore hl _ _
    | inr r =>
      dsimp only [mkB2Node]
      by_cases h0 : depOnly0 op = true
      · rw [ite_eq_left h0]; exact isCleanRes_postcompCore hl _ _
      · rw [ite_eq_right h0]
        by_cases h1 : depOnly1 op = true
        · rw [ite_eq_left h1]; exact isCleanRes_postcompCore hr _ _
        · rw [ite_eq_right h1]
          have h0f : depOnly0 op = false := Bool.eq_false_iff.mpr h0
          have h1f : depOnly1 op = false := Bool.eq_false_iff.mpr h1
          cases l with
          | leaf i a =>
            cases r with
            | leaf j b =>
              dsimp only
              by_cases hij : i = j
              · rw [ite_eq_left hij]
                exact isCleanRes_postcompCore (t := .leaf i false) trivial _ _
              · rw [ite_eq_right hij]
                refine ⟨h0f, h1f, fun k _ _ hlk hrk => ?_, hl, hr⟩
                cases hlk; cases hrk; exact hij rfl
            | node _ _ _ => exact ⟨h0f, h1f, fun _ _ _ _ hrk => by simp only [reduceCtorEq] at hrk,
                hl, hr⟩
          | node _ _ _ => exact ⟨h0f, h1f, fun _ _ _ hlk _ => by simp only [reduceCtorEq] at hlk,
              hl, hr⟩

/-- `toB2Core` always produces a clean result. -/
theorem isCleanRes_toB2Core (F : Formula (fullSignature 2 Bool) n) :
    IsCleanRes (toB2Core F) := by
  induction F with
  | input _ => trivial
  | gate op args ih =>
    cases op with
    | con _ => trivial
    | fn op => exact isCleanRes_mkB2Node op (ih _) (ih _)

/-- Single 1-hole evaluation frame along a root-to-node path in a `B2Core` tree. -/
structure B2Frame (n : ℕ) where
  /-- `true` if the hole sits in the right input of `op`, `false` if in the left input. -/
  isRight : Bool
  /-- Binary operation at this frame. -/
  op : (Fin 2 → Bool) → Bool
  /-- Side subtree attached to the other input of `op`. -/
  sibling : B2Core n

/-- Cleanliness invariant for a single context frame: genuinely binary gate and clean sibling. -/
@[expose] def B2Frame.IsClean (fr : B2Frame n) : Prop :=
  depOnly0 fr.op = false ∧ depOnly1 fr.op = false ∧ IsCleanCore fr.sibling

/-- Total leaf size of the side subtrees in a frame stack. -/
@[expose] def framesLeafSize : List (B2Frame n) → ℕ
  | [] => 0
  | fr :: rest => fr.sibling.leafSize + framesLeafSize rest

/-- Plug a folded `B₂` value into an innermost-first list of 1-hole context frames. -/
@[expose] def plugFrames : List (B2Frame n) → Bool ⊕ B2Core n → Bool ⊕ B2Core n
  | [], x => x
  | fr :: rest, x =>
    let next := if fr.isRight then mkB2Node fr.op (.inr fr.sibling) x
      else mkB2Node fr.op x (.inr fr.sibling)
    plugFrames rest next

/-- Plugging into `frames` produces leaf size at most `framesLeafSize frames + resLeafSize x`. -/
theorem resLeafSize_plugFrames_le (frames : List (B2Frame n)) (x : Bool ⊕ B2Core n) :
    resLeafSize (plugFrames frames x) ≤ framesLeafSize frames + resLeafSize x := by
  induction frames generalizing x with
  | nil => simp [plugFrames, framesLeafSize]
  | cons fr rest ih =>
    cases hr : fr.isRight
    · simp only [plugFrames, framesLeafSize, hr, Bool.false_eq_true, ↓reduceIte]
      have h1 := ih (mkB2Node fr.op x (.inr fr.sibling))
      have h2 : resLeafSize (mkB2Node fr.op x (.inr fr.sibling)) ≤
          resLeafSize x + fr.sibling.leafSize :=
        resLeafSize_mkB2Node_le fr.op x (.inr fr.sibling)
      omega
    · simp only [plugFrames, framesLeafSize, hr, ↓reduceIte]
      have h1 := ih (mkB2Node fr.op (.inr fr.sibling) x)
      have h2 : resLeafSize (mkB2Node fr.op (.inr fr.sibling) x) ≤
          fr.sibling.leafSize + resLeafSize x :=
        resLeafSize_mkB2Node_le fr.op (.inr fr.sibling) x
      omega

/-- Plugging a Boolean constant into `frames` produces leaf size at most `framesLeafSize frames`. -/
theorem resLeafSize_plugFrames_inl_le (frames : List (B2Frame n)) (k : Bool) :
    resLeafSize (plugFrames frames (.inl k)) ≤ framesLeafSize frames := by
  simpa [resLeafSize] using resLeafSize_plugFrames_le frames (.inl k)

/-- `plugFrames` preserves cleanliness when all frames and the plugged expression are clean. -/
theorem isCleanRes_plugFrames (frames : List (B2Frame n)) (hfr : ∀ fr ∈ frames, fr.IsClean)
    {x : Bool ⊕ B2Core n} (hx : IsCleanRes x) : IsCleanRes (plugFrames frames x) := by
  induction frames generalizing x with
  | nil => exact hx
  | cons fr rest ih =>
    have hhead : fr.IsClean := hfr fr (List.mem_cons_self ..)
    have htail : ∀ f ∈ rest, f.IsClean := fun f hf => hfr f (List.mem_cons_of_mem _ hf)
    apply ih htail
    split_ifs
    · exact isCleanRes_mkB2Node fr.op hhead.2.2 hx
    · exact isCleanRes_mkB2Node fr.op hx hhead.2.2

/-- Congruence for `plugFrames` evaluation at a fixed input vector `v`. -/
theorem resEval_plugFrames_congr (frames : List (B2Frame n))
    {x y : Bool ⊕ B2Core n} {v : BitString n} (hxy : resEval x v = resEval y v) :
    resEval (plugFrames frames x) v = resEval (plugFrames frames y) v := by
  induction frames generalizing x y with
  | nil => exact hxy
  | cons fr rest ih =>
    apply ih
    split_ifs <;> simp only [resEval_mkB2Node, hxy]

/-- Shannon expansion identity for plugging `x` into `frames`. -/
theorem resEval_plugFrames_eq_ite (frames : List (B2Frame n))
    (x : Bool ⊕ B2Core n) (v : BitString n) :
    resEval (plugFrames frames x) v =
      if resEval x v then resEval (plugFrames frames (.inl true)) v
      else resEval (plugFrames frames (.inl false)) v := by
  cases hx : resEval x v
  · simpa using resEval_plugFrames_congr frames (y := .inl false) hx
  · simpa using resEval_plugFrames_congr frames (y := .inl true) hx

/-- Result of splitting a `B2Core` tree at a balanced centroid node. -/
structure CentroidSplit (n : ℕ) where
  /-- 1-hole context from the centroid node upward to the root. -/
  frames : List (B2Frame n)
  /-- Binary operation at the centroid node. -/
  op : (Fin 2 → Bool) → Bool
  /-- Left child of the centroid node. -/
  left : B2Core n
  /-- Right child of the centroid node. -/
  right : B2Core n

/-- Walk down heavy children (`> L / 2`) from `cur` to find a centroid node whose children each
have leaf size at most `L / 2` while their sum exceeds `L / 2`. -/
@[expose] def findCentroid (L : ℕ) (acc : List (B2Frame n)) : B2Core n → CentroidSplit n
  | .leaf i neg => ⟨acc, fun v => v 0, .leaf i neg, .leaf i neg⟩
  | .node op l r =>
    if 2 * l.leafSize > L then findCentroid L (⟨false, op, r⟩ :: acc) l
    else if 2 * r.leafSize > L then findCentroid L (⟨true, op, l⟩ :: acc) r
    else ⟨acc, op, l, r⟩

/-- Size balance and semantic preservation specification for `findCentroid`. -/
theorem findCentroid_spec {L : ℕ} (hL : 2 ≤ L) (acc : List (B2Frame n)) (cur : B2Core n)
    (hcur : L < 2 * cur.leafSize) :
    let sp := findCentroid L acc cur
    framesLeafSize sp.frames + sp.left.leafSize + sp.right.leafSize =
      framesLeafSize acc + cur.leafSize ∧
    2 * sp.left.leafSize ≤ L ∧ 2 * sp.right.leafSize ≤ L ∧
    L < 2 * (sp.left.leafSize + sp.right.leafSize) ∧
    ∀ v : BitString n,
      resEval (plugFrames sp.frames (.inr (.node sp.op sp.left sp.right))) v =
        resEval (plugFrames acc (.inr cur)) v := by
  induction cur generalizing acc with
  | leaf _ _ =>
    simp only [B2Core.leafSize] at hcur; omega
  | node op l r ihl ihr =>
    dsimp only [findCentroid]
    split_ifs with hl hr
    · obtain ⟨hs, h1, h2, h3, hev⟩ := ihl (⟨false, op, r⟩ :: acc) hl
      refine ⟨?_, h1, h2, h3, fun v => (hev v).trans ?_⟩
      · simp only [framesLeafSize, B2Core.leafSize] at hs ⊢; omega
      · exact resEval_plugFrames_congr acc
          (by simp only [Bool.false_eq_true, ↓reduceIte, resEval_mkB2Node]; rfl)
    · obtain ⟨hs, h1, h2, h3, hev⟩ := ihr (⟨true, op, l⟩ :: acc) hr
      refine ⟨?_, h1, h2, h3, fun v => (hev v).trans ?_⟩
      · simp only [framesLeafSize, B2Core.leafSize] at hs ⊢; omega
      · exact resEval_plugFrames_congr acc
          (by simp only [↓reduceIte, resEval_mkB2Node]; rfl)
    · dsimp only
      refine ⟨?_, by omega, by omega, ?_, fun _ => rfl⟩
      · simp only [B2Core.leafSize]; omega
      · simp only [B2Core.leafSize] at hcur; exact hcur

/-- Cleanliness preservation for `findCentroid`. -/
theorem findCentroid_isClean {L : ℕ} (hL : 2 ≤ L) (acc : List (B2Frame n)) (cur : B2Core n)
    (hcur : L < 2 * cur.leafSize) (hacc : ∀ fr ∈ acc, fr.IsClean) (hc : IsCleanCore cur) :
    let sp := findCentroid L acc cur
    (∀ fr ∈ sp.frames, fr.IsClean) ∧
    depOnly0 sp.op = false ∧ depOnly1 sp.op = false ∧
    IsCleanCore sp.left ∧ IsCleanCore sp.right := by
  induction cur generalizing acc with
  | leaf _ _ =>
    simp only [B2Core.leafSize] at hcur; omega
  | node op l r ihl ihr =>
    obtain ⟨h0, h1, _, hcl, hcr⟩ := hc
    dsimp only [findCentroid]
    split_ifs with hl hr
    · refine ihl (⟨false, op, r⟩ :: acc) hl ?_ hcl
      intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hmem
      · exact ⟨h0, h1, hcr⟩
      · exact hacc fr hmem
    · refine ihr (⟨true, op, l⟩ :: acc) hr ?_ hcr
      intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hmem
      · exact ⟨h0, h1, hcl⟩
      · exact hacc fr hmem
    · exact ⟨hacc, h0, h1, hcl, hcr⟩

/-- De Morgan 2-to-1 multiplexer `(sel ∧ t) ∨ (¬sel ∧ f)`. -/
@[expose] def dmMux (sel t f : Formula signature n) : Formula signature n :=
  (sel.and t).or (sel.not.and f)

/-- Unary De Morgan postcomposition sending `false ↦ g0`, `true ↦ g1` with zero leaf blowup. -/
@[expose] def dmPost (G : Formula signature n) (g0 g1 : Bool) : Formula signature n :=
  if g0 = g1 then Formula.const g0 else if g1 then G else G.not

/-- Semantic specification of `dmMux`. -/
theorem eval_dmMux (sel t f : Formula signature n) (x : BitString n) :
    (dmMux sel t f).eval interpretation x =
      if sel.eval interpretation x then t.eval interpretation x else f.eval interpretation x := by
  simp only [dmMux, eval_or, eval_and, eval_not]
  cases sel.eval interpretation x <;> simp

/-- Exact leaf size of `dmMux`. -/
theorem leafSize_dmMux (sel t f : Formula signature n) :
    (dmMux sel t f).leafSize = 2 * sel.leafSize + t.leafSize + f.leafSize := by
  simp only [dmMux, leafSize_or, leafSize_and, leafSize_not]
  omega

/-- Semantic specification of `dmPost`. -/
theorem eval_dmPost (G : Formula signature n) (g0 g1 : Bool) (x : BitString n) :
    (dmPost G g0 g1).eval interpretation x = if G.eval interpretation x then g1 else g0 := by
  unfold dmPost
  cases g0 <;> cases g1 <;> cases hG : G.eval interpretation x <;> simp [hG]

/-- `dmPost` never increases leaf size. -/
theorem leafSize_dmPost_le (G : Formula signature n) (g0 g1 : Bool) :
    (dmPost G g0 g1).leafSize ≤ G.leafSize := by
  unfold dmPost
  split_ifs <;> simp

/-- Convexity secant inequality for `x ↦ x ^ α` (`α ≥ 1`) on `[a, b] ⊆ [0, ∞)`. -/
theorem rpow_le_convex_endpoints {α a b x : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a)
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ α ≤ ((b - x) / (b - a)) * a ^ α + ((x - a) / (b - a)) * b ^ α := by
  have hden : 0 < b - a := sub_pos.mpr hab
  have hconv := convexOn_rpow hα
  have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hxb) hden.le
  have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) hden.le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hden.ne']; ring
  have hcomb : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
    simp only [smul_eq_mul]
    field_simp [hden.ne']
    ring
  have hb0 : 0 ≤ b := ha.trans hab.le
  have hle := hconv.2 ha hb0 h1 h2 hsum
  rw [hcomb] at hle
  simpa only [smul_eq_mul] using hle

end Cslib.Circuits.Boolean
