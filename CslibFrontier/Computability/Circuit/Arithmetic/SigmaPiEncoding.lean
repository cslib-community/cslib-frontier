/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Encodings and polynomial-time evaluation for unbounded-fan-in rational formulas and circuits

This module provides canonical binary encodings and certified multi-tape polynomial-time
evaluators and syntactic predicates for unbounded-fan-in arithmetic formulas (`SPFormula ℚ n`)
and circuits (`SPCircuit ℚ n`):

1. **Operation encoding (`SigmaPiOp.equivSum`, `SigmaPiOp.encoding`):** encodes
   `SigmaPiOp K` via `List K ⊕ (ℕ ⊕ K)`, mapping `.add _ c` to `List.ofFn c`, `.mul m` to
   binary `m`, and `.const a` to `a`.
2. **Formula encoding (`SPFormula.toRPN`, `encRatSPFormula`):** serializes an `SPFormula ℚ n`
   by its unary input count `n` and its injective postorder (Reverse Polish Notation) token list
   `SPFormula.toRPN F : List (ℕ ⊕ SigmaPiOp ℚ)` of exact length `F.nodeCount`. Computing
   `F.nodeCount` and `F.productDepth` in unary, and exact rational evaluation at any natural-number
   input vector `xs : List ℕ`, all run in deterministic polynomial time
   (`computableInPolyTime_spFormula_nodeCount`, `computableInPolyTime_spFormula_productDepth`,
   `computableInPolyTime_evalSPFormula`) with no depth restriction, because every formula constant
   and input leaf enters the tree once.
3. **Circuit encoding (`encRatSPCircuit`):** reuses
   `Circuit.encCircuit (SigmaPiOp.encoding encRat) 1`. Computing `C.productDepth` in unary and
   deciding `C.IsSimple` run in polynomial time (`computableInPolyTime_spCircuit_productDepth`,
   `computableInPolyTime_spCircuit_isSimple`). For every fixed product-depth bound `Δ`,
   `evalSPCircuitBounded Δ` tracks per-wire product-depth along the gate list and zeroes any gate
   with product-depth `> Δ` (including unreachable dead gates), guaranteeing polynomial bit-length
   unconditionally across all inputs (`computableInPolyTime_evalSPCircuitBounded`) while agreeing
   exactly with `C.eval (sigmaPiInterpretation ℚ) (fun i => (xs.getD i.val 0 : ℚ)) 0` whenever
   `C.productDepth ≤ Δ` (`evalSPCircuitBounded_eq_eval`).

## Main definitions

* `Cslib.Circuits.Arithmetic.SigmaPiOp.equivSum`,
  `Cslib.Circuits.Arithmetic.SigmaPiOp.encoding`: binary encoding of `SigmaPiOp`.
* `Cslib.Circuits.Arithmetic.SPFormula.toRPN`: injective postorder token list of an `SPFormula`.
* `Cslib.Circuits.Arithmetic.encRatSPToken`,
  `Cslib.Circuits.Arithmetic.encRatSPFormula`,
  `Cslib.Circuits.Arithmetic.encRatSPFormulaInput`: encodings of rational `SPFormula`s and
  formula-input pairs.
* `Cslib.Circuits.Arithmetic.encRatSPCircuit`,
  `Cslib.Circuits.Arithmetic.encRatSPCircuitInput`: encodings of rational `SPCircuit`s and
  circuit-input pairs.
* `Cslib.Circuits.Arithmetic.evalSPCircuitBounded`: depth-guarded rational circuit evaluator.

## Main results

* `Cslib.Circuits.Arithmetic.SPFormula.length_toRPN`,
  `Cslib.Circuits.Arithmetic.SPFormula.toRPN_injective`: exact length and injectivity of `toRPN`.
* `Cslib.Circuits.Arithmetic.le_length_encRatSPFormula`,
  `Cslib.Circuits.Arithmetic.nodeCount_le_length_encRatSPFormula`: encoding length lower bounds.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_spFormula_nodeCount`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_spFormula_productDepth`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_evalSPFormula`: polynomial-time formula
  metadata and exact rational evaluation.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_spCircuit_productDepth`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_spCircuit_isSimple`: polynomial-time circuit
  product-depth and simplicity tests.
* `Cslib.Circuits.Arithmetic.evalSPCircuitBounded_eq_eval`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_evalSPCircuitBounded`: exactness on circuits of
  product-depth `≤ Δ` and unconditional polynomial-time certification.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM ComputableInPolyTime

private theorem sum3ElimWithInput {γ α β δ ε : Type}
    {eg : γ ↪ List Bool} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ed : δ ↪ List Bool} {ee : ε ↪ List Bool}
    {value : γ → α ⊕ (β ⊕ δ)} {fA : γ × α → ε} {fB : γ × β → ε} {fD : γ × δ → ε}
    (hv : ComputableInPolyTime value eg (encSum ea (encSum eb ed)))
    (hA : ComputableInPolyTime fA (encProd eg ea) ee)
    (hB : ComputableInPolyTime fB (encProd eg eb) ee)
    (hD : ComputableInPolyTime fD (encProd eg ed) ee) :
    ComputableInPolyTime
      (fun x => (value x).elim (fun a => fA (x, a))
        (Sum.elim (fun b => fB (x, b)) (fun d => fD (x, d)))) eg ee := by
  have hB' : ComputableInPolyTime (fun p : (γ × (β ⊕ δ)) × β => fB (p.1.1, p.2))
      (encProd (encProd eg (encSum eb ed)) eb) ee :=
    (hB.comp ((fst (encProd eg (encSum eb ed)) eb).fst'.prod (snd _ _))).of_enc_eq fun _ => rfl
  have hD' : ComputableInPolyTime (fun p : (γ × (β ⊕ δ)) × δ => fD (p.1.1, p.2))
      (encProd (encProd eg (encSum eb ed)) ed) ee :=
    (hD.comp ((fst (encProd eg (encSum eb ed)) ed).fst'.prod (snd _ _))).of_enc_eq fun _ => rfl
  have hBC : ComputableInPolyTime
      (fun q : γ × (β ⊕ δ) => Sum.elim (fun b => fB (q.1, b)) (fun d => fD (q.1, d)) q.2)
      (encProd eg (encSum eb ed)) ee :=
    sumElimWithInput (left := fun q b => fB (q.1, b)) (right := fun q d => fD (q.1, d))
      (snd eg (encSum eb ed)) hB' hD'
  exact sumElimWithInput (left := fun x a => fA (x, a))
    (right := fun x s => Sum.elim (fun b => fB (x, b)) (fun d => fD (x, d)) s) hv hA hBC

/-! ### Encoding `SigmaPiOp` -/

namespace SigmaPiOp

variable {K : Type*}

/-- Equivalence between `SigmaPiOp K` and `List K ⊕ (ℕ ⊕ K)`: a sum gate carries its coefficient
list, a product gate its arity, and a constant gate its scalar value. -/
@[expose] def equivSum : SigmaPiOp K ≃ List K ⊕ (ℕ ⊕ K) where
  toFun
    | .add _ c => .inl (List.ofFn c)
    | .mul m => .inr (.inl m)
    | .const a => .inr (.inr a)
  invFun
    | .inl cs => .add cs.length fun i => cs[i.val]
    | .inr (.inl m) => .mul m
    | .inr (.inr a) => .const a
  left_inv op := by
    cases op with
    | add m c =>
      dsimp only
      have h : ∀ (l : List K) (hm : l.length = m),
          (∀ i : Fin m, l[i.val]'(hm ▸ i.isLt) = c i) →
          SigmaPiOp.add l.length (fun i => l[i.val]) = SigmaPiOp.add m c := by
        intro l hm hget
        subst hm
        congr 1
        funext i
        exact hget i
      exact h (List.ofFn c) List.length_ofFn fun i => by simp
    | mul m => rfl
    | const a => rfl
  right_inv x := by
    rcases x with cs | m | a
    · simp [List.ofFn_getElem]
    · rfl
    · rfl

/-- Binary encoding of `SigmaPiOp K` from a scalar encoding `eK`: a sum tag followed by the
framed coefficient list (`encList eK`), or a second sum tag followed by binary arity (`encNat`)
or the encoded constant (`eK`). -/
@[expose] def encoding (eK : K ↪ List Bool) : SigmaPiOp K ↪ List Bool :=
  equivSum.toEmbedding.trans (encSum (encList eK) (encSum encNat eK))

end SigmaPiOp

/-! ### Encoding rational `SPFormula` and `SPCircuit` -/

/-- Binary encoding of single-output unbounded-fan-in rational arithmetic circuits
(`SPCircuit ℚ n`): unary input count `n` paired with
`Circuit.encCode (SigmaPiOp.encoding encRat)`. -/
abbrev encRatSPCircuit : (Σ n, SPCircuit ℚ n) ↪ List Bool :=
  Circuit.encCircuit (SigmaPiOp.encoding encRat) 1

/-- Binary encoding of `(C, xs)` pairs for rational `SPCircuit`s and binary natural input
vectors `xs : List ℕ`. -/
abbrev encRatSPCircuitInput : (Σ n, SPCircuit ℚ n) × List ℕ ↪ List Bool :=
  encProd encRatSPCircuit (encList encNat)

/-- Encoded token of a rational `SPFormula`: a sum tag selecting either a binary variable index
(`encNat`) or an encoded `SigmaPiOp ℚ`. -/
abbrev encRatSPToken : (ℕ ⊕ SigmaPiOp ℚ) ↪ List Bool :=
  encSum encNat (SigmaPiOp.encoding encRat)

namespace SPFormula

/-- Postorder (Reverse Polish Notation) token list of an `SPFormula`: an input leaf `i` emits
`Sum.inl i.val`, and a gate `op` emits its children's postorder token lists in index order
followed by `Sum.inr op`. -/
@[expose] def toRPN {K : Type*} {n : ℕ} : SPFormula K n → List (ℕ ⊕ SigmaPiOp K)
  | .input i => [.inl i.val]
  | .gate op args => ((List.finRange op.arity).flatMap fun j => toRPN (args j)) ++ [.inr op]

/-- The postorder token list of `F` has length exactly `F.nodeCount`. -/
@[simp] theorem length_toRPN {K : Type*} {n : ℕ} (F : SPFormula K n) :
    (toRPN F).length = F.nodeCount := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [toRPN, List.length_append, List.length_singleton, List.length_flatMap,
      Formula.nodeCount_gate]
    congr 1
    rw [List.map_congr_left fun j _ => ih j, ← List.ofFn_eq_map, List.sum_ofFn]

private def parseRPNStep {K : Type*} (n : ℕ) (st : Option (List (SPFormula K n)))
    (tok : ℕ ⊕ SigmaPiOp K) : Option (List (SPFormula K n)) := do
  let s ← st
  match tok with
  | .inl i =>
    if h : i < n then some (.input ⟨i, h⟩ :: s) else none
  | .inr op =>
    if h : op.arity ≤ s.length then
      let children := (s.take op.arity).reverse
      have hlen : children.length = op.arity := by
        simp [children, List.length_take, Nat.min_eq_left h]
      some (.gate op (fun j => children[j.val]'(hlen ▸ j.isLt)) :: s.drop op.arity)
    else none

private theorem foldl_parseRPNStep_none {K : Type*} (n : ℕ) (l : List (ℕ ⊕ SigmaPiOp K)) :
    l.foldl (parseRPNStep n) none = none := by
  induction l with
  | nil => rfl
  | cons a t ih => exact ih

private theorem foldl_flatMap_finRange {α β : Type*} {m : ℕ} (step : β → α → β)
    (l : Fin m → List α) (f : Fin m → β → β)
    (hl : ∀ j s, (l j).foldl step s = f j s) :
    ∀ (k : ℕ) (hk : k ≤ m) (s : β),
      (((List.finRange m).take k).flatMap l).foldl step s =
        (List.finRange k).foldl (fun acc j => f ⟨j.val, j.isLt.trans_le hk⟩ acc) s
  | 0, _, _ => by simp
  | k + 1, hk, s => by
    have hkm : k ≤ m := Nat.le_of_succ_le hk
    have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
      refine List.ext_getElem (by simp [Nat.min_eq_left hk, Nat.min_eq_left hkm]) fun i hi _ => ?_
      simp only [List.length_take, List.length_finRange, Nat.min_eq_left hk] at hi
      by_cases hik : i < k
      · rw [List.getElem_take,
          List.getElem_append_left (by simp [Nat.min_eq_left hkm, hik]), List.getElem_take]
      · have hieq : i = k := by omega
        subst hieq
        rw [List.getElem_take, List.getElem_finRange,
          List.getElem_append_right (by simp [Nat.min_eq_left hkm])]
        simp [Nat.min_eq_left hkm]
    rw [htake, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
      foldl_flatMap_finRange step l f hl k hkm s, hl,
      List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    rfl

private theorem foldl_finRange_cons {α : Type*} {m : ℕ} (g : Fin m → α) :
    ∀ (k : ℕ) (hk : k ≤ m) (s : List α),
      (List.finRange k).foldl (fun acc j => g ⟨j.val, j.isLt.trans_le hk⟩ :: acc) s =
        (List.ofFn fun j : Fin k => g ⟨j.val, j.isLt.trans_le hk⟩).reverse ++ s
  | 0, _, _ => by simp
  | k + 1, hk, s => by
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    have ih := foldl_finRange_cons g k (Nat.le_of_succ_le hk) s
    simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    rw [ih, List.ofFn_succ' (f := fun j : Fin (k + 1) => g ⟨j.val, j.isLt.trans_le hk⟩),
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons_append]
    rfl

private theorem foldl_parseRPNStep {K : Type*} {n : ℕ} (F : SPFormula K n)
    (s : List (SPFormula K n)) :
    (toRPN F).foldl (parseRPNStep n) (some s) = some (F :: s) := by
  induction F generalizing s with
  | input i =>
    simp [toRPN, parseRPNStep, i.isLt]
  | gate op args ih =>
    rw [toRPN, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hch := foldl_flatMap_finRange (parseRPNStep n) (fun j => toRPN (args j))
      (fun j st => st.map fun u => args j :: u)
      (fun j st => by
        cases st with
        | none => exact foldl_parseRPNStep_none n _
        | some u => exact ih j u)
      op.arity le_rfl (some s)
    rw [List.take_of_length_le (by simp)] at hch
    rw [hch]
    have hfold : ∀ (k : ℕ) (hk : k ≤ op.arity) (u : List (SPFormula K n)),
        (List.finRange k).foldl
          (fun acc j => acc.map fun v => args ⟨j.val, j.isLt.trans_le hk⟩ :: v) (some u) =
          some ((List.ofFn fun j : Fin k => args ⟨j.val, j.isLt.trans_le hk⟩).reverse ++ u) := by
      intro k hk u
      rw [← foldl_finRange_cons args k hk u]
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
        simpa [Fin.val_castSucc] using congrArg (Option.map (args ⟨k, hk⟩ :: ·))
          (ihk (Nat.le_of_succ_le hk))
    rw [hfold op.arity le_rfl s]
    have hle : op.arity ≤ ((List.ofFn args).reverse ++ s).length := by simp
    simp only [parseRPNStep, bind, Option.bind_some, hle, ↓reduceDIte,
      List.take_left' (by simp : (List.ofFn args).reverse.length = op.arity),
      List.reverse_reverse,
      List.drop_left' (by simp : (List.ofFn args).reverse.length = op.arity)]
    congr 2
    congr 1
    funext j
    simp

/-- Postorder serialization `SPFormula.toRPN` is injective. -/
theorem toRPN_injective {K : Type*} {n : ℕ} :
    Function.Injective (toRPN : SPFormula K n → List (ℕ ⊕ SigmaPiOp K)) := by
  intro F₁ F₂ h
  have h1 := foldl_parseRPNStep F₁ []
  have h2 := foldl_parseRPNStep F₂ []
  rw [h] at h1
  exact (List.cons.inj (Option.some.inj (h1.symm.trans h2))).1

end SPFormula

/-- Binary encoding of rational unbounded-fan-in arithmetic formulas (`SPFormula ℚ n`):
the input count `n` in unary (`encUnary`), paired with the framed postorder token list
`SPFormula.toRPN F` under `encRatSPToken`. -/
@[expose] def encRatSPFormula : (Σ n, SPFormula ℚ n) ↪ List Bool :=
  encSigma encUnary fun n =>
    (⟨SPFormula.toRPN, SPFormula.toRPN_injective⟩ : SPFormula ℚ n ↪ _).trans
      (encList encRatSPToken)

/-- Binary encoding of `(F, xs)` pairs for rational `SPFormula`s and binary natural input
vectors `xs : List ℕ`. -/
abbrev encRatSPFormulaInput : (Σ n, SPFormula ℚ n) × List ℕ ↪ List Bool :=
  encProd encRatSPFormula (encList encNat)

/-- Unfolding formula for `encRatSPFormula`. -/
theorem encRatSPFormula_apply (F : Σ n, SPFormula ℚ n) :
    encRatSPFormula F = encProd encUnary (encList encRatSPToken) (F.1, SPFormula.toRPN F.2) :=
  rfl

/-- The encoding of a rational `SPFormula` is at least as long as its number of inputs. -/
theorem le_length_encRatSPFormula (F : Σ n, SPFormula ℚ n) :
    F.1 ≤ (encRatSPFormula F).length := by
  rw [encRatSPFormula_apply, length_encProd]
  enc_len

/-- The encoding of a rational `SPFormula` is at least as long as its node count. -/
theorem nodeCount_le_length_encRatSPFormula (F : Σ n, SPFormula ℚ n) :
    F.2.nodeCount ≤ (encRatSPFormula F).length := by
  have h1 : (SPFormula.toRPN F.2).length ≤ (encList encRatSPToken (SPFormula.toRPN F.2)).length :=
    SizedListEncoding.length_le (encA := encRatSPToken) (encL := encList encRatSPToken) _
  rw [SPFormula.length_toRPN] at h1
  rw [encRatSPFormula_apply, length_encProd]
  dsimp only
  omega

/-! ### Exact rational list product in polynomial time -/

private theorem rat_prod_eq_divInt (xs : List ℚ) :
    xs.prod = Rat.divInt (xs.map Rat.num).prod ((xs.map Rat.den).prod : ℤ) := by
  rw [Rat.divInt_eq_div, Int.cast_natCast]
  induction xs with
  | nil => simp
  | cons q rest ih =>
    simp only [List.prod_cons, List.map_cons, Int.cast_mul, Nat.cast_mul]
    rw [ih]
    conv_lhs => rw [← Rat.num_div_den q]
    rw [div_mul_div_comm]

private theorem computableInPolyTime_rat_prod :
    ComputableInPolyTime (List.prod : List ℚ → ℚ) (encList encRat) encRat := by
  have h : ComputableInPolyTime
      (fun xs : List ℚ => Rat.divInt (xs.map Rat.num).prod ((xs.map Rat.den).prod : ℤ))
      (encList encRat) encRat := by
    polytime
  exact h.of_enc_eq fun xs => congrArg encRat (rat_prod_eq_divInt xs)

/-! ### Polynomial-time metadata and evaluation for `SPFormula` -/

private theorem computableInPolyTime_spFormula_arity_rpn :
    ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => (F.1, SPFormula.toRPN F.2))
      encRatSPFormula (encProd encUnary (encList encRatSPToken)) := by
  unfold encRatSPFormula
  exact sigmaView encUnary (encList encRatSPToken) (fun _ F => SPFormula.toRPN F) fun _ _ => rfl

/-- Computing `F.2.nodeCount` in unary from `encRatSPFormula F` runs in polynomial time. -/
theorem computableInPolyTime_spFormula_nodeCount :
    ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => F.2.nodeCount)
      encRatSPFormula encUnary := by
  have h := (length_list encRatSPToken).comp computableInPolyTime_spFormula_arity_rpn.snd'
  exact h.of_enc_eq fun F => congrArg encUnary (SPFormula.length_toRPN F.2).symm

private def productDepthRPNStep (st : List ℕ) (tok : ℕ ⊕ SigmaPiOp ℚ) : List ℕ :=
  match tok with
  | .inl _ => 0 :: st
  | .inr (.const _) => 0 :: st
  | .inr (.add m _) => (st.take m).foldl max 0 :: st.drop m
  | .inr (.mul m) =>
    let k := min st.length m
    ((st.take k).foldl max 0 + 1) :: st.drop k

private theorem foldl_productDepthRPNStep {n : ℕ} (F : SPFormula ℚ n) (s : List ℕ) :
    (SPFormula.toRPN F).foldl productDepthRPNStep s = SPFormula.productDepth F :: s := by
  induction F generalizing s with
  | input i => rfl
  | gate op args ih =>
    rw [SPFormula.toRPN, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hch := SPFormula.foldl_flatMap_finRange productDepthRPNStep
      (fun j => SPFormula.toRPN (args j)) (fun j u => SPFormula.productDepth (args j) :: u)
      ih op.arity le_rfl s
    rw [List.take_of_length_le (by simp)] at hch
    rw [hch, SPFormula.foldl_finRange_cons (fun j => SPFormula.productDepth (args j))
      op.arity le_rfl s]
    have hlen : (List.ofFn fun j => SPFormula.productDepth (args j)).reverse.length = op.arity := by
      simp
    have hsup :
        (List.ofFn fun j : Fin op.arity => SPFormula.productDepth (args j)).reverse.foldl max 0 =
        (Finset.univ.sup fun j : Fin op.arity => SPFormula.productDepth (args j) : ℕ) := by
      refine le_antisymm
        (List.foldl_max_le (Nat.zero_le _) fun v hv => by
          rw [List.mem_reverse] at hv
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
          exact Finset.le_sup (f := fun j : Fin op.arity => SPFormula.productDepth (args j))
            (Finset.mem_univ j))
        (Finset.sup_le fun j _ => List.mem_le_foldl_max
          (List.mem_reverse.2 (List.mem_ofFn.2 ⟨j, rfl⟩)))
    cases op with
    | const a => simp [productDepthRPNStep, SPFormula.productDepth]
    | add m c =>
      simp only [productDepthRPNStep, List.take_left' hlen, List.drop_left' hlen, hsup]
      rfl
    | mul m =>
      have hmin :
          min ((List.ofFn fun j : Fin m => SPFormula.productDepth (args j)).reverse ++ s).length m =
            m := Nat.min_eq_right (by simp)
      simp only [productDepthRPNStep, hmin, List.take_left' hlen, List.drop_left' hlen, hsup]
      rfl

private theorem computableInPolyTime_productDepthRPNStep :
    ComputableInPolyTime (fun p : List ℕ × (ℕ ⊕ SigmaPiOp ℚ) => productDepthRPNStep p.1 p.2)
      (encProd (encList encUnary) encRatSPToken) (encList encUnary) := by
  let encSt := encList encUnary
  let encOp := SigmaPiOp.encoding encRat
  let encOpRaw := encSum (encList encRat) (encSum encNat encRat)
  let encInOp := encProd encSt encOp
  have hraw : ComputableInPolyTime (fun p : List ℕ × SigmaPiOp ℚ => SigmaPiOp.equivSum p.2)
      encInOp encOpRaw := (snd encSt encOp).of_enc_eq fun _ => rfl
  have hadd : ComputableInPolyTime
      (fun q : (List ℕ × SigmaPiOp ℚ) × List ℚ =>
        (q.1.1.take q.2.length).foldl max 0 :: q.1.1.drop q.2.length)
      (encProd encInOp (encList encRat)) encSt := by
    have hst := (fst encInOp (encList encRat)).fst'
    have hm := (length_list encRat).comp (snd encInOp (encList encRat))
    exact cons' ((unary_foldl_max 0).comp (listTakeWithInput hst hm)) (listDropWithInput hst hm)
  have hmul : ComputableInPolyTime
      (fun q : (List ℕ × SigmaPiOp ℚ) × ℕ =>
        let k := min q.1.1.length q.2
        ((q.1.1.take k).foldl max 0 + 1) :: q.1.1.drop k)
      (encProd encInOp encNat) encSt := by
    have hst := (fst encInOp encNat).fst'
    have hk := binary_min_unary' ((length_list encUnary).comp hst) (snd encInOp encNat)
    exact cons' (unary_add' ((unary_foldl_max 0).comp (listTakeWithInput hst hk)) (const 1))
      (listDropWithInput hst hk)
  have hconst : ComputableInPolyTime
      (fun q : (List ℕ × SigmaPiOp ℚ) × ℚ => 0 :: q.1.1) (encProd encInOp encRat) encSt :=
    cons' (const 0) (fst encInOp encRat).fst'
  have hop : ComputableInPolyTime
      (fun p : List ℕ × SigmaPiOp ℚ => productDepthRPNStep p.1 (.inr p.2)) encInOp encSt := by
    refine (sum3ElimWithInput hraw hadd hmul hconst).of_enc_eq ?_
    rintro ⟨st, op⟩
    cases op <;> simp [SigmaPiOp.equivSum, productDepthRPNStep]
  have hinl : ComputableInPolyTime
      (fun q : (List ℕ × (ℕ ⊕ SigmaPiOp ℚ)) × ℕ => 0 :: q.1.1)
      (encProd (encProd encSt encRatSPToken) encNat) encSt :=
    cons' (const 0) (fst (encProd encSt encRatSPToken) encNat).fst'
  have hinr : ComputableInPolyTime
      (fun q : (List ℕ × (ℕ ⊕ SigmaPiOp ℚ)) × SigmaPiOp ℚ => productDepthRPNStep q.1.1 (.inr q.2))
      (encProd (encProd encSt encRatSPToken) encOp) encSt :=
    hop.comp ((fst (encProd encSt encRatSPToken) encOp).fst'.prod (snd _ _))
  refine (sumElimWithInput (left := fun p _ => 0 :: p.1)
    (right := fun p op => productDepthRPNStep p.1 (.inr op))
    (snd encSt encRatSPToken) hinl hinr).of_enc_eq ?_
  rintro ⟨st, i | op⟩ <;> rfl

/-- Computing `F.2.productDepth` in unary from `encRatSPFormula F` runs in polynomial time. -/
theorem computableInPolyTime_spFormula_productDepth :
    ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => SPFormula.productDepth F.2)
      encRatSPFormula encUnary := by
  have hrpn := computableInPolyTime_spFormula_arity_rpn.snd'
  have hfold := (foldl_spec hrpn (const ([] : List ℕ)) computableInPolyTime_productDepthRPNStep
    (invariant := fun _ consumed st =>
      st.length ≤ consumed.length ∧ ∀ d ∈ st, d ≤ consumed.length)
    (fun _ => ⟨le_rfl, by simp⟩)
    (fun _ consumed st tok _ hinv => by
      cases tok with
      | inl _ =>
        refine ⟨by simp [productDepthRPNStep]; omega, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Nat.zero_le _
        · exact (hinv.2 d hd).trans (by simp)
      | inr op =>
        cases op with
        | const _ =>
          refine ⟨by simp [productDepthRPNStep]; omega, fun d hd => ?_⟩
          rcases List.mem_cons.1 hd with rfl | hd
          · exact Nat.zero_le _
          · exact (hinv.2 d hd).trans (by simp)
        | add m _ =>
          refine ⟨by simp [productDepthRPNStep]; omega, fun d hd => ?_⟩
          rcases List.mem_cons.1 hd with rfl | hd
          · exact (List.foldl_max_le (Nat.zero_le _) fun v hv =>
              hinv.2 v (List.mem_of_mem_take hv)).trans (by simp)
          · exact (hinv.2 d (List.mem_of_mem_drop hd)).trans (by simp)
        | mul m =>
          refine ⟨by simp [productDepthRPNStep]; omega, fun d hd => ?_⟩
          rcases List.mem_cons.1 hd with rfl | hd
          · have hmax : (st.take (min st.length m)).foldl max 0 ≤ consumed.length :=
              List.foldl_max_le (Nat.zero_le _) fun v hv => hinv.2 v (List.mem_of_mem_take hv)
            simp only [List.length_append, List.length_singleton]
            omega
          · exact (hinv.2 d (List.mem_of_mem_drop hd)).trans (by simp))
    (size := fun F => (encRatSPFormula F).length * (2 * (encRatSPFormula F).length + 1))
    (by growth_poly)
    (fun F consumed st hpre hinv => by
      have hlen : consumed.length ≤ (encRatSPFormula F).length :=
        hpre.length_le.trans (by
          rw [SPFormula.length_toRPN]
          exact nodeCount_le_length_encRatSPFormula F)
      exact length_encList_unary_le (hinv.1.trans hlen) fun d hd => (hinv.2 d hd).trans hlen)).1
  exact (listHeadDWithInput hfold (const 0)).of_enc_eq fun F => by
    simp [foldl_productDepthRPNStep]

/-! ### Exact polynomial-time evaluation of `SPFormula ℚ` at natural points -/

private def evalRPNStep (xs : List ℕ) (st : List ℚ) (tok : ℕ ⊕ SigmaPiOp ℚ) : List ℚ :=
  match tok with
  | .inl i => (xs.getD i 0 : ℚ) :: st
  | .inr (.const a) => a :: st
  | .inr (.add _ c) =>
    let cs := List.ofFn c
    ((cs.zip (st.take cs.length).reverse).map fun p => p.1 * p.2).sum :: st.drop cs.length
  | .inr (.mul m) =>
    let k := min st.length m
    (st.take k).prod :: st.drop k

private theorem zip_ofFn_sum {m : ℕ} (c v : Fin m → ℚ) :
    (((List.ofFn c).zip (List.ofFn v)).map fun p => p.1 * p.2).sum = ∑ j : Fin m, c j * v j := by
  have hzip : ((List.ofFn c).zip (List.ofFn v)).map (fun p => p.1 * p.2) =
      List.ofFn fun j : Fin m => c j * v j := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hi
    simp
  rw [hzip, List.sum_ofFn]

private theorem foldl_evalRPNStep {n : ℕ} (F : SPFormula ℚ n) (xs : List ℕ) (s : List ℚ) :
    (SPFormula.toRPN F).foldl (evalRPNStep xs) s =
      F.eval (sigmaPiInterpretation ℚ) (fun i => (xs.getD i.val 0 : ℚ)) :: s := by
  induction F generalizing s with
  | input i => rfl
  | gate op args ih =>
    rw [SPFormula.toRPN, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let v : Fin op.arity → ℚ := fun j =>
      (args j).eval (sigmaPiInterpretation ℚ) (fun i => (xs.getD i.val 0 : ℚ))
    have hch := SPFormula.foldl_flatMap_finRange (evalRPNStep xs)
      (fun j => SPFormula.toRPN (args j)) (fun j u => v j :: u) ih op.arity le_rfl s
    rw [List.take_of_length_le (by simp)] at hch
    rw [hch, SPFormula.foldl_finRange_cons v op.arity le_rfl s]
    have hlen : (List.ofFn v).reverse.length = op.arity := by simp
    cases op with
    | const a => simp [evalRPNStep, sigmaPiInterpretation, sigmaPiInterpretationWith]
    | add m c =>
      have hclen : (List.ofFn c).length = m := List.length_ofFn
      simp only [evalRPNStep, hclen, List.take_left' hlen, List.drop_left' hlen,
        List.reverse_reverse, zip_ofFn_sum]
      rfl
    | mul m =>
      have hmin : min ((List.ofFn v).reverse ++ s).length m = m := Nat.min_eq_right (by simp)
      simp only [evalRPNStep, hmin, List.take_left' hlen, List.drop_left' hlen, List.prod_reverse,
        List.prod_ofFn]
      rfl

/-! #### Bit-length bounds for `SPFormula` RPN evaluation -/

private theorem rat_den_finset_sum_dvd_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ s, f i).den ∣ ∏ i ∈ s, (f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul_left _ ih)

private theorem rat_den_finset_prod_dvd_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∏ i ∈ s, f i).den ∣ ∏ i ∈ s, (f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul_left _ ih)

private theorem rat_abs_le_natAbs_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  conv_lhs => rw [← Rat.num_div_den q]
  rw [abs_div, abs_of_nonneg (a := (q.den : ℚ)) (Nat.cast_nonneg q.den)]
  have hnum : |(q.num : ℚ)| = (q.num.natAbs : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hnum]
  exact div_le_self (Nat.cast_nonneg _) hd

private theorem rat_natAbs_num_eq_abs_mul_den (q : ℚ) : (q.num.natAbs : ℚ) = |q| * (q.den : ℚ) := by
  conv_rhs => lhs; rw [← Rat.num_div_den q]
  rw [abs_div, abs_of_nonneg (a := (q.den : ℚ)) (Nat.cast_nonneg q.den),
    div_mul_cancel₀ _ (by exact_mod_cast q.den_pos.ne'), ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]

private theorem finset_sum_mul_le_prod {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (hb : ∀ i ∈ s, 1 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤ ∏ i ∈ s, (a i + 2) * b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hbx : 1 ≤ b x := hb x (Finset.mem_insert_self _ _)
    have hps : 1 ≤ ∏ i ∈ s, (a i + 2) * b i :=
      Finset.one_le_prod fun i hi =>
        Nat.mul_pos (by omega) (hb i (Finset.mem_insert_of_mem hi))
    have ih' := ih fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have h1 : a x * b x ≤ (a x + 1) * b x * ∏ i ∈ s, (a i + 2) * b i := by
      calc a x * b x ≤ (a x + 1) * b x := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ (a x + 1) * b x * ∏ i ∈ s, (a i + 2) * b i := Nat.le_mul_of_pos_right _ hps
    have h2 : (a x + 2) * b x * ∏ i ∈ s, (a i + 2) * b i =
        (a x + 1) * b x * ∏ i ∈ s, (a i + 2) * b i + b x * ∏ i ∈ s, (a i + 2) * b i := by ring
    have h3 : ∏ i ∈ s, (a i + 2) * b i ≤ b x * ∏ i ∈ s, (a i + 2) * b i :=
      Nat.le_mul_of_pos_left _ hbx
    omega

private def formulaDenProd {n : ℕ} : SPFormula ℚ n → ℕ
  | .input _ => 1
  | .gate (.const a) _ => a.den
  | .gate (.add _ c) args => (∏ j, (c j).den) * ∏ j, formulaDenProd (args j)
  | .gate (.mul _) args => ∏ j, formulaDenProd (args j)

private def formulaValBound {n : ℕ} (X : ℕ) : SPFormula ℚ n → ℕ
  | .input _ => X + 2
  | .gate (.const a) _ => a.num.natAbs + 2
  | .gate (.add _ c) args => ∏ j, ((c j).num.natAbs + 2) * formulaValBound X (args j)
  | .gate (.mul _) args => ∏ j, formulaValBound X (args j)

private theorem formulaDenProd_pos {n : ℕ} (F : SPFormula ℚ n) : 0 < formulaDenProd F := by
  induction F with
  | input _ => exact Nat.one_pos
  | gate op args ih =>
    cases op with
    | const a => exact a.den_pos
    | add _ c =>
      exact Nat.mul_pos (Finset.prod_pos fun j _ => (c j).den_pos)
        (Finset.prod_pos fun j _ => ih j)
    | mul _ => exact Finset.prod_pos fun j _ => ih j

private theorem one_le_formulaValBound {n : ℕ} (X : ℕ) (F : SPFormula ℚ n) :
    1 ≤ formulaValBound X F := by
  induction F with
  | input _ => simp [formulaValBound]
  | gate op args ih =>
    cases op with
    | const _ => simp [formulaValBound]
    | add _ _ => exact Finset.one_le_prod fun j _ => Nat.mul_pos (by omega) (ih j)
    | mul _ => exact Finset.one_le_prod fun j _ => ih j

private theorem eval_spFormula_den_abs {n : ℕ} (F : SPFormula ℚ n) (xs : List ℕ) {X : ℕ}
    (hX : ∀ x ∈ xs, x ≤ X) :
    let v := F.eval (sigmaPiInterpretation ℚ) (fun i => (xs.getD i.val 0 : ℚ))
    v.den ∣ formulaDenProd F ∧ |v| ≤ (formulaValBound X F : ℚ) := by
  induction F with
  | input i =>
    refine ⟨by simp [formulaDenProd], ?_⟩
    have hle : xs.getD i.val 0 ≤ X := by
      rcases lt_or_ge i.val xs.length with hi | hi
      · rw [List.getD_eq_getElem _ _ hi]; exact hX _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ hi]; exact Nat.zero_le _
    change |(xs.getD i.val 0 : ℚ)| ≤ ((X + 2 : ℕ) : ℚ)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle.trans (Nat.le_add_right _ _)
  | gate op args ih =>
    cases op with
    | const a =>
      refine ⟨dvd_refl _, (rat_abs_le_natAbs_num a).trans ?_⟩
      exact_mod_cast Nat.le_add_right a.num.natAbs 2
    | mul m =>
      refine ⟨(rat_den_finset_prod_dvd_prod Finset.univ _).trans
        (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => (ih j).1), ?_⟩
      change |∏ j : Fin m, (args j).eval (sigmaPiInterpretation ℚ)
          (fun i => (xs.getD i.val 0 : ℚ))| ≤ ((∏ j, formulaValBound X (args j) : ℕ) : ℚ)
      rw [Finset.abs_prod, Nat.cast_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => (ih j).2
    | add m c =>
      refine ⟨?_, ?_⟩
      · change (∑ j : Fin m, c j * (args j).eval (sigmaPiInterpretation ℚ)
            (fun i => (xs.getD i.val 0 : ℚ))).den ∣
          (∏ j : Fin m, (c j).den) * ∏ j : Fin m, formulaDenProd (args j)
        refine (rat_den_finset_sum_dvd_prod Finset.univ _).trans ?_
        calc ∏ j, (c j * (args j).eval (sigmaPiInterpretation ℚ) _).den
            ∣ ∏ j, (c j).den * ((args j).eval (sigmaPiInterpretation ℚ) _).den :=
              Finset.prod_dvd_prod_of_dvd _ _ fun j _ => Rat.mul_den_dvd _ _
          _ = (∏ j, (c j).den) * ∏ j, ((args j).eval (sigmaPiInterpretation ℚ) _).den :=
              Finset.prod_mul_distrib
          _ ∣ (∏ j, (c j).den) * ∏ j, formulaDenProd (args j) :=
              Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => (ih j).1)
      · change |∑ j : Fin m, c j * (args j).eval (sigmaPiInterpretation ℚ)
            (fun i => (xs.getD i.val 0 : ℚ))| ≤
          ((∏ j, ((c j).num.natAbs + 2) * formulaValBound X (args j) : ℕ) : ℚ)
        calc |∑ j, c j * (args j).eval (sigmaPiInterpretation ℚ) _|
            ≤ ∑ j, |c j * (args j).eval (sigmaPiInterpretation ℚ) _| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |c j| * |(args j).eval (sigmaPiInterpretation ℚ) _| :=
              Finset.sum_congr rfl fun _ _ => abs_mul _ _
          _ ≤ ∑ j, ((c j).num.natAbs : ℚ) * (formulaValBound X (args j) : ℚ) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul (rat_abs_le_natAbs_num _) (ih j).2 (abs_nonneg _) (Nat.cast_nonneg _)
          _ = ((∑ j, (c j).num.natAbs * formulaValBound X (args j) : ℕ) : ℚ) := by
              push_cast; rfl
          _ ≤ _ := by
              exact_mod_cast finset_sum_mul_le_prod Finset.univ (fun j => (c j).num.natAbs)
                (fun j => formulaValBound X (args j)) fun j _ => one_le_formulaValBound X (args j)

private theorem take_flatMap_finRange_split {α : Type*} (m : ℕ) :
    ∀ (L : Fin m → List α) (t : ℕ), t < ((List.finRange m).flatMap L).length →
      ∃ (r : Fin m),
        let pref := ((List.finRange m).take r.val).flatMap L
        pref.length ≤ t ∧ t - pref.length ≤ (L r).length ∧
          ((List.finRange m).flatMap L).take t = pref ++ (L r).take (t - pref.length) := by
  induction m with
  | zero => intro _ _ ht; simp at ht
  | succ m ihm =>
    intro L t ht
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_map] at ht ⊢
    rw [List.length_append] at ht
    by_cases htm : t < ((List.finRange m).flatMap fun j => L j.castSucc).length
    · obtain ⟨r, h1, h2, h3⟩ := ihm (fun j => L j.castSucc) t htm
      have hrm : r.val ≤ ((List.finRange m).map Fin.castSucc).length := by simp
      refine ⟨r.castSucc, ?_, ?_, ?_⟩
      · simpa [List.take_append_of_le_length hrm, ← List.map_take, List.flatMap_map] using h1
      · simpa [List.take_append_of_le_length hrm, ← List.map_take, List.flatMap_map] using h2
      · rw [List.take_append_of_le_length htm.le]
        simpa [List.take_append_of_le_length hrm, ← List.map_take, List.flatMap_map] using h3
    · have hmm : m ≤ ((List.finRange m).map Fin.castSucc).length := by simp
      have htake_m : (List.map Fin.castSucc (List.finRange m) ++ [Fin.last m]).take m =
          List.map Fin.castSucc (List.finRange m) := by
        rw [List.take_append_of_le_length hmm, List.take_of_length_le (by simp)]
      refine ⟨Fin.last m, ?_, ?_, ?_⟩
      · simp only [Fin.val_last, htake_m, List.flatMap_map]; omega
      · simp only [Fin.val_last, htake_m, List.flatMap_map]; omega
      · simp only [Fin.val_last, htake_m, List.flatMap_map, List.take_append]
        congr 1
        exact List.take_of_length_le (by omega)

private theorem fin_prefix_prod_eq {m : ℕ} (f : Fin m → ℕ) (r : Fin m) :
    (∏ j : Fin r.val, f ⟨j.val, j.isLt.trans r.isLt⟩) * f r =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ r.val), f j := by
  let S : Finset (Fin m) := Finset.univ.filter fun j => j.val ≤ r.val
  have hrS : r ∈ S := by simp [S]
  rw [← Finset.prod_erase_mul S f hrS]
  congr 1
  refine Finset.prod_bij (fun j _ => ⟨j.val, j.isLt.trans r.isLt⟩)
    (fun j _ => by
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.ne_of_val_ne (Nat.ne_of_lt j.isLt), j.isLt.le⟩)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj => by
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : j.val ≠ r.val := fun h => hj.1 (Fin.ext h)
      exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ => rfl)

private theorem one_le_nodeCount {n : ℕ} (F : SPFormula ℚ n) : 1 ≤ F.nodeCount := by
  cases F with
  | input _ => simp [Formula.nodeCount]
  | gate _ _ => rw [Formula.nodeCount_gate]; exact Nat.succ_pos _

private theorem fin_nodeCount_prefix_le {n m : ℕ} (args : Fin m → SPFormula ℚ n) (r : Fin m) :
    r.val + (args r).nodeCount ≤ ∑ j : Fin m, (args j).nodeCount := by
  let S : Finset (Fin m) := Finset.univ.filter fun j => j.val ≤ r.val
  have hrS : r ∈ S := by simp [S]
  have hcard : (S.erase r).card = r.val := by
    have hmap : S.erase r = (Finset.univ : Finset (Fin r.val)).map
        ⟨fun j => ⟨j.val, j.isLt.trans r.isLt⟩,
          fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext j
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map]
      constructor
      · intro ⟨hne, hle⟩
        have hlt : j.val < r.val := lt_of_le_of_ne hle fun h => hne (Fin.ext h)
        exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨l, hl⟩
        have hval : l.val = j.val := congrArg Fin.val hl
        exact ⟨Fin.ne_of_val_ne (by omega), by omega⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have h1 : r.val ≤ ∑ j ∈ S.erase r, (args j).nodeCount :=
    (by simp [hcard] : r.val = (S.erase r).card • 1).trans_le
      (Finset.card_nsmul_le_sum _ _ _ fun j _ => one_le_nodeCount (args j))
  have h2 : ∑ j ∈ S, (args j).nodeCount ≤ ∑ j : Fin m, (args j).nodeCount :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [← Finset.sum_erase_add S _ hrS] at h2
  omega

private theorem evalRPN_prefix_bound_full {n : ℕ} (F : SPFormula ℚ n) (xs : List ℕ) {X : ℕ}
    (hX : ∀ x ∈ xs, x ≤ X) (stack : List ℚ) (Ds Ms : ℕ) (hMs : 1 ≤ Ms)
    (hden : ∀ v ∈ stack, v.den ∣ Ds) (habs : ∀ v ∈ stack, |v| ≤ (Ms : ℚ)) :
    let st := (SPFormula.toRPN F).foldl (evalRPNStep xs) stack
    st.length ≤ stack.length + F.nodeCount ∧
    (∀ v ∈ st, v.den ∣ Ds * formulaDenProd F) ∧
    (∀ v ∈ st, |v| ≤ ((Ms * formulaValBound X F : ℕ) : ℚ)) := by
  rw [foldl_evalRPNStep]
  have hev := eval_spFormula_den_abs F xs hX
  have hpos := one_le_nodeCount F
  refine ⟨by simp; omega, fun v hv => ?_, fun v hv => ?_⟩
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact hev.1.trans (dvd_mul_left _ _)
    · exact (hden v hv).trans (dvd_mul_right _ _)
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact hev.2.trans (by exact_mod_cast Nat.le_mul_of_pos_left _ hMs)
    · have hle : Ms ≤ Ms * formulaValBound X F :=
        Nat.le_mul_of_pos_right Ms (one_le_formulaValBound X F)
      exact (habs v hv).trans (by exact_mod_cast hle)

private theorem formulaDenProd_children_dvd {n : ℕ} (op : SigmaPiOp ℚ)
    (args : Fin op.arity → SPFormula ℚ n) :
    (∏ j : Fin op.arity, formulaDenProd (args j)) ∣ formulaDenProd (.gate op args) := by
  cases op with
  | const _ => simp [formulaDenProd]
  | mul _ => exact dvd_refl _
  | add _ _ => exact dvd_mul_left _ _

private theorem formulaValBound_children_le {n : ℕ} (X : ℕ) (op : SigmaPiOp ℚ)
    (args : Fin op.arity → SPFormula ℚ n) :
    (∏ j : Fin op.arity, formulaValBound X (args j)) ≤ formulaValBound X (.gate op args) := by
  cases op with
  | const _ => simp [formulaValBound]
  | mul _ => exact le_rfl
  | add _ _ => exact Finset.prod_le_prod fun j _ => Nat.le_mul_of_pos_left _ (by omega)

private theorem evalRPN_prefix_children_le {n : ℕ} (op : SigmaPiOp ℚ)
    (args : Fin op.arity → SPFormula ℚ n) (xs : List ℕ) {X : ℕ} (hX : ∀ x ∈ xs, x ≤ X)
    (stack : List ℚ) (Ds Ms : ℕ) (hMs : 1 ≤ Ms)
    (hden : ∀ v ∈ stack, v.den ∣ Ds) (habs : ∀ v ∈ stack, |v| ≤ (Ms : ℚ))
    {m : ℕ} (hm : m ≤ op.arity) :
    let st := (((List.finRange op.arity).take m).flatMap fun j => SPFormula.toRPN (args j)).foldl
      (evalRPNStep xs) stack
    let Ds' := Ds * ∏ j : Fin m, formulaDenProd (args ⟨j.val, j.isLt.trans_le hm⟩)
    let Ms' := Ms * ∏ j : Fin m, formulaValBound X (args ⟨j.val, j.isLt.trans_le hm⟩)
    st.length = m + stack.length ∧ 1 ≤ Ms' ∧
    (∀ w ∈ st, w.den ∣ Ds') ∧ (∀ w ∈ st, |w| ≤ (Ms' : ℚ)) := by
  let v : Fin op.arity → ℚ := fun j =>
    (args j).eval (sigmaPiInterpretation ℚ) (fun i => (xs.getD i.val 0 : ℚ))
  have hch := SPFormula.foldl_flatMap_finRange (evalRPNStep xs)
    (fun j => SPFormula.toRPN (args j)) (fun j u => v j :: u)
    (fun j u => foldl_evalRPNStep (args j) xs u) m hm stack
  dsimp only
  rw [hch, SPFormula.foldl_finRange_cons v m hm stack]
  have hprod_pos : 1 ≤ ∏ j : Fin m, formulaValBound X (args ⟨j.val, j.isLt.trans_le hm⟩) :=
    Finset.one_le_prod fun _ _ => one_le_formulaValBound X _
  refine ⟨by simp, Nat.mul_pos hMs hprod_pos, fun w hw => ?_, fun w hw => ?_⟩
  · rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hw)
      have hdvd := Finset.dvd_prod_of_mem
        (fun l : Fin m => formulaDenProd (args ⟨l.val, l.isLt.trans_le hm⟩)) (Finset.mem_univ j)
      exact ((eval_spFormula_den_abs _ xs hX).1.trans hdvd).trans (dvd_mul_left _ _)
    · exact (hden w hw).trans (dvd_mul_right _ _)
  · rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hw)
      have hle := Finset.single_le_prod
        (f := fun l : Fin m => formulaValBound X (args ⟨l.val, l.isLt.trans_le hm⟩))
        (fun _ _ => one_le_formulaValBound X _) (Finset.mem_univ j)
      exact (eval_spFormula_den_abs _ xs hX).2.trans
        (by exact_mod_cast hle.trans (Nat.le_mul_of_pos_left _ hMs))
    · exact (habs w hw).trans (by exact_mod_cast Nat.le_mul_of_pos_right Ms hprod_pos)

private theorem evalRPN_prefix_bound {n : ℕ} (F : SPFormula ℚ n) (xs : List ℕ) {X : ℕ}
    (hX : ∀ x ∈ xs, x ≤ X) (stack : List ℚ) (Ds Ms : ℕ) (hMs : 1 ≤ Ms)
    (hden : ∀ v ∈ stack, v.den ∣ Ds) (habs : ∀ v ∈ stack, |v| ≤ (Ms : ℚ)) :
    ∀ k ≤ (SPFormula.toRPN F).length,
      let st := ((SPFormula.toRPN F).take k).foldl (evalRPNStep xs) stack
      st.length ≤ stack.length + F.nodeCount ∧
      (∀ v ∈ st, v.den ∣ Ds * formulaDenProd F) ∧
      (∀ v ∈ st, |v| ≤ ((Ms * formulaValBound X F : ℕ) : ℚ)) := by
  induction F generalizing stack Ds Ms with
  | input i =>
    intro k hk
    rcases (by simp [SPFormula.toRPN] at hk; omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine ⟨by simp, fun v hv => (hden v hv).trans (dvd_mul_right _ _), fun v hv =>
        (habs v hv).trans (by
          exact_mod_cast Nat.le_mul_of_pos_right Ms (one_le_formulaValBound X (.input i)))⟩
    · simpa [SPFormula.toRPN] using
        evalRPN_prefix_bound_full (.input i) xs hX stack Ds Ms hMs hden habs
  | gate op args ih =>
    intro k hk
    set ch := (List.finRange op.arity).flatMap fun j => SPFormula.toRPN (args j)
    have hk' : k ≤ ch.length + 1 := by
      simpa only [SPFormula.toRPN, List.length_append, List.length_singleton] using hk
    by_cases hfull : k = ch.length + 1
    · subst hfull
      rw [show ch.length + 1 = (SPFormula.toRPN (.gate op args)).length by
          simp [SPFormula.toRPN, ch], List.take_length]
      exact evalRPN_prefix_bound_full (.gate op args) xs hX stack Ds Ms hMs hden habs
    · by_cases hch_eq : k = ch.length
      · subst hch_eq
        obtain ⟨hL, -, hD, hA⟩ :=
          evalRPN_prefix_children_le op args xs hX stack Ds Ms hMs hden habs le_rfl
        rw [List.take_of_length_le (by simp)] at hL hD hA
        have hlen : op.arity ≤ (Formula.gate op args : SPFormula ℚ n).nodeCount := by
          rw [Formula.nodeCount_gate]
          exact ((by simp : op.arity = Finset.univ.card • 1).trans_le
            (Finset.card_nsmul_le_sum _ _ _ fun j _ => one_le_nodeCount (args j))).trans
            (Nat.le_succ _)
        dsimp only
        rw [SPFormula.toRPN, List.take_left' rfl]
        exact ⟨hL.le.trans (by omega),
          fun w hw => (hD w hw).trans
            (Nat.mul_dvd_mul_left Ds (formulaDenProd_children_dvd op args)),
          fun w hw => (hA w hw).trans (by
            exact_mod_cast Nat.mul_le_mul_left Ms (formulaValBound_children_le X op args))⟩
      · have hlt : k < ch.length := by omega
        rw [SPFormula.toRPN, List.take_append_of_le_length hlt.le]
        obtain ⟨r, -, hrem_le, htake_split⟩ :=
          take_flatMap_finRange_split op.arity (fun j => SPFormula.toRPN (args j)) k hlt
        rw [htake_split, List.foldl_append]
        obtain ⟨hL0, hMs', hden', habs'⟩ :=
          evalRPN_prefix_children_le op args xs hX stack Ds Ms hMs hden habs r.isLt.le
        obtain ⟨hL, hD, hA⟩ := ih r _ _ _ hMs' hden' habs' _ hrem_le
        have hden_sub := (fin_prefix_prod_eq (fun j => formulaDenProd (args j)) r).symm ▸
          Finset.prod_dvd_prod_of_subset _ Finset.univ _ (Finset.subset_univ _)
        have hval_sub := (fin_prefix_prod_eq (fun j => formulaValBound X (args j)) r).symm ▸
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
            fun j _ _ => one_le_formulaValBound X (args j)
        have hnode := fin_nodeCount_prefix_le args r
        rw [Formula.nodeCount_gate]
        refine ⟨by omega,
          fun w hw => (hD w hw).trans (by
            rw [mul_assoc]
            exact Nat.mul_dvd_mul_left Ds (hden_sub.trans (formulaDenProd_children_dvd op args))),
          fun w hw => (hA w hw).trans (by
            exact_mod_cast (by
              rw [mul_assoc]
              exact Nat.mul_le_mul_left Ms
                (hval_sub.trans (formulaValBound_children_le X op args))))⟩

private theorem length_encList_flatMap_finRange {α : Type} (enc : α ↪ List Bool) {m : ℕ}
    (L : Fin m → List α) :
    (encList enc ((List.finRange m).flatMap L)).length =
      ∑ j : Fin m, (encList enc (L j)).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map,
      encList_append, List.length_append, ih (fun j => L j.castSucc), Fin.sum_univ_castSucc]

private theorem sum_length_encRat_le_encList {m : ℕ} (c : Fin m → ℚ) :
    ∑ j : Fin m, ((encRat (c j)).length + 1) ≤ (encList encRat (List.ofFn c)).length := by
  have h : ∑ j : Fin m, ((encRat (c j)).length + 1) =
      ((List.ofFn c).map fun q => (encRat q).length + 1).sum := by
    rw [← List.sum_ofFn, List.map_ofFn]; rfl
  rw [h]
  clear h
  induction List.ofFn c with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_delimit]
    omega

private theorem formulaDenProd_le_two_pow {n : ℕ} (F : SPFormula ℚ n) :
    formulaDenProd F ≤ 2 ^ (encList encRatSPToken (SPFormula.toRPN F)).length := by
  induction F with
  | input _ => exact Nat.one_le_two_pow
  | gate op args ih =>
    rw [SPFormula.toRPN, encList_append, List.length_append,
      length_encList_flatMap_finRange, pow_add]
    have hch : ∏ j : Fin op.arity, formulaDenProd (args j) ≤
        2 ^ ∑ j : Fin op.arity, (encList encRatSPToken (SPFormula.toRPN (args j))).length := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun j _ => ih j
    cases op with
    | const a =>
      have hlen : (encRat a).length ≤ (encList encRatSPToken [.inr (.const a)]).length := by
        simp only [encList_cons, encList_nil, List.append_nil, length_delimit, encRatSPToken,
          encSum_inr, SigmaPiOp.encoding, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
          SigmaPiOp.equivSum, Equiv.coe_fn_mk, List.length_cons]
        omega
      exact ((den_lt_two_pow_length_encRat a).le.trans
        (Nat.pow_le_pow_right two_pos hlen)).trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
    | mul _ => exact hch.trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    | add m c =>
      have hc : ∏ j : Fin m, (c j).den ≤ 2 ^ (encList encRatSPToken [.inr (.add m c)]).length := by
        have h1 : ∏ j : Fin m, (c j).den ≤ 2 ^ ∑ j : Fin m, ((encRat (c j)).length + 1) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_le_prod fun j _ =>
            (den_lt_two_pow_length_encRat (c j)).le.trans
              (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
        have hwrap : (encList encRat (List.ofFn c)).length ≤
            (encList encRatSPToken [.inr (.add m c)]).length := by
          simp only [encList_cons, encList_nil, List.append_nil, length_delimit, encRatSPToken,
            encSum_inr, SigmaPiOp.encoding, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
            SigmaPiOp.equivSum, Equiv.coe_fn_mk, encSum_inl, List.length_cons]
          omega
        exact h1.trans (Nat.pow_le_pow_right two_pos ((sum_length_encRat_le_encList c).trans hwrap))
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul hc hch

private theorem natAbs_add_two_le_two_pow (q : ℚ) :
    q.num.natAbs + 2 ≤ 2 ^ ((encRat q).length + 1) := by
  have hlt := natAbs_num_lt_two_pow_length_encRat q
  have h2 : 2 ≤ 2 ^ (encRat q).length :=
    (show 2 ≤ 2 ^ 4 by norm_num).trans (Nat.pow_le_pow_right two_pos (four_le_length_encRat q))
  rw [pow_succ]
  omega

private theorem formulaValBound_le_two_pow {n : ℕ} (B : ℕ) (F : SPFormula ℚ n) :
    formulaValBound (2 ^ B) F ≤
      2 ^ ((encList encRatSPToken (SPFormula.toRPN F)).length * (B + 4)) := by
  induction F with
  | input i =>
    have h1 : 1 ≤ (encList encRatSPToken [.inl i.val]).length := by
      simp [encList_cons, length_delimit]
    have hle : 2 ^ B + 2 ≤ 2 ^ (B + 4) := by
      have hpow : 2 ^ (B + 4) = 16 * 2 ^ B := by rw [pow_add]; ring
      have := Nat.one_le_two_pow (n := B)
      omega
    rw [SPFormula.toRPN]
    exact hle.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  | gate op args ih =>
    rw [SPFormula.toRPN, encList_append, List.length_append,
      length_encList_flatMap_finRange, Nat.add_mul, pow_add]
    have hch : ∏ j : Fin op.arity, formulaValBound (2 ^ B) (args j) ≤
        2 ^ ((∑ j : Fin op.arity, (encList encRatSPToken (SPFormula.toRPN (args j))).length) *
          (B + 4)) := by
      rw [Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun j _ => ih j
    cases op with
    | const a =>
      have hwrap : (encRat a).length + 1 ≤
          (encList encRatSPToken [.inr (.const a)]).length * (B + 4) := by
        simp only [encList_cons, encList_nil, List.append_nil, length_delimit, encRatSPToken,
          encSum_inr, SigmaPiOp.encoding, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
          SigmaPiOp.equivSum, Equiv.coe_fn_mk, List.length_cons]
        nlinarith
      exact ((natAbs_add_two_le_two_pow a).trans (Nat.pow_le_pow_right two_pos hwrap)).trans
        (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
    | mul _ => exact hch.trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    | add m c =>
      have hc : ∏ j : Fin m, ((c j).num.natAbs + 2) ≤
          2 ^ ((encList encRatSPToken [.inr (.add m c)]).length * (B + 4)) := by
        have h1 : ∏ j : Fin m, ((c j).num.natAbs + 2) ≤
            2 ^ ∑ j : Fin m, ((encRat (c j)).length + 1) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_le_prod fun j _ => natAbs_add_two_le_two_pow (c j)
        have hwrap : (encList encRat (List.ofFn c)).length ≤
            (encList encRatSPToken [.inr (.add m c)]).length := by
          simp only [encList_cons, encList_nil, List.append_nil, length_delimit, encRatSPToken,
            encSum_inr, SigmaPiOp.encoding, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
            SigmaPiOp.equivSum, Equiv.coe_fn_mk, encSum_inl, List.length_cons]
          omega
        exact h1.trans (Nat.pow_le_pow_right two_pos
          (((sum_length_encRat_le_encList c).trans hwrap).trans
            (Nat.le_mul_of_pos_right _ (by omega))))
      change (∏ j : Fin m, ((c j).num.natAbs + 2) * formulaValBound (2 ^ B) (args j)) ≤ _
      rw [Finset.prod_mul_distrib, Nat.mul_comm]
      exact Nat.mul_le_mul hch hc

private theorem computableInPolyTime_evalRPNStep_op :
    ComputableInPolyTime (fun p : (List ℕ × List ℚ) × SigmaPiOp ℚ =>
      evalRPNStep p.1.1 p.1.2 (.inr p.2))
      (encProd (encProd (encList encNat) (encList encRat)) (SigmaPiOp.encoding encRat))
      (encList encRat) := by
  let encP := encProd (encList encNat) (encList encRat)
  let encOp := SigmaPiOp.encoding encRat
  let encInOp := encProd encP encOp
  let encOpRaw := encSum (encList encRat) (encSum encNat encRat)
  have hraw : ComputableInPolyTime (fun p : (List ℕ × List ℚ) × SigmaPiOp ℚ =>
      SigmaPiOp.equivSum p.2) encInOp encOpRaw := (snd encP encOp).of_enc_eq fun _ => rfl
  have hadd : ComputableInPolyTime
      (fun q : ((List ℕ × List ℚ) × SigmaPiOp ℚ) × List ℚ =>
        ((q.2.zip (q.1.1.2.take q.2.length).reverse).map fun p => p.1 * p.2).sum ::
          q.1.1.2.drop q.2.length) (encProd encInOp (encList encRat)) (encList encRat) := by
    have hst := (fst encInOp (encList encRat)).fst'.snd'
    have hm := (length_list encRat).comp (snd encInOp (encList encRat))
    have hzip := (ComputableInPolyTime.zip encRat encRat).comp
      ((snd encInOp (encList encRat)).prod ((listReverse encRat).comp (listTakeWithInput hst hm)))
    exact cons' (rat_sum.comp ((ComputableInPolyTime.map rat_mul).comp hzip))
      (listDropWithInput hst hm)
  have hmul : ComputableInPolyTime
      (fun q : ((List ℕ × List ℚ) × SigmaPiOp ℚ) × ℕ =>
        let k := min q.1.1.2.length q.2
        (q.1.1.2.take k).prod :: q.1.1.2.drop k) (encProd encInOp encNat) (encList encRat) := by
    have hst := (fst encInOp encNat).fst'.snd'
    have hk := binary_min_unary' ((length_list encRat).comp hst) (snd encInOp encNat)
    exact cons' (computableInPolyTime_rat_prod.comp (listTakeWithInput hst hk))
      (listDropWithInput hst hk)
  have hconst : ComputableInPolyTime
      (fun q : ((List ℕ × List ℚ) × SigmaPiOp ℚ) × ℚ => q.2 :: q.1.1.2)
      (encProd encInOp encRat) (encList encRat) :=
    cons' (snd encInOp encRat) (fst encInOp encRat).fst'.snd'
  refine (sum3ElimWithInput hraw hadd hmul hconst).of_enc_eq ?_
  rintro ⟨⟨xs, st⟩, op⟩
  cases op <;> simp [SigmaPiOp.equivSum, evalRPNStep]

private theorem computableInPolyTime_evalRPNStep :
    ComputableInPolyTime (fun p : (List ℕ × List ℚ) × (ℕ ⊕ SigmaPiOp ℚ) =>
      evalRPNStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encNat) (encList encRat)) encRatSPToken) (encList encRat) := by
  let encP := encProd (encList encNat) (encList encRat)
  let encIn := encProd encP encRatSPToken
  have hinl : ComputableInPolyTime
      (fun q : ((List ℕ × List ℚ) × (ℕ ⊕ SigmaPiOp ℚ)) × ℕ => (q.1.1.1.getD q.2 0 : ℚ) :: q.1.1.2)
      (encProd encIn encNat) (encList encRat) := by
    have hval := rat_natCast.comp (listGetD_binary 0 (encA := encNat) (encL := encList encNat)
      (fst encIn encNat).fst'.fst' (snd encIn encNat))
    exact cons' hval (fst encIn encNat).fst'.snd'
  have hinr : ComputableInPolyTime
      (fun q : ((List ℕ × List ℚ) × (ℕ ⊕ SigmaPiOp ℚ)) × SigmaPiOp ℚ =>
        evalRPNStep q.1.1.1 q.1.1.2 (.inr q.2))
      (encProd encIn (SigmaPiOp.encoding encRat)) (encList encRat) :=
    computableInPolyTime_evalRPNStep_op.comp ((fst encIn _).fst'.prod (snd encIn _))
  refine (sumElimWithInput (left := fun p i => (p.1.1.getD i 0 : ℚ) :: p.1.2)
    (right := fun p op => evalRPNStep p.1.1 p.1.2 (.inr op))
    (snd encP encRatSPToken) hinl hinr).of_enc_eq ?_
  rintro ⟨⟨xs, st⟩, i | op⟩ <;> rfl

private theorem mem_le_two_pow_length_encList {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    x ≤ 2 ^ (encList encNat xs).length :=
  (Nat.lt_size_self x).le.trans (Nat.pow_le_pow_right two_pos (by
    have h := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) xs x hx
    rwa [encNat_apply, Nat.size_eq_bits_len] at h))

private theorem getD_le_two_pow_length_encList (xs : List ℕ) (u : ℕ) :
    xs.getD u 0 ≤ 2 ^ (encList encNat xs).length := by
  rcases lt_or_ge u xs.length with hlt | hge
  · rw [List.getD_eq_getElem _ _ hlt]
    exact mem_le_two_pow_length_encList (List.getElem_mem hlt)
  · rw [List.getD_eq_default _ _ hge]
    exact Nat.zero_le _

private theorem length_encRat_le_of_abs_den (v : ℚ) {a b : ℕ}
    (habs : |v| ≤ ((2 ^ a : ℕ) : ℚ)) (hden : v.den ≤ 2 ^ b) :
    (encRat v).length ≤ 2 * (a + b + 1) + (b + 1) + 3 := by
  have hq : (v.num.natAbs : ℚ) ≤ ((2 ^ a * 2 ^ b : ℕ) : ℚ) := by
    rw [rat_natAbs_num_eq_abs_mul_den, Nat.cast_mul]
    exact mul_le_mul habs (by exact_mod_cast hden) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hnum : v.num.natAbs ≤ 2 ^ (a + b) := by
    have hnat : v.num.natAbs ≤ 2 ^ a * 2 ^ b := by exact_mod_cast hq
    rwa [← pow_add] at hnat
  have hs1 : (2 ^ (a + b)).size ≤ a + b + 1 :=
    Nat.size_le.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  have hs2 : (2 ^ b).size ≤ b + 1 :=
    Nat.size_le.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  have hlenv := length_encRat_le v hnum hden
  omega

private theorem length_encList_evalRPN_prefix_le (p : (Σ n, SPFormula ℚ n) × List ℕ)
    {k : ℕ} (hk : k ≤ (SPFormula.toRPN p.1.2).length) :
    let L := (encRatSPFormula p.1).length
    let B := (encList encNat p.2).length
    (encList encRat (((SPFormula.toRPN p.1.2).take k).foldl (evalRPNStep p.2) [])).length ≤
      L * (2 * (2 * (L * (B + 5) + 1) + (L + 1) + 3) + 1) := by
  set L := (encRatSPFormula p.1).length
  set B := (encList encNat p.2).length
  obtain ⟨hlen, hden, habs⟩ := evalRPN_prefix_bound p.1.2 p.2
    (fun _ hx => mem_le_two_pow_length_encList hx) [] 1 1 le_rfl (by simp) (by simp) k hk
  rw [List.length_nil, Nat.zero_add] at hlen
  rw [Nat.one_mul] at hden habs
  have hLrpn : (encList encRatSPToken (SPFormula.toRPN p.1.2)).length ≤ L := by
    rw [show L = (encRatSPFormula p.1).length from rfl, encRatSPFormula_apply, length_encProd]
    dsimp only; omega
  have hD : formulaDenProd p.1.2 ≤ 2 ^ L :=
    (formulaDenProd_le_two_pow p.1.2).trans (Nat.pow_le_pow_right two_pos hLrpn)
  have hM : formulaValBound (2 ^ B) p.1.2 ≤ 2 ^ (L * (B + 4)) :=
    (formulaValBound_le_two_pow B p.1.2).trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hLrpn))
  refine length_encList_le_mul encRat (hlen.trans (nodeCount_le_length_encRatSPFormula p.1))
    fun v hv => ?_
  have hlenv := length_encRat_le_of_abs_den v ((habs v hv).trans (by exact_mod_cast hM))
    ((Nat.le_of_dvd (formulaDenProd_pos _) (hden v hv)).trans hD)
  have hadd : L * (B + 4) + L = L * (B + 5) := by ring
  omega

/-- **Exact rational evaluation of any encoded `SPFormula ℚ` at a natural-number point runs in
polynomial time** (without any depth restriction). -/
theorem computableInPolyTime_evalSPFormula :
    ComputableInPolyTime
      (fun p : (Σ n, SPFormula ℚ n) × List ℕ =>
        p.1.2.eval (sigmaPiInterpretation ℚ) (fun i => (p.2.getD i.val 0 : ℚ)))
      encRatSPFormulaInput encRat := by
  have hrpn : ComputableInPolyTime (fun p : (Σ n, SPFormula ℚ n) × List ℕ => SPFormula.toRPN p.1.2)
      encRatSPFormulaInput (encList encRatSPToken) :=
    computableInPolyTime_spFormula_arity_rpn.snd'.comp (fst _ _)
  have hfold := (foldlWith_spec (par := Prod.snd) (list := fun p => SPFormula.toRPN p.1.2)
    (init := fun _ => ([] : List ℚ)) (step := evalRPNStep)
    (snd _ _) hrpn (const []) computableInPolyTime_evalRPNStep
    (invariant := fun p consumed st =>
      st = ((SPFormula.toRPN p.1.2).take consumed.length).foldl (evalRPNStep p.2) [])
    (fun _ => rfl)
    (fun p consumed st tok hpre hinv => by
      obtain ⟨rest, hrest⟩ := hpre
      have htake : (SPFormula.toRPN p.1.2).take (consumed.length + 1) =
          (SPFormula.toRPN p.1.2).take consumed.length ++ [tok] := by
        rw [← hrest, List.take_left' (by simp), List.append_assoc, List.take_left]
      rw [List.length_append, List.length_singleton, htake, List.foldl_append, List.foldl_cons,
        List.foldl_nil, hinv])
    (size := fun p =>
      let L := (encRatSPFormula p.1).length
      let B := (encList encNat p.2).length
      L * (2 * (2 * (L * (B + 5) + 1) + (L + 1) + 3) + 1))
    (by growth_poly)
    (fun p consumed st hpre hinv => by
      rw [hinv]
      exact length_encList_evalRPN_prefix_le p hpre.length_le)).1
  exact (listHeadDWithInput hfold (const 0)).of_enc_eq fun p => by
    simp [foldl_evalRPNStep]

/-! ### Polynomial-time metadata and bounded-depth evaluation for `SPCircuit` -/

private def rawProductDepthTable (n : ℕ) (gates : List (SigmaPiOp ℚ × List ℕ)) : List ℕ :=
  gates.foldl (fun table g =>
    table ++ [g.2.foldl (fun acc w => max acc (table.getD w 0)) 0 + g.1.mulCost])
    (List.replicate n 0)

private def rawProductDepthCode (n : ℕ) (code : List (SigmaPiOp ℚ × List ℕ) × List ℕ) : ℕ :=
  code.2.foldl (fun acc w => max acc ((rawProductDepthTable n code.1).getD w 0)) 0

private theorem rawProductDepthTable_append_singleton (n : ℕ)
    (gates : List (SigmaPiOp ℚ × List ℕ)) (g : SigmaPiOp ℚ × List ℕ) :
    rawProductDepthTable n (gates ++ [g]) =
      rawProductDepthTable n gates ++
        [g.2.foldl (fun acc w => max acc ((rawProductDepthTable n gates).getD w 0)) 0 +
          g.1.mulCost] := by
  simp only [rawProductDepthTable, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawProductDepthTable_prefix (n : ℕ) (a b : List (SigmaPiOp ℚ × List ℕ)) :
    rawProductDepthTable n a <+: rawProductDepthTable n (a ++ b) := by
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton b g ih =>
    rw [← List.append_assoc, rawProductDepthTable_append_singleton]
    exact ih.trans (List.prefix_append _ _)

private theorem length_rawProductDepthTable (n : ℕ) (gates : List (SigmaPiOp ℚ × List ℕ)) :
    (rawProductDepthTable n gates).length = n + gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp [rawProductDepthTable]
  | append_singleton gates g ih =>
    simp [rawProductDepthTable_append_singleton, ih, Nat.add_assoc]

private theorem le_of_mem_rawProductDepthTable (n : ℕ) (gates : List (SigmaPiOp ℚ × List ℕ)) :
    ∀ v ∈ rawProductDepthTable n gates, v ≤ gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp [rawProductDepthTable]
  | append_singleton gates g ih =>
    intro v hv
    rw [rawProductDepthTable_append_singleton, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact (ih v hv).trans (by simp)
    · rw [List.length_append, List.length_singleton, ← List.foldl_map]
      have hmax : (g.2.map fun w => (rawProductDepthTable n gates).getD w 0).foldl max 0 ≤
          gates.length :=
        List.foldl_max_le (Nat.zero_le _)
          (List.forall_mem_map.mpr fun w _ => List.getD_le_of_forall_le ih w)
      have hcost := SigmaPiOp.mulCost_le_one g.1
      omega

private theorem rawProductDepthTable_eq_evalCode (n : ℕ)
    (gates : List (SigmaPiOp ℚ × List ℕ)) (h : ∀ g ∈ gates, g.2.length = g.1.arity) :
    rawProductDepthTable n gates =
      evalCode (depthInterpretation (σ := sigmaPiSignature ℚ) SigmaPiOp.mulCost) 0
        (List.replicate n 0) gates := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
    rw [rawProductDepthTable_append_singleton, evalCode_append_singleton,
      ih fun g' hg' => h g' (List.mem_append_left _ hg')]
    set t := evalCode (depthInterpretation (σ := sigmaPiSignature ℚ) SigmaPiOp.mulCost) 0
      (List.replicate n 0) gates
    have har : g.2.length = g.1.arity :=
      h g (List.mem_append_right _ (List.mem_singleton_self g))
    have hmap : (List.finRange g.1.arity).map (fun a => g.2[a.val]?.elim 0 (t.getD · 0)) =
        g.2.map (t.getD · 0) :=
      List.ext_getElem (by simp [har]) fun _ _ hi' => by
        simp [List.getElem?_eq_getElem (by simpa using hi')]
    simp only [depthInterpretation, Fin.foldl_eq_finRange_foldl, ← List.foldl_map, hmap]

private theorem rawProductDepthCode_code_eq_productDepth {n : ℕ} (C : SPCircuit ℚ n) :
    rawProductDepthCode n C.code = C.productDepth := by
  have hout (j : Fin 1) :
      (rawProductDepthTable n C.program.code).getD (C.outputs j).toNat 0 =
        C.program.wireDepthsWith SigmaPiOp.mulCost (C.outputs j) := by
    change (rawProductDepthTable n C.code.1).getD (C.outputs j).toNat 0 = _
    rw [rawProductDepthTable_eq_evalCode n C.code.1 fun g hg => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
          exact (C.isCodeFrom_code.getElem k hk).1,
      Circuit.getD_evalCode_depthInterpretation SigmaPiOp.mulCost C j]
  simp only [rawProductDepthCode, Circuit.code, List.ofFn_eq_map, List.foldl_map, hout]
  rw [SPCircuit.productDepth, Circuit.depthWith, Fin.foldl_eq_finRange_foldl]

private theorem computableInPolyTime_mulCost :
    ComputableInPolyTime (SigmaPiOp.mulCost : SigmaPiOp ℚ → ℕ)
      (SigmaPiOp.encoding encRat) encUnary := by
  let encOpRaw := encSum (encList encRat) (encSum encNat encRat)
  have hraw : ComputableInPolyTime (SigmaPiOp.equivSum : SigmaPiOp ℚ → _)
      (SigmaPiOp.encoding encRat) encOpRaw :=
    (id' (encIn := SigmaPiOp.encoding encRat)).of_enc_eq fun _ => rfl
  have h : ComputableInPolyTime
      (fun op : SigmaPiOp ℚ =>
        (SigmaPiOp.equivSum op).elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (SigmaPiOp.encoding encRat) encUnary :=
    sum3ElimWithInput hraw (const 0) (const 1) (const 0)
  refine h.of_enc_eq fun op => ?_
  cases op <;> rfl

/-- Computing `C.2.productDepth` in unary from `encRatSPCircuit C` runs in polynomial time. -/
theorem computableInPolyTime_spCircuit_productDepth :
    ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => C.2.productDepth)
      encRatSPCircuit encUnary := by
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × (SigmaPiOp ℚ × List ℕ) =>
        p.1 ++ [p.2.2.foldl (fun acc w => max acc (p.1.getD w 0)) 0 + p.2.1.mulCost])
      (encProd (encList encUnary) encG) (encList encUnary) := by
    let encS := encProd (encList encUnary) encG
    have hvals : ComputableInPolyTime
        (fun p : List ℕ × (SigmaPiOp ℚ × List ℕ) => p.2.2.map fun w => p.1.getD w 0)
        encS (encList encUnary) :=
      mapWithInput (encA := encNat) (snd (encList encUnary) encG).snd'
        (listGetD_binary 0 (encA := encUnary) (encL := encList encUnary)
          (fst encS encNat).fst' (snd encS encNat))
    have hmax : ComputableInPolyTime
        (fun p : List ℕ × (SigmaPiOp ℚ × List ℕ) =>
          p.2.2.foldl (fun acc w => max acc (p.1.getD w 0)) 0) encS encUnary := by
      simpa only [Function.comp_def, List.foldl_map] using (unary_foldl_max 0).comp hvals
    exact listAppend' (fst _ _) (cons' (unary_add' hmax
      (computableInPolyTime_mulCost.comp (snd _ _).fst')) (const []))
  have htable : ComputableInPolyTime
      (fun p : ℕ × List (SigmaPiOp ℚ × List ℕ) => rawProductDepthTable p.1 p.2)
      (encProd encUnary (encList encG)) (encList encUnary) := by
    refine foldl' (snd encUnary (encList encG))
      (replicate (fst encUnary (encList encG)) (const 0)) hstep
      (B := fun p => (p.1 + p.2.length) * (2 * p.2.length + 1)) (by growth_poly)
      fun p i hi => ?_
    change (encList encUnary (rawProductDepthTable p.1 (p.2.take i))).length ≤ _
    exact length_encList_unary_le
      (by rw [length_rawProductDepthTable]
          exact Nat.add_le_add_left ((List.length_take_le _ _).trans hi) _)
      fun v hv =>
        (le_of_mem_rawProductDepthTable _ _ v hv).trans ((List.length_take_le _ _).trans hi)
  have hcode : ComputableInPolyTime
      (fun p : ℕ × (List (SigmaPiOp ℚ × List ℕ) × List ℕ) => rawProductDepthCode p.1 p.2)
      (encProd encUnary (Circuit.encCode (SigmaPiOp.encoding encRat))) encUnary := by
    let encC := encProd encUnary (Circuit.encCode (SigmaPiOp.encoding encRat))
    have htab : ComputableInPolyTime
        (fun p : ℕ × (List (SigmaPiOp ℚ × List ℕ) × List ℕ) => rawProductDepthTable p.1 p.2.1)
        encC (encList encUnary) := htable.comp ((fst _ _).prod (snd _ _).fst')
    have hvals : ComputableInPolyTime
        (fun p : ℕ × (List (SigmaPiOp ℚ × List ℕ) × List ℕ) =>
          p.2.2.map fun w => (rawProductDepthTable p.1 p.2.1).getD w 0) encC (encList encUnary) :=
      mapWithInput (encA := encNat) (snd _ _).snd'
        (listGetD_binary 0 (encA := encUnary) (encL := encList encUnary)
          (htab.comp (fst encC encNat)) (snd encC encNat))
    simpa only [rawProductDepthCode, Function.comp_def, List.foldl_map] using
      (unary_foldl_max 0).comp hvals
  have hview := Circuit.computableInPolyTime_arity_code (σ := sigmaPiSignature ℚ)
    (SigmaPiOp.encoding encRat) 1
  exact (hcode.comp hview).of_enc_eq fun C =>
    congrArg encUnary (rawProductDepthCode_code_eq_productDepth C.2).symm

private def listNodupBool (ws : List ℕ) : Bool :=
  (List.range ws.length).all fun i =>
    (List.range ws.length).all fun j => (i == j) || !(ws.getD i 0 == ws.getD j 0)

private theorem listNodupBool_iff (ws : List ℕ) : listNodupBool ws = true ↔ ws.Nodup := by
  simp only [listNodupBool, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, beq_eq_false_iff_ne, ne_eq, List.nodup_iff_injective_getElem]
  constructor
  · intro h i j hij
    rcases h i.val i.isLt j.val j.isLt with heq | hne
    · exact Fin.ext heq
    · exact absurd (by simpa [List.getD_eq_getElem, i.isLt, j.isLt] using hij) hne
  · intro h i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr fun heq => hij ?_
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
      exact congrArg Fin.val (h (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

private def isSimpleCode (gates : List (SigmaPiOp ℚ × List ℕ)) : Bool :=
  gates.all fun g => match g.1 with
    | .mul _ => listNodupBool g.2
    | _ => true

private theorem isSimpleCode_iff {n : ℕ} (C : SPCircuit ℚ n) :
    isSimpleCode C.code.1 = true ↔ C.IsSimple := by
  simp only [isSimpleCode, List.all_eq_true, SPCircuit.IsSimple]
  constructor
  · intro h k m hop a b hab
    have hmem : (C.program.lines k).code ∈ C.code.1 := by
      change (C.program.lines k).code ∈ C.program.code
      rw [Program.code_eq_ofFn_lines]
      exact List.mem_ofFn.2 ⟨k, rfl⟩
    have hg := h _ hmem
    generalize hline : C.program.lines k = l at hg hop a b hab
    cases l with
    | mk op wires =>
      dsimp only at hop a b hab
      subst hop
      simp only [Line.code] at hg
      have hinj := List.nodup_iff_injective_getElem.1 ((listNodupBool_iff _).1 hg)
      have ha : a.val < (List.ofFn fun j => (wires j).toNat).length := by simp
      have hb : b.val < (List.ofFn fun j => (wires j).toNat).length := by simp
      have hget := hinj (a₁ := ⟨a.val, ha⟩) (a₂ := ⟨b.val, hb⟩) (by simp [hab])
      exact Fin.ext (by simpa using congrArg Fin.val hget)
  · intro h g hg
    change g ∈ C.program.code at hg
    rw [Program.code_eq_ofFn_lines] at hg
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hg
    have hk := h k
    generalize C.program.lines k = l at hk ⊢
    cases l with
    | mk op wires =>
      cases op with
      | add _ _ => rfl
      | const _ => rfl
      | mul m =>
        simp only [Line.code]
        rw [listNodupBool_iff, List.nodup_iff_injective_getElem]
        intro a b hab
        simp only [List.getElem_ofFn] at hab
        have ha : a.val < m := by simpa using a.isLt
        have hb : b.val < m := by simpa using b.isLt
        have heq := hk m rfl (a₁ := ⟨a.val, ha⟩) (a₂ := ⟨b.val, hb⟩) (Wire.toNat_injective hab)
        exact Fin.ext (by simpa using congrArg Fin.val heq)

/-- Computable decidability of `SPCircuit.IsSimple`. -/
instance SPCircuit.instDecidableIsSimple {K : Type*} {n : ℕ} (C : SPCircuit K n) :
    Decidable C.IsSimple := by
  haveI : ∀ k : Fin C.size, Decidable (∀ m, (C.program.lines k).op = .mul m →
      Function.Injective (C.program.lines k).wires) := fun k => by
    generalize C.program.lines k = l
    cases l with
    | mk op wires =>
      cases op with
      | add _ _ => exact isTrue fun _ h => by cases h
      | const _ => exact isTrue fun _ h => by cases h
      | mul m =>
        refine decidable_of_iff (Function.Injective wires)
          ⟨fun h _ h' => by cases h'; exact h, fun h => h m rfl⟩
  exact Fintype.decidableForallFintype

/-- Deciding `C.2.IsSimple` from `encRatSPCircuit C` runs in polynomial time. -/
theorem computableInPolyTime_spCircuit_isSimple :
    ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => decide C.2.IsSimple)
      encRatSPCircuit encBool := by
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  have hnodup : ComputableInPolyTime listNodupBool (encList encNat) encBool := by
    let enc1 := encProd (encList encNat) encUnary
    let enc2 := encProd enc1 encUnary
    unfold listNodupBool
    refine allWithInput (encA := encUnary) (range.comp (length_list encNat)) ?_
    refine allWithInput (encA := encUnary) (range.comp ((length_list encNat).comp (fst _ _))) ?_
    have heq : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2 == q.2) enc2 encBool :=
      ComputableInPolyTime.beq (fst enc1 encUnary).snd' (snd enc1 encUnary)
    have h1 := listGetDWithInput (encIn := enc2) (encA := encNat)
      (fst enc1 encUnary).fst' (fst enc1 encUnary).snd' 0
    have h2 := listGetDWithInput (encIn := enc2) (encA := encNat)
      (fst enc1 encUnary).fst' (snd enc1 encUnary) 0
    exact bool_or.comp (heq.prod (bool_not.comp (ComputableInPolyTime.beq h1 h2)))
  have hgate : ComputableInPolyTime
      (fun g : SigmaPiOp ℚ × List ℕ =>
        match g.1 with | .mul _ => listNodupBool g.2 | _ => true) encG encBool := by
    let encOpRaw := encSum (encList encRat) (encSum encNat encRat)
    have hraw : ComputableInPolyTime (fun g : SigmaPiOp ℚ × List ℕ => SigmaPiOp.equivSum g.1)
        encG encOpRaw := (fst _ _).of_enc_eq fun _ => rfl
    have hmul : ComputableInPolyTime (fun q : (SigmaPiOp ℚ × List ℕ) × ℕ => listNodupBool q.1.2)
        (encProd encG encNat) encBool := hnodup.comp (fst encG encNat).snd'
    refine (sum3ElimWithInput hraw (const true) hmul (const true)).of_enc_eq ?_
    rintro ⟨op, ws⟩
    cases op <;> rfl
  have hview := Circuit.computableInPolyTime_arity_code (σ := sigmaPiSignature ℚ)
    (SigmaPiOp.encoding encRat) 1
  have hall := allWithInput (encA := encG)
    (test := fun (_ : Σ n, SPCircuit ℚ n) (g : SigmaPiOp ℚ × List ℕ) =>
      match g.1 with | .mul _ => listNodupBool g.2 | _ => true)
    (hview.snd'.fst') ((hgate.comp (snd encRatSPCircuit encG)).of_enc_eq fun _ => rfl)
  exact hall.of_enc_eq fun C => congrArg encBool (Bool.eq_iff_iff.2 (by
    change decide C.2.IsSimple = true ↔ isSimpleCode C.2.code.1 = true
    rw [isSimpleCode_iff, decide_eq_true_iff]))

/-! ### Depth-guarded rational evaluation of `SPCircuit ℚ` -/

private def evalSigmaPiGate (vals : List ℚ) (op : SigmaPiOp ℚ) (ws : List ℕ) : ℚ :=
  match op with
  | .const a => a
  | .add _ c => (((List.ofFn c).zip (ws.map fun w => vals.getD w 0)).map fun p => p.1 * p.2).sum
  | .mul _ => (ws.map fun w => vals.getD w 0).prod

private def evalSPCircuitStep (Δ : ℕ) (st : List ℚ × List ℕ) (g : SigmaPiOp ℚ × List ℕ) :
    List ℚ × List ℕ :=
  let pd := g.2.foldl (fun acc w => max acc (st.2.getD w 0)) 0 + g.1.mulCost
  let v := if pd ≤ Δ then evalSigmaPiGate st.1 g.1 g.2 else 0
  (st.1 ++ [v], st.2 ++ [pd])

/-- Depth-guarded rational evaluator for `SPCircuit ℚ n`: walks the gate list tracking per-wire
product-depth, evaluating every gate of product-depth `≤ Δ` exactly and zeroing gates of
product-depth `> Δ` (including unreachable dead gates). -/
def evalSPCircuitBounded (Δ : ℕ) (C : Σ n, SPCircuit ℚ n) (xs : List ℕ) : ℚ :=
  let initVals := (List.range C.1).map fun i => (xs.getD i 0 : ℚ)
  let initPds := List.replicate C.1 0
  let final := C.2.code.1.foldl (evalSPCircuitStep Δ) (initVals, initPds)
  final.1.getD (C.2.code.2.getD 0 0) 0

private theorem evalSigmaPiGate_eq_interpretation {vals full : List ℚ} {op : SigmaPiOp ℚ}
    {ws : List ℕ} (har : ws.length = op.arity)
    (hw : ∀ w ∈ ws, vals.getD w 0 = full.getD w 0) :
    evalSigmaPiGate vals op ws =
      (sigmaPiInterpretation ℚ) op (fun a => ws[a.val]?.elim 0 (full.getD · 0)) := by
  cases op with
  | const a => rfl
  | mul m =>
    simp only [evalSigmaPiGate, sigmaPiInterpretation, sigmaPiInterpretationWith]
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp [har]) fun j hj _ => ?_
    simp only [List.length_map] at hj
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem?_eq_getElem hj, Option.elim_some]
    exact hw _ (List.getElem_mem hj)
  | add m c =>
    simp only [evalSigmaPiGate, sigmaPiInterpretation, sigmaPiInterpretationWith]
    have hmap : ws.map (fun w => vals.getD w 0) =
        List.ofFn fun a : Fin m => ws[a.val]?.elim 0 (full.getD · 0) := by
      refine List.ext_getElem (by simp [har]) fun j hj _ => ?_
      simp only [List.length_map] at hj
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem?_eq_getElem hj, Option.elim_some]
      exact hw _ (List.getElem_mem hj)
    rw [hmap, zip_ofFn_sum]
    rfl

private theorem evalSPCircuitStep_exact (Δ : ℕ) {n : ℕ} (C : SPCircuit ℚ n) (xs : List ℕ) :
    ∀ (k : ℕ), k ≤ C.size →
      let st := (C.code.1.take k).foldl (evalSPCircuitStep Δ)
        ((List.range n).map fun i => (xs.getD i 0 : ℚ), List.replicate n 0)
      let fullVal := evalCode (sigmaPiInterpretation ℚ) 0
        (List.ofFn fun i : Fin n => (xs.getD i.val 0 : ℚ)) C.code.1
      let fullPd := rawProductDepthTable n C.code.1
      st.1.length = n + k ∧ st.2.length = n + k ∧
      (∀ u < n + k, st.2.getD u 0 = fullPd.getD u 0) ∧
      (∀ u < n + k, fullPd.getD u 0 ≤ Δ → st.1.getD u 0 = fullVal.getD u 0) := by
  have hcodeLen : C.code.1.length = C.size := Circuit.length_code_fst C
  have hfullPd : ∀ m,
      rawProductDepthTable n (C.code.1.take m) <+: rawProductDepthTable n C.code.1 := fun m => by
    conv_rhs => rw [← List.take_append_drop m C.code.1]
    exact rawProductDepthTable_prefix n _ _
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp, by simp, fun u hu => ?_, fun u hu _ => ?_⟩
    · obtain ⟨_, ht⟩ := hfullPd 0
      exact (ht ▸ List.getD_append _ _ _ _ (by simp [rawProductDepthTable, Nat.lt_of_lt_of_eq hu
        (Nat.add_zero n)])).symm
    · obtain ⟨_, ht⟩ := prefix_evalCode (sigmaPiInterpretation ℚ) 0
        (List.ofFn fun i : Fin n => (xs.getD i.val 0 : ℚ)) C.code.1
      rw [← ht, List.getD_append _ _ _ _ (by simp [Nat.lt_of_lt_of_eq hu (Nat.add_zero n)])]
      simp [List.getD_eq_getElem?_getD, Nat.lt_of_lt_of_eq hu (Nat.add_zero n)]
  | succ k ih =>
    obtain ⟨hl1, hl2, hpd, hval⟩ := ih (Nat.le_of_succ_le hk)
    have hkt : k < C.code.1.length := by omega
    set g := C.code.1[k]
    set st := (C.code.1.take k).foldl (evalSPCircuitStep Δ)
      ((List.range n).map fun i => (xs.getD i 0 : ℚ), List.replicate n 0) with hst
    have hg_wf := C.isCodeFrom_code.getElem k hkt
    have hwin : ∀ w ∈ g.2, w < n + k := fun w hw => by
      simpa only [Nat.add_zero] using hg_wf.2 w hw
    have hpd_cur : g.2.foldl (fun acc w => max acc (st.2.getD w 0)) 0 + g.1.mulCost =
        (rawProductDepthTable n C.code.1).getD (n + k) 0 := by
      have hlenk : (rawProductDepthTable n (C.code.1.take k)).length = n + k := by
        rw [length_rawProductDepthTable, List.length_take, Nat.min_eq_left hkt.le]
      have harg : ∀ w ∈ g.2, st.2.getD w 0 = (rawProductDepthTable n (C.code.1.take k)).getD w 0 :=
        fun w hw => by
          obtain ⟨_, ht⟩ := hfullPd k
          rw [hpd w (hwin w hw), ← ht, List.getD_append _ _ _ _ (hlenk ▸ hwin w hw)]
      rw [← List.foldl_map, List.map_congr_left harg, List.foldl_map]
      obtain ⟨_, ht⟩ := hfullPd (k + 1)
      rw [List.take_succ_eq_append_getElem hkt, rawProductDepthTable_append_singleton] at ht
      rw [← ht, List.append_assoc, List.singleton_append, ← hlenk, List.getD_append_cons_length]
    rw [List.take_succ_eq_append_getElem hkt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← hst]
    simp only [evalSPCircuitStep]
    refine ⟨by simp [hl1, Nat.add_assoc], by simp [hl2, Nat.add_assoc], fun u hu => ?_,
      fun u hu hpd_u => ?_⟩
    · by_cases huk : u < n + k
      · exact (List.getD_append _ _ _ _ (hl2 ▸ huk)).trans (hpd u huk)
      · obtain rfl : u = n + k := by omega
        rw [← hl2, List.getD_append_cons_length, hl2, hpd_cur]
    · by_cases huk : u < n + k
      · exact (List.getD_append _ _ _ _ (hl1 ▸ huk)).trans (hval u huk hpd_u)
      · obtain rfl : u = n + k := by omega
        rw [← hl1, List.getD_append_cons_length, hl1, hpd_cur, ite_eq_left hpd_u,
          show (evalCode (sigmaPiInterpretation ℚ) 0
              (List.ofFn fun i : Fin n => (xs.getD i.val 0 : ℚ)) C.code.1).getD (n + k) 0 = _ by
            simpa only [List.length_ofFn] using getD_evalCode (sigmaPiInterpretation ℚ) 0
              (List.ofFn fun i : Fin n => (xs.getD i.val 0 : ℚ))
              (by simpa using C.isCodeFrom_code) (List.getElem?_eq_getElem hkt)]
        refine evalSigmaPiGate_eq_interpretation hg_wf.1 fun w hw => hval w (hwin w hw) ?_
        have hle : st.2.getD w 0 ≤ g.2.foldl (fun acc w' => max acc (st.2.getD w' 0)) 0 :=
          (List.foldl_map (g := max) (f := fun w' => st.2.getD w' 0) (init := 0) (l := g.2)) ▸
            List.mem_le_foldl_max (List.mem_map_of_mem hw)
        exact ((hpd w (hwin w hw)) ▸ hle).trans ((Nat.le_add_right _ _).trans (hpd_cur ▸ hpd_u))

/-- Whenever `C.2.productDepth ≤ Δ`, `evalSPCircuitBounded Δ C xs` computes the exact rational
evaluation of `C.2` at `i ↦ (xs.getD i 0 : ℚ)`. -/
theorem evalSPCircuitBounded_eq_eval {Δ : ℕ} {C : Σ n, SPCircuit ℚ n}
    (hΔ : C.2.productDepth ≤ Δ) (xs : List ℕ) :
    evalSPCircuitBounded Δ C xs =
      C.2.eval (sigmaPiInterpretation ℚ) (fun i => (xs.getD i.val 0 : ℚ)) 0 := by
  have hcodeLen : C.2.code.1.length = C.2.size := Circuit.length_code_fst C.2
  have hex := evalSPCircuitStep_exact Δ C.2 xs C.2.size le_rfl
  rw [show C.2.code.1.take C.2.size = C.2.code.1 from List.take_of_length_le hcodeLen.le] at hex
  have hout_eq : C.2.code.2.getD 0 0 = (C.2.outputs 0).toNat := by simp [Circuit.code]
  have hout_lt : (C.2.outputs 0).toNat < C.1 + C.2.size := (C.2.outputs 0).toNat_lt
  have hout_pd : (rawProductDepthTable C.1 C.2.code.1).getD (C.2.outputs 0).toNat 0 ≤ Δ := by
    have hpd_le : (rawProductDepthTable C.1 C.2.code.1).getD (C.2.outputs 0).toNat 0 ≤
        rawProductDepthCode C.1 C.2.code := by
      simp only [rawProductDepthCode, Circuit.code, List.ofFn_succ, List.ofFn_zero,
        List.foldl_cons, List.foldl_nil, Nat.zero_max]
      rfl
    exact hpd_le.trans (by rwa [rawProductDepthCode_code_eq_productDepth])
  rw [evalSPCircuitBounded, hout_eq, hex.2.2.2 _ hout_lt hout_pd, Circuit.eval_eq_getD]

/-! #### Bit-length invariant for `evalSPCircuitBounded Δ` -/

private def opDenProd : SigmaPiOp ℚ → ℕ
  | .const a => a.den
  | .add _ c => ∏ j, (c j).den
  | .mul _ => 1

private def circuitDenProd (gates : List (SigmaPiOp ℚ × List ℕ)) : ℕ :=
  (gates.map fun g => opDenProd g.1).prod

private theorem opDenProd_pos (op : SigmaPiOp ℚ) : 0 < opDenProd op := by
  cases op with
  | const a => exact a.den_pos
  | add _ c => exact Finset.prod_pos fun j _ => (c j).den_pos
  | mul _ => exact Nat.one_pos

private theorem circuitDenProd_pos (gates : List (SigmaPiOp ℚ × List ℕ)) :
    0 < circuitDenProd gates := by
  unfold circuitDenProd
  induction gates with
  | nil => simp
  | cons g rest ih => exact Nat.mul_pos (opDenProd_pos g.1) ih

private theorem opDenProd_le_two_pow (op : SigmaPiOp ℚ) :
    opDenProd op ≤ 2 ^ (SigmaPiOp.encoding encRat op).length := by
  cases op with
  | const a =>
    refine (den_lt_two_pow_length_encRat a).le.trans (Nat.pow_le_pow_right two_pos ?_)
    simp [SigmaPiOp.encoding, SigmaPiOp.equivSum]
  | mul _ => exact Nat.one_le_two_pow
  | add m c =>
    have h1 : ∏ j : Fin m, (c j).den ≤ 2 ^ ∑ j : Fin m, ((encRat (c j)).length + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun j _ =>
        (den_lt_two_pow_length_encRat (c j)).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
    exact h1.trans (Nat.pow_le_pow_right two_pos
      ((sum_length_encRat_le_encList c).trans (by simp [SigmaPiOp.encoding, SigmaPiOp.equivSum])))

private theorem circuitDenProd_le_two_pow {n : ℕ} (C : SPCircuit ℚ n) :
    circuitDenProd C.code.1 ≤ 2 ^ (encRatSPCircuit ⟨n, C⟩).length := by
  have h1 : ∀ gates : List (SigmaPiOp ℚ × List ℕ),
      circuitDenProd gates ≤
        2 ^ (encList (Circuit.encGate (SigmaPiOp.encoding encRat)) gates).length := fun gates => by
    induction gates with
    | nil => simp [circuitDenProd]
    | cons g rest ih =>
      simp only [circuitDenProd, List.map_cons, List.prod_cons, encList_cons, List.length_append,
        length_delimit, pow_add]
      have hg : opDenProd g.1 ≤
          2 ^ (2 * (Circuit.encGate (SigmaPiOp.encoding encRat) g).length + 1) := by
        refine (opDenProd_le_two_pow g.1).trans (Nat.pow_le_pow_right two_pos ?_)
        have hleft := length_le_encProd_left (SigmaPiOp.encoding encRat) (encList encNat) g
        change (SigmaPiOp.encoding encRat g.1).length ≤ _ at hleft ⊢
        change _ ≤ 2 * (encProd (SigmaPiOp.encoding encRat) (encList encNat) g).length + 1
        omega
      exact Nat.mul_le_mul hg ih
  refine (h1 C.code.1).trans (Nat.pow_le_pow_right two_pos ?_)
  rw [encRatSPCircuit, Circuit.encCircuit_apply, length_encProd, Circuit.encCode, length_encProd]
  dsimp only
  omega

private def depthExp (W S : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g + 1
  | r + 1, g => W * depthExp W S r S + (g + 1)

private theorem depthExp_mono_g {W S r g₁ g₂ : ℕ} (h : g₁ ≤ g₂) :
    depthExp W S r g₁ ≤ depthExp W S r g₂ := by
  cases r <;> simp only [depthExp] <;> omega

private theorem depthExp_mono_r {W S g r₁ r₂ : ℕ} (hW : 1 ≤ W) (hg : g ≤ S) (h : r₁ ≤ r₂) :
    depthExp W S r₁ g ≤ depthExp W S r₂ g := by
  induction h with
  | refl => exact le_rfl
  | @step r _ ih =>
    refine ih.trans ?_
    have h1 : depthExp W S r g ≤ depthExp W S r S := depthExp_mono_g hg
    simp only [depthExp]
    have h2 : depthExp W S r S ≤ W * depthExp W S r S := Nat.le_mul_of_pos_left _ hW
    omega

private theorem depthExp_le_pow {W S : ℕ} (hW : 1 ≤ W) :
    ∀ r : ℕ, depthExp W S r S ≤ (W + 1) ^ r * (S + 1)
  | 0 => by simp [depthExp]
  | r + 1 => by
    have ih := depthExp_le_pow (S := S) hW r
    have h1 : S + 1 ≤ (W + 1) ^ r * (S + 1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    simp only [depthExp, pow_succ']
    nlinarith

private theorem spCircuit_gate_bounds {n : ℕ} (C : SPCircuit ℚ n) (B : ℕ) :
    let L := (encRatSPCircuit ⟨n, C⟩).length
    let A := 2 ^ (L + B + 2)
    ∀ g ∈ C.code.1,
      g.2.length ≤ max L 1 ∧
      (∀ a : ℚ, g.1 = .const a → a.num.natAbs ≤ A) ∧
      (∀ m (c : Fin m → ℚ), g.1 = .add m c → ∀ j, (c j).num.natAbs ≤ A) ∧
      opDenProd g.1 ∣ circuitDenProd C.code.1 := by
  intro L A g hg
  have hlistL : (encList (Circuit.encGate (SigmaPiOp.encoding encRat)) C.code.1).length ≤ L := by
    change _ ≤ (encRatSPCircuit ⟨n, C⟩).length
    rw [encRatSPCircuit, Circuit.encCircuit_apply, length_encProd, Circuit.encCode, length_encProd]
    dsimp only
    omega
  have hgateL : (Circuit.encGate (SigmaPiOp.encoding encRat) g).length ≤ L :=
    (SizedListEncoding.length_elem_le (encA := Circuit.encGate (SigmaPiOp.encoding encRat))
      (encL := encList _) C.code.1 g hg).trans hlistL
  have hge : (SigmaPiOp.encoding encRat g.1).length ≤ L :=
    (length_le_encProd_left _ _ g).trans hgateL
  refine ⟨?_, fun a ha => ?_, fun m c hc j => ?_, List.dvd_prod (List.mem_map.2 ⟨g, hg, rfl⟩)⟩
  · exact ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) g.2).trans
      ((length_le_encProd_right _ _ g).trans hgateL)).trans (le_max_left _ _)
  · rw [ha] at hge
    have h1 : (encRat a).length ≤ L := by
      simp only [SigmaPiOp.encoding, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
        SigmaPiOp.equivSum, Equiv.coe_fn_mk, encSum_inr, List.length_cons] at hge; omega
    exact (natAbs_num_lt_two_pow_length_encRat a).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  · rw [hc] at hge
    have h1 : (encRat (c j)).length ≤ (encList encRat (List.ofFn c)).length :=
      SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) _ _
        (List.mem_ofFn.2 ⟨j, rfl⟩)
    have h2 : (encList encRat (List.ofFn c)).length ≤ L := by
      simp only [SigmaPiOp.encoding, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
        SigmaPiOp.equivSum, Equiv.coe_fn_mk, encSum_inl, List.length_cons] at hge; omega
    exact (natAbs_num_lt_two_pow_length_encRat (c j)).le.trans
      (Nat.pow_le_pow_right two_pos (by omega))

private theorem rat_den_sum_common_dvd {m : ℕ} (c v : Fin m → ℚ) (R : ℕ)
    (hv : ∀ j, (v j).den ∣ R) :
    (∑ j : Fin m, c j * v j).den ∣ (∏ j : Fin m, (c j).den) * R := by
  have h : ∀ s : Finset (Fin m), (∑ j ∈ s, c j * v j).den ∣ (∏ j ∈ s, (c j).den) * R := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      have hterm : (c j * v j).den ∣ (c j).den * R :=
        (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul_left _ (hv j))
      exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd
        (hterm.trans (by rw [mul_assoc, mul_left_comm]; exact dvd_mul_left _ _))
        (ih.trans (by rw [mul_assoc]; exact dvd_mul_left _ _)))
  exact h Finset.univ

private theorem evalSPCircuitStep_bound_add {W S A D₀ pd k m : ℕ} (hmW : m ≤ W)
    {vals : List ℚ} {ws : List ℕ} (hgm : ws.length = m) (c : Fin m → ℚ)
    (hcA : ∀ j, (c j).num.natAbs ≤ A) (hcdvd : ∏ j : Fin m, (c j).den ∣ D₀)
    (hv : ∀ j : Fin m,
      let v := vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0
      v.den ∣ D₀ ^ depthExp W S pd k ∧ |v| ≤ ((W * A : ℕ) : ℚ) ^ depthExp W S pd k) :
    (evalSigmaPiGate vals (.add m c) ws).den ∣ D₀ ^ depthExp W S pd (k + 1) ∧
    |evalSigmaPiGate vals (.add m c) ws| ≤ ((W * A : ℕ) : ℚ) ^ depthExp W S pd (k + 1) := by
  have hsum_eq : evalSigmaPiGate vals (.add m c) ws =
      ∑ j : Fin m, c j * vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0 := by
    simp only [evalSigmaPiGate]
    have hmap : ws.map (fun w => vals.getD w 0) =
        List.ofFn fun j : Fin m => vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0 :=
      List.ext_getElem (by simp [hgm]) fun i hi _ => by simp
    rw [hmap, zip_ofFn_sum]
  have hstep_exp : depthExp W S pd k + 1 = depthExp W S pd (k + 1) := by
    cases pd with
    | zero => simp [depthExp]
    | succ _ => simp [depthExp]; omega
  rw [hsum_eq, ← hstep_exp, pow_succ', pow_succ']
  refine ⟨(rat_den_sum_common_dvd c _ _ fun j => (hv j).1).trans (Nat.mul_dvd_mul_right hcdvd _),
    ?_⟩
  calc |∑ j : Fin m, c j * vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0|
      ≤ ∑ j : Fin m, |c j * vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |c j| * |vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0| :=
        Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ ≤ ∑ _j : Fin m, (A : ℚ) * ((W * A : ℕ) : ℚ) ^ depthExp W S pd k :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul ((rat_abs_le_natAbs_num _).trans (by exact_mod_cast hcA j))
            (hv j).2 (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (m : ℚ) * ((A : ℚ) * ((W * A : ℕ) : ℚ) ^ depthExp W S pd k) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (W : ℚ) * ((A : ℚ) * ((W * A : ℕ) : ℚ) ^ depthExp W S pd k) := by
        have hpos : (0 : ℚ) ≤ (A : ℚ) * ((W * A : ℕ) : ℚ) ^ depthExp W S pd k := by positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmW) hpos
    _ = ((W * A : ℕ) : ℚ) * ((W * A : ℕ) : ℚ) ^ depthExp W S pd k := by push_cast; ring

private theorem evalSPCircuitStep_bound_mul {W S A D₀ r k m : ℕ} (hW1 : 1 ≤ W) (hA1 : 1 ≤ A)
    (hmW : m ≤ W) {vals : List ℚ} {ws : List ℕ} (hgm : ws.length = m)
    (hv : ∀ j : Fin m,
      let v := vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0
      v.den ∣ D₀ ^ depthExp W S r S ∧ |v| ≤ ((W * A : ℕ) : ℚ) ^ depthExp W S r S) :
    (evalSigmaPiGate vals (.mul m) ws).den ∣ D₀ ^ depthExp W S (r + 1) (k + 1) ∧
    |evalSigmaPiGate vals (.mul m) ws| ≤ ((W * A : ℕ) : ℚ) ^ depthExp W S (r + 1) (k + 1) := by
  have hprod_eq : evalSigmaPiGate vals (.mul m) ws =
      ∏ j : Fin m, vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0 := by
    simp only [evalSigmaPiGate]
    have hmap : ws.map (fun w => vals.getD w 0) =
        List.ofFn fun j : Fin m => vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0 :=
      List.ext_getElem (by simp [hgm]) fun i hi _ => by simp
    rw [hmap, List.prod_ofFn]
  have hexp_le : m * depthExp W S r S ≤ depthExp W S (r + 1) (k + 1) := by
    simp only [depthExp]
    exact (Nat.mul_le_mul_right _ hmW).trans (Nat.le_add_right _ _)
  rw [hprod_eq]
  refine ⟨?_, ?_⟩
  · calc (∏ j : Fin m, vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0).den
        ∣ ∏ j : Fin m, (vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0).den :=
          rat_den_finset_prod_dvd_prod _ _
      _ ∣ ∏ _j : Fin m, D₀ ^ depthExp W S r S :=
          Finset.prod_dvd_prod_of_dvd _ _ fun j _ => (hv j).1
      _ = D₀ ^ (m * depthExp W S r S) := by simp [Finset.prod_const, ← pow_mul, Nat.mul_comm]
      _ ∣ D₀ ^ depthExp W S (r + 1) (k + 1) := pow_dvd_pow D₀ hexp_le
  · rw [Finset.abs_prod]
    calc ∏ j : Fin m, |vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0|
        ≤ ∏ _j : Fin m, ((W * A : ℕ) : ℚ) ^ depthExp W S r S :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => (hv j).2
      _ = ((W * A : ℕ) : ℚ) ^ (m * depthExp W S r S) := by
          simp [Finset.prod_const, ← pow_mul, Nat.mul_comm]
      _ ≤ ((W * A : ℕ) : ℚ) ^ depthExp W S (r + 1) (k + 1) :=
          pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos hW1 hA1) hexp_le

private theorem evalSPCircuitStep_bound_gate {Δ n W S A D₀ k : ℕ} (hW1 : 1 ≤ W) (hA1 : 1 ≤ A)
    (hkS : k ≤ S) {st : List ℚ × List ℕ} {g : SigmaPiOp ℚ × List ℕ}
    (hg_len : g.2.length ≤ W) (hg_ar : g.2.length = g.1.arity) (hg_in : ∀ w ∈ g.2, w < n + k)
    (hconst : ∀ a : ℚ, g.1 = .const a → a.num.natAbs ≤ A)
    (haddc : ∀ m (c : Fin m → ℚ), g.1 = .add m c → ∀ j, (c j).num.natAbs ≤ A)
    (hop_dvd : opDenProd g.1 ∣ D₀)
    (hu_inv : ∀ u < n + k,
      let r := st.2.getD u 0
      if r ≤ Δ then
        (st.1.getD u 0).den ∣ D₀ ^ depthExp W S r k ∧
        |st.1.getD u 0| ≤ ((W * A : ℕ) : ℚ) ^ depthExp W S r k
      else st.1.getD u 0 = 0) :
    let pd := g.2.foldl (fun acc w => max acc (st.2.getD w 0)) 0 + g.1.mulCost
    pd ≤ Δ →
      (evalSigmaPiGate st.1 g.1 g.2).den ∣ D₀ ^ depthExp W S pd (k + 1) ∧
      |evalSigmaPiGate st.1 g.1 g.2| ≤ ((W * A : ℕ) : ℚ) ^ depthExp W S pd (k + 1) := by
  intro pd hpdΔ
  have harg_le : ∀ w ∈ g.2, st.2.getD w 0 + g.1.mulCost ≤ pd := fun w hw => by
    have h1 : st.2.getD w 0 ≤ g.2.foldl (fun acc w' => max acc (st.2.getD w' 0)) 0 := by
      rw [← List.foldl_map]; exact List.mem_le_foldl_max (List.mem_map_of_mem hw)
    omega
  cases hop : g.1 with
  | const a =>
    have hge1 : 1 ≤ depthExp W S pd (k + 1) := by
      cases pd with
      | zero => simp [depthExp]
      | succ _ => simp [depthExp]; omega
    have hdvd : a.den ∣ D₀ := by rwa [hop, opDenProd] at hop_dvd
    have habs : |a| ≤ ((W * A : ℕ) : ℚ) := (rat_abs_le_natAbs_num a).trans
      (by exact_mod_cast (hconst a hop).trans (Nat.le_mul_of_pos_left _ hW1))
    exact ⟨hdvd.trans (dvd_pow_self D₀ (by omega)),
      habs.trans (le_self_pow₀ (by exact_mod_cast Nat.mul_pos hW1 hA1) (by omega))⟩
  | add m c =>
    have hgm : g.2.length = m := by simpa [hop] using hg_ar
    refine evalSPCircuitStep_bound_add (hgm ▸ hg_len) hgm c (haddc m c hop)
      (by rwa [hop, opDenProd] at hop_dvd) fun j => ?_
    set w := g.2[j.val]'(hgm ▸ j.isLt)
    have hwmem : w ∈ g.2 := List.getElem_mem _
    have hwr : st.2.getD w 0 ≤ pd := by
      have h1 := harg_le w hwmem
      simp only [hop, SigmaPiOp.mulCost, Nat.add_zero] at h1
      exact h1
    have hinv_w := hu_inv w (hg_in w hwmem)
    dsimp only at hinv_w
    rw [ite_eq_left (hwr.trans hpdΔ)] at hinv_w
    have hmono := depthExp_mono_r hW1 hkS hwr
    exact ⟨hinv_w.1.trans (pow_dvd_pow D₀ hmono),
      hinv_w.2.trans (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos hW1 hA1) hmono)⟩
  | mul m =>
    have hgm : g.2.length = m := by simpa [hop] using hg_ar
    have hcost1 : g.1.mulCost = 1 := by simp [hop]
    have hpd_pos : 1 ≤ pd := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pd ≠ 0)
    rw [hr]
    refine evalSPCircuitStep_bound_mul hW1 hA1 (hgm ▸ hg_len) hgm fun j => ?_
    set w := g.2[j.val]'(hgm ▸ j.isLt)
    have hwmem : w ∈ g.2 := List.getElem_mem _
    have hwr : st.2.getD w 0 ≤ r := by
      have h1 := harg_le w hwmem
      simp only [hop, SigmaPiOp.mulCost] at h1
      omega
    have hinv_w := hu_inv w (hg_in w hwmem)
    dsimp only at hinv_w
    rw [ite_eq_left (by omega : st.2.getD w 0 ≤ Δ)] at hinv_w
    have hmono := (depthExp_mono_r hW1 hkS hwr).trans
      (depthExp_mono_g (W := W) (S := S) (r := r) hkS)
    exact ⟨hinv_w.1.trans (pow_dvd_pow D₀ hmono),
      hinv_w.2.trans (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos hW1 hA1) hmono)⟩

private theorem evalSPCircuitStep_bound (Δ : ℕ) {n : ℕ} (C : SPCircuit ℚ n) (xs : List ℕ) :
    let L := (encRatSPCircuit ⟨n, C⟩).length
    let B := (encList encNat xs).length
    let W := max L 1
    let A := 2 ^ (L + B + 2)
    let D₀ := circuitDenProd C.code.1
    ∀ (k : ℕ), k ≤ C.size →
      let st := (C.code.1.take k).foldl (evalSPCircuitStep Δ)
        ((List.range n).map fun i => (xs.getD i 0 : ℚ), List.replicate n 0)
      st.1.length = n + k ∧ st.2.length = n + k ∧
      (∀ d ∈ st.2, d ≤ k) ∧
      ∀ u < n + k,
        let r := st.2.getD u 0
        if r ≤ Δ then
          (st.1.getD u 0).den ∣ D₀ ^ depthExp W C.size r k ∧
          |st.1.getD u 0| ≤ ((W * A : ℕ) : ℚ) ^ depthExp W C.size r k
        else st.1.getD u 0 = 0 := by
  intro L B W A D₀
  have hW1 : 1 ≤ W := le_max_right _ _
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hcodeLen : C.code.1.length = C.size := Circuit.length_code_fst C
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp, by simp, by simp, fun u hu => ?_⟩
    have hun : u < n := by omega
    simp only [List.take_zero, List.foldl_nil,
      show (List.replicate n 0).getD u 0 = 0 by simp [List.getD_eq_getElem?_getD, hun],
      Nat.zero_le, ↓reduceIte, depthExp, Nat.zero_add, pow_one,
      show ((List.range n).map fun i => (xs.getD i 0 : ℚ)).getD u 0 = (xs.getD u 0 : ℚ) by
        simp [List.getD_eq_getElem?_getD, hun]]
    refine ⟨by simp, ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (getD_le_two_pow_length_encList xs u).trans
      ((Nat.pow_le_pow_right two_pos (by omega : B ≤ L + B + 2)).trans
        (Nat.le_mul_of_pos_left _ hW1))
  | succ k ih =>
    obtain ⟨hl1, hl2, hpd_le, hu_inv⟩ := ih (Nat.le_of_succ_le hk)
    have hkt : k < C.code.1.length := by omega
    set g := C.code.1[k]
    have hg_wf := C.isCodeFrom_code.getElem k hkt
    set st := (C.code.1.take k).foldl (evalSPCircuitStep Δ)
      ((List.range n).map fun i => (xs.getD i 0 : ℚ), List.replicate n 0) with hst
    rw [List.take_succ_eq_append_getElem hkt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← hst]
    dsimp only [evalSPCircuitStep]
    set pd := g.2.foldl (fun acc w => max acc (st.2.getD w 0)) 0 + g.1.mulCost
    have hpd_bound : pd ≤ k + 1 := by
      have hmax : (g.2.map fun w => st.2.getD w 0).foldl max 0 ≤ k :=
        List.foldl_max_le (Nat.zero_le _)
          (List.forall_mem_map.2 fun w _ => List.getD_le_of_forall_le hpd_le w)
      rw [List.foldl_map] at hmax
      have := SigmaPiOp.mulCost_le_one g.1; omega
    refine ⟨by simp [hl1, Nat.add_assoc], by simp [hl2, Nat.add_assoc],
      fun d hd => (List.mem_append.1 hd).elim (fun h => (hpd_le d h).trans (Nat.le_succ k))
        fun h => (List.mem_singleton.1 h) ▸ hpd_bound, fun u hu => ?_⟩
    by_cases huk : u < n + k
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      have hprev := hu_inv u huk
      dsimp only at hprev
      split_ifs with hr
      · rw [ite_eq_left hr] at hprev
        have hmono := depthExp_mono_g (W := W) (S := C.size) (r := st.2.getD u 0) (Nat.le_succ k)
        exact ⟨hprev.1.trans (pow_dvd_pow D₀ hmono),
          hprev.2.trans (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos hW1 hA1) hmono)⟩
      · rwa [ite_eq_right hr] at hprev
    · obtain rfl : u = n + k := by omega
      rw [← hl2, List.getD_append_cons_length, hl2, ← hl1, List.getD_append_cons_length]
      split_ifs with hpdΔ
      · obtain ⟨hg_len, hc1, hc2, hdvd⟩ := spCircuit_gate_bounds C B g (List.getElem_mem hkt)
        exact evalSPCircuitStep_bound_gate hW1 hA1 (Nat.le_of_succ_le hk) hg_len hg_wf.1
          (fun w hw => by have := hg_wf.2 w hw; omega) hc1 hc2 hdvd hu_inv hpdΔ
      · rfl

private theorem computableInPolyTime_evalSigmaPiGate :
    ComputableInPolyTime (fun p : List ℚ × (SigmaPiOp ℚ × List ℕ) =>
      evalSigmaPiGate p.1 p.2.1 p.2.2)
      (encProd (encList encRat) (Circuit.encGate (SigmaPiOp.encoding encRat))) encRat := by
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  let encIn := encProd (encList encRat) encG
  let encOpRaw := encSum (encList encRat) (encSum encNat encRat)
  have hraw : ComputableInPolyTime (fun p : List ℚ × (SigmaPiOp ℚ × List ℕ) =>
      SigmaPiOp.equivSum p.2.1) encIn encOpRaw :=
    (snd (encList encRat) encG).fst'.of_enc_eq fun _ => rfl
  have hvals : ComputableInPolyTime (fun p : List ℚ × (SigmaPiOp ℚ × List ℕ) =>
      p.2.2.map fun w => p.1.getD w 0) encIn (encList encRat) :=
    mapWithInput (encA := encNat) (snd (encList encRat) encG).snd'
      (listGetD_binary 0 (encA := encRat) (encL := encList encRat)
        (fst encIn encNat).fst' (snd encIn encNat))
  have hadd : ComputableInPolyTime
      (fun q : (List ℚ × (SigmaPiOp ℚ × List ℕ)) × List ℚ =>
        ((q.2.zip (q.1.2.2.map fun w => q.1.1.getD w 0)).map fun p => p.1 * p.2).sum)
      (encProd encIn (encList encRat)) encRat := by
    have hzip := (ComputableInPolyTime.zip encRat encRat).comp
      ((snd encIn (encList encRat)).prod (hvals.comp (fst encIn (encList encRat))))
    exact rat_sum.comp ((ComputableInPolyTime.map rat_mul).comp hzip)
  have hmul : ComputableInPolyTime
      (fun q : (List ℚ × (SigmaPiOp ℚ × List ℕ)) × ℕ =>
        (q.1.2.2.map fun w => q.1.1.getD w 0).prod) (encProd encIn encNat) encRat :=
    computableInPolyTime_rat_prod.comp (hvals.comp (fst encIn encNat))
  have hconst : ComputableInPolyTime
      (fun q : (List ℚ × (SigmaPiOp ℚ × List ℕ)) × ℚ => q.2) (encProd encIn encRat) encRat :=
    snd encIn encRat
  refine (sum3ElimWithInput hraw hadd hmul hconst).of_enc_eq ?_
  rintro ⟨vals, op, ws⟩
  cases op <;> simp [SigmaPiOp.equivSum, evalSigmaPiGate]

private theorem computableInPolyTime_evalSPCircuitStep (Δ : ℕ) :
    ComputableInPolyTime
      (fun p : (List ℚ × List ℕ) × (SigmaPiOp ℚ × List ℕ) => evalSPCircuitStep Δ p.1 p.2)
      (encProd (encProd (encList encRat) (encList encUnary))
        (Circuit.encGate (SigmaPiOp.encoding encRat)))
      (encProd (encList encRat) (encList encUnary)) := by
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  let encSt := encProd (encList encRat) (encList encUnary)
  let encIn := encProd encSt encG
  have hpdvals : ComputableInPolyTime
      (fun p : (List ℚ × List ℕ) × (SigmaPiOp ℚ × List ℕ) => p.2.2.map fun w => p.1.2.getD w 0)
      encIn (encList encUnary) :=
    mapWithInput (encA := encNat) (snd encSt encG).snd'
      (listGetD_binary 0 (encA := encUnary) (encL := encList encUnary)
        (fst encIn encNat).fst'.snd' (snd encIn encNat))
  have hmax : ComputableInPolyTime
      (fun p : (List ℚ × List ℕ) × (SigmaPiOp ℚ × List ℕ) =>
        p.2.2.foldl (fun acc w => max acc (p.1.2.getD w 0)) 0) encIn encUnary := by
    simpa only [Function.comp_def, List.foldl_map] using (unary_foldl_max 0).comp hpdvals
  have hpd : ComputableInPolyTime
      (fun p : (List ℚ × List ℕ) × (SigmaPiOp ℚ × List ℕ) =>
        p.2.2.foldl (fun acc w => max acc (p.1.2.getD w 0)) 0 + p.2.1.mulCost) encIn encUnary :=
    unary_add' hmax (computableInPolyTime_mulCost.comp (snd encSt encG).fst')
  have hgate : ComputableInPolyTime
      (fun p : (List ℚ × List ℕ) × (SigmaPiOp ℚ × List ℕ) =>
        evalSigmaPiGate p.1.1 p.2.1 p.2.2) encIn encRat :=
    computableInPolyTime_evalSigmaPiGate.comp ((fst encSt encG).fst'.prod (snd encSt encG))
  have hv : ComputableInPolyTime
      (fun p : (List ℚ × List ℕ) × (SigmaPiOp ℚ × List ℕ) =>
        if p.2.2.foldl (fun acc w => max acc (p.1.2.getD w 0)) 0 + p.2.1.mulCost ≤ Δ then
          evalSigmaPiGate p.1.1 p.2.1 p.2.2
        else 0) encIn encRat :=
    ((unary_le' hpd (const Δ)).ite' hgate (const (encOut := encRat) 0)).of_enc_eq fun p => by simp
  unfold evalSPCircuitStep
  exact (listAppend' (fst encSt encG).fst' (cons' hv (const []))).prod
    (listAppend' (fst encSt encG).snd' (cons' hpd (const [])))

private theorem length_encState_evalSPCircuitStep_le (Δ : ℕ)
    (p : (Σ n, SPCircuit ℚ n) × List ℕ) {k : ℕ} (hk : k ≤ p.1.2.size) :
    let L := (encRatSPCircuit p.1).length
    let B := (encList encNat p.2).length
    let E := (L + 2) ^ (Δ + 1)
    let st := (p.1.2.code.1.take k).foldl (evalSPCircuitStep Δ)
      ((List.range p.1.1).map fun i => (p.2.getD i 0 : ℚ), List.replicate p.1.1 0)
    (encProd (encList encRat) (encList encUnary) st).length ≤
      2 * (2 * L * (2 * (2 * ((3 * L + B + 4) * E + 1) + (L * E + 1) + 3) + 1)) + 1 +
        2 * L * (2 * L + 1) := by
  dsimp only
  set L := (encRatSPCircuit p.1).length
  set B := (encList encNat p.2).length
  set W := max L 1
  set A := 2 ^ (L + B + 2)
  set D₀ := circuitDenProd p.1.2.code.1
  set E := (L + 2) ^ (Δ + 1)
  have hnL : p.1.1 ≤ L := Circuit.le_length_encCircuit _ p.1
  have hsL : p.1.2.size ≤ L := Circuit.size_le_length_encCircuit _ p.1
  obtain ⟨hl1, hl2, hpd_le, hu_inv⟩ := evalSPCircuitStep_bound Δ p.1.2 p.2 k hk
  set st := (p.1.2.code.1.take k).foldl (evalSPCircuitStep Δ)
    ((List.range p.1.1).map fun i => (p.2.getD i 0 : ℚ), List.replicate p.1.1 0)
  have hW1 : 1 ≤ W := le_max_right _ _
  have hD0_le : D₀ ≤ 2 ^ L := circuitDenProd_le_two_pow p.1.2
  have hWA : W * A ≤ 2 ^ (2 * L + B + 3) := by
    have hW_pow : W ≤ 2 ^ (L + 1) := max_le
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ L)))
      Nat.one_le_two_pow
    exact (Nat.mul_le_mul_right _ hW_pow).trans_eq (by rw [← pow_add]; ring_nf)
  have hE_ge : ∀ r ≤ Δ, depthExp W p.1.2.size r k ≤ E := fun r hr =>
    (((depthExp_mono_r hW1 hk hr).trans (depthExp_mono_g (r := Δ) hk)).trans
      (depthExp_le_pow (S := p.1.2.size) hW1 Δ)).trans
      ((Nat.mul_le_mul (Nat.pow_le_pow_left (by dsimp only [W]; omega) Δ) (by omega)).trans
        (pow_succ (L + 2) Δ).symm.le)
  have hst1 : (encList encRat st.1).length ≤
      2 * L * (2 * (2 * ((3 * L + B + 4) * E + 1) + (L * E + 1) + 3) + 1) := by
    refine length_encList_le_mul encRat (by omega) fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hv
    rw [show st.1[u] = st.1.getD u 0 from (List.getD_eq_getElem _ _ hu).symm]
    have hinv_u := hu_inv u (by omega)
    dsimp only at hinv_u
    split_ifs at hinv_u with hr
    · have hdep := hE_ge _ hr
      have hvden : (st.1.getD u 0).den ≤ 2 ^ (L * E) :=
        ((Nat.le_of_dvd (pow_pos (circuitDenProd_pos _) _) hinv_u.1).trans
          (Nat.pow_le_pow_left hD0_le _)).trans (by
            rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left L hdep))
      have hvabs : |st.1.getD u 0| ≤ ((2 ^ ((2 * L + B + 3) * E) : ℕ) : ℚ) :=
        hinv_u.2.trans (by
          exact_mod_cast ((Nat.pow_le_pow_left hWA _).trans_eq (pow_mul 2 _ _).symm).trans
            (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hdep)))
      have hlenv := length_encRat_le_of_abs_den (st.1.getD u 0) hvabs hvden
      have hsum_le : (2 * L + B + 3) * E + L * E ≤ (3 * L + B + 4) * E := by
        rw [← add_mul]; exact Nat.mul_le_mul_right E (by omega)
      omega
    · rw [hinv_u, length_encRat]; norm_num; omega
  have hst2 : (encList encUnary st.2).length ≤ 2 * L * (2 * L + 1) :=
    length_encList_unary_le (by omega) fun d hd => (hpd_le d hd).trans (hk.trans hsL)
  rw [length_encProd]
  omega

/-- **Polynomial-time bounded-depth evaluation of rational `SPCircuit`s:** for every fixed
product-depth bound `Δ`, `evalSPCircuitBounded Δ` runs in deterministic polynomial time across
all encoded `(C, xs)` pairs. -/
theorem computableInPolyTime_evalSPCircuitBounded (Δ : ℕ) :
    ComputableInPolyTime (fun p : (Σ n, SPCircuit ℚ n) × List ℕ =>
      evalSPCircuitBounded Δ p.1 p.2) encRatSPCircuitInput encRat := by
  have hview := (Circuit.computableInPolyTime_arity_code (σ := sigmaPiSignature ℚ)
    (SigmaPiOp.encoding encRat) 1).comp (fst encRatSPCircuit (encList encNat))
  have hinitVals : ComputableInPolyTime
      (fun p : (Σ n, SPCircuit ℚ n) × List ℕ => (List.range p.1.1).map fun i => (p.2.getD i 0 : ℚ))
      encRatSPCircuitInput (encList encRat) :=
    mapWithInput (encA := encUnary) (f := fun p i => (p.2.getD i 0 : ℚ)) (range.comp hview.fst')
      (rat_natCast.comp (listGetDWithInput (encA := encNat)
        (fst encRatSPCircuitInput encUnary).snd' (snd encRatSPCircuitInput encUnary) 0))
  have hinitPds : ComputableInPolyTime
      (fun p : (Σ n, SPCircuit ℚ n) × List ℕ => List.replicate p.1.1 0)
      encRatSPCircuitInput (encList encUnary) :=
    replicate hview.fst' (const 0)
  have hfold := (foldl_spec hview.snd'.fst' (hinitVals.prod hinitPds)
    (computableInPolyTime_evalSPCircuitStep Δ)
    (invariant := fun p consumed st =>
      st = (p.1.2.code.1.take consumed.length).foldl (evalSPCircuitStep Δ)
        ((List.range p.1.1).map fun i => (p.2.getD i 0 : ℚ), List.replicate p.1.1 0))
    (fun _ => rfl)
    (fun p consumed st g hpre hinv => by
      obtain ⟨rest, hrest⟩ := hpre
      dsimp only [Function.comp_apply] at hrest
      have htake : p.1.2.code.1.take (consumed.length + 1) =
          p.1.2.code.1.take consumed.length ++ [g] := by
        rw [← hrest, List.take_left' (by simp), List.append_assoc, List.take_left]
      rw [List.length_append, List.length_singleton, htake, List.foldl_append, List.foldl_cons,
        List.foldl_nil, hinv])
    (size := fun p =>
      let L := (encRatSPCircuit p.1).length
      let B := (encList encNat p.2).length
      let E := (L + 2) ^ (Δ + 1)
      2 * (2 * L * (2 * (2 * ((3 * L + B + 4) * E + 1) + (L * E + 1) + 3) + 1)) + 1 +
        2 * L * (2 * L + 1))
    (by growth_poly)
    (fun p consumed st hpre hinv => by
      rw [hinv]
      dsimp only [Function.comp_apply] at hpre
      have hk := hpre.length_le
      rw [Circuit.length_code_fst] at hk
      exact length_encState_evalSPCircuitStep_le Δ p hk)).1
  have hout : ComputableInPolyTime (fun p : (Σ n, SPCircuit ℚ n) × List ℕ => p.1.2.code.2.getD 0 0)
      encRatSPCircuitInput encNat :=
    listGetDWithInput (encA := encNat) hview.snd'.snd' (const 0) 0
  exact listGetD_binary 0 (encA := encRat) (encL := encList encRat) hfold.fst' hout

/-! ### Checked boundary examples -/

/-- A dead `mul` gate of product-depth `1` does not affect `evalSPCircuitBounded 0` when the
output wire is an input wire (product-depth `0`). -/
private example :
    let prog : Program (sigmaPiSignature ℚ) 1 1 :=
      Program.empty.gate ⟨.mul 2, ![.input 0, .input 0]⟩
    let C : SPCircuit ℚ 1 := ⟨prog, ![.input 0]⟩
    C.productDepth = 0 ∧ evalSPCircuitBounded 0 ⟨1, C⟩ [7] = 7 := by
  decide

private example :
    let F : SPFormula ℚ 2 := SPFormula.add ![1, -1] ![.input 0, .input 0]
    (SPFormula.toRPN F).length = 3 ∧ F.eval (sigmaPiInterpretation ℚ) ![5, 9] = 0 := by
  refine ⟨by decide, ?_⟩
  simp [SPFormula.add, sigmaPiInterpretation, sigmaPiInterpretationWith, Fin.sum_univ_two]

end Cslib.Circuits.Arithmetic
