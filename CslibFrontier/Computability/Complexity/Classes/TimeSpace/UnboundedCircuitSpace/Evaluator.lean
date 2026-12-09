/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.TreeReduction
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.BlockScanner
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Williams
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.BalancedParameters
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NormalizePoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.FirstHalt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.TreeEval.Ary.Packed.Executable
import CslibFrontier.Computability.TreeEval.Ary.Packed.ParametersSpace
import CslibFrontier.Computability.TreeEval.Ary.Packed.QueryGateSpace
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerOutput
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerPoint
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerQuery
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerZero
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(√(g log g) + log |enc|)`-space evaluation of unbounded-fan-in `{NOT, AND, OR, XOR}` circuits

This module compiles the binary Tree Evaluation reduction (`TreeReduction`) and streaming block
scanner (`BlockScanner`) following [SibgatullinWilliams2026] and [Shalunov2025] through the packed
Cook–Mertz controller (`RawController.Query`, `QueryGate`, `BalancedParameters`) into a native
deterministic multitape Turing machine (`MultiTapeTM`) evaluating any single-output
unbounded-fan-in `{NOT, AND, OR, XOR}` circuit (`Unbounded.extSignature`,
`Unbounded.extInterpretation (modGate 2)`), with **no** bound on gate fan-ins or total wire count.

## Source → Lean mapping

* **Machine & encoding model**: deterministic multitape Turing machines (`MultiTapeTM`,
  `ComputableInTimeAndSpace`, `DSPACE`) over canonical binary encodings
  `encUnboundedXorCircuitValue` (framed `Unbounded.encExtCircuit 1` paired with `encBits` input)
  and `encCircuitValue` (`Cslib.Complexity.CircuitValue`).
* **Gate basis & size parameter**: gate count `g = c.size` over `Unbounded.extSignature` under
  `Unbounded.extInterpretation (modGate 2)` (unbounded-fan-in `{NOT, AND, OR, XOR}` with arbitrary
  fan-in and wire count; constants `false`/`true` as arity-0 `OR`/`AND`), and canonical fan-in-2
  De Morgan `Boolean.signature` for `CircuitValue`.
* **Circuit-evaluation headlines**:
  - `computableInSpace_eval_unboundedXorCircuit`:
    `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)` space evaluation on `MultiTapeTM`
    following [SibgatullinWilliams2026] and [Shalunov2025].
  - `unboundedXorCircuitValue_mem_DSPACE_sqrt`: class-level
    `UnboundedXorCircuitValue ∈ DSPACE encUnboundedXorCircuitValue (fun L => √(L · (⌊log₂ L⌋ + 1)))`
    bound.
  - `computableInSpace_eval_circuitValue` and `circuitValue_mem_DSPACE_sqrt`: fan-in-2 De Morgan
    `CircuitValue` corollaries via logspace gate-remapping `mapDeMorganGatesQM` following
    [Shalunov2025].
* **Scope**: block width (`BalancedParameters.blockWidth`), packed Cook–Mertz parameters
  (`RawController.Query`), and `QueryMachine` constants are formalization choices; this module
  handles `{NOT, AND, OR, XOR}` and De Morgan circuits (not arbitrary non-commutative unbounded
  gates or general RAM models).

## Main results

* `Cslib.Complexity.UnboundedCircuitSpace.computableInSpace_eval_unboundedXorCircuit`:
  evaluates any `g`-gate `{NOT, AND, OR, XOR}` circuit on `MultiTapeTM` in deterministic space
  `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)`.
* `Cslib.Complexity.UnboundedCircuitSpace.unboundedXorCircuitValue_mem_DSPACE_sqrt`:
  `UnboundedXorCircuitValue ∈ DSPACE encUnboundedXorCircuitValue (fun L => √(L · (⌊log₂ L⌋ + 1)))`.
* `Cslib.Complexity.UnboundedCircuitSpace.computableInSpace_eval_circuitValue`,
  `Cslib.Complexity.UnboundedCircuitSpace.circuitValue_mem_DSPACE_sqrt`:
  `O(√(g log g) + log |enc|)` and `DSPACE(√(L log L))` corollaries on canonical fan-in-2 De Morgan
  `Cslib.Complexity.CircuitValue`.

## References

* [D. Sibgatullin and R. Williams, *Space-Efficient Simulations Beyond Multitape Turing Machines*,
  ECCC TR26-223, 2026][SibgatullinWilliams2026]
* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*,
  arXiv:2504.20950, 2025][Shalunov2025]
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Complexity
open Cslib.TreeEval.Ary Cslib.TreeEval.Ary.Packed
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open _root_.Turing.MultiTapePTM.BlockComputation

/-! ### 1. Auxiliary `ComputableInSpace` lemmas and `evalBlockStep` congruence -/

private def nodeCoordsStep (ji : ℕ × ℕ) (c : ℕ) : ℕ × ℕ :=
  (if c = 0 then ji.1 else ji.2 - 1, ji.2 - 1)

private theorem nodeCoords_eq_foldl (j : ℕ) (path : List ℕ) :
    nodeCoords j path = path.foldl nodeCoordsStep (j, j) := rfl

private theorem nodeCoords_foldl_le (j : ℕ) (l : List ℕ) (a b : ℕ) (ha : a ≤ j) (hb : b ≤ j) :
    (l.foldl nodeCoordsStep (a, b)).1 ≤ j ∧
    (l.foldl nodeCoordsStep (a, b)).2 ≤ j := by
  induction l generalizing a b with
  | nil => exact ⟨ha, hb⟩
  | cons c rest ih =>
    simp only [List.foldl_cons, nodeCoordsStep]
    exact ih _ _ (by split_ifs <;> omega) (by omega)

private theorem nodeCoords_inSpace :
    ComputableInSpace (fun q : ℕ × List ℕ => nodeCoords q.1 q.2)
      (encProd encNat (encList encNat)) (encProd encNat encNat)
      fun q => (encProd encNat (encList encNat) q).length := by
  let encIn := encProd encNat (encList encNat)
  have hstep : ComputableInSpace (fun q : (ℕ × ℕ) × ℕ => nodeCoordsStep q.1 q.2)
      (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)
      fun q => (encProd (encProd encNat encNat) encNat q).length := by
    have hji := fst (encProd encNat encNat) encNat
    have hc := snd (encProd encNat encNat) encNat
    have hp := budget_natPred hji.snd'
    exact (budget_prod (budget_ite (budget_natIsZero hc) hji.fst' hp) hp).of_enc_eq fun q => by
      by_cases h : q.2 = 0 <;> simp [nodeCoordsStep, h]
  have hstate (q : ℕ × List ℕ) (i : ℕ) (_hi : i ≤ q.2.length) :
      (encProd encNat encNat ((q.2.take i).foldl nodeCoordsStep (q.1, q.1))).length ≤
        2 * (encIn q).length + 1 := by
    obtain ⟨h1, h2⟩ := nodeCoords_foldl_le q.1 (q.2.take i) q.1 q.1 le_rfl le_rfl
    have hl1 := length_encNat_mono h1
    have hl2 := length_encNat_mono h2
    dsimp only [encIn]
    simp only [length_encProd]
    omega
  have hspace (q : ℕ × List ℕ) (i : ℕ) (hi : i < q.2.length) :
      (encProd (encProd encNat encNat) encNat
        ((q.2.take i).foldl nodeCoordsStep (q.1, q.1), q.2[i])).length ≤
        8 * ((encIn q).length + 1) := by
    have hs := hstate q i hi.le
    have he := length_le_encList_of_mem encNat (List.getElem_mem hi)
    dsimp only [encIn] at hs ⊢
    simp only [length_encProd] at hs ⊢
    omega
  have hfold := ComputableInSpace.foldl (step := nodeCoordsStep)
    (Q := fun q => 8 * ((encIn q).length + 1)) (B := fun q => 2 * (encIn q).length + 1)
    (snd encNat (encList encNat))
    (budget_prod (fst encNat (encList encNat)) (fst encNat (encList encNat)))
    hstep hspace hstate
  refine (hfold.weaken (.of_le_linear 16 16 fun q => by
    dsimp only [encIn]
    simp only [length_encProd]
    omega)).of_enc_eq fun q => ?_
  rw [nodeCoords_eq_foldl]

private theorem evalBlockGate_congr_fns (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc₁ acc₂ V₁ V₂ : ℕ → Bool) (out : List Bool) (t : ℕ)
    (ht : t < b) (hacc : ∀ u < b, acc₁ u = acc₂ u) (hV : ∀ u < b, V₁ u = V₂ u) :
    evalBlockGate n gates x b j i acc₁ V₁ out t =
      evalBlockGate n gates x b j i acc₂ V₂ out t := by
  by_cases hv : j * b + t < gates.length
  · simp only [evalBlockGate, hv, ↓reduceDIte]
    have hinit : (if i = 0 then opInit (opKindOfNat gates[j * b + t].1.toNat) else acc₁ t) =
        (if i = 0 then opInit (opKindOfNat gates[j * b + t].1.toNat) else acc₂ t) := by
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, hacc t ht]
    rw [hinit]
    set k := opKindOfNat gates[j * b + t].1.toNat
    have aux : ∀ (ws : List ℕ) (cur : Bool),
        ws.foldl (fun c w =>
          if i = 0 ∧ w < n then opStep k c (x.getD w false)
          else if 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b then
            opStep k c (V₁ (w - (n + (i - 1) * b)))
          else if i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t then
            opStep k c (out.getD (w - (n + j * b)) false)
          else c) cur =
        ws.foldl (fun c w =>
          if i = 0 ∧ w < n then opStep k c (x.getD w false)
          else if 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b then
            opStep k c (V₂ (w - (n + (i - 1) * b)))
          else if i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t then
            opStep k c (out.getD (w - (n + j * b)) false)
          else c) cur := by
      intro ws
      induction ws with
      | nil => intro _; rfl
      | cons w rest ih =>
        intro cur
        simp only [List.foldl_cons]
        have hstep : (if i = 0 ∧ w < n then opStep k cur (x.getD w false)
            else if 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b then
              opStep k cur (V₁ (w - (n + (i - 1) * b)))
            else if i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t then
              opStep k cur (out.getD (w - (n + j * b)) false)
            else cur) =
            (if i = 0 ∧ w < n then opStep k cur (x.getD w false)
            else if 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b then
              opStep k cur (V₂ (w - (n + (i - 1) * b)))
            else if i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t then
              opStep k cur (out.getD (w - (n + j * b)) false)
            else cur) := by
          split_ifs with h1 h2
          · rfl
          · have hu : w - (n + (i - 1) * b) < b := by
              have hmul : i * b = (i - 1) * b + b := by
                cases i with
                | zero => omega
                | succ i' => simp [Nat.add_mul]
              omega
            rw [hV _ hu]
          · rfl
          · rfl
        rw [hstep]
        exact ih _
    exact aux gates[j * b + t].2 _
  · simp only [evalBlockGate, hv, ↓reduceDIte]

private theorem evalBlockPrefix_congr_fns (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc₁ acc₂ V₁ V₂ : ℕ → Bool)
    (hacc : ∀ u < b, acc₁ u = acc₂ u) (hV : ∀ u < b, V₁ u = V₂ u) (len : ℕ) (hlen : len ≤ b) :
    evalBlockPrefix n gates x b j i acc₁ V₁ len =
      evalBlockPrefix n gates x b j i acc₂ V₂ len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [evalBlockPrefix_succ, evalBlockPrefix_succ, ih (by omega),
      evalBlockGate_congr_fns n gates x b j i acc₁ acc₂ V₁ V₂ _ len hlen hacc hV]

private theorem evalBlockStep_congr_fns (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc₁ acc₂ V₁ V₂ : ℕ → Bool)
    (hacc : ∀ u < b, acc₁ u = acc₂ u) (hV : ∀ u < b, V₁ u = V₂ u) :
    evalBlockStep n gates x b j i acc₁ V₁ = evalBlockStep n gates x b j i acc₂ V₂ := by
  funext t
  simp only [evalBlockStep, evalBlockStepList]
  rw [evalBlockPrefix_congr_fns n gates x b j i acc₁ acc₂ V₁ V₂ hacc hV b le_rfl]

/-! ### 2. Leaf chunk-streaming machine (`leafQM`) -/

private structure LeafState where
  alphabet : ℕ
  r : ℕ
  phase : ℕ
  evalSt : BlockEvalState
  remMask : ℕ
  idx : ℕ
  chunks : List ℕ

private enc_structure encLeafState : LeafState where
  alphabet : encNat, r : encNat, phase : encNat, evalSt : encBlockEvalState,
  remMask : encNat, idx : encNat, chunks : (encList encNat)

private def leafInit (p : BlockEvalParams) (alphabet r : ℕ) : LeafState :=
  ⟨alphabet, r, 0, blockEvalInit p, 0, 0, []⟩

private def leafQM : QueryMachine LeafState where
  init := leafInit ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 0
  query s := if s.phase = 0 then blockEvalQM.query s.evalSt else 0
  next q :=
    let s := q.1
    if s.phase = 0 then
      if blockEvalQM.halted s.evalSt then
        { s with phase := 1, remMask := s.evalSt.outMask, idx := 0, chunks := [] }
      else
        { s with evalSt := blockEvalQM.next (s.evalSt, q.2) }
    else if s.idx < s.r then
      let digit := if s.alphabet = 0 then 0 else s.remMask % s.alphabet
      { s with remMask := s.remMask / s.alphabet, idx := s.idx + 1, chunks := s.chunks ++ [digit] }
    else s
  emit _ := []
  halted s := decide (s.phase ≠ 0 ∧ s.r ≤ s.idx)
  finish _ := []

private def leafAnswer (s : LeafState) : RawController.Reply := (1, s.chunks)

attribute [local fun_prop] blockEvalInit_inSpace blockEvalQM_query_inSpace
  blockEvalQM_next_inSpace blockEvalQM_halted_inSpace

private theorem leafInit_inSpace :
    ComputableInSpace (fun q : BlockEvalParams × ℕ × ℕ => leafInit q.1 q.2.1 q.2.2)
      (encProd encBlockEvalParams (encProd encNat encNat)) encLeafState
      fun q => (encProd encBlockEvalParams (encProd encNat encNat) q).length := by
  space [leafInit]

private theorem leafQM_query_inSpace :
    ComputableInSpace leafQM.query encLeafState encNat fun s => (encLeafState s).length := by
  space [leafQM]

private theorem leafQM_next_inSpace :
    ComputableInSpace leafQM.next (QueryMachine.encStateRead encLeafState) encLeafState
      fun p => (QueryMachine.encStateRead encLeafState p).length := by
  space [leafQM]

private theorem leafQM_halted_inSpace :
    ComputableInSpace leafQM.halted encLeafState encBool fun s => (encLeafState s).length := by
  space [leafQM]

private theorem leafAnswer_inSpace :
    ComputableInSpace leafAnswer encLeafState RawController.encReply
      fun s => (encLeafState s).length := by
  space [leafAnswer]

private def leafSpaceBound (paramsLen b alphabet r L : ℕ) : ℕ :=
  16 * blockEvalSpaceBound paramsLen b L + 16 * (encNat alphabet).length + 16 * (encNat r).length +
    4 * (r * (2 * (encNat alphabet).length + 1)) + 64

private theorem leafState_enc_le {alphabet r ph remMask idx paramsLen b L : ℕ}
    {evalSt : BlockEvalState} {chunks : List ℕ}
    (hph : ph ≤ 1) (heval : (encBlockEvalState evalSt).length ≤ blockEvalSpaceBound paramsLen b L)
    (hrem : (encNat remMask).length ≤ b) (hidx : idx ≤ r)
    (hch : (encList encNat chunks).length ≤ r * (2 * (encNat alphabet).length + 1)) :
    (encLeafState ⟨alphabet, r, ph, evalSt, remMask, idx, chunks⟩).length ≤
      leafSpaceBound paramsLen b alphabet r L := by
  have h1 : (encNat ph).length ≤ 1 := by
    rw [length_encNat_eq_size]; exact Nat.size_le.mpr (by omega)
  have h2 := length_encNat_mono hidx
  have hb_le : b ≤ blockEvalSpaceBound paramsLen b L := by dsimp only [blockEvalSpaceBound]; omega
  dsimp only [leafSpaceBound]
  enc_len [encLeafState_apply]

private theorem leafQM_runs {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (p : BlockEvalParams) (alphabet : ℕ) (halph : 0 < alphabet)
    (hn : p.n = n) (hg : p.g = c.size)
    (hcirc : p.circLen = (Unbounded.encExtCircuit 1 ⟨n, c⟩).length)
    (hi0 : p.i = 0) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let B := leafSpaceBound (encBlockEvalParams p).length p.b alphabet p.r w.length
    ∃ T st,
      leafQM.runFrom w (leafInit p alphabet p.r) T = st ∧
      (∀ t < T, leafQM.halted (leafQM.runFrom w (leafInit p alphabet p.r) t) = false) ∧
      leafQM.halted st = true ∧
      (∀ t ≤ T, (encLeafState (leafQM.runFrom w (leafInit p alphabet p.r) t)).length ≤ B) ∧
      ∃ mask < 2 ^ p.b,
        (∀ t : Fin p.b, mask.testBit t.val =
          evalBlockStep n c.code.1 (List.ofFn x) p.b p.j 0 (fun _ => false) (fun _ => false) t) ∧
        st.chunks = List.ofFn fun u : Fin p.r => gridDigit alphabet mask u.val := by
  intro w B
  obtain ⟨T₀, stEnd, hrun₀, hpre₀, hbd₀, hhalt₀, -, hmask_lt, hmask_tb⟩ :=
    blockEvalQM_runs c x p hn hg hcirc
  have hph0 : ∀ t ≤ T₀,
      leafQM.runFrom w (leafInit p alphabet p.r) t =
        ⟨alphabet, p.r, 0, blockEvalQM.runFrom w (blockEvalInit p) t, 0, 0, []⟩ := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.step]
      have hnh_ev : blockEvalQM.halted (blockEvalQM.runFrom w (blockEvalInit p) t) = false :=
        hpre₀ t (by omega)
      simp only [leafQM, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true,
        ↓reduceIte, hnh_ev]
      congr 1
      rw [QueryMachine.runFrom_succ, QueryMachine.step, hnh_ev]
      rfl
  have hst1 : leafQM.runFrom w (leafInit p alphabet p.r) (T₀ + 1) =
      ⟨alphabet, p.r, 1, stEnd, stEnd.outMask, 0, []⟩ := by
    rw [QueryMachine.runFrom_succ, hph0 T₀ le_rfl, hrun₀, QueryMachine.step]
    simp only [leafQM, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true,
      ↓reduceIte, hhalt₀]
  have hph1 : ∀ u ≤ p.r,
      leafQM.runFrom w ⟨alphabet, p.r, 1, stEnd, stEnd.outMask, 0, []⟩ u =
        ⟨alphabet, p.r, 1, stEnd, stEnd.outMask / alphabet ^ u, u,
          List.ofFn fun k : Fin u => gridDigit alphabet stEnd.outMask k.val⟩ := by
    intro u hu
    induction u with
    | zero => simp
    | succ u ih =>
      rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.step]
      have hnh : leafQM.halted ⟨alphabet, p.r, 1, stEnd, stEnd.outMask / alphabet ^ u, u,
          List.ofFn fun k : Fin u => gridDigit alphabet stEnd.outMask k.val⟩ = false := by
        simp only [leafQM, decide_eq_false_iff_not]; omega
      have hlt : u < p.r := by omega
      rw [hnh]
      simp only [Bool.false_eq_true, ↓reduceIte, leafQM, one_ne_zero, hlt, halph.ne']
      congr 1
      · rw [pow_succ, Nat.div_div_eq_div_mul]
      · rw [List.ofFn_succ']
        simp [gridDigit, List.concat_eq_append]
  have hstEnd_bd : (encBlockEvalState stEnd).length ≤
      blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length := by
    rw [← hrun₀]; exact hbd₀ T₀ le_rfl
  refine ⟨T₀ + 1 + p.r,
    ⟨alphabet, p.r, 1, stEnd, stEnd.outMask / alphabet ^ p.r, p.r,
      List.ofFn fun u : Fin p.r => gridDigit alphabet stEnd.outMask u.val⟩,
    ?_, ?_, ?_, ?_, stEnd.outMask, hmask_lt, ?_, rfl⟩
  · rw [QueryMachine.runFrom_add, hst1, hph1 p.r le_rfl]
  · intro t ht
    by_cases ht0 : t ≤ T₀
    · rw [hph0 t ht0]; rfl
    · have hu : t - (T₀ + 1) < p.r := by omega
      have heq : t = (T₀ + 1) + (t - (T₀ + 1)) := by omega
      rw [heq, QueryMachine.runFrom_add, hst1, hph1 _ hu.le]
      simp only [leafQM, decide_eq_false_iff_not]; omega
  · simp only [leafQM, decide_eq_true_eq]; omega
  · intro t ht
    by_cases ht0 : t ≤ T₀
    · rw [hph0 t ht0]
      exact leafState_enc_le (by omega) (hbd₀ t ht0) (by simp) (Nat.zero_le _) (by simp)
    · have hu : t - (T₀ + 1) ≤ p.r := by omega
      rw [show t = (T₀ + 1) + (t - (T₀ + 1)) by omega, QueryMachine.runFrom_add, hst1, hph1 _ hu]
      have hrem : (encNat (stEnd.outMask / alphabet ^ (t - (T₀ + 1)))).length ≤ p.b := by
        rw [length_encNat_eq_size]
        exact Nat.size_le.mpr ((Nat.div_le_self _ _).trans_lt hmask_lt)
      have hch : (encList encNat (List.ofFn fun k : Fin (t - (T₀ + 1)) =>
          gridDigit alphabet stEnd.outMask k.val)).length ≤
          p.r * (2 * (encNat alphabet).length + 1) := by
        have hl := length_encList_le encNat
          (List.ofFn fun k : Fin (t - (T₀ + 1)) => gridDigit alphabet stEnd.outMask k.val)
          (b := (encNat alphabet).length) fun z hz => by
            obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hz
            exact length_encNat_mono (Nat.mod_lt _ halph).le
        rw [List.length_ofFn] at hl
        exact hl.trans (Nat.mul_le_mul_right _ hu)
      exact leafState_enc_le (by omega) hstEnd_bd hrem hu hch
  · intro t
    rw [hmask_tb t, hi0]
    have hi_ign : ∀ len,
        evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j 0
          (fun u => p.k.testBit u) (fun u => p.k.testBit (p.r * p.m + u)) len =
        evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j 0
          (fun _ => false) (fun _ => false) len := by
      intro len
      induction len with
      | zero => rfl
      | succ len ih =>
        rw [evalBlockPrefix_succ, evalBlockPrefix_succ, ih]
        by_cases hv : p.j * p.b + len < c.code.1.length <;> simp [evalBlockGate, hv]
    simp only [evalBlockStep, evalBlockStepList, hi_ign p.b]

/-! ### 3. Single-coordinate interpolation (`interpQM`) and gate-vector (`gateVecQM`) -/

private structure InterpCtx where
  n : ℕ
  g : ℕ
  circLen : ℕ
  b : ℕ
  m : ℕ
  r : ℕ
  j : ℕ
  i : ℕ
  chunk : ℕ

private enc_structure encInterpCtx : InterpCtx where
  n : encNat, g : encNat, circLen : encNat, b : encNat, m : encNat,
  r : encNat, j : encNat, i : encNat, chunk : encNat

private abbrev ChunkCalleeState := (ℕ × ℕ) × BlockEvalState

private abbrev encChunkCallee : ChunkCalleeState ↪ List Bool :=
  encProd (encProd encNat encNat) encBlockEvalState

private def chunkCalleeQM : QueryMachine ChunkCalleeState where
  init := ((0, 0), blockEvalQM.init)
  query q := blockEvalQM.query q.2
  next p := (p.1.1, blockEvalQM.next (p.1.2, p.2))
  emit _ := []
  halted q := blockEvalQM.halted q.2
  finish _ := []

private def chunkCalleeAnswer (q : ChunkCalleeState) : ℕ :=
  maskChunk q.1.1 q.2.outMask q.1.2

private def chunkStart (q : QueryGate.State InterpCtx) : ChunkCalleeState :=
  let c := q.params.context
  ((q.params.grid.alphabet, c.chunk),
    blockEvalInit ⟨c.n, c.g, c.circLen, c.b, c.m, c.r, c.j, c.i, q.counter⟩)

private def interpTemplate : QueryGate.Params InterpCtx :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0⟩, [], 0⟩

private abbrev InterpState :=
  QueryGate.State InterpCtx ⊕ (QueryGate.State InterpCtx × ChunkCalleeState)

private abbrev encInterpState : InterpState ↪ List Bool :=
  QueryGate.encMachineState encInterpCtx encChunkCallee

private def interpQM : QueryMachine InterpState :=
  QueryGate.machine interpTemplate chunkCalleeQM chunkStart chunkCalleeAnswer

private def interpInitial (q : QueryGate.Params InterpCtx) : InterpState :=
  .inl (QueryGate.initial q)

private def interpAnswer : InterpState → ℕ :=
  Sum.elim (fun s => s.acc) (fun _ => 0)

private theorem chunkCalleeQM_runFrom (w : List Bool) (ac : ℕ × ℕ) (st : BlockEvalState) (t : ℕ) :
    chunkCalleeQM.runFrom w (ac, st) t = (ac, blockEvalQM.runFrom w st t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.step, QueryMachine.runFrom_succ,
      QueryMachine.step]
    change (if blockEvalQM.halted _ then _ else _) = _
    split_ifs <;> rfl

attribute [local fun_prop] maskChunk_inSpace

private theorem chunkCalleeQM_query_inSpace :
    ComputableInSpace chunkCalleeQM.query encChunkCallee encNat
      fun s => (encChunkCallee s).length := by
  space [chunkCalleeQM]

private theorem chunkCalleeQM_next_inSpace :
    ComputableInSpace chunkCalleeQM.next (QueryMachine.encStateRead encChunkCallee) encChunkCallee
      fun p => (QueryMachine.encStateRead encChunkCallee p).length := by
  space [chunkCalleeQM]

private theorem chunkCalleeQM_halted_inSpace :
    ComputableInSpace chunkCalleeQM.halted encChunkCallee encBool
      fun s => (encChunkCallee s).length := by
  space [chunkCalleeQM]

private theorem chunkCalleeAnswer_inSpace :
    ComputableInSpace chunkCalleeAnswer encChunkCallee encNat
      fun s => (encChunkCallee s).length := by
  have hac := fst (encProd encNat encNat) encBlockEvalState
  have hst := snd (encProd encNat encNat) encBlockEvalState
  exact (budget_comp_linear maskChunk_inSpace
    (budget_prod (budget_prod hac.fst' (encBlockEvalState_outMask_budget hst)) hac.snd')).of_enc_eq
    fun _ => rfl

private theorem chunkStart_inSpace :
    ComputableInSpace chunkStart (QueryGate.encState encInterpCtx) encChunkCallee
      fun s => (QueryGate.encState encInterpCtx s).length := by
  have hid := budget_id (enc := QueryGate.encState encInterpCtx) (.refl _)
  have hpar := QueryGate.encState_params_budget encInterpCtx hid
  have hc := QueryGate.encParams_context_budget encInterpCtx hpar
  have halph := QueryGate.encGridParams_alphabet_budget
    (QueryGate.encParams_grid_budget encInterpCtx hpar)
  have hbp := encBlockEvalParams_mk_budget
    (encInterpCtx_n_budget hc) (encInterpCtx_g_budget hc) (encInterpCtx_circLen_budget hc)
    (encInterpCtx_b_budget hc) (encInterpCtx_m_budget hc) (encInterpCtx_r_budget hc)
    (encInterpCtx_j_budget hc) (encInterpCtx_i_budget hc)
    (QueryGate.encState_counter_budget encInterpCtx hid)
  exact budget_prod (budget_prod halph (encInterpCtx_chunk_budget hc))
    (budget_comp_linear blockEvalInit_inSpace hbp)

private theorem interpQM_query_inSpace :
    ComputableInSpace interpQM.query encInterpState encNat fun s => (encInterpState s).length :=
  QueryGate.machine_query_inSpace encInterpCtx encChunkCallee interpTemplate chunkCalleeQM
    chunkStart chunkCalleeAnswer chunkCalleeQM_query_inSpace chunkStart_inSpace

private theorem interpQM_next_inSpace :
    ComputableInSpace interpQM.next (QueryMachine.encStateRead encInterpState) encInterpState
      fun p => (QueryMachine.encStateRead encInterpState p).length :=
  QueryGate.machine_next_inSpace encInterpCtx encChunkCallee interpTemplate chunkCalleeQM
    chunkStart chunkCalleeAnswer chunkCalleeQM_next_inSpace chunkCalleeQM_halted_inSpace
    chunkStart_inSpace chunkCalleeAnswer_inSpace

private theorem interpQM_halted_inSpace :
    ComputableInSpace interpQM.halted encInterpState encBool fun s => (encInterpState s).length :=
  QueryGate.machine_halted_inSpace encInterpCtx encChunkCallee interpTemplate chunkCalleeQM
    chunkStart chunkCalleeAnswer

private theorem interpInitial_inSpace :
    ComputableInSpace interpInitial (QueryGate.encParams encInterpCtx) encInterpState
      fun q => (QueryGate.encParams encInterpCtx q).length := by
  have hid := budget_id (enc := QueryGate.encParams encInterpCtx) (.refl _)
  have hst := QueryGate.encState_mk_budget encInterpCtx hid
    (budget_const (encB := encNat) 0) (budget_const (encB := encNat) 0)
  exact (budget_comp_linear
    (of_inO (ComputableInO.inl (QueryGate.encState encInterpCtx)
      (encProd (QueryGate.encState encInterpCtx) encChunkCallee))) hst).of_enc_eq fun _ => rfl

private theorem interpAnswer_inSpace :
    ComputableInSpace interpAnswer encInterpState encNat fun s => (encInterpState s).length :=
  sumElim (QueryGate.encState_acc_budget encInterpCtx (budget_id (.refl _)))
    (budget_const (encB := encNat) 0)

/-- One packed coordinate interpolation runs in bounded space and computes `gateExtension`. -/
private theorem interpQM_runs_bounded {n p r m b j i : ℕ} [Fact p.Prime]
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hb : b ≤ r * m) (hm : 0 < m)
    (h : Fin (2 ^ m) ↪ ZMod p) (hh : ∀ a, h a = (a.val : ZMod p))
    (xv : Fin 2 → Fin r → ZMod p) (chunk : Fin r) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let circLen := (Unbounded.encExtCircuit 1 ⟨n, c⟩).length
    let ctx : InterpCtx := ⟨n, c.size, circLen, b, m, r, j, i, chunk.val⟩
    let params : QueryGate.Params InterpCtx := QueryGate.gateParams (s := 2 ^ m) ctx xv
    let maxP : BlockEvalParams := ⟨n, c.size, circLen, b, m, r, j, i, (2 ^ m) ^ (2 * r)⟩
    let D := 2 * (2 * (encNat (2 ^ m)).length + 1 + (encNat chunk.val).length) + 1 +
      blockEvalSpaceBound (encBlockEvalParams maxP).length b w.length
    ∃ T z,
      (∀ t < T, interpQM.halted (interpQM.runFrom w (interpInitial params) t) = false) ∧
      interpQM.halted (interpQM.runFrom w (interpInitial params) T) = true ∧
      interpAnswer (interpQM.runFrom w (interpInitial params) T) = z ∧
      (z : ZMod p) = Packed.gateExtension h (Packed.packBits hb) (Packed.unpackBits hb)
        (circuitGate n c.code.1 (List.ofFn x) b j i) xv chunk ∧
      ∀ t ≤ T, (encInterpState (interpQM.runFrom w (interpInitial params) t)).length ≤
        16 * ((QueryGate.encParams encInterpCtx params).length + 1) + D + 2 := by
  intro w circLen ctx params maxP D
  let f := circuitGate n c.code.1 (List.ofFn x) b j i
  let tbl := QueryGate.gateTable (Nat.two_pow_pos m) (Packed.packBits hb) (Packed.unpackBits hb) f
    chunk
  have hsup : ∀ k < params.limit, ∃ U,
      (∀ t < U, chunkCalleeQM.halted
        (chunkCalleeQM.runFrom w (chunkStart (QueryGate.sumState params tbl k)) t) = false) ∧
      chunkCalleeQM.halted
        (chunkCalleeQM.runFrom w (chunkStart (QueryGate.sumState params tbl k)) U) = true ∧
      chunkCalleeAnswer
        (chunkCalleeQM.runFrom w (chunkStart (QueryGate.sumState params tbl k)) U) = tbl k ∧
      ∀ t ≤ U, (encChunkCallee
        (chunkCalleeQM.runFrom w (chunkStart (QueryGate.sumState params tbl k)) t)).length ≤ D := by
    intro k hk
    have hcnt : (QueryGate.sumState params tbl k).counter = k := QueryGate.sumState_counter ..
    let bp : BlockEvalParams := ⟨n, c.size, circLen, b, m, r, j, i, k⟩
    have hstart_eq : chunkStart (QueryGate.sumState params tbl k) =
        ((2 ^ m, chunk.val), blockEvalInit bp) := by
      rw [chunkStart, hcnt]
      rfl
    obtain ⟨U, stEnd, hrun, hpre, hbd, hhalt, -, hmask_lt, hmask_tb⟩ :=
      blockEvalQM_runs c x bp rfl rfl rfl
    refine ⟨U, fun t ht => ?_, ?_, ?_, fun t ht => ?_⟩
    · rw [hstart_eq, chunkCalleeQM_runFrom]; exact hpre t ht
    · rw [hstart_eq, chunkCalleeQM_runFrom, hrun]; exact hhalt
    · rw [hstart_eq, chunkCalleeQM_runFrom, hrun]
      change maskChunk (2 ^ m) stEnd.outMask chunk.val = tbl k
      have hgate_eq : f (fun c' => unpackBits hb (blocksEquiv (fun a : Fin (2 * r) =>
          (⟨gridDigit (2 ^ m) k a, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m))) c')) =
          evalBlockStep n c.code.1 (List.ofFn x) b j i
            (fun u => k.testBit u) (fun u => k.testBit (r * m + u)) := by
        dsimp only [f, circuitGate]
        refine evalBlockStep_congr_fns n c.code.1 (List.ofFn x) b j i _ _ _ _ ?_ ?_
        · intro u hu
          simp only [hu, ↓reduceDIte, unpackBits_counterAssignment_eq_testBit hb hm k 0 ⟨u, hu⟩,
            Fin.val_zero, Nat.zero_mul, Nat.zero_add]
        · intro u hu
          simp only [hu, ↓reduceDIte, unpackBits_counterAssignment_eq_testBit hb hm k 1 ⟨u, hu⟩,
            Fin.val_one, Nat.one_mul]
      rw [maskChunk_eq_packBits hb hmask_lt hmask_tb chunk]
      dsimp only [tbl, QueryGate.gateTable]
      rw [hgate_eq]
    · rw [hstart_eq, chunkCalleeQM_runFrom]
      have hbp_le : (encBlockEvalParams bp).length ≤ (encBlockEvalParams maxP).length := by
        have hk_le : k ≤ (2 ^ m) ^ (2 * r) := hk.le
        have hkn := length_encNat_mono hk_le
        enc_len [encBlockEvalParams_apply, bp, maxP]
      have hlocal := hbd t ht
      have hmono : blockEvalSpaceBound (encBlockEvalParams bp).length b w.length ≤
          blockEvalSpaceBound (encBlockEvalParams maxP).length b w.length := by
        dsimp only [blockEvalSpaceBound]; omega
      dsimp only [D, encChunkCallee, w, bp] at hlocal hmono ⊢
      simp only [length_encProd]
      omega
  have hrun_eq_gen : ∀ t, interpQM.runFrom w (interpInitial params) t =
      (QueryGate.machine params chunkCalleeQM chunkStart chunkCalleeAnswer).runFrom w
        (.inl (QueryGate.initial params)) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_succ, ih]
      rfl
  obtain ⟨U, hU, hUbd⟩ := QueryGate.exists_runFrom_sumState_encoding_le encInterpCtx encChunkCallee
    params chunkCalleeQM chunkStart chunkCalleeAnswer w tbl D (Fact.out : p.Prime).pos
    hsup params.limit le_rfl
  have hU_interp : interpQM.runFrom w (interpInitial params) U =
      .inl ⟨params, (2 ^ m) ^ (2 * r),
        interpolateGrid p (2 ^ m) (2 * r) tbl
          (List.ofFn fun a : Fin (2 * r) => (blocksEquiv.symm xv a).val)⟩ := by
    rw [hrun_eq_gen U, hU]
    exact congrArg Sum.inl (QueryGate.State.ext rfl (QueryGate.sumState_counter ..) rfl)
  have hhaltU : interpQM.halted (interpQM.runFrom w (interpInitial params) U) = true := by
    rw [hU_interp]
    exact decide_eq_true le_rfl
  obtain ⟨T, hTle, hThalt, hTpre, hTstate⟩ :=
    QueryMachine.exists_first_halt_le interpQM w (interpInitial params) U hhaltU
  refine ⟨T, interpolateGrid p (2 ^ m) (2 * r) tbl
    (List.ofFn fun a : Fin (2 * r) => (blocksEquiv.symm xv a).val),
    hTpre, hThalt, ?_, ?_, fun t ht => ?_⟩
  · rw [hTstate, hU_interp]; rfl
  · rw [← Packed.counterGateExtension_eq (Nat.two_pow_pos m) h hh (Packed.packBits hb)
      (Packed.unpackBits hb) f xv chunk]
    rfl
  · rw [hrun_eq_gen t]
    exact hUbd t (ht.trans hTle)

/-! ### 4. Complete gate-vector loop (`gateVecQM`) -/

private abbrev GateVecParams := QueryGate.Params InterpCtx × ℕ
private abbrev GateVecCaller := GateVecParams × ℕ × List ℕ
private abbrev GateVecState := GateVecCaller ⊕ (GateVecCaller × InterpState)

private abbrev encGateVecParams : GateVecParams ↪ List Bool :=
  encProd (QueryGate.encParams encInterpCtx) encNat

private abbrev encGateVecCaller : GateVecCaller ↪ List Bool :=
  encProd encGateVecParams (encProd encNat (encList encNat))

private abbrev encGateVecState : GateVecState ↪ List Bool :=
  encSum encGateVecCaller (encProd encGateVecCaller encInterpState)

private def setInterpChunk (q : QueryGate.Params InterpCtx) (chunk : ℕ) :
    QueryGate.Params InterpCtx :=
  { q with context := { q.context with chunk := chunk } }

private def gateVecStart (s : GateVecCaller) : InterpState :=
  interpInitial (setInterpChunk s.1.1 s.2.1)

private def gateVecResume (s : GateVecCaller) (ret : InterpState) : GateVecCaller :=
  (s.1, s.2.1 + 1, s.2.2 ++ [interpAnswer ret % s.1.1.grid.modulus])

private def gateVecRequest (s : GateVecCaller) : Option InterpState :=
  if s.2.1 < s.1.2 then some (gateVecStart s) else none

private def gateVecCaller : QueryMachine GateVecCaller where
  init := ((interpTemplate, 0), 0, [])
  query _ := 0
  next := Prod.fst
  emit _ := []
  halted s := decide (s.1.2 ≤ s.2.1)
  finish _ := []

private def gateVecQM : QueryMachine GateVecState :=
  gateVecCaller.withCalls interpQM gateVecRequest gateVecResume

private def gateVecInitial (params : GateVecParams) : GateVecState := .inl (params, 0, [])

private def gateVecAnswer : GateVecState → RawController.Reply :=
  Sum.elim (fun s => (0, s.2.2)) (fun _ => (0, []))

attribute [local fun_prop] interpInitial_inSpace interpAnswer_inSpace

private theorem setInterpChunk_inSpace :
    ComputableInSpace (fun a : QueryGate.Params InterpCtx × ℕ => setInterpChunk a.1 a.2)
      (encProd (QueryGate.encParams encInterpCtx) encNat) (QueryGate.encParams encInterpCtx)
      fun a => (encProd (QueryGate.encParams encInterpCtx) encNat a).length := by
  have hq := fst (QueryGate.encParams encInterpCtx) encNat
  have hch := snd (QueryGate.encParams encInterpCtx) encNat
  have hc := QueryGate.encParams_context_budget encInterpCtx hq
  have hc' := encInterpCtx_mk_budget
    (encInterpCtx_n_budget hc) (encInterpCtx_g_budget hc) (encInterpCtx_circLen_budget hc)
    (encInterpCtx_b_budget hc) (encInterpCtx_m_budget hc) (encInterpCtx_r_budget hc)
    (encInterpCtx_j_budget hc) (encInterpCtx_i_budget hc) hch
  exact QueryGate.encParams_mk_budget encInterpCtx hc'
    (QueryGate.encParams_grid_budget encInterpCtx hq)
    (QueryGate.encParams_point_budget encInterpCtx hq)
    (QueryGate.encParams_limit_budget encInterpCtx hq)

attribute [local fun_prop] setInterpChunk_inSpace

private theorem gateVecStart_inSpace :
    ComputableInSpace gateVecStart encGateVecCaller encInterpState
      fun s => (encGateVecCaller s).length := by
  space [gateVecStart]

private theorem gateVecResume_inSpace :
    ComputableInSpace (fun a : GateVecCaller × InterpState => gateVecResume a.1 a.2)
      (encProd encGateVecCaller encInterpState) encGateVecCaller
      fun a => (encProd encGateVecCaller encInterpState a).length := by
  have hmod : ComputableInSpace
      (fun a : GateVecCaller × InterpState => a.1.1.1.grid.modulus)
      (encProd encGateVecCaller encInterpState) encNat
      fun a => (encProd encGateVecCaller encInterpState a).length :=
    QueryGate.encGridParams_modulus_budget
      (QueryGate.encParams_grid_budget encInterpCtx (fst encGateVecCaller encInterpState).fst'.fst')
  space [gateVecResume]

private theorem gateVecRequest_inSpace :
    ComputableInSpace gateVecRequest encGateVecCaller (encOption encInterpState)
      fun s => (encGateVecCaller s).length := by
  have hSome : ComputableInSpace (fun s => some (gateVecStart s)) encGateVecCaller
      (encOption encInterpState) fun s => (encGateVecCaller s).length :=
    budget_comp_linear
      (of_inO (ComputableInDegree.optionSome (enc₁ := encInterpState)).inO_one)
      gateVecStart_inSpace
  have hlt : ComputableInSpace (fun s : GateVecCaller => decide (s.2.1 < s.1.2))
      encGateVecCaller encBool fun s => (encGateVecCaller s).length := by space
  refine (budget_ite hlt hSome (budget_const none)).of_enc_eq fun s => ?_
  by_cases h : s.2.1 < s.1.2 <;> simp [gateVecRequest, h]

private theorem gateVecCaller_halted_inSpace :
    ComputableInSpace gateVecCaller.halted encGateVecCaller encBool
      fun s => (encGateVecCaller s).length := by
  space [gateVecCaller]

private theorem gateVecQM_query_inSpace :
    ComputableInSpace gateVecQM.query encGateVecState encNat
      fun s => (encGateVecState s).length :=
  QueryMachine.withCalls_query_inSpace _ _ _ _ _ _ (budget_const 0) interpQM_query_inSpace
    gateVecRequest_inSpace

private theorem gateVecQM_next_inSpace :
    ComputableInSpace gateVecQM.next (QueryMachine.encStateRead encGateVecState) encGateVecState
      fun p => (QueryMachine.encStateRead encGateVecState p).length :=
  QueryMachine.withCalls_next_inSpace _ _ _ _ _ _ (fst _ _) interpQM_next_inSpace
    interpQM_halted_inSpace gateVecRequest_inSpace gateVecResume_inSpace

private theorem gateVecQM_halted_inSpace :
    ComputableInSpace gateVecQM.halted encGateVecState encBool
      fun s => (encGateVecState s).length :=
  QueryMachine.withCalls_halted_inSpace _ _ _ _ _ _ gateVecCaller_halted_inSpace

private theorem gateVecInitial_inSpace :
    ComputableInSpace gateVecInitial encGateVecParams encGateVecState
      fun p => (encGateVecParams p).length := by
  have hid : ComputableInSpace (fun p : GateVecParams => p) encGateVecParams encGateVecParams
      fun p => (encGateVecParams p).length := of_inO ComputableInDegree.id'.inO_one
  have hc := budget_prod hid
    (budget_prod (budget_const (encB := encNat) 0) (budget_const (encB := encList encNat) []))
  exact (budget_comp_linear
    (of_inO (ComputableInO.inl encGateVecCaller (encProd encGateVecCaller encInterpState)))
    hc).of_enc_eq fun _ => rfl

private theorem gateVecAnswer_inSpace :
    ComputableInSpace gateVecAnswer encGateVecState RawController.encReply
      fun s => (encGateVecState s).length :=
  sumElim
    (budget_prod (budget_const (encB := encNat) 0)
      (snd' (snd encGateVecParams (encProd encNat (encList encNat)))))
    (budget_const (encB := RawController.encReply) (0, []))

private def gateVecCallerSpace (params : GateVecParams) : ℕ :=
  8 * ((encGateVecParams params).length + 1) +
    params.2 * (2 * (encNat params.1.grid.modulus).length + 1)

private theorem gateVecQM_runs_bounded {n p r m b j i : ℕ} [Fact p.Prime]
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hb : b ≤ r * m) (hm : 0 < m)
    (h : Fin (2 ^ m) ↪ ZMod p) (hh : ∀ a, h a = (a.val : ZMod p))
    (xv : Fin 2 → Fin r → ZMod p) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let circLen := (Unbounded.encExtCircuit 1 ⟨n, c⟩).length
    let ctx0 : InterpCtx := ⟨n, c.size, circLen, b, m, r, j, i, 0⟩
    let ctxMax : InterpCtx := ⟨n, c.size, circLen, b, m, r, j, i, r⟩
    let params : GateVecParams := (QueryGate.gateParams (s := 2 ^ m) ctx0 xv, r)
    let maxPar := QueryGate.gateParams (s := 2 ^ m) ctxMax xv
    let maxP : BlockEvalParams := ⟨n, c.size, circLen, b, m, r, j, i, (2 ^ m) ^ (2 * r)⟩
    let D := 2 * (2 * (encNat (2 ^ m)).length + 1 + (encNat r).length) + 1 +
      blockEvalSpaceBound (encBlockEvalParams maxP).length b w.length
    let B := 2 * gateVecCallerSpace params +
      16 * ((QueryGate.encParams encInterpCtx maxPar).length + 1) + D + 4
    ∃ T values,
      (∀ t < T, gateVecQM.halted (gateVecQM.runFrom w (gateVecInitial params) t) = false) ∧
      gateVecQM.halted (gateVecQM.runFrom w (gateVecInitial params) T) = true ∧
      gateVecAnswer (gateVecQM.runFrom w (gateVecInitial params) T) = (0, values) ∧
      (∀ ch : Fin r, (values.getD ch.val 0 : ZMod p) =
        Packed.gateExtension h (Packed.packBits hb) (Packed.unpackBits hb)
          (circuitGate n c.code.1 (List.ofFn x) b j i) xv ch) ∧
      ∀ t ≤ T, (encGateVecState (gateVecQM.runFrom w (gateVecInitial params) t)).length ≤ B := by
  classical
  intro w circLen ctx0 ctxMax params maxPar maxP D B
  choose times scalars hpre hhalt hans hscalar hsize using fun ch : Fin r =>
    interpQM_runs_bounded (j := j) (i := i) c x hb hm h hh xv ch
  let vals : ℕ → ℕ := fun ch => if hch : ch < r then scalars ⟨ch, hch⟩ else 0
  let pref (k : ℕ) : GateVecCaller := (params, k, List.ofFn fun u : Fin k => vals u % p)
  have hpref_le (k : ℕ) (hk : k ≤ r) :
      (encGateVecCaller (pref k)).length ≤ gateVecCallerSpace params := by
    have hck := length_encNat_mono hk
    have hl := length_encList_le encNat (List.ofFn fun u : Fin k => vals u % p)
      (b := (encNat p).length) fun _ ha => by
        obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
        exact length_encNat_mono (Nat.mod_lt _ (Fact.out : p.Prime).pos).le
    simp only [List.length_ofFn] at hl
    have hmul := Nat.mul_le_mul_right (2 * (encNat p).length + 1) hk
    dsimp only [pref, gateVecCallerSpace, params, QueryGate.gateParams] at *
    enc_len [encGateVecCaller, encGateVecParams]
  obtain ⟨U, hU, hUbd⟩ := QueryMachine.exists_runFrom_chain_encoding_le (M := gateVecQM) (w := w)
    encGateVecState (B := B) (fun k => .inl (pref k)) r
    (by
      have h0 := hpref_le 0 (Nat.zero_le _)
      change (encGateVecCaller (pref 0)).length + 1 ≤ B
      dsimp only [B]; omega)
    (fun k hk => by
      let ch : Fin r := ⟨k, hk⟩
      have hst : gateVecStart (pref k) =
          interpInitial (QueryGate.gateParams (s := 2 ^ m)
            ⟨n, c.size, circLen, b, m, r, j, i, k⟩ xv) := rfl
      have hres : gateVecResume (pref k)
          (interpQM.runFrom w (gateVecStart (pref k)) (times ch)) = pref (k + 1) := by
        rw [hst, gateVecResume, hans ch]
        simp only [pref, params, QueryGate.gateParams]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp only [List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last, vals, hk, ↓reduceDIte, ch]
      refine ⟨times ch + 2, ?_, fun t ht => ?_⟩
      · rw [← hres]
        exact QueryMachine.withCalls_runFrom_call gateVecCaller interpQM gateVecRequest
          gateVecResume w (pref k) (gateVecStart (pref k)) (times ch)
          (decide_eq_false (by dsimp only [pref, params]; omega))
          (by simp [gateVecRequest, pref, params, hk])
          (hpre ch) (hhalt ch)
      · have hcall := QueryMachine.withCalls_runFrom_call_encoding_le gateVecCaller interpQM
          gateVecRequest gateVecResume w encGateVecCaller encInterpState
          (s := pref k) (start := gateVecStart (pref k)) (T := times ch)
          (C := gateVecCallerSpace params)
          (D := 16 * ((QueryGate.encParams encInterpCtx maxPar).length + 1) + D + 2)
          (decide_eq_false (by dsimp only [pref, params]; omega))
          (by simp [gateVecRequest, pref, params, hk])
          (hpre ch) (hhalt ch) (hpref_le k hk.le) (hres ▸ hpref_le (k + 1) hk)
          (fun t' ht' => by
            have hloc := hsize ch t' ht'
            have hpar_le : (QueryGate.encParams encInterpCtx
                (QueryGate.gateParams (s := 2 ^ m)
                  ⟨n, c.size, circLen, b, m, r, j, i, k⟩ xv)).length ≤
                (QueryGate.encParams encInterpCtx maxPar).length := by
              have hkn := length_encNat_mono hk.le
              enc_len [QueryGate.encParams_apply, QueryGate.encGridParams_apply,
                QueryGate.gateParams, encInterpCtx_apply, maxPar, ctxMax]
            have hkn := length_encNat_mono hk.le
            rw [hst]
            dsimp only [D, w, circLen, maxP, ch] at hloc hpar_le ⊢
            omega) t ht
        exact hcall.trans (by dsimp only [B]; omega))
  have hhaltU : gateVecQM.halted (gateVecQM.runFrom w (gateVecInitial params) U) = true := by
    change gateVecQM.halted (gateVecQM.runFrom w (.inl (pref 0)) U) = true
    rw [hU]
    exact decide_eq_true le_rfl
  obtain ⟨T, hTle, hThalt, hTpre, hTstate⟩ :=
    QueryMachine.exists_first_halt_le gateVecQM w (gateVecInitial params) U hhaltU
  refine ⟨T, List.ofFn fun u : Fin r => vals u % p, hTpre, hThalt, ?_, fun ch => ?_, fun t ht => ?_⟩
  · rw [hTstate]; change gateVecAnswer (gateVecQM.runFrom w (.inl (pref 0)) U) = _; rw [hU]; rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left ch.isLt,
      Option.getD_some, ZMod.natCast_mod]
    simpa only [vals, ch.isLt, ↓reduceDIte] using hscalar ch
  · exact hUbd t (ht.trans hTle)

/-! ### 5. Unified supplier and packed Cook–Mertz evaluator (`rawEvalQM`) -/

private structure EvalContext where
  n : ℕ
  g : ℕ
  circLen : ℕ
  jOut : ℕ
  outBitIdx : ℕ
  b : ℕ
  m : ℕ
  alphabet : ℕ
  limit : ℕ

private enc_structure encEvalContext : EvalContext where
  n : encNat, g : encNat, circLen : encNat, jOut : encNat, outBitIdx : encNat,
  b : encNat, m : encNat, alphabet : encNat, limit : encNat

private abbrev SupplierState := RawController.Reply ⊕ (LeafState ⊕ GateVecState)

private abbrev encSupplierState : SupplierState ↪ List Bool :=
  encSum RawController.encReply (encSum encLeafState encGateVecState)

private def supplierStart (args : RawController.Query.RequestArgs EvalContext) : SupplierState :=
  let (ctx, (p, d, r), (tag, path, point, _)) := args
  if tag = 0 then
    if path.length < ctx.jOut then .inl (2, [])
    else if path.length = ctx.jOut then
      let ji := nodeCoords ctx.jOut path
      .inr (.inl (leafInit ⟨ctx.n, ctx.g, ctx.circLen, ctx.b, ctx.m, r, ji.1, 0, 0⟩
        ctx.alphabet r))
    else .inl (0, [])
  else if tag = 1 then
    if path.length < ctx.jOut then
      let ji := nodeCoords ctx.jOut path
      let q : QueryGate.Params InterpCtx :=
        ⟨⟨ctx.n, ctx.g, ctx.circLen, ctx.b, ctx.m, r, ji.1, ji.2, 0⟩,
          ⟨p, ctx.alphabet, d * r⟩, NormalizePoint.normalize p point, ctx.limit⟩
      .inr (.inr (gateVecInitial (q, r)))
    else .inl (0, [])
  else .inl (0, [])

private def supplierQM : QueryMachine SupplierState where
  init := .inl (0, [])
  query := Sum.elim (fun _ => 0) (Sum.elim leafQM.query gateVecQM.query)
  next p := p.1.elim
    (fun rep => .inl rep)
    (fun s => s.elim
      (fun ls => .inr (.inl (leafQM.next (ls, p.2))))
      (fun gs => .inr (.inr (gateVecQM.next (gs, p.2)))))
  emit _ := []
  halted := Sum.elim (fun _ => true) (Sum.elim leafQM.halted gateVecQM.halted)
  finish _ := []

private def supplierAnswer : SupplierState → RawController.Reply :=
  Sum.elim id (Sum.elim leafAnswer gateVecAnswer)

private theorem supplierQM_runFrom_leaf (w : List Bool) (ls : LeafState) (t : ℕ) :
    supplierQM.runFrom w (.inr (.inl ls)) t = .inr (.inl (leafQM.runFrom w ls t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.step, QueryMachine.runFrom_succ,
      QueryMachine.step]
    change (if leafQM.halted _ then _ else _) = _
    split_ifs <;> rfl

private theorem supplierQM_runFrom_gate (w : List Bool) (gs : GateVecState) (t : ℕ) :
    supplierQM.runFrom w (.inr (.inr gs)) t = .inr (.inr (gateVecQM.runFrom w gs t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.step, QueryMachine.runFrom_succ,
      QueryMachine.step]
    change (if gateVecQM.halted _ then _ else _) = _
    split_ifs <;> rfl

attribute [local fun_prop] nodeCoords_inSpace leafInit_inSpace gateVecInitial_inSpace
  NormalizePoint.normalize_inSpace

private theorem supplierStart_inSpace :
    ComputableInSpace supplierStart (RawController.Query.encRequestArgs encEvalContext)
      encSupplierState fun a => (RawController.Query.encRequestArgs encEvalContext a).length := by
  let encA := RawController.Query.encRequestArgs encEvalContext
  have hctx := fst encEvalContext (encProd RawController.encParams RawController.encNeed)
  have hr := snd encEvalContext (encProd RawController.encParams RawController.encNeed)
  have hpar := hr.fst'
  have hneed := hr.snd'
  have htag := hneed.fst'
  have hpath := hneed.snd'.fst'
  have hpoint := hneed.snd'.snd'.fst'
  have hp := hpar.fst'
  have hd := hpar.snd'.fst'
  have hrc := hpar.snd'.snd'
  have hjOut := encEvalContext_jOut_budget hctx
  have hlen := budget_length hpath
  have hji := budget_comp_linear nodeCoords_inSpace (budget_prod hjOut hpath)
  have hinl1 := of_inO (ComputableInO.inl RawController.encReply
    (encSum encLeafState encGateVecState))
  have hinr1 := of_inO (ComputableInO.inr RawController.encReply
    (encSum encLeafState encGateVecState))
  have hinl2 := of_inO (ComputableInO.inl encLeafState encGateVecState)
  have hinr2 := of_inO (ComputableInO.inr encLeafState encGateVecState)
  have hleafP : ComputableInSpace
      (fun a : RawController.Query.RequestArgs EvalContext =>
        let ctx := a.1; let r := a.2.1.2.2; let ji := nodeCoords ctx.jOut a.2.2.2.1
        BlockEvalParams.mk ctx.n ctx.g ctx.circLen ctx.b ctx.m r ji.1 0 0)
      encA encBlockEvalParams fun a => (encA a).length := by
    exact encBlockEvalParams_mk_budget (encEvalContext_n_budget hctx) (encEvalContext_g_budget hctx)
      (encEvalContext_circLen_budget hctx) (encEvalContext_b_budget hctx)
      (encEvalContext_m_budget hctx) hrc hji.fst' (budget_const 0) (budget_const 0)
  have hleaf := budget_comp_linear hinr1 (budget_comp_linear hinl2
    (budget_comp_linear leafInit_inSpace
      (budget_prod hleafP (budget_prod (encEvalContext_alphabet_budget hctx) hrc))))
  have hictx : ComputableInSpace
      (fun a : RawController.Query.RequestArgs EvalContext =>
        let ctx := a.1; let r := a.2.1.2.2; let ji := nodeCoords ctx.jOut a.2.2.2.1
        InterpCtx.mk ctx.n ctx.g ctx.circLen ctx.b ctx.m r ji.1 ji.2 0)
      encA encInterpCtx fun a => (encA a).length :=
    encInterpCtx_mk_budget (encEvalContext_n_budget hctx) (encEvalContext_g_budget hctx)
      (encEvalContext_circLen_budget hctx) (encEvalContext_b_budget hctx)
      (encEvalContext_m_budget hctx) hrc hji.fst' hji.snd' (budget_const 0)
  have hnorm := budget_comp_linear NormalizePoint.normalize_inSpace
    (NormalizePoint.encArgs_mk_budget hp hpoint)
  have hq : ComputableInSpace
      (fun a : RawController.Query.RequestArgs EvalContext =>
        let ctx := a.1; let p := a.2.1.1; let d := a.2.1.2.1; let r := a.2.1.2.2
        let ji := nodeCoords ctx.jOut a.2.2.2.1
        (QueryGate.Params.mk (InterpCtx.mk ctx.n ctx.g ctx.circLen ctx.b ctx.m r ji.1 ji.2 0)
          (QueryGate.GridParams.mk p ctx.alphabet (d * r))
          (NormalizePoint.normalize p a.2.2.2.2.1) ctx.limit, r))
      encA encGateVecParams fun a => (encA a).length :=
    budget_prod
      (QueryGate.encParams_mk_budget encInterpCtx hictx
        (QueryGate.encGridParams_mk_budget hp (encEvalContext_alphabet_budget hctx)
          (budget_natMul hd hrc))
        hnorm (encEvalContext_limit_budget hctx))
      hrc
  have hgate := budget_comp_linear hinr1 (budget_comp_linear hinr2
    (budget_comp_linear gateVecInitial_inSpace hq))
  have htwo := budget_const (Bs := fun a => (encA a).length) (encIn := encA)
    (encB := encSupplierState) (.inl (2, []))
  have hzero := budget_const (Bs := fun a => (encA a).length) (encIn := encA)
    (encB := encSupplierState) (.inl (0, []))
  refine (budget_ite (budget_natIsZero htag)
    (budget_ite (budget_natLt hlen hjOut) htwo
      (budget_ite (budget_natEq hlen hjOut) hleaf hzero))
    (budget_ite (budget_natEq htag (budget_const 1))
      (budget_ite (budget_natLt hlen hjOut) hgate hzero)
      hzero)).of_enc_eq ?_
  rintro ⟨ctx, ⟨p, d, r⟩, ⟨tag, path, point, ch⟩⟩
  simp only [supplierStart]
  by_cases ht0 : tag = 0 <;> by_cases ht1 : tag = 1 <;>
    by_cases hlt : path.length < ctx.jOut <;> by_cases heq : path.length = ctx.jOut <;>
    simp [ht0, ht1, hlt, heq]

private theorem supplierQM_query_inSpace :
    ComputableInSpace supplierQM.query encSupplierState encNat
      fun s => (encSupplierState s).length :=
  sumElim (budget_const 0) (sumElim leafQM_query_inSpace gateVecQM_query_inSpace)

private theorem supplierQM_next_inSpace :
    ComputableInSpace supplierQM.next (QueryMachine.encStateRead encSupplierState) encSupplierState
      fun p => (QueryMachine.encStateRead encSupplierState p).length := by
  have hinl1 := of_inO (ComputableInO.inl RawController.encReply
    (encSum encLeafState encGateVecState))
  have hinr1 := of_inO (ComputableInO.inr RawController.encReply
    (encSum encLeafState encGateVecState))
  have hinl2 := of_inO (ComputableInO.inl encLeafState encGateVecState)
  have hinr2 := of_inO (ComputableInO.inr encLeafState encGateVecState)
  have h1 := budget_comp_linear hinl1 (fst RawController.encReply (encOption encBool))
  have h2 := budget_comp_linear hinr1 (budget_comp_linear hinl2 leafQM_next_inSpace)
  have h3 := budget_comp_linear hinr1 (budget_comp_linear hinr2 gateVecQM_next_inSpace)
  exact sumElimFst h1 (sumElimFst h2 h3)

private theorem supplierQM_halted_inSpace :
    ComputableInSpace supplierQM.halted encSupplierState encBool
      fun s => (encSupplierState s).length :=
  sumElim (budget_const true) (sumElim leafQM_halted_inSpace gateVecQM_halted_inSpace)

private theorem supplierAnswer_inSpace :
    ComputableInSpace supplierAnswer encSupplierState RawController.encReply
      fun s => (encSupplierState s).length :=
  sumElim (of_inO ComputableInDegree.id'.inO_one)
    (sumElim leafAnswer_inSpace gateVecAnswer_inSpace)

private def rawTemplate : RawController.Query.Context EvalContext :=
  (⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, (0, 0, 0), [], [], none)

private abbrev RawEvalState :=
  RawController.Query.Context EvalContext ⊕
    (RawController.Query.Context EvalContext × SupplierState)

private abbrev encRawEvalState : RawEvalState ↪ List Bool :=
  RawController.Query.encMachineState encEvalContext encSupplierState

private def rawEvalQM : QueryMachine RawEvalState :=
  RawController.Query.machine rawTemplate supplierQM supplierStart supplierAnswer

/-! ### 6. Top-level evaluator `QueryMachine` (direct input read vs. packed TreeEval) -/

private abbrev DirectState := ℕ × Bool × Bool
private abbrev encDirectState : DirectState ↪ List Bool := encProd encNat (encProd encBool encBool)

private abbrev TopState := DirectState ⊕ RawEvalState
private abbrev encTopState : TopState ↪ List Bool := encSum encDirectState encRawEvalState

private def topQM : QueryMachine TopState where
  init := .inl (0, true, false)
  query := Sum.elim (fun s => s.1) rawEvalQM.query
  next p := p.1.elim
    (fun s => .inl (s.1, true, p.2.getD false))
    (fun s => .inr (rawEvalQM.next (s, p.2)))
  emit _ := []
  halted := Sum.elim (fun s => s.2.1) rawEvalQM.halted
  finish := Sum.elim (fun s => [s.2.2])
    (Sum.elim
      (fun q => [RawController.Output.bit ⟨⟨q.1.b, q.1.m, q.2.1.1, q.2.1.2.2, 0⟩, q.2.2.1⟩
        q.1.outBitIdx])
      (fun _ => [false]))

private theorem topQM_query_inSpace :
    ComputableInSpace topQM.query encTopState encNat fun s => (encTopState s).length :=
  sumElim (fst encNat (encProd encBool encBool))
    (RawController.Query.machine_query_inSpace encEvalContext encSupplierState rawTemplate
      supplierQM supplierStart supplierAnswer supplierQM_query_inSpace supplierStart_inSpace)

private theorem topQM_next_inSpace :
    ComputableInSpace topQM.next (QueryMachine.encStateRead encTopState) encTopState
      fun p => (QueryMachine.encStateRead encTopState p).length := by
  have hraw := RawController.Query.machine_next_inSpace encEvalContext encSupplierState rawTemplate
    supplierQM supplierStart supplierAnswer supplierQM_next_inSpace supplierQM_halted_inSpace
    supplierStart_inSpace supplierAnswer_inSpace
  have hleft_step : ComputableInSpace
      (fun p : DirectState × Option Bool => (p.1.1, true, p.2.getD false))
      (QueryMachine.encStateRead encDirectState) encDirectState
      fun p => (QueryMachine.encStateRead encDirectState p).length := by space
  have hleft := budget_comp_linear
    (of_inO (ComputableInO.inl encDirectState encRawEvalState)) hleft_step
  have hright := budget_comp_linear
    (of_inO (ComputableInO.inr encDirectState encRawEvalState)) hraw
  exact sumElimFst hleft hright

private theorem topQM_halted_inSpace :
    ComputableInSpace topQM.halted encTopState encBool fun s => (encTopState s).length :=
  sumElim (fst' (snd encNat (encProd encBool encBool)))
    (RawController.Query.machine_halted_inSpace encEvalContext encSupplierState rawTemplate
      supplierQM supplierStart supplierAnswer)

private theorem topQM_finish_inSpace :
    ComputableInSpace topQM.finish encTopState encBits fun s => (encTopState s).length := by
  have hdir : ComputableInSpace (fun s : DirectState => [s.2.2]) encDirectState encBits
      fun s => (encDirectState s).length :=
    (snd' (snd encNat (encProd encBool encBool))).of_enc_eq fun _ => rfl
  have hbit : ComputableInSpace
      (fun q : RawController.Query.Context EvalContext =>
        RawController.Output.bit ⟨⟨q.1.b, q.1.m, q.2.1.1, q.2.1.2.2, 0⟩, q.2.2.1⟩ q.1.outBitIdx)
      (RawController.Query.encContext encEvalContext) encBool
      fun q => (RawController.Query.encContext encEvalContext q).length := by
    have hctx := fst encEvalContext RawController.encFullState
    have hfull := snd encEvalContext RawController.encFullState
    have hm := encEvalContext_m_budget hctx
    have hj := encEvalContext_outBitIdx_budget hctx
    have hp := hfull.fst'.fst'
    have hbank := hfull.snd'.fst'
    have hcell := budget_getD hbank (budget_natDiv hj hm)
    have htb := budget_comp_linear natTestBit_linear
      (budget_prod (budget_natMod hcell hp) (budget_natMod hj hm))
    exact htb.of_enc_eq fun q => by
      simp [RawController.Output.bit]
  have hraw : ComputableInSpace
      (Sum.elim
        (fun q : RawController.Query.Context EvalContext =>
          [RawController.Output.bit ⟨⟨q.1.b, q.1.m, q.2.1.1, q.2.1.2.2, 0⟩, q.2.2.1⟩ q.1.outBitIdx])
        (fun _ : RawController.Query.Context EvalContext × SupplierState => [false]))
      encRawEvalState encBits fun s => (encRawEvalState s).length :=
    sumElim (hbit.of_enc_eq fun _ => rfl) (budget_const [false])
  exact sumElim hdir hraw

/-! ### 7. Native initializer (`startStateOfHeader`) -/

private def startStateOfHeader (h : HeaderInfo) : TopState :=
  if h.outWire < h.numInputs then
    .inl (2 * h.circLen + 1 + h.outWire, false, false)
  else
    let gOut := h.outWire - h.numInputs
    let b := BalancedParameters.blockWidth h.numGates
    let (m, r, alphabet, p) := Packed.parameters 2 b
    let limit := alphabet ^ (2 * r)
    let jOut := gOut / b
    let outBitIdx := gOut % b
    let ctx : EvalContext :=
      ⟨h.numInputs, h.numGates, h.circLen, jOut, outBitIdx, b, m, alphabet, limit⟩
    let bank := List.replicate (3 * r) p
    .inr (.inl (ctx, (p, 2, r), (bank, [], some (1, 0))))

private theorem replicate_inSpace :
    ComputableInSpace (fun q : ℕ × ℕ => List.replicate q.1 q.2)
      (encProd encNat encNat) (encList encNat)
      fun q => q.1 * (2 * (encNat q.2).length + 1) + (encProd encNat encNat q).length := by
  let encIn := encProd encNat encNat
  let B := fun q : ℕ × ℕ => q.1 * (2 * (encNat q.2).length + 1) + (encIn q).length
  have hstep : ComputableInSpace (fun q : ℕ × List ℕ => (q.1, q.2 ++ [q.1]))
      (encProd encNat (encList encNat)) (encProd encNat (encList encNat))
      fun q => (encProd encNat (encList encNat) q).length := by space
  have hiter_eq : ∀ (x n : ℕ),
      (fun q : ℕ × List ℕ => (q.1, q.2 ++ [q.1]))^[n] (x, []) = (x, List.replicate n x) := by
    intro x n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, List.replicate_succ']
  have hstate (q : ℕ × ℕ) (i : ℕ) (hi : i ≤ q.1) :
      (encProd encNat (encList encNat)
        ((fun p : ℕ × List ℕ => (p.1, p.2 ++ [p.1]))^[i] (q.2, []))).length ≤ 4 * B q + 4 := by
    rw [hiter_eq]
    have hl := length_encList_le encNat (List.replicate i q.2) (b := (encNat q.2).length)
      fun z hz => by rw [List.eq_of_mem_replicate hz]
    rw [List.length_replicate] at hl
    have hmul := Nat.mul_le_mul_right (2 * (encNat q.2).length + 1) hi
    dsimp only [B, encIn]
    simp only [length_encProd]
    omega
  have hin : (fun q => (encIn q).length) ≼ B := .of_le fun q => by dsimp only [B]; omega
  have hloop := budget_iterate ((fst encNat encNat).weaken hin)
    (budget_prod ((snd encNat encNat).weaken hin) (budget_const []))
    hstep hstate (.of_le_linear 4 4 fun _ => le_rfl)
  exact (snd' hloop).of_enc_eq fun q => by rw [hiter_eq]

private theorem startStateOfHeader_inSpace :
    ComputableInSpace startStateOfHeader encHeaderInfo encTopState
      fun h => BalancedParameters.blockWidth h.numGates + (encHeaderInfo h).length + 1 := by
  let B := fun h : HeaderInfo =>
    BalancedParameters.blockWidth h.numGates + (encHeaderInfo h).length + 1
  have hin : (fun h => (encHeaderInfo h).length) ≼ B :=
    .of_le fun h => by dsimp only [B]; omega
  have hself : ComputableInSpace (fun h : HeaderInfo => h) encHeaderInfo encHeaderInfo B :=
    (of_inO ComputableInDegree.id'.inO_one).weaken hin
  have hn := encHeaderInfo_numInputs_budget hself
  have hg := encHeaderInfo_numGates_budget hself
  have hout := encHeaderInfo_outWire_budget hself
  have hcl := encHeaderInfo_circLen_budget hself
  have hb : ComputableInSpace (fun h : HeaderInfo => BalancedParameters.blockWidth h.numGates)
      encHeaderInfo encNat B :=
    budget_comp_linear BalancedParameters.blockWidth_inSpace hg
  have hpar := budget_comp_linear Packed.parameters_inSpace (budget_prod (budget_const 2) hb)
  have hm := hpar.fst'
  have hr := hpar.snd'.fst'
  have halph := hpar.snd'.snd'.fst'
  have hp := hpar.snd'.snd'.snd'
  have hlimit : ComputableInSpace
      (fun h : HeaderInfo => (2 ^ chunkWidth 2 (BalancedParameters.blockWidth h.numGates)) ^
        (2 * chunkCount 2 (BalancedParameters.blockWidth h.numGates)))
      encHeaderInfo encNat B := by
    refine budget_natPow_variable halph (budget_natMul (budget_const 2) hr)
      (.of_le_linear 32 32 fun h => ?_)
    set b := BalancedParameters.blockWidth h.numGates
    have hbpos : 0 < b := BalancedParameters.blockWidth_pos h.numGates
    have hrm := Packed.chunkCount_mul_lt (d := 2) (by decide) hbpos
    have hrle := Packed.chunkCount_le (d := 2) (by decide) hbpos
    have hmle := Packed.chunkWidth_le 2 b
    have h2size : (2 : ℕ).size = 2 := by decide
    have halph_len : (encNat (2 ^ chunkWidth 2 b)).length = chunkWidth 2 b + 1 := by
      rw [length_encNat_eq_size, Nat.size_pow]
    have h2r_len : (encNat (2 * chunkCount 2 b)).length ≤ 2 * b := by
      have h1 := length_encNat_le_self (2 * chunkCount 2 b)
      omega
    have hprod : (2 * chunkCount 2 b + 1) * (chunkWidth 2 b + 1) =
        2 * (chunkCount 2 b * chunkWidth 2 b) + 2 * chunkCount 2 b + chunkWidth 2 b + 1 := by ring
    dsimp only [B, Packed.parameters]
    rw [halph_len]
    omega
  have hbank : ComputableInSpace
      (fun h : HeaderInfo =>
        List.replicate (3 * chunkCount 2 (BalancedParameters.blockWidth h.numGates))
          (fieldModulus 2 (BalancedParameters.blockWidth h.numGates)))
      encHeaderInfo (encList encNat) B := by
    refine budget_comp replicate_inSpace (budget_prod (budget_natMul (budget_const 3) hr) hp)
      (.of_le_linear 128 128 fun h => ?_)
    set b := BalancedParameters.blockWidth h.numGates
    have hbpos : 0 < b := BalancedParameters.blockWidth_pos h.numGates
    have hmle := Packed.chunkWidth_le 2 b
    have h2size : (2 : ℕ).size = 2 := by decide
    have hfr := Packed.chunkCount_mul_framed_fieldModulus_size_le (d := 2) (by decide) hbpos 2
    have hp_sz := Packed.fieldModulus_size_le (d := 2) (by decide) hbpos
    have hrle := Packed.chunkCount_le (d := 2) (by decide) hbpos
    have h3r_len : (encNat (3 * chunkCount 2 b)).length ≤ 3 * b :=
      (length_encNat_le_self _).trans (by omega)
    dsimp only [B, Packed.parameters]
    rw [length_encProd, length_encNat_eq_size, length_encNat_eq_size] at *
    nlinarith
  have hgOut := budget_natSub hout hn
  have hctx := encEvalContext_mk_budget hn hg hcl (budget_natDiv hgOut hb) (budget_natMod hgOut hb)
    hb hm halph hlimit
  have hrawState := budget_prod hbank
    (budget_prod (budget_const (encB := encList RawController.encFrame) [])
      (budget_const (encB := encOption (encProd encNat encNat)) (some (1, 0))))
  have hrawCtx := budget_prod hctx
    (budget_prod (budget_prod hp (budget_prod (budget_const (encB := encNat) 2) hr)) hrawState)
  have htree := budget_comp_linear
    (of_inO (ComputableInO.inr encDirectState encRawEvalState))
    (budget_comp_linear
      (of_inO (ComputableInO.inl (RawController.Query.encContext encEvalContext)
        (encProd (RawController.Query.encContext encEvalContext) encSupplierState)))
      hrawCtx)
  have hdir := budget_comp_linear
    (of_inO (ComputableInO.inl encDirectState encRawEvalState))
    (budget_prod (budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hcl)
      (budget_const 1)) hout)
      (budget_prod (budget_const false) (budget_const false)))
  refine (budget_ite (budget_natLt hout hn) hdir htree).of_enc_eq fun h => ?_
  by_cases hlt : h.outWire < h.numInputs <;> simp [startStateOfHeader, hlt, Packed.parameters]

/-! ### 8. Main space-bounded evaluation theorem for `{NOT, AND, OR, XOR}` circuits -/

private theorem topQM_runFrom_raw (w : List Bool) (s : RawEvalState) (t : ℕ) :
    topQM.runFrom w (.inr s) t = .inr (rawEvalQM.runFrom w s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.step, QueryMachine.runFrom_succ,
      QueryMachine.step]
    change (if rawEvalQM.halted _ then _ else _) = _
    split_ifs <;> rfl

private theorem gate_supplier_space_le {n g circLen b m r p j i L S : ℕ} [Fact p.Prime]
    (xv : Fin 2 → Fin r → ZMod p)
    (hb_S : b ≤ S) (hlog_S : Nat.log2 L + 1 ≤ S)
    (hn : (encNat n).length ≤ Nat.log2 L + 4) (hg : (encNat g).length ≤ Nat.log2 L + 4)
    (hcl : (encNat circLen).length ≤ Nat.log2 L + 4)
    (hj : (encNat j).length ≤ Nat.log2 L + 4) (hi : (encNat i).length ≤ Nat.log2 L + 4)
    (hm_le : m ≤ b + 2) (hr_le : r ≤ b)
    (hp_sz : p.size ≤ 2 * m + 2) (hr_p_sz : r * (2 * p.size + 1) ≤ 9 * (b + m))
    (halph : (encNat (2 ^ m)).length = m + 1)
    (hlim : (encNat ((2 ^ m) ^ (2 * r))).length ≤ 2 * (b + m) + 1) :
    let ctx0 : InterpCtx := ⟨n, g, circLen, b, m, r, j, i, 0⟩
    let ctxMax : InterpCtx := ⟨n, g, circLen, b, m, r, j, i, r⟩
    let params : GateVecParams := (QueryGate.gateParams (s := 2 ^ m) ctx0 xv, r)
    let maxPar := QueryGate.gateParams (s := 2 ^ m) ctxMax xv
    let maxP : BlockEvalParams := ⟨n, g, circLen, b, m, r, j, i, (2 ^ m) ^ (2 * r)⟩
    let D := 2 * (2 * (encNat (2 ^ m)).length + 1 + (encNat r).length) + 1 +
      blockEvalSpaceBound (encBlockEvalParams maxP).length b L
    2 * gateVecCallerSpace params +
      16 * ((QueryGate.encParams encInterpCtx maxPar).length + 1) + D + 6 ≤ 200000 * S := by
  intro ctx0 ctxMax params maxPar maxP D
  have hS1 : 1 ≤ S := by omega
  have hb_l : (encNat b).length ≤ b := length_encNat_le_self b
  have hm_l : (encNat m).length ≤ m := length_encNat_le_self m
  have hr_l : (encNat r).length ≤ b := (length_encNat_le_self r).trans hr_le
  have h2r_l : (encNat (2 * r)).length ≤ 2 * b := (length_encNat_le_self _).trans (by omega)
  have hp_l : (encNat p).length ≤ 2 * m + 2 := by rw [length_encNat_eq_size]; exact hp_sz
  have hpt_len : (encList encNat (List.ofFn fun a : Fin (2 * r) =>
      (blocksEquiv.symm xv a).val)).length ≤ 18 * (b + m) := by
    have hl := length_encList_le encNat
      (List.ofFn fun a : Fin (2 * r) => (blocksEquiv.symm xv a).val)
      (b := p.size) fun z hz => by
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hz
        rw [length_encNat_eq_size]
        exact Nat.size_le_size (ZMod.val_lt _).le
    rw [List.length_ofFn, Nat.mul_assoc] at hl
    exact hl.trans (by omega)
  have hctx_le : ∀ ch ≤ r,
      (encInterpCtx ⟨n, g, circLen, b, m, r, j, i, ch⟩).length ≤ 450 * S := by
    intro ch hch
    have hch_l : (encNat ch).length ≤ b := (length_encNat_mono hch).trans hr_l
    enc_len [encInterpCtx_apply]
  have hqpar_le : ∀ ch ≤ r,
      (QueryGate.encParams encInterpCtx
        (QueryGate.gateParams (s := 2 ^ m) ⟨n, g, circLen, b, m, r, j, i, ch⟩ xv)).length ≤
        1200 * S := by
    intro ch hch
    have hc := hctx_le ch hch
    enc_len [QueryGate.encParams_apply, QueryGate.encGridParams_apply, QueryGate.gateParams]
  have hmaxP_len : (encBlockEvalParams maxP).length ≤ 600 * S := by
    enc_len [encBlockEvalParams_apply, maxP]
  have hgvc_le : gateVecCallerSpace params ≤ 25000 * S := by
    have hq0 := hqpar_le 0 (Nat.zero_le _)
    have hr_p : r * (2 * (encNat p).length + 1) ≤ 9 * (b + m) := by
      rw [length_encNat_eq_size]; exact hr_p_sz
    dsimp only [gateVecCallerSpace, encGateVecParams, params, ctx0]
    rw [length_encProd]
    dsimp only [QueryGate.gateParams] at hq0 ⊢
    omega
  have hqmax := hqpar_le r le_rfl
  dsimp only [D, blockEvalSpaceBound, maxPar, ctxMax] at hqmax ⊢
  omega

/-- Direct input-wire branch of `topQM_runs_bounded`: reads input bit `(c.outputs 0).toNat` in one
query step. -/
private theorem topQM_runs_direct {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hlt_n : (c.outputs 0).toNat < n) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let S := BalancedParameters.blockWidth c.size + Nat.log2 w.length + 1
    ∃ T,
      topQM.halted (topQM.runFrom w (startStateOfHeader (headerInfoOf ⟨n, c, x⟩)) T) = true ∧
      (∀ t < T, topQM.halted (topQM.runFrom w (startStateOfHeader (headerInfoOf ⟨n, c, x⟩)) t) =
        false) ∧
      encBool (c.eval (Unbounded.extInterpretation (modGate 2)) x 0) =
        topQM.outputFrom w (startStateOfHeader (headerInfoOf ⟨n, c, x⟩)) T ∧
      ∀ t ≤ T,
        (encTopState (topQM.runFrom w (startStateOfHeader (headerInfoOf ⟨n, c, x⟩)) t)).length ≤
          500000 * S := by
  intro w S
  set h := headerInfoOf ⟨n, c, x⟩
  have hcirc_le : (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ w.length := by
    dsimp only [w]
    rw [encUnboundedXorCircuitValue_apply, length_encProd]
    dsimp only
    omega
  have hn_le : n ≤ w.length :=
    (Circuit.le_length_encCircuit (σ := Unbounded.extSignature) (m := 1)
      Unbounded.encExtOp ⟨n, c⟩).trans hcirc_le
  have hstart : startStateOfHeader h = .inl (2 * h.circLen + 1 + h.outWire, false, false) := by
    simp only [startStateOfHeader, h, headerInfoOf, hlt_n, ↓reduceIte]
  have hread : topQM.read w (.inl (2 * h.circLen + 1 + h.outWire, false, false)) =
      some (x ⟨h.outWire, hlt_n⟩) := by
    change w[2 * (Unbounded.encExtCircuit 1 ⟨n, c⟩).length + 1 + (c.outputs 0).toNat]? =
      some (x ⟨(c.outputs 0).toNat, hlt_n⟩)
    dsimp only [w]
    rw [encUnboundedXorCircuitValue_apply, encProd_apply]
    dsimp only
    rw [List.getElem?_append_right (by rw [length_delimit]; omega), length_delimit,
      Nat.add_sub_cancel_left]
    simp [encBits_apply, hlt_n]
  have hstep1 : topQM.runFrom w (startStateOfHeader h) 1 =
      .inl (2 * h.circLen + 1 + h.outWire, true, x ⟨h.outWire, hlt_n⟩) := by
    rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, hstart, QueryMachine.step]
    change topQM.next (.inl (2 * h.circLen + 1 + h.outWire, false, false),
      topQM.read w (.inl (2 * h.circLen + 1 + h.outWire, false, false))) = _
    rw [hread]
    rfl
  refine ⟨1, by rw [hstep1]; rfl, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · obtain rfl : t = 0 := by omega
    rw [QueryMachine.runFrom_zero, hstart]
    rfl
  · rw [QueryMachine.outputFrom_eq_finish_of_emit_nil _ _ (fun _ => rfl), hstep1]
    change [c.eval (Unbounded.extInterpretation (modGate 2)) x 0] = [x ⟨h.outWire, hlt_n⟩]
    congr 1
    rw [Circuit.eval_eq_getD,
      getD_evalCode_of_lt (Unbounded.extInterpretation (modGate 2)) false (List.ofFn x) c.code.1
        (by rw [List.length_ofFn]; exact hlt_n)]
    simp [h, headerInfoOf, List.getD_eq_getElem?_getD, hlt_n]
  · have hsz : (encNat (2 * h.circLen + 1 + h.outWire)).length ≤ Nat.log2 w.length + 4 :=
      length_encNat_le_log2_add (k := 3) (by dsimp only [h, headerInfoOf]; omega)
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [QueryMachine.runFrom_zero, hstart]
      dsimp only [S]
      enc_len [encTopState, encDirectState]
    · obtain rfl : t = 1 := by omega
      rw [hstep1]
      dsimp only [S]
      enc_len [encTopState, encDirectState]

private theorem inst_basic_bounds {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) :
    (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length ∧
    n ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length ∧
    c.size ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length := by
  have hcirc_le :
      (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤
        (encUnboundedXorCircuitValue ⟨n, c, x⟩).length := by
    rw [encUnboundedXorCircuitValue_apply, length_encProd]
    dsimp only
    omega
  exact ⟨hcirc_le,
    (Circuit.le_length_encCircuit (σ := Unbounded.extSignature) (m := 1)
      Unbounded.encExtOp ⟨n, c⟩).trans hcirc_le,
    (Circuit.size_le_length_encCircuit (σ := Unbounded.extSignature) (m := 1)
      Unbounded.encExtOp ⟨n, c⟩).trans hcirc_le⟩

private theorem balancedParams_enc_bounds {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n)
    {w : List Bool} (hw : w = encUnboundedXorCircuitValue ⟨n, c, x⟩ := by rfl)
    {b : ℕ} (hb : b = BalancedParameters.blockWidth c.size := by rfl)
    {m : ℕ} (hm : m = chunkWidth 2 b := by rfl)
    {r : ℕ} (hr : r = chunkCount 2 b := by rfl) :
    r ≤ b ∧ m ≤ b + 2 ∧ r * m < b + m ∧
    (encNat (2 ^ m)).length = m + 1 ∧
    (encNat ((2 ^ m) ^ (2 * r))).length ≤ 2 * (b + m) + 1 ∧
    (encNat n).length ≤ Nat.log2 w.length + 4 ∧
    (encNat c.size).length ≤ Nat.log2 w.length + 4 ∧
    (encNat (Unbounded.encExtCircuit 1 ⟨n, c⟩).length).length ≤ Nat.log2 w.length + 4 := by
  subst hw hb hm hr
  obtain ⟨hcirc_le, hn_le, hg_le⟩ := inst_basic_bounds c x
  have hb_pos : 0 < BalancedParameters.blockWidth c.size := BalancedParameters.blockWidth_pos c.size
  have hr_le_b : chunkCount 2 (BalancedParameters.blockWidth c.size) ≤
      BalancedParameters.blockWidth c.size := chunkCount_le (by decide) hb_pos
  have hm_le : chunkWidth 2 (BalancedParameters.blockWidth c.size) ≤
      BalancedParameters.blockWidth c.size + 2 := by
    have h1 := chunkWidth_le 2 (BalancedParameters.blockWidth c.size)
    have h2 : (2 : ℕ).size = 2 := by decide
    omega
  have hrm_lt : chunkCount 2 (BalancedParameters.blockWidth c.size) *
      chunkWidth 2 (BalancedParameters.blockWidth c.size) <
      BalancedParameters.blockWidth c.size + chunkWidth 2 (BalancedParameters.blockWidth c.size) :=
    chunkCount_mul_lt (by decide) hb_pos
  refine ⟨hr_le_b, hm_le, hrm_lt, ?_, ?_,
    length_encNat_le_log2_add (k := 3) (by omega),
    length_encNat_le_log2_add (k := 3) (by omega),
    length_encNat_le_log2_add (k := 3) (by omega)⟩
  · rw [length_encNat_eq_size, Nat.size_pow]
  · rw [← pow_mul, length_encNat_eq_size, Nat.size_pow]
    nlinarith

/-- Tag-0 (`.call`) supplier correctness & space bound for `supplierQM` on `circuitSubtree`. -/
private theorem supplierQM_call_correct {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le_L : jOut ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let b := BalancedParameters.blockWidth c.size
    let m := chunkWidth 2 b
    let r := chunkCount 2 b
    let p := fieldModulus 2 b
    let : Fact p.Prime := ⟨fieldModulus_prime 2 b⟩
    let ctx : EvalContext :=
      ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx,
        b, m, 2 ^ m, (2 ^ m) ^ (2 * r)⟩
    let Ttree := circuitSubtree n c.code.1 (List.ofFn x) b jOut jOut le_rfl
    let hb_pos : 0 < b := BalancedParameters.blockWidth_pos c.size
    let hb_rm : b ≤ r * m := le_chunkCount_mul (by decide) hb_pos
    let encFn : (Fin b → Bool) → Fin r → ZMod p :=
      fun bits u => ((Packed.packBits hb_rm bits u).val : ZMod p)
    let extFn := Packed.gateExtension (d := 2) (alphabetEmbedding (by decide) hb_pos)
      (Packed.packBits hb_rm) (Packed.unpackBits hb_rm)
    let S := b + Nat.log2 w.length + 1
    ∀ (regs : Cslib.TreeEval.Ary.State (ZMod p) 2 r) (stack : List (Iter.Frame (ZMod p) 2))
      (coeff : ZMod p) (target : Fin 3),
      ∃ U,
        (∀ t < U, supplierQM.halted (supplierQM.runFrom w
          (supplierStart (ctx, (p, 2, r), (0, (Iter.path stack).map Fin.val, [], 0))) t) = false) ∧
        supplierQM.halted (supplierQM.runFrom w
          (supplierStart (ctx, (p, 2, r), (0, (Iter.path stack).map Fin.val, [], 0))) U) = true ∧
        RawController.ReplyCorrect encFn extFn Ttree.nodeAt ⟨regs, stack, .call coeff target⟩
          (supplierAnswer (supplierQM.runFrom w
            (supplierStart (ctx, (p, 2, r), (0, (Iter.path stack).map Fin.val, [], 0))) U)) ∧
        ∀ t ≤ U, (encSupplierState (supplierQM.runFrom w
          (supplierStart (ctx, (p, 2, r), (0, (Iter.path stack).map Fin.val, [], 0))) t)).length ≤
            200000 * S := by
  intro w b m r p _ ctx Ttree hb_pos hb_rm encFn extFn S regs stack coeff target
  obtain ⟨hcirc_le, hn_le, hg_le⟩ :
      (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ w.length ∧ n ≤ w.length ∧ c.size ≤ w.length :=
    inst_basic_bounds c x
  have hjOut_le : jOut ≤ w.length := hjOut_le_L
  set path := Iter.path stack
  have hnode := nodeAt_circuitSubtree n c.code.1 (List.ofFn x) b jOut path
  by_cases hlt_p : path.length < jOut
  · have hst : supplierStart (ctx, (p, 2, r), (0, path.map Fin.val, [], 0)) = .inl (2, []) := by
      simp only [supplierStart, ctx, List.length_map, hlt_p, ↓reduceIte]
    refine ⟨0, (fun _ h => nomatch h), hst ▸ rfl, ?_, fun t ht => ?_⟩
    · rw [QueryMachine.runFrom_zero, hst]
      simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inl]
      dsimp only [Ttree, path] at hnode ⊢
      rw [hnode]
      simp only [path, hlt_p, ↓reduceIte]
      rfl
    · obtain rfl : t = 0 := by omega
      rw [QueryMachine.runFrom_zero, hst]
      have : (encSupplierState (.inl (2, []))).length ≤ 10 := by decide
      dsimp only [S]
      omega
  · by_cases heq_p : path.length = jOut
    · set ji := nodeCoords jOut (path.map Fin.val)
      have hji_le : ji.1 ≤ jOut :=
        (nodeCoords_bounds jOut (path.map Fin.val) (by simp [heq_p])).2.2
      set bp : BlockEvalParams :=
        ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, b, m, r, ji.1, 0, 0⟩
      have hst : supplierStart (ctx, (p, 2, r), (0, path.map Fin.val, [], 0)) =
          .inr (.inl (leafInit bp (2 ^ m) r)) := by
        simp only [supplierStart, ctx, List.length_map, heq_p, lt_irrefl, ↓reduceIte, bp, ji]
      obtain ⟨U, lsEnd, hUrun, hUpre, hUhalt, hUbd, mask, hmask_lt, hmask_tb, hchunks⟩ :=
        leafQM_runs c x bp (2 ^ m) (Nat.two_pow_pos m) rfl rfl rfl rfl
      refine ⟨U, fun t ht => by rw [hst, supplierQM_runFrom_leaf]; exact hUpre t ht,
        by rw [hst, supplierQM_runFrom_leaf, hUrun]; exact hUhalt, ?_, fun t ht => ?_⟩
      · rw [hst, supplierQM_runFrom_leaf, hUrun]
        simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inr, Sum.elim_inl,
          leafAnswer]
        dsimp only [Ttree, path] at hnode ⊢
        rw [hnode]
        simp only [path, heq_p, lt_irrefl, ↓reduceIte]
        refine ⟨trivial, fun ch => ?_⟩
        rw [hchunks, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left ch.isLt,
          Option.getD_some, ← maskChunk_eq_gridDigit,
          maskChunk_eq_packBits hb_rm hmask_lt hmask_tb ch]
      · rw [hst, supplierQM_runFrom_leaf]
        have hloc := hUbd t ht
        obtain ⟨hr_le_b, hm_le, hrm_lt, halph_len, _, h1, h2, h3⟩ :=
          balancedParams_enc_bounds c x (w := w) (b := b) (m := m) (r := r)
        have hbp_len : (encBlockEvalParams bp).length ≤ 400 * S := by
          have h4 : (encNat b).length ≤ b := length_encNat_le_self b
          have h5 : (encNat m).length ≤ m := length_encNat_le_self m
          have h6 : (encNat r).length ≤ b := (length_encNat_le_self r).trans hr_le_b
          have h7 : (encNat ji.1).length ≤ Nat.log2 w.length + 4 :=
            length_encNat_le_log2_add (k := 3) (by omega)
          have h0 : (encNat 0).length = 0 := rfl
          dsimp only [S]
          enc_len [encBlockEvalParams_apply, bp]
        have hrm_fr : r * (2 * (encNat (2 ^ m)).length + 1) ≤ 6 * (b + m) := by
          rw [halph_len]
          nlinarith
        have hr_len : (encNat r).length ≤ b := (length_encNat_le_self r).trans hr_le_b
        change (encLeafState (leafQM.runFrom w (leafInit bp (2 ^ m) r) t)).length + 2 ≤ 200000 * S
        dsimp only [leafSpaceBound, blockEvalSpaceBound, bp, w, S] at hloc hbp_len ⊢
        omega
    · have hst : supplierStart (ctx, (p, 2, r), (0, path.map Fin.val, [], 0)) = .inl (0, []) := by
        simp only [supplierStart, ctx, List.length_map, hlt_p, heq_p, ↓reduceIte]
      refine ⟨0, (fun _ h => nomatch h), hst ▸ rfl, ?_, fun t ht => ?_⟩
      · rw [QueryMachine.runFrom_zero, hst]
        simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inl]
        dsimp only [Ttree, path] at hnode ⊢
        rw [hnode]
        simp only [path, hlt_p, heq_p, ↓reduceIte]
        rfl
      · obtain rfl : t = 0 := by omega
        rw [QueryMachine.runFrom_zero, hst]
        have : (encSupplierState (.inl (0, []))).length = 2 := rfl
        dsimp only [S]
        omega

/-- Tag-1 (`.ret`) supplier correctness & space bound for `supplierQM` on `circuitSubtree`. -/
private theorem supplierQM_ret_correct {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le_L : jOut ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let b := BalancedParameters.blockWidth c.size
    let m := chunkWidth 2 b
    let r := chunkCount 2 b
    let p := fieldModulus 2 b
    let : Fact p.Prime := ⟨fieldModulus_prime 2 b⟩
    let ctx : EvalContext :=
      ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx,
        b, m, 2 ^ m, (2 ^ m) ^ (2 * r)⟩
    let Ttree := circuitSubtree n c.code.1 (List.ofFn x) b jOut jOut le_rfl
    let hb_pos : 0 < b := BalancedParameters.blockWidth_pos c.size
    let hb_rm : b ≤ r * m := le_chunkCount_mul (by decide) hb_pos
    let encFn : (Fin b → Bool) → Fin r → ZMod p :=
      fun bits u => ((Packed.packBits hb_rm bits u).val : ZMod p)
    let extFn := Packed.gateExtension (d := 2) (alphabetEmbedding (by decide) hb_pos)
      (Packed.packBits hb_rm) (Packed.unpackBits hb_rm)
    let S := b + Nat.log2 w.length + 1
    ∀ (regs : Cslib.TreeEval.Ary.State (ZMod p) 2 r) (fr : Iter.Frame (ZMod p) 2)
      (stack : List (Iter.Frame (ZMod p) 2)),
      fr.undo = false ∧ ¬fr.child.val + 1 < 2 →
      let req : RawController.Need :=
        (1, (Iter.path stack).map Fin.val, RawController.point 2 r fr.target.val
          (RawController.ofRegs regs), 0)
      ∃ U,
        (∀ t < U, supplierQM.halted (supplierQM.runFrom w
          (supplierStart (ctx, (p, 2, r), req)) t) = false) ∧
        supplierQM.halted (supplierQM.runFrom w
          (supplierStart (ctx, (p, 2, r), req)) U) = true ∧
        RawController.ReplyCorrect encFn extFn Ttree.nodeAt ⟨regs, fr :: stack, .ret⟩
          (supplierAnswer (supplierQM.runFrom w
            (supplierStart (ctx, (p, 2, r), req)) U)) ∧
        ∀ t ≤ U, (encSupplierState (supplierQM.runFrom w
          (supplierStart (ctx, (p, 2, r), req)) t)).length ≤ 200000 * S := by
  intro w b m r p _ ctx Ttree hb_pos hb_rm encFn extFn S regs fr stack hguard req
  obtain ⟨hcirc_le, hn_le, hg_le⟩ :
      (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ w.length ∧ n ≤ w.length ∧ c.size ≤ w.length :=
    inst_basic_bounds c x
  have hjOut_le : jOut ≤ w.length := hjOut_le_L
  set path := Iter.path stack
  have hnode := nodeAt_circuitSubtree n c.code.1 (List.ofFn x) b jOut path
  by_cases hlt_p : path.length < jOut
  · set ji := nodeCoords jOut (path.map Fin.val)
    have hji_bd := nodeCoords_bounds jOut (path.map Fin.val) (by simp; omega)
    let xv : Fin 2 → Fin r → ZMod p := fun c' => regs (reg fr.target c')
    have hnorm_pt : NormalizePoint.normalize p
        (RawController.point 2 r fr.target.val (RawController.ofRegs regs)) =
        List.ofFn fun a : Fin (2 * r) => (blocksEquiv.symm xv a).val := by
      rw [RawController.point_ofRegs]
      exact NormalizePoint.normalize_ofFn (Fact.out : p.Prime).pos (blocksEquiv.symm xv)
    let ctx0 : InterpCtx :=
      ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, b, m, r, ji.1, ji.2, 0⟩
    let gpar : GateVecParams := (QueryGate.gateParams (s := 2 ^ m) ctx0 xv, r)
    have hst : supplierStart (ctx, (p, 2, r), req) = .inr (.inr (gateVecInitial gpar)) := by
      have hst_len : stack.length < jOut := by simpa [path] using hlt_p
      simp [supplierStart, req, ctx, path, one_ne_zero, List.length_map, hst_len, hnorm_pt, gpar,
        QueryGate.gateParams, ctx0, ji]
    have hm_pos : 0 < m := chunkWidth_pos (by decide) hb_pos
    obtain ⟨U, values, hUpre, hUhalt, hUans, hUvals, hUbd⟩ :=
      gateVecQM_runs_bounded (j := ji.1) (i := ji.2) c x hb_rm hm_pos
        (alphabetEmbedding (by decide) hb_pos) (fun _ => rfl) xv
    refine ⟨U, fun t ht => by rw [hst, supplierQM_runFrom_gate]; exact hUpre t ht,
      by rw [hst, supplierQM_runFrom_gate]; exact hUhalt, ?_, fun t ht => ?_⟩
    · rw [hst, supplierQM_runFrom_gate]
      change if fr.undo = false ∧ ¬fr.child.val + 1 < 2 then
        ∀ ch : Fin r,
          ((gateVecAnswer (gateVecQM.runFrom w (gateVecInitial gpar) U)).2.getD ch 0 : ZMod p) =
          RawController.expectedGate extFn Ttree.nodeAt regs stack fr.target ch
        else True
      simp only [hguard, RawController.expectedGate]
      dsimp only [gpar, ctx0, Ttree, w] at hUans ⊢
      rw [hUans, hnode]
      simp only [hlt_p, ↓reduceIte]
      exact hUvals
    · rw [hst, supplierQM_runFrom_gate]
      have hloc := hUbd t ht
      obtain ⟨hr_le_b, hm_le, _, halph_len, hlim_le, hn_enc, hg_enc, hcirc_enc⟩ :=
        balancedParams_enc_bounds c x (w := w) (b := b) (m := m) (r := r)
      have hji1 : ji.1 ≤ jOut := hji_bd.2.2
      have hji2 : ji.2 ≤ jOut := hji_bd.2.1.trans hji1
      have hsp_g := gate_supplier_space_le (n := n) (g := c.size)
        (circLen := (Unbounded.encExtCircuit 1 ⟨n, c⟩).length)
        (b := b) (m := m) (r := r) (p := p) (j := ji.1) (i := ji.2) (L := w.length) (S := S) xv
        (by dsimp only [S]; omega) (by dsimp only [S]; omega)
        hn_enc hg_enc hcirc_enc
        (length_encNat_le_log2_add (k := 3) (by omega))
        (length_encNat_le_log2_add (k := 3) (by omega))
        hm_le hr_le_b (fieldModulus_size_le (by decide) hb_pos)
        (chunkCount_mul_framed_fieldModulus_size_le (by decide) hb_pos 2) halph_len hlim_le
      change (encGateVecState (gateVecQM.runFrom w (gateVecInitial gpar) t)).length + 2 ≤
        200000 * S
      dsimp only [gpar, ctx0, w, p, r, m] at hloc hsp_g ⊢
      omega
  · have hst : supplierStart (ctx, (p, 2, r), req) = .inl (0, []) := by
      simp only [supplierStart, req, ctx, path, one_ne_zero, List.length_map, hlt_p, ↓reduceIte]
    refine ⟨0, (fun _ h => nomatch h), hst ▸ rfl, ?_, fun t ht => ?_⟩
    · rw [QueryMachine.runFrom_zero, hst]
      change if fr.undo = false ∧ ¬fr.child.val + 1 < 2 then
        ∀ ch : Fin r, (((0, []).2 : List ℕ).getD ch 0 : ZMod p) =
          RawController.expectedGate extFn Ttree.nodeAt regs stack fr.target ch
        else True
      simp only [hguard, RawController.expectedGate]
      dsimp only [Ttree]
      rw [hnode]
      intro ch
      simp only [hlt_p, ↓reduceIte]
      split_ifs <;> simp
    · obtain rfl : t = 0 := by omega
      rw [QueryMachine.runFrom_zero, hst]
      have : (encSupplierState (.inl (0, []))).length = 2 := rfl
      dsimp only [S]
      omega

/-- Encoding length bound for the `EvalContext` attached to an encoded circuit instance. -/
private theorem evalContext_enc_le {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le_L : jOut ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length)
    (houtBit_lt : outBitIdx < BalancedParameters.blockWidth c.size) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let b := BalancedParameters.blockWidth c.size
    let m := chunkWidth 2 b
    let r := chunkCount 2 b
    let ctx : EvalContext :=
      ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx,
        b, m, 2 ^ m, (2 ^ m) ^ (2 * r)⟩
    (encEvalContext ctx).length ≤ 600 * (b + Nat.log2 w.length + 1) := by
  intro w b m r ctx
  obtain ⟨_, hm_le, _, halph, hlim, h1, h2, h3⟩ :=
    balancedParams_enc_bounds c x (w := w) (b := b) (m := m) (r := r)
  have hjOut_le : jOut ≤ w.length := hjOut_le_L
  have h4 : (encNat jOut).length ≤ Nat.log2 w.length + 4 :=
    length_encNat_le_log2_add (k := 3) (by omega)
  have h5 : (encNat outBitIdx).length ≤ b := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (houtBit_lt.trans Nat.lt_two_pow_self)
  have h6 : (encNat b).length ≤ b := length_encNat_le_self b
  have h7 : (encNat m).length ≤ m := length_encNat_le_self m
  enc_len [encEvalContext_apply, ctx]

/-- Unified supplier correctness dispatch for every controller step on `circuitSubtree`. -/
private theorem supplierQM_all_correct {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le_L : jOut ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let b := BalancedParameters.blockWidth c.size
    let m := chunkWidth 2 b
    let r := chunkCount 2 b
    let p := fieldModulus 2 b
    let : Fact p.Prime := ⟨fieldModulus_prime 2 b⟩
    let ctx : EvalContext :=
      ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx,
        b, m, 2 ^ m, (2 ^ m) ^ (2 * r)⟩
    let Ttree := circuitSubtree n c.code.1 (List.ofFn x) b jOut jOut le_rfl
    let hb_pos : 0 < b := BalancedParameters.blockWidth_pos c.size
    let hb_rm : b ≤ r * m := le_chunkCount_mul (by decide) hb_pos
    let encFn : (Fin b → Bool) → Fin r → ZMod p :=
      fun bits u => ((Packed.packBits hb_rm bits u).val : ZMod p)
    let extFn := Packed.gateExtension (d := 2) (alphabetEmbedding (by decide) hb_pos)
      (Packed.packBits hb_rm) (Packed.unpackBits hb_rm)
    let S := b + Nat.log2 w.length + 1
    ∀ stepIdx req,
      RawController.need p 2 r (RawController.ofCfg
        (Iter.runFrom (by decide) encFn extFn (RawController.units p) Ttree.nodeAt
          (Iter.initialCfg 0 1 0) stepIdx)) = some req →
      ∃ U,
        (∀ t < U, supplierQM.halted (supplierQM.runFrom w
          (supplierStart (ctx, (p, 2, r), req)) t) = false) ∧
        supplierQM.halted (supplierQM.runFrom w
          (supplierStart (ctx, (p, 2, r), req)) U) = true ∧
        RawController.ReplyCorrect encFn extFn Ttree.nodeAt
          (Iter.runFrom (by decide) encFn extFn (RawController.units p) Ttree.nodeAt
            (Iter.initialCfg 0 1 0) stepIdx)
          (supplierAnswer (supplierQM.runFrom w
            (supplierStart (ctx, (p, 2, r), req)) U)) ∧
        ∀ t ≤ U, (encSupplierState (supplierQM.runFrom w
          (supplierStart (ctx, (p, 2, r), req)) t)).length ≤ 200000 * S := by
  intro w b m r p _ ctx Ttree hb_pos hb_rm encFn extFn S stepIdx req hneed
  rcases hcfg : Iter.runFrom (by decide) encFn extFn (RawController.units p) Ttree.nodeAt
    (Iter.initialCfg 0 1 0) stepIdx with ⟨regs, stack, mode⟩
  rw [hcfg] at hneed
  cases mode with
  | call coeff target =>
    rw [RawController.need_ofCfg_call] at hneed
    cases hneed
    exact supplierQM_call_correct (outBitIdx := outBitIdx) c x hjOut_le_L regs stack coeff target
  | ret =>
    cases stack with
    | nil =>
      have hv := RawController.validBank_ofRegs (Fact.out : p.Prime).two_le regs
      simp [RawController.need, RawController.ofCfg, RawController.ofMode, hv,
        RawController.needCore] at hneed
    | cons fr stack =>
      by_cases hguard : fr.undo = false ∧ ¬fr.child.val + 1 < 2
      · rw [RawController.need_ofCfg_ret regs fr stack hguard.1 hguard.2] at hneed
        cases hneed
        exact supplierQM_ret_correct (outBitIdx := outBitIdx) c x hjOut_le_L regs fr stack hguard
      · have hv := RawController.validBank_ofRegs (Fact.out : p.Prime).two_le regs
        simp_all [RawController.need, RawController.ofCfg, RawController.ofMode,
          RawController.needCore, RawController.ofFrame]

/-- Quantitative space bound on every state reached by `topQM` on `encUnboundedXorCircuitValue`. -/
private theorem topQM_runs_bounded (inst : Σ n, Circuit Unbounded.extSignature n 1 × BitString n) :
    let w := encUnboundedXorCircuitValue inst
    let S := BalancedParameters.blockWidth inst.2.1.size + Nat.log2 w.length + 1
    ∃ T,
      topQM.halted (topQM.runFrom w (startStateOfHeader (headerInfoOf inst)) T) = true ∧
      (∀ t < T, topQM.halted (topQM.runFrom w (startStateOfHeader (headerInfoOf inst)) t) = false) ∧
      encBool (inst.2.1.eval (Unbounded.extInterpretation (modGate 2)) inst.2.2 0) =
        topQM.outputFrom w (startStateOfHeader (headerInfoOf inst)) T ∧
      ∀ t ≤ T, (encTopState (topQM.runFrom w (startStateOfHeader (headerInfoOf inst)) t)).length ≤
        500000 * S := by
  classical
  rcases inst with ⟨n, c, x⟩
  by_cases hlt_n : (c.outputs 0).toNat < n
  · exact topQM_runs_direct c x hlt_n
  · set w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    set L := w.length
    set g := c.size
    set S := BalancedParameters.blockWidth g + Nat.log2 L + 1
    set h := headerInfoOf ⟨n, c, x⟩
    obtain ⟨_, _, hg_le⟩ :
        (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ L ∧ n ≤ L ∧ c.size ≤ L :=
      inst_basic_bounds c x
    set gOut := (c.outputs 0).toNat - n
    have hout_eq : (c.outputs 0).toNat = n + gOut := by omega
    set b := BalancedParameters.blockWidth g
    have hb_pos : 0 < b := BalancedParameters.blockWidth_pos g
    set m := chunkWidth 2 b
    set r := chunkCount 2 b
    set p := fieldModulus 2 b
    set jOut := gOut / b
    set outBitIdx := gOut % b
    let : Fact p.Prime := ⟨fieldModulus_prime 2 b⟩
    have hb_rm : b ≤ r * m := le_chunkCount_mul (by decide) hb_pos
    have hjOut_le_hz : jOut ≤ BalancedParameters.horizon g :=
      Nat.div_le_of_le_mul (by nlinarith [BalancedParameters.coverage g, (c.outputs 0).toNat_lt])
    have hjOut_le_L : jOut ≤ L :=
      (Nat.div_le_self gOut b).trans (by linarith [(c.outputs 0).toNat_lt])
    have houtBit_lt : outBitIdx < b := Nat.mod_lt _ hb_pos
    set ctx : EvalContext :=
      ⟨n, g, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx, b, m, 2 ^ m,
        (2 ^ m) ^ (2 * r)⟩
    have hctx_len : (encEvalContext ctx).length ≤ 600 * S :=
      evalContext_enc_le c x hjOut_le_L houtBit_lt
    set Bsup := 200000 * S
    set Ttree := circuitSubtree n c.code.1 (List.ofFn x) b jOut jOut le_rfl
    let encFn : (Fin b → Bool) → Fin r → ZMod p :=
      fun bits u => ((Packed.packBits hb_rm bits u).val : ZMod p)
    let extFn := Packed.gateExtension (d := 2) (alphabetEmbedding (by decide) hb_pos)
      (Packed.packBits hb_rm) (Packed.unpackBits hb_rm)
    obtain ⟨clock, hrun, hbound⟩ := RawController.Query.exists_runFrom_root_encoded_bound
      encEvalContext encSupplierState rawTemplate supplierQM supplierStart supplierAnswer
      w ctx (by decide) encFn extFn Ttree 0 1 0 Bsup
      (supplierQM_all_correct (outBitIdx := outBitIdx) c x hjOut_le_L)
    have hstart_eq : startStateOfHeader h =
        .inr (.inl (ctx, (p, 2, r), RawController.ofCfg
          (Iter.initialCfg (0 : Cslib.TreeEval.Ary.State (ZMod p) 2 r) 1 (0 : Fin 3)))) := by
      simp only [startStateOfHeader, h, headerInfoOf, hlt_n, ↓reduceIte, Packed.parameters,
        RawController.ofCfg_initial_zero, ctx, gOut, b, m, r, p, jOut, outBitIdx]
      rfl
    have hhalt_clock : topQM.halted (topQM.runFrom w (startStateOfHeader h) clock) = true := by
      rw [hstart_eq, topQM_runFrom_raw]
      dsimp only [rawEvalQM]
      rw [hrun]
      change RawController.Query.halted _ = true
      simp [RawController.Query.halted, RawController.ofCfg, RawController.ofMode]
    obtain ⟨T, hTle, hThalt, hTpre, hTstate⟩ :=
      QueryMachine.exists_first_halt_le topQM w (startStateOfHeader h) clock hhalt_clock
    refine ⟨T, hThalt, hTpre, ?_, fun t ht => ?_⟩
    · rw [QueryMachine.outputFrom_eq_finish_of_emit_nil _ _ (fun _ => rfl), hTstate, hstart_eq,
        topQM_runFrom_raw]
      dsimp only [rawEvalQM]
      rw [hrun]
      set out : RawController.Output.Args := ⟨⟨b, m, p, r, 0⟩, RawController.ofRegs
        (procWith encFn extFn (RawController.units p) Ttree 1 0 0)⟩
      change [c.eval (Unbounded.extInterpretation (modGate 2)) x 0] =
        [RawController.Output.bit out outBitIdx]
      congr 1
      have hdec : RawController.Output.decode out = List.ofFn Ttree.eval :=
        RawController.Output.decode_packed_procWith_zero_target (d := 2) (b := b) (by decide)
          hb_pos Ttree 0 0 rfl
      have hvalid : RawController.Output.valid out = true := by
        by_contra hnv
        have hlen := congrArg List.length hdec
        simp only [RawController.Output.decode, Bool.eq_false_iff.mpr hnv, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, List.length_ofFn] at hlen
        omega
      rw [RawController.Output.decode_eq _ hvalid] at hdec
      have hget := congrArg (fun l : List Bool => l[outBitIdx]?) hdec
      simp only [List.getElem?_ofFn, out, dite_eq_left houtBit_lt, Option.some.injEq] at hget
      exact hget.symm ▸ (eval_circuitSubtree_output c x hb_pos hout_eq).symm
    · rw [hstart_eq, topQM_runFrom_raw]
      have hbd := hbound t (ht.trans hTle)
      have hpack := RawController.Query.queryStateBound_packed_le (encEvalContext ctx).length Bsup
        (d := 2) (b := b) (H := jOut) (by decide) hb_pos
      have h2sz : (2 : ℕ).size = 2 := by decide
      have hjOut_m : jOut * (m + 1) ≤ 45 * b := by
        have h1 : m ≤ 2 + b.size := Nat.size_mul_le 2 b
        have h2 := Nat.mul_le_mul hjOut_le_hz (show m + 1 ≤ 3 * (b.size + 1) by omega)
        have h3 := Nat.mul_le_mul_left 3 (BalancedParameters.storage_le g)
        rw [mul_left_comm] at h2
        dsimp only [b] at h2 ⊢
        omega
      change (encRawEvalState (rawEvalQM.runFrom w _ t)).length + 1 ≤ 500000 * S
      dsimp only [encRawEvalState, rawEvalQM, p, r, m, Bsup, S] at hbd hpack hjOut_m hctx_len ⊢
      omega

private theorem blockWidth_le_sqrt_log2 (g : ℕ) :
    BalancedParameters.blockWidth g ≤ 5 * Nat.sqrt (g * (Nat.log2 g + 1)) + 5 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · decide
  · have hsq := BalancedParameters.blockWidth_sq_le hg
    have hsize : g.size ≤ Nat.log2 g + 1 := by
      simpa only [length_encNat_eq_size] using length_encNat_le_log2 (j := g) le_rfl
    have h1 : BalancedParameters.blockWidth g ^ 2 ≤ 4 * (g * (Nat.log2 g + 1) + 1) := by
      nlinarith [Nat.mul_le_mul_left g hsize]
    exact le_affine_sqrt_of_sq_le h1

/-- **Unbounded-fan-in `{NOT, AND, OR, XOR}` circuit evaluation in `O(√(g log g) + log |enc|)`
space** (following [SibgatullinWilliams2026] and [Shalunov2025]): every single-output `g`-gate
unbounded-fan-in `{NOT, AND, OR, XOR}` circuit can be evaluated deterministically on a native
`MultiTapeTM` in space `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)`, with no restriction on
gate fan-ins or total wire count. -/
theorem computableInSpace_eval_unboundedXorCircuit :
    ∃ time c, ComputableInTimeAndSpace
      (fun x : Σ n, Circuit Unbounded.extSignature n 1 × BitString n =>
        x.2.1.eval (Unbounded.extInterpretation (modGate 2)) x.2.2 0)
      encUnboundedXorCircuitValue encBool time
      (fun x => c * (Nat.sqrt (x.2.1.size * (Nat.log2 x.2.1.size + 1)) +
        Nat.log2 (encUnboundedXorCircuitValue x).length + 1)) := by
  classical
  let S (x : Σ n, Circuit Unbounded.extSignature n 1 × BitString n) : ℕ :=
    BalancedParameters.blockWidth x.2.1.size +
      Nat.log2 (encUnboundedXorCircuitValue x).length + 1
  have hinit : ComputableInSpace (fun x => startStateOfHeader (headerInfoOf x))
      encUnboundedXorCircuitValue encTopState S := by
    refine budget_comp startStateOfHeader_inSpace
      (computableInSpace_headerInfo.weaken (.of_le fun x => by dsimp only [S]; omega))
      (.of_le_linear 40 40 fun x => ?_)
    have hlen := length_encHeaderInfo_le x
    change BalancedParameters.blockWidth x.2.1.size + (encHeaderInfo (headerInfoOf x)).length + 1 ≤
      40 * (BalancedParameters.blockWidth x.2.1.size +
        Nat.log2 (encUnboundedXorCircuitValue x).length + 1) + 40
    omega
  choose T hhalt hpre hout hsize using topQM_runs_bounded
  obtain ⟨time, c, hcomp⟩ := QueryMachine.computableInSpaceFrom topQM
    topQM_query_inSpace topQM_next_inSpace (budget_const []) topQM_halted_inSpace
    topQM_finish_inSpace T S hinit hhalt hpre hout
    (fun x => by dsimp only [S]; omega) ⟨500000, hsize⟩
  refine ⟨time, 6 * c, hcomp.mono (fun _ => le_rfl) fun x => ?_⟩
  have hbw := blockWidth_le_sqrt_log2 x.2.1.size
  dsimp only [S]
  have : 6 * c * (Nat.sqrt (x.2.1.size * (Nat.log2 x.2.1.size + 1)) +
      Nat.log2 (encUnboundedXorCircuitValue x).length + 1) =
      c * (6 * (Nat.sqrt (x.2.1.size * (Nat.log2 x.2.1.size + 1)) +
      Nat.log2 (encUnboundedXorCircuitValue x).length + 1)) := by ring
  rw [this]
  exact Nat.mul_le_mul_left c (by omega)

private theorem mul_sqrt_add_log2_le (c : ℕ) {g L : ℕ} (hg_le : g ≤ L) :
    c * (Nat.sqrt (g * (Nat.log2 g + 1)) + Nat.log2 L + 1) ≤
      3 * c * Nat.sqrt (L * (Nat.log2 L + 1)) + 3 * c := by
  have hlog_mono : Nat.log2 g ≤ Nat.log2 L := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right hg_le
  have hsqrt_mono : Nat.sqrt (g * (Nat.log2 g + 1)) ≤ Nat.sqrt (L * (Nat.log2 L + 1)) :=
    Nat.sqrt_le_sqrt (Nat.mul_le_mul hg_le (Nat.add_le_add_right hlog_mono 1))
  have hlog_le_sqrt : Nat.log2 L ≤ Nat.sqrt (L * (Nat.log2 L + 1)) + 1 := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · have hsq : Nat.log2 L ^ 2 ≤ L * (Nat.log2 L + 1) := by nlinarith [Nat.log2_le_self L]
      have := Nat.le_sqrt.mpr (by simpa only [sq] using hsq)
      omega
  calc c * (Nat.sqrt (g * (Nat.log2 g + 1)) + Nat.log2 L + 1)
      ≤ c * (3 * Nat.sqrt (L * (Nat.log2 L + 1)) + 3) := Nat.mul_le_mul_left c (by omega)
    _ = 3 * c * Nat.sqrt (L * (Nat.log2 L + 1)) + 3 * c := by ring

/-- **Class-level `DSPACE(√(L log L))` upper bound for unbounded-fan-in `{NOT, AND, OR, XOR}`
circuit evaluation** (following [SibgatullinWilliams2026] and [Shalunov2025]):
`UnboundedXorCircuitValue` belongs to
`DSPACE encUnboundedXorCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1)))`. -/
theorem unboundedXorCircuitValue_mem_DSPACE_sqrt :
    UnboundedXorCircuitValue ∈
      DSPACE encUnboundedXorCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1))) := by
  obtain ⟨time, c, k, Q, hfin, tm, htm⟩ := computableInSpace_eval_unboundedXorCircuit
  refine mem_DSPACE_iff.mpr ⟨3 * c, 3 * c, time, k, Q, hfin, tm, fun ⟨n, circ, x⟩ => ?_⟩
  have hx := htm ⟨n, circ, x⟩
  have hout : indicator UnboundedXorCircuitValue ⟨n, circ, x⟩ =
      circ.eval (Unbounded.extInterpretation (modGate 2)) x 0 := by
    by_cases h : (⟨n, circ, x⟩ :
        Σ n, Circuit Unbounded.extSignature n 1 × BitString n) ∈ UnboundedXorCircuitValue
    · have hv : circ.eval (Unbounded.extInterpretation (modGate 2)) x 0 = true := h
      simp [indicator, h, hv]
    · simp only [indicator, h]
      cases hv : circ.eval (Unbounded.extInterpretation (modGate 2)) x 0
      · rfl
      · exact absurd hv h
  refine ⟨by rw [hout]; exact hx.1, hx.2.1, hx.2.2.mono ?_⟩
  set L := (encUnboundedXorCircuitValue ⟨n, circ, x⟩).length
  have hg_le : circ.size ≤ L := by
    have h1 := Circuit.size_le_length_encCircuit (σ := Unbounded.extSignature) (m := 1)
      Unbounded.encExtOp ⟨n, circ⟩
    dsimp only [L]
    rw [encUnboundedXorCircuitValue_apply, length_encProd]
    dsimp only [Unbounded.encExtCircuit] at h1 ⊢
    omega
  exact mul_sqrt_add_log2_le c hg_le

/-! ### 9. Fan-in-2 De Morgan `CircuitValue` corollaries

Following [Shalunov2025]. -/

private structure MapGateState where
  phase : ℕ
  pos : ℕ
  cnt : ℕ

private enc_structure encMapGateState : MapGateState where
  phase : encNat, pos : encNat, cnt : encNat

/-- Unary code image of `deMorganToUnboundedXor` on `Boolean.Op.toNat ∈ {0,1,2,3,4}`:
`const false (0) ↦ or 0 (2)`, `const true (1) ↦ and 0 (1)`, `not (2) ↦ not (0)`,
`and (3) ↦ and 2 (7)`, `or (4) ↦ or 2 (8)`. -/
private def mappedOpNat (k : ℕ) : ℕ :=
  if k = 0 then 2 else if k = 1 then 1 else if k = 2 then 0 else if k = 3 then 7 else 8

private def mappedOpBits (k : ℕ) : List Bool :=
  (List.replicate (mappedOpNat k) [true, true, true, true]).flatten ++ [true, false]

private def mapDeMorganGatesQM : QueryMachine MapGateState where
  init := ⟨0, 0, 0⟩
  query s := if s.phase = 1 then s.pos + 1 else s.pos
  next p :=
    let s := p.1
    if s.phase = 0 then
      match p.2 with
      | none => ⟨4, s.pos, 0⟩
      | some _ => ⟨1, s.pos, 0⟩
    else if s.phase = 1 then
      if p.2.getD false then ⟨1, s.pos + 4, s.cnt + 1⟩ else ⟨2, s.pos + 2, 0⟩
    else if s.phase = 2 then
      if p.2.getD false then ⟨3, s.pos + 1, 0⟩ else ⟨0, s.pos + 1, 0⟩
    else if s.phase = 3 then ⟨2, s.pos + 1, 0⟩
    else s
  emit p :=
    let s := p.1
    if s.phase = 1 then
      if p.2.getD false then [] else mappedOpBits s.cnt
    else if s.phase = 2 then
      if p.2.getD false then [true] else [false]
    else if s.phase = 3 then [p.2.getD false]
    else []
  halted s := decide (s.phase = 4)
  finish _ := []

private theorem mappedOpBits_inSpace :
    ComputableInSpace mappedOpBits encNat encBits fun k => (encNat k).length := by
  have hk := budget_id (BigOLe.refl fun k : ℕ => (encNat k).length)
  have h : ComputableInSpace
      (fun k : ℕ =>
        if decide (k = 0) then mappedOpBits 0
        else if decide (k = 1) then mappedOpBits 1
        else if decide (k = 2) then mappedOpBits 2
        else if decide (k = 3) then mappedOpBits 3
        else mappedOpBits 4)
      encNat encBits fun k => (encNat k).length :=
    budget_ite (budget_natEq hk (budget_const 0)) (budget_const (mappedOpBits 0))
      (budget_ite (budget_natEq hk (budget_const 1)) (budget_const (mappedOpBits 1))
        (budget_ite (budget_natEq hk (budget_const 2)) (budget_const (mappedOpBits 2))
          (budget_ite (budget_natEq hk (budget_const 3)) (budget_const (mappedOpBits 3))
            (budget_const (mappedOpBits 4)))))
  refine h.of_enc_eq fun k => ?_
  by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> by_cases h3 : k = 3 <;>
    simp [mappedOpBits, mappedOpNat, h0, h1, h2, h3]

attribute [local fun_prop] mappedOpBits_inSpace

private theorem frame_frame_encUnary (k : ℕ) (rest : List Bool) :
    delimit (delimit (encUnary k) ++ rest) =
      (List.replicate k [true, true, true, true]).flatten ++ [true, false] ++ delimit rest := by
  induction k with
  | zero => simp [encUnary_apply, delimit_nil, delimit_cons]
  | succ k ih =>
    simp only [encUnary_apply] at ih ⊢
    simp only [List.replicate_succ, delimit_cons, List.cons_append, List.flatten_cons,
      List.append_assoc, List.nil_append, ih]

/-- Compositional run record with emitted bits and workspace invariant for `mapDeMorganGatesQM`. -/
private structure MapGateRuns (w : List Bool) (s₁ s₂ : MapGateState) (e : List Bool) (T : ℕ) :
    Prop where
  run_eq : mapDeMorganGatesQM.runFrom w s₁ T = s₂
  not_halted : ∀ t < T, mapDeMorganGatesQM.halted (mapDeMorganGatesQM.runFrom w s₁ t) = false
  emitted : ((List.range T).map fun t => mapDeMorganGatesQM.emit
    (mapDeMorganGatesQM.runFrom w s₁ t,
      mapDeMorganGatesQM.read w (mapDeMorganGatesQM.runFrom w s₁ t))).flatten = e
  inv : ∀ t ≤ T, (mapDeMorganGatesQM.runFrom w s₁ t).phase ≤ 4 ∧
    (mapDeMorganGatesQM.runFrom w s₁ t).pos ≤ w.length ∧
    (mapDeMorganGatesQM.runFrom w s₁ t).cnt ≤ 4

private theorem mapGateInv_mk {w : List Bool} {ph pos cnt : ℕ}
    (h1 : ph ≤ 4) (h2 : pos ≤ w.length) (h3 : cnt ≤ 4) :
    (⟨ph, pos, cnt⟩ : MapGateState).phase ≤ 4 ∧
    (⟨ph, pos, cnt⟩ : MapGateState).pos ≤ w.length ∧
    (⟨ph, pos, cnt⟩ : MapGateState).cnt ≤ 4 :=
  ⟨h1, h2, h3⟩

private theorem MapGateRuns.refl {w : List Bool} {s : MapGateState}
    (h : s.phase ≤ 4 ∧ s.pos ≤ w.length ∧ s.cnt ≤ 4) : MapGateRuns w s s [] 0 where
  run_eq := rfl
  not_halted := fun _ h => nomatch h
  emitted := rfl
  inv := fun t ht => by
    obtain rfl : t = 0 := by omega
    exact h

private theorem MapGateRuns.step {w : List Bool} {s s' : MapGateState} {e : List Bool}
    (hnh : mapDeMorganGatesQM.halted s = false)
    (hnxt : mapDeMorganGatesQM.next (s, mapDeMorganGatesQM.read w s) = s')
    (hem : mapDeMorganGatesQM.emit (s, mapDeMorganGatesQM.read w s) = e)
    (h1 : s.phase ≤ 4 ∧ s.pos ≤ w.length ∧ s.cnt ≤ 4)
    (h2 : s'.phase ≤ 4 ∧ s'.pos ≤ w.length ∧ s'.cnt ≤ 4) : MapGateRuns w s s' e 1 where
  run_eq := by
    rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step, hnh, hnxt]
    rfl
  not_halted := fun t ht => by
    obtain rfl : t = 0 := by omega
    exact hnh
  emitted := by simp [hem]
  inv := fun t ht => by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact h1
    · obtain rfl : t = 1 := by omega
      rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step, hnh, hnxt]
      exact h2

private theorem MapGateRuns.trans {w : List Bool} {s₁ s₂ s₃ : MapGateState} {e₁ e₂ : List Bool}
    {T₁ T₂ : ℕ} (h₁ : MapGateRuns w s₁ s₂ e₁ T₁) (h₂ : MapGateRuns w s₂ s₃ e₂ T₂) :
    MapGateRuns w s₁ s₃ (e₁ ++ e₂) (T₁ + T₂) where
  run_eq := by rw [QueryMachine.runFrom_add, h₁.run_eq, h₂.run_eq]
  not_halted := fun t ht => by
    by_cases hlt : t < T₁
    · exact h₁.not_halted t hlt
    · rw [show t = T₁ + (t - T₁) by omega, QueryMachine.runFrom_add, h₁.run_eq]
      exact h₂.not_halted (t - T₁) (by omega)
  emitted := by
    rw [List.range_add, List.map_append, List.flatten_append, h₁.emitted, List.map_map]
    congr 1
    rw [← h₂.emitted]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, QueryMachine.runFrom_add, h₁.run_eq]
  inv := fun t ht => by
    by_cases hle : t ≤ T₁
    · exact h₁.inv t hle
    · rw [show t = T₁ + (t - T₁) by omega, QueryMachine.runFrom_add, h₁.run_eq]
      exact h₂.inv (t - T₁) (by omega)

private theorem mapDeMorganGatesQM_next_inSpace :
    ComputableInSpace mapDeMorganGatesQM.next
      (QueryMachine.encStateRead encMapGateState) encMapGateState
      fun p => (QueryMachine.encStateRead encMapGateState p).length := by
  have hs := fst encMapGateState (encOption encBool)
  have hob := snd encMapGateState (encOption encBool)
  have hph := encMapGateState_phase_budget hs
  have hpos := encMapGateState_pos_budget hs
  have hcnt := encMapGateState_cnt_budget hs
  have hsome := budget_optionIsSome hob
  have hb := budget_optionGetD false hob
  refine (budget_ite (budget_natEq hph (budget_const 0))
    (budget_ite hsome
      (encMapGateState_mk_budget (budget_const 1) hpos (budget_const 0))
      (encMapGateState_mk_budget (budget_const 4) hpos (budget_const 0)))
    (budget_ite (budget_natEq hph (budget_const 1))
      (budget_ite hb
        (encMapGateState_mk_budget (budget_const 1) (budget_natAdd hpos (budget_const 4))
          (budget_natSucc hcnt))
        (encMapGateState_mk_budget (budget_const 2) (budget_natAdd hpos (budget_const 2))
          (budget_const 0)))
      (budget_ite (budget_natEq hph (budget_const 2))
        (budget_ite hb
          (encMapGateState_mk_budget (budget_const 3) (budget_natSucc hpos) (budget_const 0))
          (encMapGateState_mk_budget (budget_const 0) (budget_natSucc hpos) (budget_const 0)))
        (budget_ite (budget_natEq hph (budget_const 3))
          (encMapGateState_mk_budget (budget_const 2) (budget_natSucc hpos) (budget_const 0))
          hs)))).of_enc_eq fun p => ?_
  rcases p with ⟨s, _ | b⟩ <;> simp [mapDeMorganGatesQM]

private theorem mapDeMorganGatesQM_emit_inSpace :
    ComputableInSpace mapDeMorganGatesQM.emit
      (QueryMachine.encStateRead encMapGateState) encBits
      fun p => (QueryMachine.encStateRead encMapGateState p).length := by
  have hs := fst encMapGateState (encOption encBool)
  have hob := snd encMapGateState (encOption encBool)
  have hph := encMapGateState_phase_budget hs
  have hcnt := encMapGateState_cnt_budget hs
  have hb := budget_optionGetD false hob
  have hbit : ComputableInSpace (fun p : MapGateState × Option Bool => [p.2.getD false])
      (QueryMachine.encStateRead encMapGateState) encBits
      fun p => (QueryMachine.encStateRead encMapGateState p).length :=
    hb.of_enc_eq fun _ => rfl
  refine (budget_ite (budget_natEq hph (budget_const 1))
    (budget_ite hb (budget_const []) (budget_comp_linear mappedOpBits_inSpace hcnt))
    (budget_ite (budget_natEq hph (budget_const 2))
      (budget_ite hb (budget_const [true]) (budget_const [false]))
      (budget_ite (budget_natEq hph (budget_const 3)) hbit (budget_const [])))).of_enc_eq
    fun p => by simp [mapDeMorganGatesQM]

/-- Phases 2–3 of `mapDeMorganGatesQM`: copy a delimited bit list verbatim into output. -/
private theorem mapDeMorganGatesQM_copy_delimit (w bs : List Bool) (p0 : ℕ)
    (hb : ∀ u < (delimit bs).length, w[p0 + u]? = (delimit bs)[u]?)
    (hp0 : p0 + (delimit bs).length ≤ w.length) :
    ∃ T, MapGateRuns w ⟨2, p0, 0⟩ ⟨0, p0 + (delimit bs).length, 0⟩ (delimit bs) T := by
  induction bs generalizing p0 with
  | nil =>
    have hr : mapDeMorganGatesQM.read w ⟨2, p0, 0⟩ = some false := by
      change w[p0]? = some false
      simpa using hb 0 (by simp)
    exact ⟨1, MapGateRuns.step rfl (by rw [hr]; rfl) (by rw [hr]; rfl)
      (mapGateInv_mk (by omega) (by simp at hp0; omega) (by omega))
      (mapGateInv_mk (by omega) hp0 (by omega))⟩
  | cons b bs ih =>
    have hlen_f : (delimit (b :: bs)).length = 2 + (delimit bs).length := by
      simp [length_delimit]
      omega
    have hr2 : mapDeMorganGatesQM.read w ⟨2, p0, 0⟩ = some true := by
      change w[p0]? = some true
      simpa [delimit_cons] using hb 0 (by omega)
    have hr3 : mapDeMorganGatesQM.read w ⟨3, p0 + 1, 0⟩ = some b := by
      change w[p0 + 1]? = some b
      simpa [delimit_cons] using hb 1 (by rw [length_delimit]; simp)
    have hs2 := MapGateRuns.step (w := w) (s := ⟨2, p0, 0⟩) (s' := ⟨3, p0 + 1, 0⟩) (e := [true])
      rfl (by rw [hr2]; rfl) (by rw [hr2]; rfl)
      (mapGateInv_mk (by omega) (by omega) (by omega))
      (mapGateInv_mk (by omega) (by omega) (by omega))
    have hs3 := MapGateRuns.step (w := w) (s := ⟨3, p0 + 1, 0⟩) (s' := ⟨2, p0 + 2, 0⟩) (e := [b])
      rfl (by rw [hr3]; rfl) (by rw [hr3]; rfl)
      (mapGateInv_mk (by omega) (by omega) (by omega))
      (mapGateInv_mk (by omega) (by omega) (by omega))
    obtain ⟨T', hT'⟩ := ih (p0 + 2) (fun u hu => by
      have h := hb (u + 2) (by omega)
      rw [show p0 + (u + 2) = p0 + 2 + u by omega] at h
      simpa [delimit_cons] using h) (by omega)
    rw [show p0 + 2 + (delimit bs).length = p0 + (delimit (b :: bs)).length by omega] at hT'
    exact ⟨1 + 1 + T', by simpa [delimit_cons] using (hs2.trans hs3).trans hT'⟩

/-- Phases 0→1→2 of `mapDeMorganGatesQM`: count the `k` doubly-framed unary opcode bits and emit
`mappedOpBits k`. -/
private theorem mapDeMorganGatesQM_scan_op (w : List Bool) (pos0 k : ℕ)
    (hk : k ≤ 4) (hpos_end : pos0 + (4 * k + 2) ≤ w.length)
    (hbit : ∀ u < 4 * k + 2,
      w[pos0 + u]? = ((List.replicate k [true, true, true, true]).flatten ++ [true, false])[u]?) :
    ∃ T, MapGateRuns w ⟨0, pos0, 0⟩ ⟨2, pos0 + 4 * k + 2, 0⟩ (mappedOpBits k) T := by
  have hrep :
      (List.replicate k [true, true, true, true]).flatten = List.replicate (4 * k) true := by
    generalize k = m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [List.replicate_succ, List.flatten_cons, ihm, show 4 * (m + 1) = 4 + 4 * m by omega,
        List.replicate_add]
      rfl
  have hrep_len : (List.replicate k [true, true, true, true]).flatten.length = 4 * k := by
    rw [hrep, List.length_replicate]
  have hr0 : mapDeMorganGatesQM.read w ⟨0, pos0, 0⟩ = some true := by
    change w[pos0]? = some true
    have h0 := hbit 0 (by omega)
    rw [Nat.add_zero, hrep] at h0
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0] at h0
      simpa using h0
    · rw [show 4 * k = (4 * k - 1) + 1 by omega, List.replicate_succ] at h0
      simpa using h0
  have hs0 := MapGateRuns.step (w := w) (s := ⟨0, pos0, 0⟩) (s' := ⟨1, pos0, 0⟩) (e := [])
    rfl (by rw [hr0]; rfl) (by rw [hr0]; rfl)
    (mapGateInv_mk (by omega) (by omega) (by omega))
    (mapGateInv_mk (by omega) (by omega) (by omega))
  have hread1 (j : ℕ) (hj : j ≤ k) :
      mapDeMorganGatesQM.read w ⟨1, pos0 + 4 * j, j⟩ =
        (List.replicate (4 * k) true ++ [true, false])[4 * j + 1]? := by
    change w[pos0 + 4 * j + 1]? = _
    have h1 := hbit (4 * j + 1) (by omega)
    rwa [show pos0 + (4 * j + 1) = pos0 + 4 * j + 1 by omega, hrep] at h1
  have hph1 : ∀ j ≤ k, ∃ T, MapGateRuns w ⟨1, pos0, 0⟩ ⟨1, pos0 + 4 * j, j⟩ [] T := by
    intro j hj
    induction j with
    | zero => exact ⟨0, MapGateRuns.refl (mapGateInv_mk (by omega) (by omega) (by omega))⟩
    | succ j ihj =>
      obtain ⟨Tj, hTj⟩ := ihj (by omega)
      have hr1 : mapDeMorganGatesQM.read w ⟨1, pos0 + 4 * j, j⟩ = some true := by
        rw [hread1 j (by omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate, ite_eq_left (by omega)]
      have hst1 := MapGateRuns.step (w := w) (s := ⟨1, pos0 + 4 * j, j⟩)
        (s' := ⟨1, pos0 + 4 * (j + 1), j + 1⟩) (e := []) rfl
        (by
          rw [hr1]
          simp [mapDeMorganGatesQM]
          omega)
        (by
          rw [hr1]
          rfl)
        (mapGateInv_mk (by omega) (by omega) (by omega))
        (mapGateInv_mk (by omega) (by omega) (by omega))
      exact ⟨Tj + 1, by simpa using hTj.trans hst1⟩
  obtain ⟨Tc, hTc⟩ := hph1 k le_rfl
  have hr1_end : mapDeMorganGatesQM.read w ⟨1, pos0 + 4 * k, k⟩ = some false := by
    rw [hread1 k le_rfl, List.getElem?_append_right (by simp), List.length_replicate,
      show 4 * k + 1 - 4 * k = 1 by omega]
    rfl
  have hs1_end := MapGateRuns.step (w := w) (s := ⟨1, pos0 + 4 * k, k⟩)
    (s' := ⟨2, pos0 + 4 * k + 2, 0⟩) (e := mappedOpBits k) rfl
    (by
      rw [hr1_end]
      rfl)
    (by
      rw [hr1_end]
      rfl)
    (mapGateInv_mk (by omega) (by omega) (by omega))
    (mapGateInv_mk (by omega) (by omega) (by omega))
  exact ⟨_, by simpa only [List.nil_append] using (hs0.trans hTc).trans hs1_end⟩

/-- Single-gate translation step for `mapDeMorganGatesQM`: re-encodes `g` at offset `pos0`. -/
private theorem mapDeMorganGatesQM_one_gate (gs₁ gs₂ : List (Boolean.Op × List ℕ))
    (g : Boolean.Op × List ℕ) :
    let w := encList Boolean.encGate (gs₁ ++ g :: gs₂)
    let pos0 := (encList Boolean.encGate gs₁).length
    ∃ T, MapGateRuns w ⟨0, pos0, 0⟩ ⟨0, pos0 + (delimit (Boolean.encGate g)).length, 0⟩
      (delimit (Circuit.encGate Unbounded.encExtOp (deMorganToUnboundedXor g.1, g.2))) T := by
  intro w pos0
  set k := g.1.toNat
  have hk4 : k ≤ 4 := by
    dsimp only [k]
    cases g.1 with
    | const b => cases b <;> decide
    | not => decide
    | and => decide
    | or => decide
  set rest := encList encNat g.2
  have hw_split : w = encList Boolean.encGate gs₁ ++
      (delimit (Boolean.encGate g) ++ encList Boolean.encGate gs₂) := by
    dsimp only [w]
    rw [encList_append, encList_cons]
  have hg_layout : delimit (Boolean.encGate g) =
      (List.replicate k [true, true, true, true]).flatten ++ [true, false] ++ delimit rest :=
    frame_frame_encUnary k rest
  have hlen_pref :
      ((List.replicate k [true, true, true, true]).flatten ++ [true, false]).length =
        4 * k + 2 := by
    rw [List.length_append]
    have hrep : (List.replicate k [true, true, true, true]).flatten.length = 4 * k := by
      generalize k = m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [List.replicate_succ, List.flatten_cons, List.length_append, ihm]
        change 4 + 4 * m = 4 * (m + 1)
        omega
    rw [hrep]
    rfl
  have hpos_end : pos0 + (4 * k + 2 + (delimit rest).length) ≤ w.length := by
    rw [hw_split, List.length_append, List.length_append, hg_layout, List.length_append, hlen_pref]
    dsimp only [pos0]
    omega
  have hbit : ∀ u < (delimit (Boolean.encGate g)).length,
      w[pos0 + u]? = (delimit (Boolean.encGate g))[u]? := fun u hu => by
    rw [hw_split, List.getElem?_append_right (by dsimp only [pos0]; omega)]
    rw [show pos0 + u - (encList Boolean.encGate gs₁).length = u by dsimp only [pos0]; omega,
      List.getElem?_append_left hu]
  obtain ⟨Top, hTop⟩ := mapDeMorganGatesQM_scan_op w pos0 k hk4 (by omega) fun u hu => by
    rw [hbit u (by rw [hg_layout, List.length_append, hlen_pref]; omega), hg_layout,
      List.getElem?_append_left (by omega)]
  obtain ⟨Tr, hTr⟩ := mapDeMorganGatesQM_copy_delimit w rest (pos0 + 4 * k + 2) (fun u hu => by
    have h1 := hbit (4 * k + 2 + u) (by rw [hg_layout, List.length_append, hlen_pref]; omega)
    rw [show pos0 + (4 * k + 2 + u) = pos0 + 4 * k + 2 + u by omega] at h1
    rw [h1, hg_layout, List.getElem?_append_right (by rw [hlen_pref]; omega), hlen_pref,
      Nat.add_sub_cancel_left]) (by omega)
  have hpos_next : pos0 + 4 * k + 2 + (delimit rest).length =
      pos0 + (delimit (Boolean.encGate g)).length := by
    rw [hg_layout, List.length_append, hlen_pref]
    omega
  rw [hpos_next] at hTr
  have hmap_op : (deMorganToUnboundedXor g.1).toNat = mappedOpNat k := by
    dsimp only [k]
    rcases g.1 with (_ | _) | _ | _ | _ <;> rfl
  have hall := hTop.trans hTr
  have hem : mappedOpBits k ++ delimit rest =
      delimit (Circuit.encGate Unbounded.encExtOp (deMorganToUnboundedXor g.1, g.2)) := by
    simp only [Circuit.encGate, encProd_apply, Unbounded.encExtOp,
      Function.Embedding.coeFn_mk, hmap_op]
    rw [frame_frame_encUnary, mappedOpBits]
  rw [hem] at hall
  exact ⟨_, hall⟩

private theorem computableInLogSpace_mapDeMorganGates :
    ComputableInLogSpace
      (fun gs : List (Boolean.Op × List ℕ) =>
        gs.map fun g => (deMorganToUnboundedXor g.1, g.2))
      (encList Boolean.encGate) (encList (Circuit.encGate Unbounded.encExtOp)) := by
  have hq : ComputableInSpace mapDeMorganGatesQM.query encMapGateState encNat
      fun s => (encMapGateState s).length := by space [mapDeMorganGatesQM]
  have hh : ComputableInSpace mapDeMorganGatesQM.halted encMapGateState encBool
      fun s => (encMapGateState s).length := by space [mapDeMorganGatesQM]
  have hf : ComputableInSpace mapDeMorganGatesQM.finish encMapGateState encBits
      fun s => (encMapGateState s).length := budget_const []
  have hrun_all : ∀ gs : List (Boolean.Op × List ℕ),
      ∃ T, MapGateRuns (encList Boolean.encGate gs) ⟨0, 0, 0⟩
        ⟨4, (encList Boolean.encGate gs).length, 0⟩
        (encList (Circuit.encGate Unbounded.encExtOp)
          (gs.map fun g => (deMorganToUnboundedXor g.1, g.2))) T := by
    intro gs
    set w := encList Boolean.encGate gs
    have hprefix : ∀ gs₁ gs₂, gs = gs₁ ++ gs₂ →
        ∃ T, MapGateRuns w ⟨0, 0, 0⟩ ⟨0, (encList Boolean.encGate gs₁).length, 0⟩
          (encList (Circuit.encGate Unbounded.encExtOp)
            (gs₁.map fun g => (deMorganToUnboundedXor g.1, g.2))) T := by
      intro gs₁
      induction gs₁ using List.reverseRecOn with
      | nil =>
        intro _ _
        exact ⟨0, MapGateRuns.refl (mapGateInv_mk (by omega) (Nat.zero_le _) (by omega))⟩
      | append_singleton gs₁ g ih =>
        intro gs₂ hgs
        obtain ⟨T₁, hT₁⟩ := ih (g :: gs₂) (by simpa [List.append_assoc] using hgs)
        obtain ⟨T₂, hT₂⟩ := mapDeMorganGatesQM_one_gate gs₁ gs₂ g
        have hw_eq : encList Boolean.encGate (gs₁ ++ g :: gs₂) = w := by
          dsimp only [w]
          rw [hgs, List.append_assoc, List.singleton_append]
        rw [hw_eq] at hT₂
        have hcomb := hT₁.trans hT₂
        have hlen_next : (encList Boolean.encGate gs₁).length + (delimit (Boolean.encGate g)).length
            = (encList Boolean.encGate (gs₁ ++ [g])).length := by
          rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append]
        have hout_next :
            encList (Circuit.encGate Unbounded.encExtOp)
              (gs₁.map fun g => (deMorganToUnboundedXor g.1, g.2)) ++
              delimit (Circuit.encGate Unbounded.encExtOp (deMorganToUnboundedXor g.1, g.2)) =
            encList (Circuit.encGate Unbounded.encExtOp)
              ((gs₁ ++ [g]).map fun g => (deMorganToUnboundedXor g.1, g.2)) := by
          rw [List.map_append, List.map_singleton, encList_append, encList_cons, encList_nil,
            List.append_nil]
        rw [hlen_next, hout_next] at hcomb
        exact ⟨_, hcomb⟩
    obtain ⟨T₁, hT₁⟩ := hprefix gs [] (by simp)
    have hr_end : mapDeMorganGatesQM.read w ⟨0, w.length, 0⟩ = none := by
      change w[w.length]? = none
      exact List.getElem?_eq_none le_rfl
    have hfin := MapGateRuns.step (w := w) (s := ⟨0, w.length, 0⟩) (s' := ⟨4, w.length, 0⟩)
      (e := [])
      rfl (by rw [hr_end]; rfl) (by rw [hr_end]; rfl)
      (mapGateInv_mk (by omega) le_rfl (by omega))
      (mapGateInv_mk (by omega) le_rfl (by omega))
    exact ⟨T₁ + 1, by simpa using hT₁.trans hfin⟩
  choose time hrun using hrun_all
  refine mapDeMorganGatesQM.computableInLogSpace hq mapDeMorganGatesQM_next_inSpace
    mapDeMorganGatesQM_emit_inSpace hh hf time
    (fun gs => by
      change mapDeMorganGatesQM.halted (mapDeMorganGatesQM.runFrom _ ⟨0, 0, 0⟩ (time gs)) = true
      rw [(hrun gs).run_eq]
      rfl)
    (fun gs t ht => (hrun gs).not_halted t ht)
    (fun gs => by
      rw [QueryMachine.output_eq_of_not_halted _ _ ((hrun gs).not_halted)]
      have hfin_nil : mapDeMorganGatesQM.finish
          (mapDeMorganGatesQM.run (encList Boolean.encGate gs) (time gs)) = [] := rfl
      rw [hfin_nil, List.append_nil]
      exact (hrun gs).emitted.symm)
    ⟨32, fun gs t ht => by
      obtain ⟨h1, h2, h3⟩ := (hrun gs).inv t ht
      change (mapDeMorganGatesQM.run (encList Boolean.encGate gs) t).phase ≤ 4 at h1
      change (mapDeMorganGatesQM.run (encList Boolean.encGate gs) t).pos ≤
        (encList Boolean.encGate gs).length at h2
      change (mapDeMorganGatesQM.run (encList Boolean.encGate gs) t).cnt ≤ 4 at h3
      have he1 :
          (encNat (mapDeMorganGatesQM.run (encList Boolean.encGate gs) t).phase).length ≤ 3 := by
        rw [length_encNat_eq_size]
        exact Nat.size_le.mpr (by omega)
      have he2 : (encNat (mapDeMorganGatesQM.run (encList Boolean.encGate gs) t).pos).length ≤
          Nat.log2 (encList Boolean.encGate gs).length + 1 := length_encNat_le_log2 h2
      have he3 :
          (encNat (mapDeMorganGatesQM.run (encList Boolean.encGate gs) t).cnt).length ≤ 3 := by
        rw [length_encNat_eq_size]
        exact Nat.size_le.mpr (by omega)
      enc_len [encMapGateState_apply]⟩

private theorem computableInLogSpace_embedDeMorganInstance :
    ComputableInLogSpace embedDeMorganInstance encCircuitValue encUnboundedXorCircuitValue := by
  have hunpack : ComputableInLogSpace
      (fun x : Σ n, Circuit Boolean.signature n 1 × BitString n =>
        ((x.1, (x.2.1.code.1, x.2.1.code.2)), List.ofFn x.2.2))
      encCircuitValue
      (encProd (encProd encUnary (encProd (encList Boolean.encGate) (encList encNat))) encBits) :=
    ComputableInLogSpace.of_eq fun _ => rfl
  have hcirc := (ComputableInLogSpace.fst _ encBits).comp hunpack
  have hinp := (ComputableInLogSpace.snd _ encBits).comp hunpack
  have hn := (ComputableInLogSpace.fst encUnary _).comp hcirc
  have hcode := (ComputableInLogSpace.snd encUnary _).comp hcirc
  have hgs := (ComputableInLogSpace.fst (encList Boolean.encGate) (encList encNat)).comp hcode
  have houts := (ComputableInLogSpace.snd (encList Boolean.encGate) (encList encNat)).comp hcode
  have hmapped := computableInLogSpace_mapDeMorganGates.comp hgs
  have hpair := ComputableInLogSpace.pair
    (ComputableInLogSpace.pair hn (ComputableInLogSpace.pair hmapped houts)) hinp
  refine hpair.congr fun x => ?_
  change encProd (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) encBits
    ((x.1, (x.2.1.mapOp deMorganToUnboundedXor).code), List.ofFn x.2.2) = _
  rw [Circuit.code_mapOp]
  rfl

private theorem length_embedDeMorganInstance_le
    (x : Σ n, Circuit Boolean.signature n 1 × BitString n) :
    (encUnboundedXorCircuitValue (embedDeMorganInstance x)).length ≤
      12 * (encCircuitValue x).length + 12 := by
  have hgate : ∀ g : Boolean.Op × List ℕ,
      (Circuit.encGate Unbounded.encExtOp (deMorganToUnboundedXor g.1, g.2)).length ≤
        (Boolean.encGate g).length + 16 := by
    intro g
    have hop : (deMorganToUnboundedXor g.1).toNat ≤ 8 := by
      rcases g.1 with (_ | _) | _ | _ | _ <;> decide
    simp only [Circuit.encGate, Boolean.encGate, encProd_apply, List.length_append, length_delimit,
      Unbounded.encExtOp, Boolean.encOp, Function.Embedding.coeFn_mk, encUnary_apply,
      List.length_replicate]
    omega
  have hlist : ∀ gs : List (Boolean.Op × List ℕ),
      (encList (Circuit.encGate Unbounded.encExtOp)
        (gs.map fun g => (deMorganToUnboundedXor g.1, g.2))).length ≤
        12 * (encList Boolean.encGate gs).length := by
    intro gs
    induction gs with
    | nil => simp
    | cons g rest ih =>
      have hg := hgate g
      have hpos : 1 ≤ (Boolean.encGate g).length := by
        simp only [Boolean.encGate, Circuit.encGate, encProd_apply, List.length_append,
          length_delimit]
        omega
      simp only [List.map_cons, encList_cons, List.length_append, length_delimit] at ih ⊢
      omega
  rcases x with ⟨n, circ, inp⟩
  have hl := hlist circ.code.1
  change (encProd (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) encBits
    ((n, (circ.mapOp deMorganToUnboundedXor).code), List.ofFn inp)).length ≤ _
  rw [Circuit.code_mapOp, encCircuitValue_apply]
  simp only [Circuit.encCode, Boolean.encCode, length_encProd]
  dsimp only [Boolean.encGate] at hl
  omega

/-- **De Morgan circuit evaluation in `O(√(g log g) + log |enc|)` space** (following
[Shalunov2025]): every canonical fan-in-2 De Morgan circuit of size `g`
(`Cslib.Complexity.CircuitValue`) can be evaluated deterministically on a native `MultiTapeTM` in
space `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)`. -/
theorem computableInSpace_eval_circuitValue :
    ∃ time c, ComputableInTimeAndSpace
      (fun x : Σ n, Circuit Boolean.signature n 1 × BitString n =>
        x.2.1.eval Boolean.interpretation x.2.2 0)
      encCircuitValue encBool time
      (fun x => c * (Nat.sqrt (x.2.1.size * (Nat.log2 x.2.1.size + 1)) +
        Nat.log2 (encCircuitValue x).length + 1)) := by
  obtain ⟨tf, cf, hf⟩ := computableInLogSpace_embedDeMorganInstance
  obtain ⟨tg, cg, hg⟩ := computableInSpace_eval_unboundedXorCircuit
  obtain ⟨cc, hcomp⟩ := hf.comp_space hg
  have hfn : (fun x : Σ n, Circuit Boolean.signature n 1 × BitString n =>
        x.2.1.eval Boolean.interpretation x.2.2 0) =
      (fun x : Σ n, Circuit Unbounded.extSignature n 1 × BitString n =>
        x.2.1.eval (Unbounded.extInterpretation (modGate 2)) x.2.2 0) ∘
        embedDeMorganInstance :=
    funext fun ⟨_, c, x⟩ => (embedDeMorganInstance_eval c x).symm
  rw [hfn]
  refine ⟨_, cc * (cf + 6 * cg + 20), hcomp.mono (fun _ => le_rfl) fun x => ?_⟩
  have hlen := length_embedDeMorganInstance_le x
  set L := (encCircuitValue x).length
  set M := (encUnboundedXorCircuitValue (embedDeMorganInstance x)).length
  have hlogM : Nat.log2 M ≤ Nat.log2 L + 5 := by
    have h1 : M ≤ 24 * (L + 1) := by omega
    have h2 : Nat.log2 M ≤ Nat.log2 (24 * (L + 1)) := by
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right h1
    have h3 : 24 * (L + 1) < 2 ^ (Nat.log2 L + 6) :=
      Nat.lt_two_pow_log2_add (k := 5) (by omega)
    have h4 : Nat.log2 (24 * (L + 1)) < Nat.log2 L + 6 :=
      (Nat.log2_lt (by omega)).mpr h3
    omega
  have hencL : (encNat (L + 1)).length ≤ Nat.log2 L + 2 :=
    length_encNat_le_log2_add_two le_rfl
  have hencM : (encNat (M + 1)).length ≤ Nat.log2 L + 7 :=
    (length_encNat_le_log2_add_two le_rfl).trans (by omega)
  have hsz : (embedDeMorganInstance x).2.1.size = x.2.1.size := rfl
  rw [hsz, Nat.mul_assoc]
  refine Nat.mul_le_mul_left cc ?_
  set R := Nat.sqrt (x.2.1.size * (Nat.log2 x.2.1.size + 1))
  nlinarith

/-- **Class-level `DSPACE(√(L log L))` upper bound on canonical De Morgan `CircuitValue`**
(following [Shalunov2025]):
`CircuitValue ∈ DSPACE encCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1)))`. -/
theorem circuitValue_mem_DSPACE_sqrt :
    CircuitValue ∈ DSPACE encCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1))) := by
  obtain ⟨time, c, k, Q, hfin, tm, htm⟩ := computableInSpace_eval_circuitValue
  refine mem_DSPACE_iff.mpr ⟨3 * c, 3 * c, time, k, Q, hfin, tm, fun ⟨n, circ, x⟩ => ?_⟩
  have hx := htm ⟨n, circ, x⟩
  have hout : indicator CircuitValue ⟨n, circ, x⟩ = circ.eval Boolean.interpretation x 0 := by
    by_cases h : (⟨n, circ, x⟩ :
        Σ n, Circuit Boolean.signature n 1 × BitString n) ∈ CircuitValue
    · simp [indicator, h, mem_CircuitValue.mp h]
    · simp only [indicator, h]
      cases hv : circ.eval Boolean.interpretation x 0
      · rfl
      · exact absurd (mem_CircuitValue.mpr hv) h
  refine ⟨by rw [hout]; exact hx.1, hx.2.1, hx.2.2.mono ?_⟩
  set L := (encCircuitValue ⟨n, circ, x⟩).length
  have hg_le : circ.size ≤ L := by
    have h1 : circ.size ≤ (encProd encUnary Boolean.encCode (n, circ.code)).length :=
      Circuit.size_le_length_encCircuit (σ := Boolean.signature) (m := 1) Boolean.encOp ⟨n, circ⟩
    dsimp only [L]
    rw [encCircuitValue_apply, length_encProd]
    dsimp only
    omega
  exact mul_sqrt_add_log2_le c hg_le

end Cslib.Complexity.UnboundedCircuitSpace
