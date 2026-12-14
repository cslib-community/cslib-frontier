/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SparseDepthTwoSharpSAT.DominanceSemantics
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SparseDepthTwoSharpSAT.Partition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Algorithms.BentleyDominance
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Choose.Bounds -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native Multi-Tape TM Complexity Bounds for Bentley Dominance Evaluation

Compiles the guarded variable-partition dominance counter countPartitionSharpSAT (safePartition c x)
from DominanceSemantics to native multi-tape Turing machines
(Turing.MultiTapeTM.ComputableInO), achieving time and space
O(2 ^ (F + s + s / 4) * poly(L)) via streaming radix sort and ComputableInO.iterate.

## Main definitions

* Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.safePartition: guarded partition
  wrapper returning default outside the depth, sparsity, and threshold guards.

## Main results

* Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.safePartition_of_pos,
  safePartition_of_neg: equation lemmas for safePartition.
* Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.computableInO_countSafePartition:
  native multi-tape TM ComputableInO time and space bound O(2 ^ (F + s + s / 4) * poly)
  for counting on safePartition c x.

## References

* [R. Impagliazzo, R. Paturi, S. Schneider, *A Satisfiability Algorithm for Sparse Depth Two
  Threshold Circuits*][ImpagliazzoPaturiSchneider2013]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo

open Turing.MultiTapeTM Cslib.Algorithms.BentleyDominance Cslib.BitString

private instance : Inhabited BranchMeta :=
  ⟨mkBranchMeta default⟩

/-! ### 4. Native Multi-Tape TM Complexity Bounds -/

/-- Safe partition wrapper: returns `computePartition c (extractSparseForm x)` when
`sparseDepthTwoGuardBool c x && sparseThresholdN0 c ≤ x.1`, and `default` otherwise. -/
def safePartition (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) :
    SparsePartition :=
  if sparseDepthTwoGuardBool c x && decide (sparseThresholdN0 c ≤ x.1) then
    computePartition c (extractSparseForm x)
  else
    default

/-- `safePartition c x` reduces to `computePartition c (extractSparseForm x)` when the depth,
sparsity, and threshold guards hold. -/
theorem safePartition_of_pos {c : ℕ} {x : Σ n, Circuit IntThreshold.signature n 1}
    (hg : sparseDepthTwoGuardBool c x = true) (hn : sparseThresholdN0 c ≤ x.1) :
    safePartition c x = computePartition c (extractSparseForm x) := by
  simp [safePartition, hg, hn]

/-- `safePartition c x` returns `default` when either guard fails. -/
theorem safePartition_of_neg {c : ℕ} {x : Σ n, Circuit IntThreshold.signature n 1}
    (h : (sparseDepthTwoGuardBool c x && decide (sparseThresholdN0 c ≤ x.1)) = false) :
    safePartition c x = default := by
  simp [safePartition, h]

/-- Validated partition wrapper for any input `x`. -/
private def safeBranchMeta (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) : BranchMeta :=
  mkBranchMeta (safePartition c x)

private theorem safeBranchMeta_valid (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) :
    validBranchMeta (safeBranchMeta c x) = true ∧
    36 * (safeBranchMeta c x).part.crossing.length ≤ (safeBranchMeta c x).part.scaleS ∧
    (safePartition c x).freeVars.length + 2 * (safePartition c x).scaleS ≤ x.1 := by
  by_cases h : sparseDepthTwoGuardBool c x && decide (sparseThresholdN0 c ≤ x.1)
  · have hg : sparseDepthTwoGuard c x :=
      (sparseDepthTwoGuardBool_eq c x).mp ((Bool.and_eq_true _ _).mp h).1
    have hn0 : sparseThresholdN0 c ≤ x.1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    obtain ⟨hn_eq, _, hw_len, htot⟩ := extractSparseForm_invariants x hg
    obtain ⟨hform, _, _, _, hL, hR, hF, _, _, h4s, _, hpermG, _, _, h36⟩ :=
      partition_spec c (extractSparseForm x) (hn_eq.symm ▸ htot) (hn_eq.symm ▸ hn0)
        (fun g hg' => hn_eq.symm ▸ hw_len g hg')
    have hsum :
        ((computePartition c (extractSparseForm x)).crossing.map fun g => g.topW.natAbs).sum +
        ((computePartition c (extractSparseForm x)).leftOnly.map fun g => g.topW.natAbs).sum +
        ((computePartition c (extractSparseForm x)).rightOnly.map fun g => g.topW.natAbs).sum =
        ((extractSparseForm x).bottomGates.map fun g => g.topW.natAbs).sum := by
      rw [← List.sum_append, ← List.map_append, ← List.sum_append, ← List.map_append]
      exact (hpermG.map _).sum_eq
    have hv : validBranchMeta (mkBranchMeta (computePartition c (extractSparseForm x))) = true := by
      have hfl : (computePartition c (extractSparseForm x)).freeVars.length ≤
          (computePartition c (extractSparseForm x)).form.n := by rw [hform]; omega
      have hsum' :
          ((computePartition c (extractSparseForm x)).crossing.map fun g => g.topW.natAbs).sum +
          ((computePartition c (extractSparseForm x)).leftOnly.map fun g => g.topW.natAbs).sum +
          ((computePartition c (extractSparseForm x)).rightOnly.map fun g => g.topW.natAbs).sum =
          ((computePartition c (extractSparseForm x)).form.bottomGates.map
            fun g => g.topW.natAbs).sum := by
        rw [hform]
        exact hsum
      simp [mkBranchMeta, validBranchMeta, hL, hR, hfl, hsum']
    have hlen : (computePartition c (extractSparseForm x)).freeVars.length +
        2 * (computePartition c (extractSparseForm x)).scaleS ≤ x.1 := by
      rw [hF, hn_eq]; omega
    simpa [safeBranchMeta, safePartition, h] using ⟨hv, h36, hlen⟩
  · simp only [safeBranchMeta, safePartition, h, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · simp only [mkBranchMeta, validBranchMeta,
        show (default : SparsePartition).leftVars = [] from rfl,
        show (default : SparsePartition).rightVars = [] from rfl,
        show (default : SparsePartition).freeVars = [] from rfl,
        show (default : SparsePartition).scaleS = 0 from rfl,
        show (default : SparsePartition).crossing = [] from rfl,
        show (default : SparsePartition).leftOnly = [] from rfl,
        show (default : SparsePartition).rightOnly = [] from rfl,
        show (default : SparsePartition).form = default from rfl,
        show (default : SparseCircuitForm).bottomGates = [] from rfl,
        List.length_nil, List.map_nil, List.sum_nil, Nat.zero_le, Nat.add_zero,
        decide_true, Bool.and_true]
    · rw [show (mkBranchMeta default).part = default from rfl,
        show (default : SparsePartition).crossing = [] from rfl,
        show (default : SparsePartition).scaleS = 0 from rfl]
      decide
    · show (default : SparsePartition).freeVars.length +
          2 * (default : SparsePartition).scaleS ≤ x.1
      rw [show (default : SparsePartition).freeVars = [] from rfl,
        show (default : SparsePartition).scaleS = 0 from rfl]
      exact Nat.zero_le _

@[local fun_prop]
private theorem computableInPolyTime_maskDot :
    ComputableInPolyTime (fun p : (List ℕ × List Bool) × List ℤ => maskDot p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encNat) encBits) (encList encIntBin)) encIntBin := by
  open ComputableInPolyTime in
  let encPairs := encProd (encList encNat) encBits
  let encS := encProd encPairs (encList encIntBin)
  let encP := encProd encNat encBool
  have hz := (zip encNat encBool).comp
    ((fst encPairs (encList encIntBin)).fst'.prod
      (bitsToList.comp (fst encPairs (encList encIntBin)).snd'))
  have hxW := (snd encPairs (encList encIntBin)).comp (fst encS encP)
  have ha := snd encS encP
  have hm := mapWithInput
    (f := fun (q : (List ℕ × List Bool) × List ℤ) (p : ℕ × Bool) =>
      if p.2 then q.2.getD p.1 0 else 0) hz
    (ComputableInPolyTime.ite ha.snd'
      (listGetD_binary (encA := encIntBin) (0 : ℤ) hxW ha.fst') (const (0 : ℤ)))
  exact (intBin_sum.comp hm).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_maskDot'
    {α : Type} {enc : α ↪ List Bool}
    {vsFn : α → List ℕ} {bsFn : α → List Bool} {wsFn : α → List ℤ}
    (hvs : ComputableInPolyTime vsFn enc (encList encNat))
    (hbs : ComputableInPolyTime bsFn enc encBits)
    (hws : ComputableInPolyTime wsFn enc (encList encIntBin)) :
    ComputableInPolyTime (fun a => maskDot (vsFn a) (bsFn a) (wsFn a)) enc encIntBin :=
  computableInPolyTime_maskDot.comp ((hvs.prod hbs).prod hws)

private theorem computableInPolyTime_sideGateAcc
    {varsFn : SparsePartition → List ℕ} {gatesFn : SparsePartition → List BottomGate}
    (hvars : ComputableInPolyTime varsFn encSparsePartition (encList encNat))
    (hgates : ComputableInPolyTime gatesFn encSparsePartition (encList encBottomGate)) :
    ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      ((gatesFn p.1.1).map fun g =>
        if decide (g.bias < maskDot (varsFn p.1.1) p.2 g.weights +
          maskDot p.1.1.freeVars p.1.2 g.weights) then g.topW else 0).sum)
      (encProd (encProd encSparsePartition encBits) encBits) encIntBin := by
  open ComputableInPolyTime in
  let encL := encProd encSparsePartition encBits
  let encIn := encProd encL encBits
  have hP := (fst encL encBits).fst'
  have hP' := hP.comp (fst encIn encBottomGate)
  have haF' := (fst encL encBits).snd'.comp (fst encIn encBottomGate)
  have haS' := (snd encL encBits).comp (fst encIn encBottomGate)
  have hg := snd encIn encBottomGate
  have hdot := intBin_add'
    (computableInPolyTime_maskDot' (hvars.comp hP') haS' (encBottomGate_weights_polyTime hg))
    (computableInPolyTime_maskDot' (encSparsePartition_freeVars_polyTime hP') haF'
      (encBottomGate_weights_polyTime hg))
  exact intBin_sum.comp (mapWithInput
    (f := fun (p : (SparsePartition × List Bool) × List Bool) (g : BottomGate) =>
      if decide (g.bias < maskDot (varsFn p.1.1) p.2 g.weights +
        maskDot p.1.1.freeVars p.1.2 g.weights) then g.topW else 0)
    (hgates.comp hP)
    (ComputableInPolyTime.ite (intBin_lt' (encBottomGate_bias_polyTime hg) hdot)
      (encBottomGate_topW_polyTime hg) (const (0 : ℤ))))

private theorem computableInPolyTime_redPoint :
    ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      redPoint p.1.1 p.1.2 p.2)
      (encProd (encProd encSparsePartition encBits) encBits) encDomPoint := by
  open ComputableInPolyTime in
  have hgates := computableInPolyTime_sideGateAcc
    (encSparsePartition_leftVars_polyTime id') (encSparsePartition_leftOnly_polyTime id')
  exact encDomPoint_mk_polyTime (const (0 : ℕ)) (const true) (by polytime)
    (intBin_add' (by polytime) hgates)

private theorem computableInPolyTime_bluePoint :
    ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      bluePoint p.1.1 p.1.2 p.2)
      (encProd (encProd encSparsePartition encBits) encBits) encDomPoint := by
  open ComputableInPolyTime in
  have hgates := computableInPolyTime_sideGateAcc
    (encSparsePartition_rightVars_polyTime id') (encSparsePartition_rightOnly_polyTime id')
  exact encDomPoint_mk_polyTime (const (0 : ℕ)) (const false) (by polytime)
    (intBin_sub' (by polytime) hgates)

private theorem computableInPolyTime_mkBranchMeta :
    ComputableInPolyTime mkBranchMeta encSparsePartition encBranchMeta := by
  open ComputableInPolyTime in
  have hslack : ComputableInPolyTime
      (fun P : SparsePartition => P.leftVars.length + P.rightVars.length + P.freeVars.length + 1)
      encSparsePartition encNat :=
    binary_add' (binary_add' (binary_add'
      (length_list_binary encNat |>.comp (encSparsePartition_leftVars_polyTime id'))
      (length_list_binary encNat |>.comp (encSparsePartition_rightVars_polyTime id')))
      (length_list_binary encNat |>.comp (encSparsePartition_freeVars_polyTime id'))) (const 1)
  have hmCoord : ComputableInPolyTime maxCoordBound encSparsePartition encNat := by
    have hvals := mapWithInput
      (f := fun (P : SparsePartition) (g : BottomGate) =>
        (P.leftVars.length + P.rightVars.length + P.freeVars.length + 1) *
          (g.weights.map Int.natAbs).sum + g.bias.natAbs + 1)
      (encSparsePartition_crossing_polyTime id')
      (binary_add' (binary_add' (binary_mul' (hslack.comp (fst encSparsePartition encBottomGate))
        (binary_sum.comp (map intBin_natAbs |>.comp
          (encBottomGate_weights_polyTime (snd encSparsePartition encBottomGate)))))
        (intBin_natAbs.comp (encBottomGate_bias_polyTime (snd encSparsePartition encBottomGate))))
        (const 1))
    have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => max p.1.2 p.2)
        (encProd (encProd encNat encNat) encNat) encNat :=
      (ComputableInPolyTime.ite
        (binary_lt' (fst (encProd encNat encNat) encNat).snd'
          (snd (encProd encNat encNat) encNat))
        (snd (encProd encNat encNat) encNat) (fst (encProd encNat encNat) encNat).snd').of_enc_eq
        fun p => congrArg encNat (by
          by_cases h : p.1.2 < p.2
          · simp [h, Nat.le_of_lt]
          · simp [h, Nat.le_of_not_lt])
    have hfold := foldlWith_nat_le (par := fun _ : SparsePartition => (0 : ℕ))
      (step := fun (_ : ℕ) acc a => max acc a)
      (const (0 : ℕ)) hvals (const (0 : ℕ)) (binary_sum.comp hvals) hstep
      (fun _ => Nat.zero_le _) fun _ acc a ha hacc => max_le hacc (List.le_sum_of_mem ha)
    exact hfold.of_enc_eq fun P => by
      congr 1
      dsimp only [maxCoordBound]
      rw [List.foldl_map, foldl_max_eq_listMax, Nat.max_eq_right (Nat.zero_le _)]
  have haccBound : ComputableInPolyTime leafAccBound encSparsePartition encNat :=
    binary_mul' (const 2) (binary_add' (binary_add' (binary_add'
      (intBin_natAbs.comp
        (encSparseCircuitForm_topBias_polyTime (encSparsePartition_form_polyTime id')))
      (const 1))
      (binary_mul' hslack (binary_sum.comp (map intBin_natAbs |>.comp
        (encSparseCircuitForm_topDirect_polyTime (encSparsePartition_form_polyTime id'))))))
      (binary_sum.comp (map (intBin_natAbs.comp (encBottomGate_topW_polyTime id')) |>.comp
        (encSparseCircuitForm_bottomGates_polyTime (encSparsePartition_form_polyTime id')))))
  have hrounds : ComputableInPolyTime
      (fun P : SparsePartition => P.scaleS + 1 + P.crossing.length) encSparsePartition encUnary :=
    unary_add' (unary_add' (encSparsePartition_scaleS_polyTime id') (const 1))
      ((length_list encBottomGate).comp (encSparsePartition_crossing_polyTime id'))
  have hpar : ComputableInPolyTime domParams encSparsePartition encDomPassParams :=
    encDomPassParams_mk_polyTime
      ((map (encBottomGate_topW_polyTime id')).comp (encSparsePartition_crossing_polyTime id'))
      (unary_mul' (const 2) hrounds)
      (binary_size.comp (binary_add' (binary_mul' (const 2) hmCoord) (const 1)))
      (intBin_natCast.comp hmCoord)
  exact encBranchMeta_mk_polyTime id' hpar haccBound hmCoord hrounds
    (binary_size.comp (binary_add' (binary_mul' (const 2) haccBound) (const 1)))

private theorem computableInPolyTime_validBranchMeta :
    ComputableInPolyTime validBranchMeta encBranchMeta encBool := by
  open ComputableInPolyTime in
  have hP := encBranchMeta_part_polyTime id'
  have hm := computableInPolyTime_mkBranchMeta.comp hP
  have h1 := unary_beq ((length_list encNat).comp (encSparsePartition_leftVars_polyTime hP))
    (encSparsePartition_scaleS_polyTime hP)
  have h2 := unary_beq ((length_list encNat).comp (encSparsePartition_rightVars_polyTime hP))
    (encSparsePartition_scaleS_polyTime hP)
  have h3 := unary_beq (unary_sub'
    ((length_list encNat).comp (encSparsePartition_freeVars_polyTime hP))
    (encSparseCircuitForm_n_polyTime (encSparsePartition_form_polyTime hP))) (const 0)
  have h4 : ComputableInPolyTime (fun m : BranchMeta =>
      decide (m.par = (mkBranchMeta m.part).par)) encBranchMeta encBool :=
    (encBranchMeta_par_polyTime id').decide_eq' (encBranchMeta_par_polyTime hm)
  have h5 : ComputableInPolyTime (fun m : BranchMeta =>
      decide (m.coordBound = (mkBranchMeta m.part).coordBound)) encBranchMeta encBool :=
    (encBranchMeta_coordBound_polyTime id').decide_eq' (encBranchMeta_coordBound_polyTime hm)
  have h6 : ComputableInPolyTime (fun m : BranchMeta =>
      decide (m.accBound = (mkBranchMeta m.part).accBound)) encBranchMeta encBool :=
    (encBranchMeta_accBound_polyTime id').decide_eq' (encBranchMeta_accBound_polyTime hm)
  have h7 := unary_beq (encBranchMeta_rounds_polyTime id') (encBranchMeta_rounds_polyTime hm)
  have h8 := unary_beq (encBranchMeta_bAcc_polyTime id')
    (binary_size.comp (binary_add' (binary_mul' (const 2) (encBranchMeta_accBound_polyTime id'))
      (const 1)))
  have htopSum (f : SparsePartition → List BottomGate)
      (hf : ComputableInPolyTime f encSparsePartition (encList encBottomGate)) :=
    binary_sum.comp ((map (intBin_natAbs.comp (encBottomGate_topW_polyTime id'))).comp (hf.comp hP))
  have hlhs := binary_add' (binary_add' (htopSum _ (encSparsePartition_crossing_polyTime id'))
    (htopSum _ (encSparsePartition_leftOnly_polyTime id')))
    (htopSum _ (encSparsePartition_rightOnly_polyTime id'))
  have hrhs := htopSum (fun P => P.form.bottomGates)
    (encSparseCircuitForm_bottomGates_polyTime (encSparsePartition_form_polyTime id'))
  have h9 := binary_lt' hlhs (binary_add' hrhs (const 1))
  exact (bool_and' (bool_and' (bool_and' (bool_and' h1 h2) (bool_and' h3 h4))
    (bool_and' (bool_and' h5 h6) (bool_and' h7 h8))) h9).of_enc_eq fun m => by
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [validBranchMeta, Bool.and_eq_true, Function.comp_apply, and_assoc]
      simp only [beq_iff_eq, decide_eq_true_eq, Nat.sub_eq_zero_iff_le, Nat.lt_succ_iff]
      simp only [mkBranchMeta, Function.comp_def]

private theorem computableInPolyTime_leafSortKey :
    ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × DomPoint =>
      leafSortKey q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd encNat (encProd encUnary encUnary)) encDomPoint) encBits := by
  open ComputableInPolyTime in
  let encK := encProd encNat (encProd encUnary encUnary)
  have hb0 : ComputableInPolyTime (fun b : Bool => [!b]) encBool encBits := of_finite _
  have hbit := hb0.comp (encDomPoint_isRed_polyTime (snd encK encDomPoint))
  have hacc := intBin_toNat.comp (intBin_sub'
    (intBin_natCast.comp (fst encK encDomPoint).fst')
    (encDomPoint_acc_polyTime (snd encK encDomPoint)))
  have hmid := bitsLow (fst encK encDomPoint).snd'.fst' hacc
  have hhi := bitsLow (fst encK encDomPoint).snd'.snd'
    (encDomPoint_subId_polyTime (snd encK encDomPoint))
  exact (bitsAppend (bitsAppend hbit hmid) hhi).of_enc_eq fun _ =>
    congrArg encBits (leafSortKey_eq _ _ _ _)

private theorem two_pow_scaleS_le_branchPotBound (m : BranchMeta)
    (hm : validBranchMeta m = true) :
    2 ^ m.part.scaleS ≤ branchPotBound m := by
  simp only [branchPotBound, hm, ↓reduceIte, potFactor]
  have hpos : 1 ≤ Nat.choose (m.part.scaleS + 1 + m.part.crossing.length + 1)
      (m.part.crossing.length + 1) := Nat.choose_pos (by omega)
  have h1 : 1 ≤ 2 * Nat.choose (m.part.scaleS + 1 + m.part.crossing.length + 1)
      (m.part.crossing.length + 1) - 1 := by omega
  have h2 : 2 ^ m.part.scaleS ≤ 2 ^ (m.part.scaleS + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  exact h2.trans (Nat.le_mul_of_pos_left _ h1)

private theorem one_le_branchPotBound (m : BranchMeta) : 1 ≤ branchPotBound m := by
  by_cases hm : validBranchMeta m = true
  · exact Nat.one_le_two_pow.trans (two_pow_scaleS_le_branchPotBound m hm)
  · simp [branchPotBound, hm]

private theorem branchPotBound_le_pow (m : BranchMeta) :
    branchPotBound m ≤ 2 ^ (2 * m.part.scaleS + m.part.crossing.length + 5) := by
  by_cases hm : validBranchMeta m = true
  · simp only [branchPotBound, hm, ↓reduceIte, potFactor]
    have hch := Nat.choose_le_two_pow (m.part.scaleS + 1 + m.part.crossing.length + 1)
      (m.part.crossing.length + 1)
    have hEq : m.part.scaleS + 1 + m.part.crossing.length + 1 =
        m.part.scaleS + m.part.crossing.length + 2 := by omega
    rw [hEq] at hch ⊢
    have hsub : 2 * Nat.choose (m.part.scaleS + m.part.crossing.length + 2)
        (m.part.crossing.length + 1) - 1 ≤
        2 ^ (m.part.scaleS + m.part.crossing.length + 3) := by
      rw [pow_succ']; omega
    calc _ ≤ 2 ^ (m.part.scaleS + m.part.crossing.length + 3) * 2 ^ (m.part.scaleS + 1) :=
          Nat.mul_le_mul_right _ hsub
      _ = 2 ^ (2 * m.part.scaleS + m.part.crossing.length + 4) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * m.part.scaleS + m.part.crossing.length + 5) :=
          Nat.pow_le_pow_right (by decide) (by omega)
  · simp only [branchPotBound, hm, Bool.false_eq_true, ↓reduceIte]; exact Nat.one_le_two_pow

private theorem validBranchMeta_point_enc_le (m : BranchMeta) (hm : validBranchMeta m = true)
    (t : ℕ) (ht : t ≤ m.rounds) (pts : List DomPoint)
    (hinv : BentleyInv m.par m.rounds m.accBound m.part.crossing.length t pts) :
    (∀ q ∈ pts, (encDomPoint q).length ≤ 100 * ((encBranchMeta m).length + 1) ^ 2) ∧
    (encDomPassParams m.par).length ≤ 10 * ((encBranchMeta m).length + 1) := by
  have hm' := hm
  simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm'
  rcases hm' with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hpar⟩, hmCoord⟩, _⟩, hR⟩, _⟩, _⟩
  have hsub_len : m.par.bSub ≤ (encBranchMeta m).length := by
    have h := (encDomPassParams_bSub_length_le m.par).trans (encBranchMeta_par_length_le m)
    simpa only [encUnary_apply, List.length_replicate] using h
  have hcoord_len : m.par.bCoord ≤ (encBranchMeta m).length := by
    have h := (encDomPassParams_bCoord_length_le m.par).trans (encBranchMeta_par_length_le m)
    simpa only [encUnary_apply, List.length_replicate] using h
  have hacc_len : m.accBound.size ≤ (encBranchMeta m).length := by
    rw [← length_encNat_eq_size]; exact encBranchMeta_accBound_length_le m
  have hD_len : m.part.crossing.length ≤ (encBranchMeta m).length :=
    (length_le_length_encList encBottomGate _).trans
      ((encSparsePartition_crossing_length_le m.part).trans (encBranchMeta_part_length_le m))
  have hpar_len : (encDomPassParams m.par).length ≤ (encBranchMeta m).length :=
    encBranchMeta_par_length_le m
  refine ⟨fun q hq => ?_, hpar_len.trans (by omega)⟩
  have hqSub : q.subId.size ≤ m.par.bSub := Nat.size_le.mpr (by
    have h1 := hinv.hsub q hq
    have h4 : 4 ^ t ≤ 2 ^ m.par.bSub := by
      calc 4 ^ t ≤ 4 ^ m.rounds := Nat.pow_le_pow_right (by decide) ht
        _ = 2 ^ (2 * m.rounds) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
        _ = 2 ^ m.par.bSub := by rw [hpar]; simp [domParams, hR]
    exact h1.trans_le h4)
  have hqC : ∀ c ∈ q.coords, c.natAbs.size ≤ m.par.bCoord + 1 := fun c hc => Nat.size_le.mpr (by
    have ⟨hnonneg, hlt⟩ := hinv.hcoord q hq c hc
    have hshift : m.par.coordShift = (m.coordBound : ℤ) := by
      rw [hpar]; simp only [domParams, hmCoord]
    have hbC : m.par.bCoord = (2 * m.coordBound + 1).size := by
      rw [hpar]; simp only [domParams, hmCoord]
    have hcb : m.coordBound < 2 ^ m.par.bCoord := by
      rw [hbC]; exact lt_of_le_of_lt (by omega) (Nat.lt_size_self _)
    have hcabs : c.natAbs ≤ (c + m.par.coordShift).toNat + m.coordBound := by
      rw [hshift] at hnonneg ⊢; omega
    rw [pow_succ]; omega)
  have hqAcc : q.acc.natAbs.size ≤ m.accBound.size :=
    Nat.size_le_size (le_trans (by omega) (hinv.hacc q hq))
  have hlen_pt := length_encDomPoint_le q (hqSub.trans hsub_len) ((hinv.hlen q hq).trans hD_len)
    (fun c hc => (hqC c hc).trans (Nat.add_le_add_right hcoord_len 1)) (hqAcc.trans hacc_len)
  have hW : (encBranchMeta m).length ≤ (encBranchMeta m).length + 1 := Nat.le_succ _
  have hW1 : 1 ≤ ((encBranchMeta m).length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have hmul : 10 * (encBranchMeta m).length * (2 * ((encBranchMeta m).length + 1) + 3) ≤
      50 * ((encBranchMeta m).length + 1) ^ 2 := by
    have h3 : 2 * ((encBranchMeta m).length + 1) + 3 ≤ 5 * ((encBranchMeta m).length + 1) := by
      omega
    calc 10 * (encBranchMeta m).length * (2 * ((encBranchMeta m).length + 1) + 3)
        ≤ 10 * ((encBranchMeta m).length + 1) * (5 * ((encBranchMeta m).length + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 10 hW) h3
      _ = 50 * ((encBranchMeta m).length + 1) ^ 2 := by ring
  have hWsq : (encBranchMeta m).length + 1 ≤ ((encBranchMeta m).length + 1) ^ 2 :=
    Nat.le_self_pow (by decide) _
  omega

/-- Encoding width parameter for `(m, idx)` inputs to `countBranch`. -/
private def branchWidth (p : BranchMeta × ℕ) : ℕ :=
  (encBranchMeta p.1).length + (encNat p.2).length + 1

private theorem branchMeta_scaleS_crossing_le (m : BranchMeta) :
    m.part.scaleS ≤ (encBranchMeta m).length ∧
    m.part.crossing.length ≤ (encBranchMeta m).length := by
  have hs : m.part.scaleS ≤ (encBranchMeta m).length := by
    have h := (encSparsePartition_scaleS_length_le m.part).trans (encBranchMeta_part_length_le m)
    simpa only [encUnary_apply, List.length_replicate] using h
  have hd : m.part.crossing.length ≤ (encBranchMeta m).length :=
    (length_le_length_encList encBottomGate _).trans
      ((encSparsePartition_crossing_length_le m.part).trans (encBranchMeta_part_length_le m))
  exact ⟨hs, hd⟩

private theorem size_succ_le_ten_branchWidth {p : BranchMeta × ℕ} {len : ℕ}
    (hlen : len ≤ branchPotBound p.1) :
    Nat.size (len + 1) ≤ 10 * branchWidth p := by
  have hlt : len + 1 < 2 ^ (2 * p.1.part.scaleS + p.1.part.crossing.length + 6) := by
    have hlen_b := hlen.trans (branchPotBound_le_pow p.1)
    have hge2 : 2 ≤ 2 ^ (2 * p.1.part.scaleS + p.1.part.crossing.length + 5) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 1 ≤ 2 * p.1.part.scaleS + p.1.part.crossing.length + 5)
    rw [pow_succ]
    omega
  have ⟨hs1, hd1⟩ := branchMeta_scaleS_crossing_le p.1
  refine (Nat.size_le.mpr hlt).trans ?_
  dsimp only [branchWidth]
  omega

private def branchWidthSq (p : BranchMeta × ℕ) : ℕ :=
  (branchWidth p) ^ 2

private theorem branchWidth_le_branchWidthSq (p : BranchMeta × ℕ) :
    branchWidth p ≤ branchWidthSq p := by
  have h1 : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
  dsimp only [branchWidthSq]; nlinarith

private theorem branchWidthSq_pow_le (p : BranchMeta × ℕ) (d : ℕ) :
    (branchWidthSq p + 1) ^ d ≤ 2 ^ d * (branchWidth p) ^ (2 * d) := by
  have h1 : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
  have h2 : branchWidthSq p + 1 ≤ 2 * (branchWidth p) ^ 2 := by
    dsimp only [branchWidthSq]; nlinarith
  calc (branchWidthSq p + 1) ^ d ≤ (2 * (branchWidth p) ^ 2) ^ d := Nat.pow_le_pow_left h2 d
    _ = 2 ^ d * ((branchWidth p) ^ 2) ^ d := Nat.mul_pow _ _ _
    _ = 2 ^ d * (branchWidth p) ^ (2 * d) := by rw [← Nat.pow_mul]

private theorem branch_enc_pow_le_linearPolyBox (e d : ℕ) (hed : e ≤ d) :
    (fun p : BranchMeta × ℕ => ((encProd encBranchMeta encNat p).length + 1) ^ e) ≼
      fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d := by
  refine ⟨3 ^ e, fun p => ?_⟩
  have hbw : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
  have hEnc : (encProd encBranchMeta encNat p).length + 1 ≤ 3 * (branchWidthSq p + 1) := by
    have h1 : (encProd encBranchMeta encNat p).length + 1 ≤ 3 * branchWidth p := by
      dsimp only [branchWidth]; enc_len
    exact h1.trans (Nat.mul_le_mul_left 3 (Nat.le_trans (branchWidth_le_branchWidthSq p)
      (Nat.le_succ _)))
  have hpow : ((encProd encBranchMeta encNat p).length + 1) ^ e ≤
      3 ^ e * (branchWidthSq p + 1) ^ d :=
    (Nat.pow_le_pow_left hEnc e).trans ((Nat.mul_pow 3 (branchWidthSq p + 1) e).le.trans
      (Nat.mul_le_mul_left (3 ^ e)
        (Nat.pow_le_pow_right (Nat.succ_pos (branchWidthSq p)) hed)))
  dsimp only [linearPolyBox]
  calc ((encProd encBranchMeta encNat p).length + 1) ^ e
      ≤ 3 ^ e * (branchWidthSq p + 1) ^ d := hpow
    _ ≤ 3 ^ e * ((branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ d) :=
        Nat.mul_le_mul_left (3 ^ e)
          (Nat.le_mul_of_pos_left ((branchWidthSq p + 1) ^ d) (Nat.succ_pos (branchPotBound p.1)))
    _ ≤ 3 ^ e * ((encProd encBranchMeta encNat p).length +
          (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ d + 1) :=
        Nat.mul_le_mul_left (3 ^ e)
          ((Nat.le_add_left ((branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ d)
            (encProd encBranchMeta encNat p).length).trans (Nat.le_succ _))

private theorem computableInO_polyTime_box {α : Type} {encA : α ↪ List Bool}
    {f : BranchMeta × ℕ → α}
    (hf : ComputableInPolyTime f (encProd encBranchMeta encNat) encA) :
    ∃ d, ComputableInO f (encProd encBranchMeta encNat) encA
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  obtain ⟨d, hd⟩ := hf.exists_computableInO_pow
  have hb := branch_enc_pow_le_linearPolyBox d d le_rfl
  exact ⟨d, hd.weaken hb hb⟩

private theorem filteredMasks_len_bounds {varsFn : SparsePartition → List ℕ}
    (hspec : ∀ m, validBranchMeta m = true → (varsFn m.part).length = m.part.scaleS)
    (hle : ∀ m, (varsFn m.part).length ≤ (encBranchMeta m).length) (p : BranchMeta × ℕ) :
    let n := if validBranchMeta p.1 then (varsFn p.1.part).length else 0
    n ≤ branchWidthSq p ∧ 2 ^ n ≤ branchPotBound p.1 := by
  intro n
  have hbw := branchWidth_le_branchWidthSq p
  refine ⟨?_, ?_⟩
  · dsimp only [n, branchWidth] at hbw ⊢
    split_ifs
    · exact (hle p.1).trans (by omega)
    · exact Nat.zero_le _
  · dsimp only [n]
    by_cases hv : validBranchMeta p.1 = true
    · simp only [hv, ↓reduceIte, hspec p.1 hv]
      exact two_pow_scaleS_le_branchPotBound p.1 hv
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, pow_zero]
      exact one_le_branchPotBound p.1

private theorem computableInO_masks_box {varsFn : SparsePartition → List ℕ}
    (hvars : ComputableInPolyTime varsFn encSparsePartition (encList encNat))
    (hspec : ∀ m, validBranchMeta m = true → (varsFn m.part).length = m.part.scaleS)
    (hle : ∀ m, (varsFn m.part).length ≤ (encBranchMeta m).length) :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ =>
        allMasks (if validBranchMeta p.1 then (varsFn p.1.part).length else 0))
      (encProd encBranchMeta encNat) (encList encBits)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  open ComputableInPolyTime in
  let lenFn (p : BranchMeta × ℕ) : ℕ :=
    if validBranchMeta p.1 then (varsFn p.1.part).length else 0
  have hlenPT : ComputableInPolyTime lenFn (encProd encBranchMeta encNat) encNat :=
    ComputableInPolyTime.ite (computableInPolyTime_validBranchMeta.comp (fst encBranchMeta encNat))
      ((length_list_binary encNat).comp
        (hvars.comp (encBranchMeta_part_polyTime (fst encBranchMeta encNat))))
      (const 0)
  obtain ⟨dL, io_len⟩ := hlenPT.exists_computableInO_pow
  obtain ⟨dM, io_masks⟩ := computableInO_allMasks
  let D := max dL dM
  refine ⟨D, (io_masks.comp io_len).weaken ⟨3 ^ D + 1, fun p => ?_⟩
    ⟨3 ^ D + 1, fun p => ?_⟩⟩
  all_goals
    dsimp only [linearPolyBox]
    have hEnc : (encProd encBranchMeta encNat p).length + 1 ≤ 3 * branchWidth p := by
      dsimp only [branchWidth]; enc_len
    have hbw := branchWidth_le_branchWidthSq p
    have hPowL : ((encProd encBranchMeta encNat p).length + 1) ^ dL ≤
        3 ^ D * (branchWidthSq p + 1) ^ D :=
      (Nat.pow_le_pow_left (hEnc.trans (Nat.mul_le_mul_left 3 (hbw.trans (Nat.le_succ _))))
        dL).trans
        ((Nat.mul_pow 3 (branchWidthSq p + 1) dL).le.trans
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
            (Nat.pow_le_pow_right (Nat.succ_pos (branchWidthSq p)) (le_max_left _ _))))
    obtain ⟨hlen_le, htwo⟩ := filteredMasks_len_bounds hspec hle p
    have hPowM : 2 ^ lenFn p * (lenFn p + 1) ^ dM ≤
        branchPotBound p.1 * (branchWidthSq p + 1) ^ D :=
      Nat.mul_le_mul htwo
        ((Nat.pow_le_pow_left (Nat.add_le_add_right hlen_le 1) dM).trans
          (Nat.pow_le_pow_right (Nat.succ_pos (branchWidthSq p)) (le_max_right _ _)))
    have hA : ((encProd encBranchMeta encNat p).length + 1) ^ dL ≤
        3 ^ D * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
          (branchWidthSq p) D :=
      hPowL.trans (Nat.mul_le_mul_left (3 ^ D)
        ((Nat.le_mul_of_pos_left ((branchWidthSq p + 1) ^ D)
          (Nat.succ_pos (branchPotBound p.1))).trans
          (Nat.le_add_left ((branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ D)
            (encProd encBranchMeta encNat p).length)))
    have hB : 2 ^ lenFn p * (lenFn p + 1) ^ dM ≤
        linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
          (branchWidthSq p) D :=
      hPowM.trans ((Nat.mul_le_mul_right ((branchWidthSq p + 1) ^ D)
          (Nat.le_succ (branchPotBound p.1))).trans
        (Nat.le_add_left ((branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ D)
          (encProd encBranchMeta encNat p).length))
    calc ((encProd encBranchMeta encNat p).length + 1) ^ dL +
          2 ^ lenFn p * (lenFn p + 1) ^ dM
        ≤ 3 ^ D * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D +
          linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D := Nat.add_le_add hA hB
      _ = (3 ^ D + 1) * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D := by ring
      _ ≤ (3 ^ D + 1) * (linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D + 1) :=
          Nat.mul_le_mul_left (3 ^ D + 1) (Nat.le_succ _)

private theorem computableInO_filteredMasks_box {varsFn : SparsePartition → List ℕ}
    (hvars : ComputableInPolyTime varsFn encSparsePartition (encList encNat))
    (hspec : ∀ m, validBranchMeta m = true → (varsFn m.part).length = m.part.scaleS)
    (hle : ∀ m, (varsFn m.part).length ≤ (encBranchMeta m).length) :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ =>
        if validBranchMeta p.1 then allMasks (varsFn p.1.part).length else [])
      (encProd encBranchMeta encNat) (encList encBits)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  obtain ⟨dM, io_masks⟩ := computableInO_masks_box hvars hspec hle
  obtain ⟨_, io_val⟩ := computableInO_polyTime_box
    (computableInPolyTime_validBranchMeta.comp (ComputableInPolyTime.fst encBranchMeta encNat))
  have hP_sz : (fun p : BranchMeta × ℕ => (encBool (validBranchMeta p.1)).length) ≼
      branchWidthSq := ⟨2, fun p => by
    have h1 := encBool_length_le_two (validBranchMeta p.1)
    have hbw := branchWidth_le_branchWidthSq p
    dsimp only [branchWidth] at hbw
    dsimp only; omega⟩
  have hL_len : (fun p : BranchMeta × ℕ =>
      (allMasks (if validBranchMeta p.1 then (varsFn p.1.part).length else 0)).length) ≼
      fun p => branchPotBound p.1 := ⟨1, fun p => by
    dsimp only
    rw [length_allMasks]
    have := (filteredMasks_len_bounds hspec hle p).2
    omega⟩
  have hL_mem : ∃ c, ∀ p : BranchMeta × ℕ,
      ∀ bs ∈ allMasks (if validBranchMeta p.1 then (varsFn p.1.part).length else 0),
        (encBits bs).length ≤ c * (branchWidthSq p + 1) := ⟨1, fun p bs hbs => by
    rw [allMasks_eq, List.mem_map] at hbs
    obtain ⟨j, _, rfl⟩ := hbs
    rw [encBits_apply, length_lowBits]
    have := (filteredMasks_len_bounds hspec hle p).1
    omega⟩
  obtain ⟨dF, io_filt⟩ := computableInO_streamFilterWith_box io_val io_masks
    (ComputableInPolyTime.fst encBool encBits) hP_sz hL_len hL_mem
  refine ⟨dF, io_filt.of_enc_eq fun p => congrArg (encList encBits) ?_⟩
  by_cases hv : validBranchMeta p.1 = true <;> simp [hv]

private theorem computableInO_initHalf {varsFn : SparsePartition → List ℕ}
    {ptFn : (SparsePartition × List Bool) × List Bool → DomPoint}
    (hvars : ComputableInPolyTime varsFn encSparsePartition (encList encNat))
    (hspec : ∀ m, validBranchMeta m = true → (varsFn m.part).length = m.part.scaleS)
    (hle : ∀ m, (varsFn m.part).length ≤ (encBranchMeta m).length)
    (hpt : ComputableInPolyTime ptFn
      (encProd (encProd encSparsePartition encBits) encBits) encDomPoint) :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ =>
        (if validBranchMeta p.1 then allMasks (varsFn p.1.part).length else []).map
          fun bs => ptFn ((p.1.part, BitString.lowBits p.1.part.freeVars.length p.2), bs))
      (encProd encBranchMeta encNat) (encList encDomPoint)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  open ComputableInPolyTime in
  have hctxPT : ComputableInPolyTime (fun p : BranchMeta × ℕ =>
      (p.1.part, BitString.lowBits p.1.part.freeVars.length p.2))
      (encProd encBranchMeta encNat) (encProd encSparsePartition encBits) :=
    (encBranchMeta_part_polyTime (fst encBranchMeta encNat)).prod
      (bitsLow ((length_list encNat).comp (encSparsePartition_freeVars_polyTime
        (encBranchMeta_part_polyTime (fst encBranchMeta encNat)))) (snd encBranchMeta encNat))
  obtain ⟨_, io_ctx⟩ := computableInO_polyTime_box hctxPT
  obtain ⟨_, io_masks⟩ := computableInO_filteredMasks_box hvars hspec hle
  have hP_sz : (fun p : BranchMeta × ℕ =>
      (encProd encSparsePartition encBits
        (p.1.part, BitString.lowBits p.1.part.freeVars.length p.2)).length) ≼ branchWidthSq :=
    ⟨10, fun p => by
    have h1 : (encSparsePartition p.1.part).length ≤ (encBranchMeta p.1).length :=
      encBranchMeta_part_length_le p.1
    have h2 : p.1.part.freeVars.length ≤ (encBranchMeta p.1).length :=
      (length_le_length_encList encNat _).trans
        ((encSparsePartition_freeVars_length_le p.1.part).trans h1)
    have hbw := branchWidth_le_branchWidthSq p
    dsimp only [branchWidth] at hbw
    simp only [length_encProd, encBits_apply, length_lowBits]; omega⟩
  have hL_len : (fun p : BranchMeta × ℕ =>
      (if validBranchMeta p.1 then allMasks (varsFn p.1.part).length else []).length) ≼
      fun p => branchPotBound p.1 := ⟨1, fun p => by
    by_cases hv : validBranchMeta p.1 = true
    · simp only [hv, ↓reduceIte, length_allMasks, hspec p.1 hv]
      have h2 := two_pow_scaleS_le_branchPotBound p.1 hv
      omega
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      exact Nat.zero_le _⟩
  have hL_mem : ∃ c, ∀ p : BranchMeta × ℕ,
      ∀ bs ∈ (if validBranchMeta p.1 then allMasks (varsFn p.1.part).length else []),
        (encBits bs).length ≤ c * (branchWidthSq p + 1) := ⟨1, fun p bs hbs => by
    by_cases hv : validBranchMeta p.1 = true
    · simp only [hv, ↓reduceIte, allMasks_eq, List.mem_map] at hbs
      obtain ⟨j, _, rfl⟩ := hbs
      have hbw := branchWidth_le_branchWidthSq p
      rw [encBits_apply, length_lowBits]
      dsimp only [branchWidth] at hbw
      exact (hle p.1).trans (by omega)
    · simp [hv] at hbs⟩
  exact computableInO_streamMapWith_box io_ctx io_masks hpt hP_sz hL_len hL_mem

private theorem computableInO_initPoints :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ =>
        if validBranchMeta p.1 then
          (p.1.par, initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))
        else (default, []))
      (encProd encBranchMeta encNat) (encProd encDomPassParams (encList encDomPoint))
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  open ComputableInPolyTime in
  obtain ⟨_, io_par⟩ := computableInO_polyTime_box
    (ComputableInPolyTime.ite (computableInPolyTime_validBranchMeta.comp (fst encBranchMeta encNat))
      (encBranchMeta_par_polyTime (fst encBranchMeta encNat)) (const default))
  obtain ⟨_, io_red⟩ := computableInO_initHalf (encSparsePartition_leftVars_polyTime id')
    (fun m hm => by
      simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.1.1.1.1.1.1.1.1)
    (fun m => (length_le_length_encList encNat _).trans
      ((encSparsePartition_leftVars_length_le m.part).trans (encBranchMeta_part_length_le m)))
    computableInPolyTime_redPoint
  obtain ⟨_, io_blue⟩ := computableInO_initHalf (encSparsePartition_rightVars_polyTime id')
    (fun m hm => by
      simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.1.1.1.1.1.1.1.2)
    (fun m => (length_le_length_encList encNat _).trans
      ((encSparsePartition_rightVars_length_le m.part).trans (encBranchMeta_part_length_le m)))
    computableInPolyTime_bluePoint
  refine ⟨_, (computableInO_prod_box io_par (computableInO_append_box io_red io_blue)).of_enc_eq
    fun p => congrArg (encProd encDomPassParams (encList encDomPoint)) ?_⟩
  by_cases hv : validBranchMeta p.1 = true
  · simp only [Function.comp_apply, hv, ↓reduceIte, initPoints_eq]
  · simp only [Function.comp_apply, hv, Bool.false_eq_true, ↓reduceIte, List.map_nil,
      List.append_nil]

private theorem valid_traj_bounds (p : BranchMeta × ℕ) (hm : validBranchMeta p.1 = true)
    (t : ℕ) (ht : t ≤ p.1.rounds) :
    let pts := (bentleyPass p.1.par)^[t]
      (initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))
    pts.length ≤ branchPotBound p.1 ∧
    passScale p.1.par pts ≤ 200 * (branchWidth p) ^ 2 ∧
    (∀ q ∈ pts, (encDomPoint q).length ≤ 100 * (branchWidth p) ^ 2) ∧
    (encProd encDomPassParams (encList encDomPoint) (p.1.par, pts)).length ≤
      (branchPotBound p.1 + 1) * (1000 * (branchWidth p) ^ 2) := by
  have hbw : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
  obtain ⟨hbSub, hinv0⟩ :=
    validBranchMeta_bentleyInv p.1 hm (BitString.lowBits p.1.part.freeVars.length p.2)
  obtain ⟨_, hinv, hpot⟩ := bentleyPass_iterate_spec p.1.par (fun _ _ => true) p.1.rounds
    p.1.accBound p.1.part.crossing.length hbSub _ hinv0 t ht
  set pts := (bentleyPass p.1.par)^[t]
    (initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))
  have hlen : pts.length ≤ branchPotBound p.1 :=
    (length_le_totalPot hinv.hsub).trans
      (hpot.trans (totalPot_init_eq_branchPotBound p.1 hm _).le)
  obtain ⟨hpts_enc, hpar_enc⟩ := validBranchMeta_point_enc_le p.1 hm t ht pts hinv
  have hmW : (encBranchMeta p.1).length + 1 ≤ branchWidth p := by
    dsimp only [branchWidth]; omega
  have hpts_W : ∀ q ∈ pts, (encDomPoint q).length ≤ 100 * (branchWidth p) ^ 2 := fun q hq =>
    (hpts_enc q hq).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmW 2))
  have hpar_W : (encDomPassParams p.1.par).length ≤ 10 * branchWidth p :=
    hpar_enc.trans (Nat.mul_le_mul_left _ hmW)
  have hsz := size_succ_le_ten_branchWidth hlen
  have hmax : listMax (fun q => (encDomPoint q).length) pts ≤ 100 * (branchWidth p) ^ 2 :=
    listMax_le hpts_W
  have hbw2 : 1 ≤ (branchWidth p) ^ 2 := Nat.one_le_pow 2 _ hbw
  have hbw_sq : branchWidth p ≤ (branchWidth p) ^ 2 := branchWidth_le_branchWidthSq p
  have hlist_enc : (encList encDomPoint pts).length ≤
      branchPotBound p.1 * (201 * (branchWidth p) ^ 2) := by
    have hb2 : 2 * (100 * (branchWidth p) ^ 2) + 1 ≤ 201 * (branchWidth p) ^ 2 := by omega
    exact (length_encList_le encDomPoint pts hpts_W).trans (Nat.mul_le_mul hlen hb2)
  refine ⟨hlen, ?_, hpts_W, ?_⟩
  · dsimp only [passScale]; omega
  · simp only [length_encProd]
    have h1 : 2 * (encDomPassParams p.1.par).length + 1 ≤ 100 * (branchWidth p) ^ 2 := by omega
    calc 2 * (encDomPassParams p.1.par).length + 1 + (encList encDomPoint pts).length
        ≤ branchPotBound p.1 * (201 * (branchWidth p) ^ 2) + 100 * (branchWidth p) ^ 2 := by omega
      _ ≤ (branchPotBound p.1 + 1) * (1000 * (branchWidth p) ^ 2) := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

private theorem inner_traj_bounds (p : BranchMeta × ℕ) (t : ℕ)
    (ht : t ≤ if validBranchMeta p.1 then p.1.rounds else 0) :
    let init : DomPassParams × List DomPoint :=
      if validBranchMeta p.1 then
        (p.1.par, initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))
      else (default, [])
    let st := (fun q : DomPassParams × List DomPoint => (q.1, bentleyPass q.1 q.2))^[t] init
    st.2.length ≤ branchPotBound p.1 ∧
    passScale st.1 st.2 ≤ 200 * (branchWidth p) ^ 2 ∧
    (∀ q ∈ st.2, (encDomPoint q).length ≤ 100 * (branchWidth p) ^ 2) ∧
    (encProd encDomPassParams (encList encDomPoint) st).length ≤
      (branchPotBound p.1 + 1) * (1000 * (branchWidth p) ^ 2) := by
  intro init st
  by_cases hm : validBranchMeta p.1 = true
  · have hst : st = (p.1.par, (bentleyPass p.1.par)^[t]
        (initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))) := by
      simp only [st, init, hm, ↓reduceIte, step_iterate_eq]
    rw [hst]
    exact valid_traj_bounds p hm t (by simpa only [hm, ↓reduceIte] using ht)
  · have ht0 : t = 0 := by simp only [hm, Bool.false_eq_true, ↓reduceIte] at ht; omega
    have hst : st = (default, []) := by
      simp only [st, init, hm, Bool.false_eq_true, ↓reduceIte, ht0, Function.iterate_zero_apply]
    have hdef0 : (default : DomPassParams) = ⟨[], 0, 0, 0⟩ := rfl
    have hpar0 : (encDomPassParams default).length ≤ 10 := by
      have h0 := length_encDomPassParams_le default
      rw [hdef0] at h0 ⊢
      enc_len [Int.natAbs_zero, Nat.size_zero] at h0
    have hbw : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
    have hbw2 : 1 ≤ (branchWidth p) ^ 2 := Nat.one_le_pow 2 _ hbw
    have hpot1 := one_le_branchPotBound p.1
    rw [hst]
    refine ⟨by
        simp only [branchPotBound, hm, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega,
      ?_, fun _ hq => absurd hq List.not_mem_nil, ?_⟩
    · dsimp only [passScale, listMax]
      rw [List.map_nil, List.foldr_nil, Nat.add_zero]
      have hsz1 : (([] : List DomPoint).length + 1).size = 1 := by decide
      rw [hsz1]; omega
    · simp only [length_encProd, encList_nil, List.length_nil]
      calc 2 * (encDomPassParams default).length + 1 + 0 ≤ 21 := by omega
        _ ≤ 1 * (1000 * 1) := by decide
        _ ≤ (branchPotBound p.1 + 1) * (1000 * (branchWidth p) ^ 2) :=
            Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.mul_le_mul_left 1000 hbw2)

private theorem runBentleyBranch_loop_le (dN dI dP : ℕ) (p : BranchMeta × ℕ) :
    let n := if validBranchMeta p.1 then p.1.rounds else 0
    let R := (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1)
    let B := 1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1)
    let D := max (max dN dI) (max dP 2 + 1)
    (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) ≤
      6 * (1000 + 2 * 200 ^ dP + 1009) * linearPolyBox (encProd encBranchMeta encNat p).length
        (branchPotBound p.1) (branchWidthSq p) D := by
  intro n R B D
  have hbw := branchWidth_le_branchWidthSq p
  have hW1 : 1 ≤ branchWidthSq p + 1 := Nat.succ_pos _
  have hn_le : n + 1 ≤ 3 * (branchWidthSq p + 1) := by
    dsimp only [n]
    split_ifs with hv
    · have hv' := hv
      simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hv'
      have hR := hv'.1.1.2
      have ⟨hs, hd⟩ := branchMeta_scaleS_crossing_le p.1
      dsimp only [branchWidth] at hbw
      omega
    · omega
  have hlenN : (encNat n).length + 1 ≤ 3 * (branchWidthSq p + 1) :=
    (Nat.add_le_add_right (length_encNat_le_self n) 1).trans hn_le
  have hR_le : R ≤ (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) *
      (branchWidthSq p + 1) ^ (max dP 2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
  have hB_le : B ≤ 1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 2) :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have hNsq : ((encNat n).length + 1) ^ 2 ≤
      9 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 2) := by
    have h1 : ((encNat n).length + 1) ^ 2 ≤ 9 * (branchWidthSq p + 1) ^ (max dP 2) := by
      calc ((encNat n).length + 1) ^ 2
          ≤ (3 * (branchWidthSq p + 1)) ^ 2 := Nat.pow_le_pow_left hlenN 2
        _ = 9 * (branchWidthSq p + 1) ^ 2 := by ring
        _ ≤ 9 * (branchWidthSq p + 1) ^ (max dP 2) :=
            Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right hW1 (le_max_right _ _))
    exact h1.trans (Nat.mul_le_mul_right _
      (by nlinarith [Nat.succ_pos (branchPotBound p.1)]))
  have hsum : R + B + ((encNat n).length + 1) ^ 2 ≤
      (1000 + 2 * 200 ^ dP + 1009) * (branchPotBound p.1 + 1) *
        (branchWidthSq p + 1) ^ (max dP 2) :=
    (Nat.add_le_add (Nat.add_le_add hR_le hB_le) hNsq).trans_eq (by ring)
  have h1 : (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 2 + 1) ≤
      linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (le_max_right _ _))).trans
      (Nat.le_add_left _ _)
  have hmul : (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) ≤
      3 * (1000 + 2 * 200 ^ dP + 1009) *
        ((branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 2 + 1)) :=
    (Nat.mul_le_mul hn_le hsum).trans_eq (by
      rw [pow_succ]
      ring)
  exact (hmul.trans (Nat.mul_le_mul_left _ h1)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

private theorem runBentleyBranch_bounds_le (dN dI dP : ℕ) (p : BranchMeta × ℕ) :
    let n := if validBranchMeta p.1 then p.1.rounds else 0
    let R := (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1)
    let B := 1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1)
    let D := max (max dN dI) (max dP 2 + 1)
    let C := 2 * (3 ^ dN + 6 * (1000 + 2 * 200 ^ dP + 1009) + 10)
    ((encProd encBranchMeta encNat p).length + 1) ^ dN +
      linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) dI + (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) ≤
      C * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D ∧
    ((encProd encBranchMeta encNat p).length + 1) ^ dN +
      linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) dI + R + B + (encNat n).length ≤
      C * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D := by
  intro n R B D C
  have hbw := branchWidth_le_branchWidthSq p
  have hW1 : 1 ≤ branchWidthSq p + 1 := Nat.succ_pos _
  have hloop := runBentleyBranch_loop_le dN dI dP p
  have hEnc : ((encProd encBranchMeta encNat p).length + 1) ^ dN ≤
      3 ^ dN * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D := by
    have h1 : (encProd encBranchMeta encNat p).length + 1 ≤ 3 * (branchWidthSq p + 1) := by
      dsimp only [branchWidth] at hbw
      enc_len
    have h2 := (Nat.pow_le_pow_left h1 dN).trans ((Nat.mul_pow _ _ _).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega : dN ≤ D))))
    dsimp only [linearPolyBox]
    exact h2.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left ((branchWidthSq p + 1) ^ D)
        (Nat.succ_pos (branchPotBound p.1))).trans (Nat.le_add_left _ _)))
  have hI : linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) dI ≤
      linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D :=
    linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)
  have hgoal1 : ((encProd encBranchMeta encNat p).length + 1) ^ dN +
      linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) dI + (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) ≤
      C * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D := by
    have hsum := Nat.add_le_add (Nat.add_le_add hEnc hI) hloop
    have hC : 3 ^ dN + 1 + 6 * (1000 + 2 * 200 ^ dP + 1009) ≤ C := by
      dsimp only [C]
      omega
    calc _ ≤ 3 ^ dN * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D +
          linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D +
          6 * (1000 + 2 * 200 ^ dP + 1009) *
            linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
              (branchWidthSq p) D := hsum
      _ = (3 ^ dN + 1 + 6 * (1000 + 2 * 200 ^ dP + 1009)) *
            linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
              (branchWidthSq p) D := by ring
      _ ≤ C * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D := Nat.mul_le_mul_right _ hC
  have hRBn : R + B + (encNat n).length ≤ (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) :=
    (Nat.add_le_add_left ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  refine ⟨hgoal1, ?_⟩
  rw [Nat.add_assoc _ R B, Nat.add_assoc _ (R + B) (encNat n).length]
  exact (Nat.add_le_add_left hRBn _).trans hgoal1

private theorem runBentleyBranch_step_le (dP : ℕ) (p : BranchMeta × ℕ) (k : ℕ)
    (hk : k ≤ if validBranchMeta p.1 then p.1.rounds else 0) :
    let init : DomPassParams × List DomPoint :=
      if validBranchMeta p.1 then
        (p.1.par, initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))
      else (default, [])
    let st := (fun q : DomPassParams × List DomPoint => (q.1, bentleyPass q.1 q.2))^[k] init
    (encProd encDomPassParams (encList encDomPoint) st).length +
      (st.2.length + 1) * (passScale st.1 st.2) ^ dP ≤
      (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) *
        (branchWidthSq p + 1) ^ (max dP 1) := by
  intro init st
  obtain ⟨hlen, hps, _, henc⟩ := inner_traj_bounds p k hk
  have h1 : passScale st.1 st.2 ≤ 200 * (branchWidthSq p + 1) :=
    hps.trans (by dsimp only [branchWidthSq]; omega)
  have h2 : (passScale st.1 st.2) ^ dP ≤ 200 ^ dP * (branchWidthSq p + 1) ^ (max dP 1) :=
    (Nat.pow_le_pow_left h1 dP).trans ((Nat.mul_pow _ _ _).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos (branchWidthSq p))
        (le_max_left _ _))))
  have h3 : (encProd encDomPassParams (encList encDomPoint) st).length ≤
      1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1) := by
    dsimp only [branchWidthSq]
    have h2W : (branchWidth p) ^ 2 ≤ ((branchWidth p) ^ 2 + 1) ^ (max dP 1) :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by omega : max dP 1 ≠ 0) _)
    calc (encProd encDomPassParams (encList encDomPoint) st).length
        ≤ (branchPotBound p.1 + 1) * (1000 * (branchWidth p) ^ 2) := henc
      _ = 1000 * (branchPotBound p.1 + 1) * (branchWidth p) ^ 2 := by ring
      _ ≤ 1000 * (branchPotBound p.1 + 1) * ((branchWidth p) ^ 2 + 1) ^ (max dP 1) :=
          Nat.mul_le_mul_left _ h2W
  have hst2 : (st.2.length + 1) * (passScale st.1 st.2) ^ dP ≤
      2 * 200 ^ dP * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1) := by
    have hst1 : st.2.length + 1 ≤ 2 * (branchPotBound p.1 + 1) :=
      (Nat.add_le_add_right hlen 1).trans (Nat.le_mul_of_pos_left _ (by decide))
    calc (st.2.length + 1) * (passScale st.1 st.2) ^ dP
        ≤ (2 * (branchPotBound p.1 + 1)) * (200 ^ dP * (branchWidthSq p + 1) ^ (max dP 1)) :=
          Nat.mul_le_mul hst1 h2
      _ = 2 * 200 ^ dP * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1) := by ring
  calc (encProd encDomPassParams (encList encDomPoint) st).length +
        (st.2.length + 1) * (passScale st.1 st.2) ^ dP
      ≤ 1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1) +
        2 * 200 ^ dP * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1) :=
          Nat.add_le_add h3 hst2
    _ = (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) *
          (branchWidthSq p + 1) ^ (max dP 1) := by ring

private theorem computableInO_runBentleyBranch :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ => runBentleyBranch p.1 p.2)
      (encProd encBranchMeta encNat) (encList encDomPoint)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  open ComputableInPolyTime in
  have hnPT : ComputableInPolyTime (fun p : BranchMeta × ℕ =>
      if validBranchMeta p.1 then p.1.rounds else 0) (encProd encBranchMeta encNat) encNat :=
    ComputableInPolyTime.ite (computableInPolyTime_validBranchMeta.comp (fst encBranchMeta encNat))
      (unary_to_binary.comp (encBranchMeta_rounds_polyTime (fst encBranchMeta encNat))) (const 0)
  obtain ⟨dN, io_n⟩ := hnPT.exists_computableInO_pow
  obtain ⟨dI, io_init⟩ := computableInO_initPoints
  obtain ⟨dP, io_pass⟩ := computableInO_bentleyPass
  have io_step := (ComputableInO.fst encDomPassParams (encList encDomPoint)).prod io_pass
  let R (p : BranchMeta × ℕ) :=
    (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1)
  let B (p : BranchMeta × ℕ) := 1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1)
  have hiter := ComputableInO.iterate io_n io_init io_step (R := R) (Q := R) (B := B)
    (fun p k hk => runBentleyBranch_step_le dP p k hk)
    (fun p k hk => runBentleyBranch_step_le dP p k hk)
    (fun p k hk => by
      have henc := (inner_traj_bounds p k hk).2.2.2
      dsimp only [B, branchWidthSq]
      have hW2 : (branchWidth p) ^ 2 ≤ (branchWidth p) ^ 2 + 1 := Nat.le_succ _
      exact henc.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1000 hW2)).trans_eq
        (by ring)))
  let D := max (max dN dI) (max dP 2 + 1)
  let C := 2 * (3 ^ dN + 6 * (1000 + 2 * 200 ^ dP + 1009) + 10)
  exact ⟨D, ((ComputableInO.snd' hiter).of_enc_eq fun p =>
      congrArg (encList encDomPoint) (runBentleyBranch_eq p.1 p.2)).weaken
    ⟨C, fun p => (runBentleyBranch_bounds_le dN dI dP p).1.trans
      (Nat.mul_le_mul_left C (Nat.le_succ _))⟩
    ⟨C, fun p => (runBentleyBranch_bounds_le dN dI dP p).2.trans
      (Nat.mul_le_mul_left C (Nat.le_succ _))⟩⟩

private theorem runBentleyBranch_traj_bounds (p : BranchMeta × ℕ) :
    (runBentleyBranch p.1 p.2).length ≤ branchPotBound p.1 ∧
    (∀ q ∈ runBentleyBranch p.1 p.2, (encDomPoint q).length ≤ 100 * (branchWidth p) ^ 2) := by
  have h := inner_traj_bounds p _ le_rfl
  rw [runBentleyBranch_eq]
  exact ⟨h.1, h.2.2.1⟩

private theorem leafSort_keyed_mem_bound (p : BranchMeta × ℕ)
    {r : List Bool × DomPoint}
    (hr : r ∈ (runBentleyBranch p.1 p.2).map fun q =>
      (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q)) :
    (encProd encBits encDomPoint r).length ≤ 250 * (branchWidthSq p + 1) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  have hq_len := (runBentleyBranch_traj_bounds p).2 q hq
  have hk_len : (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q).length ≤
      3 * branchWidth p := by
    have h1 : p.1.bAcc ≤ (encBranchMeta p.1).length := by
      have h := encBranchMeta_bAcc_length_le p.1
      simpa only [encUnary_apply, List.length_replicate] using h
    have h2 : p.1.par.bSub ≤ (encBranchMeta p.1).length := by
      have h := (encDomPassParams_bSub_length_le p.1.par).trans (encBranchMeta_par_length_le p.1)
      simpa only [encUnary_apply, List.length_replicate] using h
    rw [leafSortKey_eq]
    simp only [List.length_append, List.length_cons, List.length_nil, length_lowBits]
    dsimp only [branchWidth]; omega
  have hbw := branchWidth_le_branchWidthSq p
  dsimp only [branchWidthSq]
  simp only [length_encProd, encBits_apply]
  nlinarith [hq_len, hk_len, hbw]

private theorem leafSort_key_sz :
    (fun p : BranchMeta × ℕ => (encProd encNat (encProd encUnary encUnary)
      (p.1.accBound, p.1.bAcc, p.1.par.bSub)).length) ≼ branchWidthSq := ⟨5, fun p => by
  have h1 : (encNat p.1.accBound).length ≤ (encBranchMeta p.1).length :=
    encBranchMeta_accBound_length_le p.1
  have h2 : (encUnary p.1.bAcc).length ≤ (encBranchMeta p.1).length :=
    encBranchMeta_bAcc_length_le p.1
  have h3 : (encUnary p.1.par.bSub).length ≤ (encBranchMeta p.1).length :=
    (encDomPassParams_bSub_length_le p.1.par).trans (encBranchMeta_par_length_le p.1)
  have hbw := branchWidth_le_branchWidthSq p
  dsimp only [branchWidth] at hbw
  simp only [length_encProd]; nlinarith⟩

private theorem leafSort_b_le :
    (fun p : BranchMeta × ℕ => 1 + p.1.bAcc + p.1.par.bSub) ≼ branchWidthSq := ⟨4, fun p => by
  have h1 : p.1.bAcc ≤ (encBranchMeta p.1).length := by
    have h := encBranchMeta_bAcc_length_le p.1
    simpa only [encUnary_apply, List.length_replicate] using h
  have h2 : p.1.par.bSub ≤ (encBranchMeta p.1).length := by
    have h := (encDomPassParams_bSub_length_le p.1.par).trans (encBranchMeta_par_length_le p.1)
    simpa only [encUnary_apply, List.length_replicate] using h
  have hlt : 1 + p.1.bAcc + p.1.par.bSub ≤ 4 * branchWidth p := by
    dsimp only [branchWidth]; omega
  exact hlt.trans (Nat.mul_le_mul_left 4 ((branchWidth_le_branchWidthSq p).trans (Nat.le_succ _)))⟩

private theorem computableInO_leafSort :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ =>
        (radixSortLSB (1 + p.1.bAcc + p.1.par.bSub)
          ((runBentleyBranch p.1 p.2).map fun q =>
            (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q))).map Prod.snd)
      (encProd encBranchMeta encNat) (encList encDomPoint)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  open ComputableInO in
  obtain ⟨dRun, io_run⟩ := computableInO_runBentleyBranch
  obtain ⟨dK, io_keyP⟩ := computableInO_polyTime_box (by
    polytime : ComputableInPolyTime (fun p : BranchMeta × ℕ =>
      (p.1.accBound, p.1.bAcc, p.1.par.bSub)) (encProd encBranchMeta encNat)
      (encProd encNat (encProd encUnary encUnary)))
  obtain ⟨dB, io_bits⟩ := computableInO_polyTime_box (by
    open ComputableInPolyTime in
    exact unary_to_binary.comp (unary_add' (unary_add' (const 1)
      (encBranchMeta_bAcc_polyTime (fst encBranchMeta encNat)))
      (encDomPassParams_bSub_polyTime (encBranchMeta_par_polyTime (fst encBranchMeta encNat)))))
  have hRun_len : (fun p : BranchMeta × ℕ => (runBentleyBranch p.1 p.2).length) ≼
      fun p => branchPotBound p.1 := ⟨1, fun p => by
    dsimp only
    rw [one_mul]
    exact (runBentleyBranch_traj_bounds p).1.trans (Nat.le_succ _)⟩
  have hRun_mem : ∃ c, ∀ p : BranchMeta × ℕ, ∀ q ∈ runBentleyBranch p.1 p.2,
      (encDomPoint q).length ≤ c * (branchWidthSq p + 1) := ⟨100, fun p q hq => by
    have := (runBentleyBranch_traj_bounds p).2 q hq
    dsimp only [branchWidthSq]; nlinarith⟩
  obtain ⟨dKey, io_keyed⟩ := computableInO_streamMapWith_box io_keyP io_run
    (computableInPolyTime_leafSortKey.prod
      (ComputableInPolyTime.snd (encProd encNat (encProd encUnary encUnary)) encDomPoint))
    leafSort_key_sz hRun_len hRun_mem
  have hEncIn : (fun p : BranchMeta × ℕ => (encProd encBranchMeta encNat p).length) ≼
      fun p => (encProd encBranchMeta encNat p).length := BigOLe.of_le fun _ => le_rfl
  have hKey_len : (fun p : BranchMeta × ℕ =>
      ((runBentleyBranch p.1 p.2).map fun q =>
        (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q)).length) ≼
      fun p => branchPotBound p.1 := by simpa only [List.length_map] using hRun_len
  obtain ⟨dSort, _, io_sorted⟩ := computableInO_radixSortLSB_box io_bits io_keyed hEncIn
    leafSort_b_le hKey_len ⟨250, fun p r hr => leafSort_keyed_mem_bound p hr⟩
  have hSort_len : (fun p : BranchMeta × ℕ =>
      (radixSortLSB (1 + p.1.bAcc + p.1.par.bSub) ((runBentleyBranch p.1 p.2).map fun q =>
        (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q))).length) ≼
      fun p => branchPotBound p.1 := ⟨1, fun p => by
    dsimp only
    rw [(perm_radixSortLSB _ _).length_eq, List.length_map, one_mul]
    exact (runBentleyBranch_traj_bounds p).1.trans (Nat.le_succ _)⟩
  exact computableInO_streamMap_box io_sorted (ComputableInPolyTime.snd encBits encDomPoint)
    hSort_len ⟨250, fun p r hr =>
      leafSort_keyed_mem_bound p ((perm_radixSortLSB _ _).subset hr)⟩

private theorem countBranch_parts_le (dSort dCnt : ℕ) (p : BranchMeta × ℕ) :
    let L := (radixSortLSB (1 + p.1.bAcc + p.1.par.bSub) ((runBentleyBranch p.1 p.2).map fun q =>
      (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q))).map Prod.snd
    let D := max dSort dCnt
    let B := branchPotBound p.1 * (branchWidth p) ^ (2 * D + 2)
    linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) dSort ≤ (2 ^ D + 1) * 4 * B ∧
      (L.length + 1) * (listMax (fun q => (encDomPoint q).length) L +
        Nat.size (L.length + 1) + 1) ^ dCnt ≤ 2 * 1000 ^ dCnt * B := by
  intro L D B
  have hperm : L.Perm (runBentleyBranch p.1 p.2) := by
    have h1 := (perm_radixSortLSB (1 + p.1.bAcc + p.1.par.bSub)
      ((runBentleyBranch p.1 p.2).map fun q =>
        (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q))).map Prod.snd
    simpa only [L, List.map_map, Function.comp_def, List.map_id'] using h1
  have hlen : L.length ≤ branchPotBound p.1 := hperm.length_eq ▸ (runBentleyBranch_traj_bounds p).1
  have hbw : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
  have hpot1 : 1 ≤ branchPotBound p.1 := one_le_branchPotBound p.1
  have hW1 : (branchWidthSq p + 1) ^ dSort ≤ 2 ^ D * (branchWidth p) ^ (2 * D) :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans (branchWidthSq_pow_le p D)
  have hmax : listMax (fun q => (encDomPoint q).length) L ≤ 100 * (branchWidth p) ^ 2 :=
    listMax_le fun q hq => (runBentleyBranch_traj_bounds p).2 q (hperm.subset hq)
  have hsz := size_succ_le_ten_branchWidth hlen
  have hcntW : (listMax (fun q => (encDomPoint q).length) L + Nat.size (L.length + 1) + 1) ^ dCnt ≤
      1000 ^ dCnt * (branchWidth p) ^ (2 * D) := by
    have hsum : listMax (fun q => (encDomPoint q).length) L + Nat.size (L.length + 1) + 1 ≤
        1000 * (branchWidth p) ^ 2 := by nlinarith
    calc _ ≤ (1000 * (branchWidth p) ^ 2) ^ dCnt := Nat.pow_le_pow_left hsum _
      _ = 1000 ^ dCnt * (branchWidth p) ^ (2 * dCnt) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ 1000 ^ dCnt * (branchWidth p) ^ (2 * D) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbw (by omega))
  dsimp only [linearPolyBox, B]
  have hbw22 : (branchWidth p) ^ (2 * D) ≤ (branchWidth p) ^ (2 * D + 2) :=
    Nat.pow_le_pow_right hbw (by omega)
  have he1 : (encProd encBranchMeta encNat p).length ≤ 3 * branchWidth p := by
    dsimp only [branchWidth]; enc_len
  refine ⟨?_, ?_⟩
  · have he2 : (encProd encBranchMeta encNat p).length ≤ 3 * B := by
      have hbl : branchWidth p ≤ B := (Nat.le_self_pow (by omega) _).trans
        (Nat.le_mul_of_pos_left _ hpot1)
      exact he1.trans (Nat.mul_le_mul_left 3 hbl)
    have hprod : (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ dSort ≤ 2 * 2 ^ D * B :=
      ((Nat.mul_le_mul (by omega : branchPotBound p.1 + 1 ≤ 2 * branchPotBound p.1)
        (hW1.trans (Nat.mul_le_mul_left _ hbw22))).trans_eq (by dsimp only [B]; ring))
    calc (encProd encBranchMeta encNat p).length +
          (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ dSort
        ≤ 3 * B + 2 * 2 ^ D * B := Nat.add_le_add he2 hprod
      _ = (3 + 2 * 2 ^ D) * B := by ring
      _ ≤ (2 ^ D + 1) * 4 * B := Nat.mul_le_mul_right B (by omega)
  · exact ((Nat.mul_le_mul (by omega : L.length + 1 ≤ 2 * branchPotBound p.1)
      (hcntW.trans (Nat.mul_le_mul_left _ hbw22))).trans_eq (by ring))

/-- Native `ComputableInO` time and space bound for a single `countBranch` call. -/
private theorem computableInO_countBranch :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ => countBranch p.1 p.2)
      (encProd encBranchMeta encNat) encNat
      (fun p => branchPotBound p.1 * (branchWidth p) ^ d)
      (fun p => branchPotBound p.1 * (branchWidth p) ^ d) := by
  open ComputableInO in
  obtain ⟨dSort, io_leafList⟩ := computableInO_leafSort
  obtain ⟨dCnt, io_cntLeaf⟩ := computableInO_countLeafSorted
  let io_comp := io_cntLeaf.comp io_leafList
  let D := max dSort dCnt
  refine ⟨2 * D + 2, (io_comp.of_enc_eq fun p =>
    congrArg encNat (countBranch_eq p.1 p.2)).weaken ?_ ?_⟩
  all_goals
    refine ⟨(2 ^ D + 1) * (1000 ^ dCnt + 10) * 10, fun p => ?_⟩
    obtain ⟨hA, hB⟩ := countBranch_parts_le dSort dCnt p
    dsimp only at hA hB ⊢
    let L := (radixSortLSB (1 + p.1.bAcc + p.1.par.bSub) ((runBentleyBranch p.1 p.2).map fun q =>
      (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q))).map Prod.snd
    let B := branchPotBound p.1 * (branchWidth p) ^ (2 * D + 2)
    have hsum : linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
          (branchWidthSq p) dSort +
        (L.length + 1) * (listMax (fun q => (encDomPoint q).length) L +
          Nat.size (L.length + 1) + 1) ^ dCnt ≤
        (2 ^ D + 1) * 4 * B + 2 * 1000 ^ dCnt * B := Nat.add_le_add hA hB
    calc linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) dSort +
          (L.length + 1) * (listMax (fun q => (encDomPoint q).length) L +
            Nat.size (L.length + 1) + 1) ^ dCnt
        ≤ (2 ^ D + 1) * 4 * B + 2 * 1000 ^ dCnt * B := hsum
      _ = ((2 ^ D + 1) * 4 + 2 * 1000 ^ dCnt) * B := by ring
      _ ≤ (2 ^ D + 1) * (1000 ^ dCnt + 10) * 10 * B := by
          refine Nat.mul_le_mul_right B ?_
          have h1 : 1 ≤ 2 ^ D + 1 := Nat.succ_pos _
          calc (2 ^ D + 1) * 4 + 2 * 1000 ^ dCnt
              ≤ (2 ^ D + 1) * 4 + (2 ^ D + 1) * (2 * 1000 ^ dCnt) :=
                Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h1) _
            _ ≤ (2 ^ D + 1) * (1000 ^ dCnt + 10) * 10 := by
                rw [← Nat.mul_add, mul_assoc]; refine Nat.mul_le_mul_left _ ?_; omega
      _ ≤ (2 ^ D + 1) * (1000 ^ dCnt + 10) * 10 * (B + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ B)

private theorem computableInPolyTime_safePartition (c : ℕ) :
    ComputableInPolyTime (safePartition c) (encIntThresholdCircuit 1) encSparsePartition := by
  open ComputableInPolyTime in
  have hcond := bool_and' (computableInPolyTime_sparseDepthTwoGuardBool c)
    (unary_beq (unary_sub' (const (sparseThresholdN0 c))
      ((Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
        encIntThresholdOp 1).fst')) (const 0))
  have hthen := (computableInPolyTime_computePartition c).comp
    computableInPolyTime_extractSparseForm
  exact (ComputableInPolyTime.ite hcond hthen (const default)).of_enc_eq fun x =>
    congrArg encSparsePartition (by
      dsimp only [safePartition]
      refine if_congr ?_ rfl rfl
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.sub_eq_zero_iff_le, decide_eq_true_eq])

private def outerStep (q : BranchMeta × ℕ × ℕ) : BranchMeta × ℕ × ℕ :=
  (q.1, q.2.1 + 1, q.2.2 + countBranch q.1 q.2.1)

private theorem outerStep_parts_le (dBr dAdd dInc : ℕ) (q : BranchMeta × ℕ × ℕ) :
    let encSt := encProd encBranchMeta (encProd encNat encNat)
    let D := max (max dBr dAdd) dInc + 2
    let B := branchPotBound q.1 * ((encSt q).length + 1) ^ D
    ((encProd encNat encNat (q.2.2, countBranch q.1 q.2.1)).length + 1) ^ dAdd ≤ 10 ^ D * B ∧
      ((encNat q.2.1).length + 1) ^ dInc ≤ B ∧
      branchPotBound q.1 * (branchWidth (q.1, q.2.1)) ^ dBr ≤ B ∧
      (encSt q).length ≤ B := by
  intro encSt D B
  have hbw_le : branchWidth (q.1, q.2.1) ≤ (encSt q).length + 1 := by
    dsimp only [branchWidth, encSt]; enc_len
  have hpot1 := one_le_branchPotBound q.1
  have hcnt_len : (encNat (countBranch q.1 q.2.1)).length ≤ 3 * ((encSt q).length + 1) := by
    by_cases hm : validBranchMeta q.1 = true
    · have hle := countBranch_le_pow q.1 hm q.2.1
      have hs : q.1.part.scaleS ≤ (encBranchMeta q.1).length := by
        have h := (encSparsePartition_scaleS_length_le q.1.part).trans
          (encBranchMeta_part_length_le q.1)
        simpa only [encUnary_apply, List.length_replicate] using h
      have hsz : (countBranch q.1 q.2.1).size ≤ 2 * q.1.part.scaleS + 1 :=
        Nat.size_le.mpr (hle.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
      rw [length_encNat_eq_size]
      have : (encBranchMeta q.1).length ≤ (encSt q).length := by dsimp only [encSt]; enc_len
      omega
    · have hpts0 : runBentleyBranch q.1 q.2.1 = [] :=
        runBentleyBranch_of_neg (Bool.eq_false_iff.mpr hm) q.2.1
      have hnil : (radixSortLSB (1 + q.1.bAcc + q.1.par.bSub)
          ((runBentleyBranch q.1 q.2.1).map fun p =>
            (leafSortKey q.1.accBound q.1.bAcc q.1.par.bSub p, p))).map Prod.snd = [] := by
        have hp := (perm_radixSortLSB (1 + q.1.bAcc + q.1.par.bSub)
          ((runBentleyBranch q.1 q.2.1).map fun p =>
            (leafSortKey q.1.accBound q.1.bAcc q.1.par.bSub p, p))).map Prod.snd
        rw [hpts0, List.map_nil] at hp
        rw [hpts0, List.map_nil]
        exact hp.eq_nil
      have hnilCnt : countLeafSorted [] = 0 := by
        simpa only [List.range_zero, List.flatMap_nil, domPairCount, List.map_nil, List.sum_nil]
          using countLeafSorted_flatMap_range_eq_domPairCount [] (fun _ _ => true) 0
            (fun _ => []) (fun _ h => absurd h (Nat.not_lt_zero _))
            (fun _ h => absurd h (Nat.not_lt_zero _))
            (fun _ h => absurd h (Nat.not_lt_zero _))
      have h0 : countBranch q.1 q.2.1 = 0 := by
        rw [countBranch_eq]
        dsimp only
        rw [hnil, hnilCnt]
      rw [h0]; have : (encNat 0).length ≤ 2 := by decide
      omega
  have hpair_add : (encProd encNat encNat (q.2.2, countBranch q.1 q.2.1)).length + 1 ≤
      10 * ((encSt q).length + 1) := by
    have hacc : (encNat q.2.2).length ≤ (encSt q).length := by dsimp only [encSt]; enc_len
    simp only [length_encProd]; omega
  have h1 : ((encProd encNat encNat (q.2.2, countBranch q.1 q.2.1)).length + 1) ^ dAdd ≤
      10 ^ D * ((encSt q).length + 1) ^ D :=
    (Nat.pow_le_pow_left hpair_add _).trans ((Nat.mul_pow _ _ _).le.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
  have h2 : (encNat q.2.1).length + 1 ≤ (encSt q).length + 1 := by dsimp only [encSt]; enc_len
  have h3 : ((encNat q.2.1).length + 1) ^ dInc ≤ ((encSt q).length + 1) ^ D :=
    (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have h4 : branchPotBound q.1 * (branchWidth (q.1, q.2.1)) ^ dBr ≤ B :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hbw_le _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  have h5 : (encSt q).length ≤ B :=
    (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ hpot1))
  exact ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hpot1)),
    h3.trans (Nat.le_mul_of_pos_left _ hpot1), h4, h5⟩

private theorem computableInO_outerStep :
    ∃ dS, ComputableInO outerStep (encProd encBranchMeta (encProd encNat encNat))
      (encProd encBranchMeta (encProd encNat encNat))
      (fun q => branchPotBound q.1 *
        ((encProd encBranchMeta (encProd encNat encNat) q).length + 1) ^ dS)
      (fun q => branchPotBound q.1 *
        ((encProd encBranchMeta (encProd encNat encNat) q).length + 1) ^ dS) := by
  open ComputableInO in
  obtain ⟨dBr, io_branch⟩ := computableInO_countBranch
  obtain ⟨dAdd, io_add⟩ :=
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
      (encProd encNat encNat) encNat).exists_computableInO_pow
  obtain ⟨dInc, io_inc⟩ :=
    (by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat).exists_computableInO_pow
  let hbr := io_branch.comp ((fst encBranchMeta (encProd encNat encNat)).prod
    (fst encNat encNat |>.comp (snd encBranchMeta (encProd encNat encNat))))
  let hsum := io_add.comp
    ((snd encNat encNat |>.comp (snd encBranchMeta (encProd encNat encNat))).prod hbr)
  let hall := (fst encBranchMeta (encProd encNat encNat)).prod
    ((io_inc.comp
      (fst encNat encNat |>.comp (snd encBranchMeta (encProd encNat encNat)))).prod hsum)
  let D := max (max dBr dAdd) dInc + 2
  refine ⟨D, hall.weaken ⟨10 ^ D + 10, fun q => ?_⟩ ⟨10 ^ D + 10, fun q => ?_⟩⟩
  all_goals
    obtain ⟨h1, h3, h4, h5⟩ := outerStep_parts_le dBr dAdd dInc q
    dsimp only at h1 h3 h4 h5 ⊢
    let B := branchPotBound q.1 * ((encProd encBranchMeta (encProd encNat encNat) q).length + 1) ^ D
    have h2 : (encProd encNat encNat q.2).length ≤ B :=
      (by enc_len : (encProd encNat encNat q.2).length ≤
        (encProd encBranchMeta (encProd encNat encNat) q).length).trans h5
    refine ((Nat.add_le_add h5 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h5 h2) h3)
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h5 h2)
        (Nat.add_le_add (Nat.add_le_add h5 (Nat.add_le_add h5 h2)) h4)) h1))).trans_eq
      (by dsimp only [B, D]; ring)).trans (Nat.mul_le_mul_left _ (Nat.le_succ B))

private theorem outerStep_iter_inv (m : BranchMeta) (hm : validBranchMeta m = true) (t : ℕ) :
    (outerStep^[t] (m, 0, 0)).1 = m ∧
    (outerStep^[t] (m, 0, 0)).2.1 = t ∧
    (outerStep^[t] (m, 0, 0)).2.2 ≤ t * 2 ^ (2 * m.part.scaleS) := by
  induction t with
  | zero => exact ⟨rfl, rfl, by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hbr := countBranch_le_pow m hm (outerStep^[t] (m, 0, 0)).2.1
    refine ⟨ih.1, by dsimp only [outerStep]; rw [ih.2.1], ?_⟩
    dsimp only [outerStep]; rw [ih.1]
    calc _ ≤ t * 2 ^ (2 * m.part.scaleS) + 2 ^ (2 * m.part.scaleS) :=
          Nat.add_le_add ih.2.2 hbr
      _ = (t + 1) * 2 ^ (2 * m.part.scaleS) := by ring

private theorem outer_traj_bounds (c : ℕ) {em C_m : ℕ}
    (hCm : ∀ x, (encBranchMeta (safeBranchMeta c x)).length ≤
      C_m * ((encIntThresholdCircuit 1 x).length + 1) ^ em)
    (x : Σ n, Circuit IntThreshold.signature n 1) (k : ℕ)
    (hk : k ≤ 2 ^ (safePartition c x).freeVars.length) :
    let encSt := encProd encBranchMeta (encProd encNat encNat)
    (outerStep^[k] (safeBranchMeta c x, 0, 0)).1 = safeBranchMeta c x ∧
    (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.1 = k ∧
    (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2 ≤ k * 2 ^ (2 * (safePartition c x).scaleS) ∧
    (encSt (outerStep^[k] (safeBranchMeta c x, 0, 0))).length ≤
      (10 * C_m + 30) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) := by
  intro encSt
  have ⟨hv, _, hfree_le⟩ := safeBranchMeta_valid c x
  obtain ⟨h1, h2, h3⟩ := outerStep_iter_inv (safeBranchMeta c x) hv k
  have hx_le : x.1 ≤ (encIntThresholdCircuit 1 x).length :=
    Circuit.le_length_encCircuit (σ := IntThreshold.signature) (m := 1) encIntThresholdOp x
  have hfree_x : (safePartition c x).freeVars.length ≤ x.1 :=
    (Nat.le_add_right _ _).trans hfree_le
  have hidx_len : (encNat k).length ≤ (encIntThresholdCircuit 1 x).length + 1 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le.mpr (hk.trans_lt (Nat.pow_lt_pow_right (by decide)
      (Nat.lt_succ_of_le hfree_x)))).trans (Nat.add_le_add_right hx_le 1)
  have hacc_le : (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2 ≤ 2 ^ x.1 := calc
    _ ≤ 2 ^ (safePartition c x).freeVars.length * 2 ^ (2 * (safePartition c x).scaleS) :=
        h3.trans (Nat.mul_le_mul_right _ hk)
    _ = 2 ^ ((safePartition c x).freeVars.length + 2 * (safePartition c x).scaleS) :=
        (pow_add _ _ _).symm
    _ ≤ 2 ^ x.1 := Nat.pow_le_pow_right (by decide) hfree_le
  have hacc_len : (encNat (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2).length ≤
      (encIntThresholdCircuit 1 x).length + 1 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le.mpr (hacc_le.trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self x.1)))).trans
      (Nat.add_le_add_right hx_le 1)
  have hL1 : (encIntThresholdCircuit 1 x).length + 1 ≤
      ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero em) _
  have hm_len : (encBranchMeta (safeBranchMeta c x)).length ≤
      C_m * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) :=
    (hCm x).trans (Nat.mul_le_mul_left C_m (Nat.pow_le_pow_right
      (Nat.succ_pos ((encIntThresholdCircuit 1 x).length)) (Nat.le_succ em)))
  have henc_st : (encSt (outerStep^[k] (safeBranchMeta c x, 0, 0))).length ≤
      (10 * C_m + 30) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) := by
    dsimp only [encSt]
    simp only [length_encProd]
    rw [h1, h2]
    let B1 := ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1)
    have hidx' : (encNat k).length ≤ B1 := hidx_len.trans hL1
    have hacc' : (encNat (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2).length ≤ B1 :=
      hacc_len.trans hL1
    have h1B : 1 ≤ B1 :=
      Nat.one_le_pow (em + 1) _ (Nat.succ_pos ((encIntThresholdCircuit 1 x).length))
    have h2m : 2 * (encBranchMeta (safeBranchMeta c x)).length ≤ 2 * C_m * B1 :=
      (Nat.mul_le_mul_left 2 hm_len).trans_eq (by ring)
    have h2i : 2 * (encNat k).length +
        (encNat (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2).length + 2 ≤ 5 * B1 :=
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hidx') hacc')
        (Nat.le_mul_of_pos_right 2 h1B)).trans_eq (by ring)
    have hcoeff : 2 * C_m + 5 ≤ 10 * C_m + 30 :=
      Nat.add_le_add (Nat.mul_le_mul_right C_m (by decide)) (by decide)
    calc 2 * (encBranchMeta (safeBranchMeta c x)).length + 1 +
          (2 * (encNat k).length + 1 +
            (encNat (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2).length)
        = 2 * (encBranchMeta (safeBranchMeta c x)).length +
            (2 * (encNat k).length +
              (encNat (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2).length + 2) := by ring
      _ ≤ 2 * C_m * B1 + 5 * B1 := Nat.add_le_add h2m h2i
      _ = (2 * C_m + 5) * B1 := by ring
      _ ≤ (10 * C_m + 30) * B1 := Nat.mul_le_mul_right B1 hcoeff
  exact ⟨h1, h2, h3, henc_st⟩

private theorem countSafePartition_parts_le (c dN dI dS em C_m : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) :
    let L := (encIntThresholdCircuit 1 x).length
    let E := max (max dN dI) ((em + 1) * max dS 2) + 2
    let P := safePartition c x
    let R := 2 ^ (P.scaleS + P.scaleS / 4 + 16) *
      ((10 * C_m + 31) * (L + 1) ^ (em + 1)) ^ dS
    let B := (10 * C_m + 30) * (L + 1) ^ (em + 1)
    R ≤ (10 * C_m + 31) ^ dS * (2 ^ (P.scaleS + P.scaleS / 4 + 16) * (L + 1) ^ E) ∧
      (2 ^ P.freeVars.length + 1) * 2 ^ (P.scaleS + P.scaleS / 4 + 16) ≤
        2 ^ 17 * 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) ∧
      (L + 1) ^ dN ≤ (L + 1) ^ E ∧ (L + 1) ^ dI ≤ (L + 1) ^ E ∧
      B ≤ (10 * C_m + 30) * (L + 1) ^ E ∧
      ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2 ≤ 4 * (L + 1) ^ E := by
  intro L E P R B
  have hx_le : x.1 ≤ L := Circuit.le_length_encCircuit (σ := IntThreshold.signature) (m := 1)
    encIntThresholdOp x
  have hfree_le : P.freeVars.length ≤ x.1 :=
    (Nat.le_add_right _ _).trans (safeBranchMeta_valid c x).2.2
  have hfn : (encNat (2 ^ P.freeVars.length)).length + 1 ≤ 2 * (L + 1) := by
    rw [length_encNat_eq_size]
    have hsz1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le hfree_le))
    omega
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have hpowE : ((L + 1) ^ (em + 1)) ^ max dS 2 ≤ (L + 1) ^ E := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right hL1 ((le_max_right (max dN dI) _).trans (Nat.le_add_right _ 2))
  have hR_le : R ≤ (10 * C_m + 31) ^ dS * (2 ^ (P.scaleS + P.scaleS / 4 + 16) * (L + 1) ^ E) := by
    have h1 : ((10 * C_m + 31) * (L + 1) ^ (em + 1)) ^ dS ≤
        (10 * C_m + 31) ^ dS * (L + 1) ^ E :=
      (Nat.mul_pow _ _ _).le.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right (Nat.one_le_pow _ _ hL1) (le_max_left dS 2)).trans hpowE))
    exact (Nat.mul_le_mul_left _ h1).trans_eq (by ring)
  have hmul : (2 ^ P.freeVars.length + 1) * 2 ^ (P.scaleS + P.scaleS / 4 + 16) ≤
      2 ^ 17 * 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) := by
    have h2E : 2 ^ P.freeVars.length + 1 ≤ 2 * 2 ^ P.freeVars.length := by
      have := Nat.one_le_two_pow (n := P.freeVars.length)
      omega
    calc _ ≤ 2 * 2 ^ P.freeVars.length * 2 ^ (P.scaleS + P.scaleS / 4 + 16) :=
          Nat.mul_le_mul_right _ h2E
      _ = 2 ^ 17 * 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) := by
          rw [show (2 : ℕ) * 2 ^ P.freeVars.length = 2 ^ (P.freeVars.length + 1) by
              rw [pow_succ'], ← pow_add, ← pow_add]
          congr 1
          omega
  have hm_E : max dS 2 ≤ E :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos em)).trans
      ((le_max_right (max dN dI) _).trans (Nat.le_add_right _ 2))
  have hsz2 : ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2 ≤ 4 * (L + 1) ^ E :=
    ((Nat.pow_le_pow_left hfn 2).trans_eq (Nat.mul_pow 2 (L + 1) 2)).trans
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hL1 ((le_max_right dS 2).trans hm_E)))
  have h2_ne : max dS 2 ≠ 0 := by omega
  exact ⟨hR_le, hmul, Nat.pow_le_pow_right hL1 (by omega), Nat.pow_le_pow_right hL1 (by omega),
    Nat.mul_le_mul_left _ ((Nat.le_self_pow h2_ne _).trans hpowE), hsz2⟩

private theorem countSafePartition_weaken_le (c dN dI dS em C_m : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) :
    let L := (encIntThresholdCircuit 1 x).length
    let E := max (max dN dI) ((em + 1) * max dS 2) + 2
    let P := safePartition c x
    let R := 2 ^ (P.scaleS + P.scaleS / 4 + 16) *
      ((10 * C_m + 31) * (L + 1) ^ (em + 1)) ^ dS
    let B := (10 * C_m + 30) * (L + 1) ^ (em + 1)
    let Target := 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) * (L + 1) ^ E
    let K := 2 ^ 17 * ((10 * C_m + 31) ^ dS + 10 * C_m + 40)
    ((L + 1) ^ dN + (L + 1) ^ dI + (2 ^ P.freeVars.length + 1) *
      (R + B + ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2) ≤ K * (Target + 1)) ∧
    ((L + 1) ^ dN + (L + 1) ^ dI + R + B + (encNat (2 ^ P.freeVars.length)).length ≤
      K * (Target + 1)) := by
  intro L E P R B Target K
  obtain ⟨hR, hmul, hN, hI, hB, hsz⟩ := countSafePartition_parts_le c dN dI dS em C_m x
  have hpow2 : 1 ≤ 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) := Nat.one_le_two_pow
  have hN' : (L + 1) ^ dN ≤ Target := hN.trans (Nat.le_mul_of_pos_left _ hpow2)
  have hI' : (L + 1) ^ dI ≤ Target := hI.trans (Nat.le_mul_of_pos_left _ hpow2)
  have hFmul : 2 ^ P.freeVars.length + 1 ≤
      2 ^ 17 * 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) :=
    (Nat.le_mul_of_pos_right _ (Nat.one_le_two_pow (n := P.scaleS + P.scaleS / 4 + 16))).trans hmul
  have hTR : (2 ^ P.freeVars.length + 1) * R ≤ 2 ^ 17 * (10 * C_m + 31) ^ dS * Target := by
    calc (2 ^ P.freeVars.length + 1) * R
        ≤ (2 ^ P.freeVars.length + 1) *
            ((10 * C_m + 31) ^ dS * (2 ^ (P.scaleS + P.scaleS / 4 + 16) * (L + 1) ^ E)) :=
          Nat.mul_le_mul_left _ hR
      _ = (10 * C_m + 31) ^ dS *
            ((2 ^ P.freeVars.length + 1) * 2 ^ (P.scaleS + P.scaleS / 4 + 16) * (L + 1) ^ E) := by
          ring
      _ ≤ (10 * C_m + 31) ^ dS *
            (2 ^ 17 * 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) * (L + 1) ^ E) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmul)
      _ = 2 ^ 17 * (10 * C_m + 31) ^ dS * Target := by dsimp only [Target]; ring
  have hTB : (2 ^ P.freeVars.length + 1) * B ≤ 2 ^ 17 * (10 * C_m + 30) * Target :=
    (Nat.mul_le_mul hFmul hB).trans_eq (by
      dsimp only [Target]
      ring)
  have hTsz : (2 ^ P.freeVars.length + 1) * ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2 ≤
      2 ^ 17 * 4 * Target :=
    (Nat.mul_le_mul hFmul hsz).trans_eq (by
      dsimp only [Target]
      ring)
  have hmain : (L + 1) ^ dN + (L + 1) ^ dI + (2 ^ P.freeVars.length + 1) *
      (R + B + ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2) ≤ K * (Target + 1) := by
    have hK : 2 + 2 ^ 17 * (10 * C_m + 31) ^ dS + 2 ^ 17 * (10 * C_m + 30) + 2 ^ 17 * 4 ≤ K := by
      dsimp only [K]
      omega
    nlinarith [hN', hI', hTR, hTB, hTsz, hK]
  have hlen_sq : (encNat (2 ^ P.freeVars.length)).length ≤
      ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have h1mul : R + B + (encNat (2 ^ P.freeVars.length)).length ≤
      (2 ^ P.freeVars.length + 1) * (R + B + ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2) :=
    (Nat.add_le_add_left hlen_sq _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact ⟨hmain, le_trans (by omega) hmain⟩

private theorem outerStep_iter_eq (m : BranchMeta) (k : ℕ) :
    outerStep^[k] (m, 0, 0) = (m, k, ((List.range k).map (countBranch m)).sum) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    rfl

private theorem outerStep_eq_countPartitionSharpSAT (c : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) :
    countPartitionSharpSAT (safePartition c x) =
      (outerStep^[2 ^ (safePartition c x).freeVars.length] (safeBranchMeta c x, 0, 0)).2.2 := by
  dsimp only [safeBranchMeta]
  rw [countPartitionSharpSAT_eq_sum, outerStep_iter_eq]

/-- Native multi-tape TM `ComputableInO` time and space bound for counting on `safePartition c x`.
-/
theorem computableInO_countSafePartition (c : ℕ) :
    ∃ e, ComputableInO (fun x => countPartitionSharpSAT (safePartition c x))
      (encIntThresholdCircuit 1) encNat
      (fun x => 2 ^ ((safePartition c x).freeVars.length + (safePartition c x).scaleS +
        (safePartition c x).scaleS / 4) * ((encIntThresholdCircuit 1 x).length + 1) ^ e)
      (fun x => 2 ^ ((safePartition c x).freeVars.length + (safePartition c x).scaleS +
        (safePartition c x).scaleS / 4) * ((encIntThresholdCircuit 1 x).length + 1) ^ e) := by
  open ComputableInO in
  have hmetaPT : ComputableInPolyTime (safeBranchMeta c)
      (encIntThresholdCircuit 1) encBranchMeta :=
    computableInPolyTime_mkBranchMeta.comp (computableInPolyTime_safePartition c)
  obtain ⟨C_m, em, hCm⟩ := hmetaPT.polyBounded_length.exists_le
  have hnPT : ComputableInPolyTime (fun x => 2 ^ (safePartition c x).freeVars.length)
      (encIntThresholdCircuit 1) encNat :=
    ComputableInPolyTime.binary_two_pow.comp ((ComputableInPolyTime.length_list encNat).comp
      (encSparsePartition_freeVars_polyTime (computableInPolyTime_safePartition c)))
  obtain ⟨dN, io_n⟩ := hnPT.exists_computableInO_pow
  have hinitPT : ComputableInPolyTime (fun x => (safeBranchMeta c x, 0, 0))
      (encIntThresholdCircuit 1) (encProd encBranchMeta (encProd encNat encNat)) := by
    have _ := hmetaPT
    polytime
  obtain ⟨dI, io_init⟩ := hinitPT.exists_computableInO_pow
  obtain ⟨dS, io_step⟩ := computableInO_outerStep
  let R (x : Σ n, Circuit IntThreshold.signature n 1) :=
    2 ^ ((safePartition c x).scaleS + (safePartition c x).scaleS / 4 + 16) *
      ((10 * C_m + 31) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1)) ^ dS
  let B (x : Σ n, Circuit IntThreshold.signature n 1) :=
    (10 * C_m + 30) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1)
  have hstep_le (x : Σ n, Circuit IntThreshold.signature n 1) (k : ℕ)
      (hk : k ≤ 2 ^ (safePartition c x).freeVars.length) :
      branchPotBound (outerStep^[k] (safeBranchMeta c x, 0, 0)).1 *
        ((encProd encBranchMeta (encProd encNat encNat)
          (outerStep^[k] (safeBranchMeta c x, 0, 0))).length + 1) ^ dS ≤ R x := by
    obtain ⟨h1, _, _, hlen⟩ := outer_traj_bounds c hCm x k hk
    have hpot := branchPotBound_sparse_le (safeBranchMeta c x) (safeBranchMeta_valid c x).2.1
    have hP1 : 1 ≤ ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) :=
      Nat.one_le_pow (em + 1) _ (Nat.succ_pos ((encIntThresholdCircuit 1 x).length))
    have hlen1 : (encProd encBranchMeta (encProd encNat encNat)
        (outerStep^[k] (safeBranchMeta c x, 0, 0))).length + 1 ≤
        (10 * C_m + 31) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) :=
      (Nat.add_le_add_right hlen 1).trans ((Nat.add_le_add_left hP1 _).trans_eq (by ring))
    rw [h1]
    exact Nat.mul_le_mul hpot (Nat.pow_le_pow_left hlen1 dS)
  have hit := ComputableInO.iterate io_n io_init io_step (R := R) (Q := R) (B := B)
    hstep_le hstep_le (fun x k hk => (outer_traj_bounds c hCm x k hk).2.2.2)
  let E := max (max dN dI) ((em + 1) * max dS 2) + 2
  refine ⟨E, (snd' (snd' hit)).of_enc_eq
    (fun x => congrArg encNat (outerStep_eq_countPartitionSharpSAT c x)) |>.weaken
    ⟨2 ^ 17 * ((10 * C_m + 31) ^ dS + 10 * C_m + 40),
      fun x => (countSafePartition_weaken_le c dN dI dS em C_m x).1⟩
    ⟨2 ^ 17 * ((10 * C_m + 31) ^ dS + 10 * C_m + 40),
      fun x => (countSafePartition_weaken_le c dN dI dS em C_m x).2⟩⟩

end Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo

