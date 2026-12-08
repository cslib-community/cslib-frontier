/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.Graph.RotationSystem.Recognition.Query
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.RecoveryInvariants
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Native bounded candidate recovery

All raw labels are binary. Unary iteration counts come only from actual endpoint fibers and
vertex lists. Split queries are temporary; loop states contain orders and one candidate block,
never systems or query history. Successful candidates use the existing certificate checker.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Turing.MultiTapeTM
open scoped RotationCertificate

/-- Framed fixed/free input followed by the binary current vertex. -/
abbrev encWordInput := encProd encFixedRotationInput encNat

/-- Framed input/vertex pair followed by a framed binary dart block. -/
abbrev encBlockInput := encProd encWordInput (encList encNat)

/-- Framed input/vertex pair followed by an optional framed binary dart block. -/
abbrev encAdvanceInput := encProd encWordInput (encSilentOption (encList encNat))

private theorem redirectEnd_polyTime : ComputableInPolyTime
    (fun p : (ℕ × List ℕ) × (ℕ × ℕ) => redirectEnd p.1.1 p.1.2 p.2.1 p.2.2)
    (encProd (encProd encNat (encList encNat)) (encProd encNat encNat)) encNat := by
  polytime [redirectEnd]

@[local fun_prop]
private theorem redirectEnd_polyTime' {α : Type} {enc : α ↪ List Bool}
    {n i v : α → ℕ} {block : α → List ℕ}
    (hn : ComputableInPolyTime n enc encNat)
    (hb : ComputableInPolyTime block enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => redirectEnd (n x) (block x) (i x) (v x)) enc encNat := by
  simpa only [Function.comp_def] using redirectEnd_polyTime.comp ((hn.prod hb).prod (hi.prod hv))

/-- The split is a native list construction even on malformed raw labels and blocks. -/
theorem split_polyTime : ComputableInPolyTime
    (fun p : (FixedRotationInput × ℕ) × List ℕ => split p.1.1 p.1.2 p.2)
    encBlockInput encFixedRotationInput := by
  unfold split encBlockInput encWordInput
  refine encFixedRotationInput_mk_polyTime (encGraph_mk_polyTime (by polytime) ?_) ?_
  · apply ComputableInPolyTime.listAppend'
    · apply ComputableInPolyTime.mapWithInput (by polytime)
      have _ : ComputableInPolyTime
          (fun p : ((FixedRotationInput × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) => 2 * p.2.2)
          (encProd (encProd (encProd encFixedRotationInput encNat) (encList encNat))
            (encProd (encProd encNat encNat) encUnary)) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by polytime)
      polytime
    · polytime
  · have _ : ComputableInPolyTime
        (fun p : (FixedRotationInput × ℕ) × List ℕ => 2 * p.1.1.graph.edges.length)
        (encProd (encProd encFixedRotationInput encNat) (encList encNat)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    polytime

/-- Only actual unused fiber darts are scanned as candidates. -/
theorem remaining_polyTime : ComputableInPolyTime
    (fun p : (FixedRotationInput × ℕ) × List ℕ => remaining p.1.1 p.1.2 p.2)
    encBlockInput (encList encNat) := by
  polytime [remaining, encBlockInput, encWordInput]

/-- First-candidate search actually calls the concrete native XOR query on each ephemeral split. -/
theorem nextCandidate_polyTime : ComputableInPolyTime
    (fun p : (FixedRotationInput × ℕ) × List ℕ => nextCandidate p.1.1 p.1.2 p.2)
    encBlockInput (encSilentOption encNat) := by
  unfold nextCandidate
  apply ComputableInPolyTime.findWithInput remaining_polyTime
  simpa only [Function.comp_def] using query_polyTime.comp
    (split_polyTime.comp (g := fun p : ((FixedRotationInput × ℕ) × List ℕ) × ℕ =>
      (p.1.1, p.1.2 ++ [p.2])) (by polytime [encBlockInput, encWordInput]))

/-- A block step has native time independent of query feasibility or input validity. -/
theorem advance_polyTime : ComputableInPolyTime
    (fun p : (FixedRotationInput × ℕ) × Option (List ℕ) => advance p.1.1 p.1.2 p.2)
    encAdvanceInput (encSilentOption (encList encNat)) := by
  unfold advance
  apply ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime)
  have harg : ComputableInPolyTime
      (fun p : ((FixedRotationInput × ℕ) × Option (List ℕ)) × List ℕ => (p.1.1, p.2))
      (encProd encAdvanceInput (encList encNat)) encBlockInput := by
    polytime [encAdvanceInput, encBlockInput, encWordInput]
  have _ := remaining_polyTime.comp' harg
  apply ComputableInPolyTime.ite' (encC := encBool) (by polytime) (by polytime)
  apply ComputableInPolyTime.optionElimWithInput (nextCandidate_polyTime.comp harg) (by polytime)
  polytime [encAdvanceInput, encWordInput]

/-- Bounded word recovery is native polynomial-time on all raw input/vertex pairs. The loop
stores only one optional block and adds at most one bounded dart per iteration. -/
theorem recoverWord_polyTime : ComputableInPolyTime
    (fun p : FixedRotationInput × ℕ => recoverWord p.1 p.2)
    encWordInput (encSilentOption (encList encNat)) := by
  have hm : ComputableInPolyTime
      (fun p : FixedRotationInput × ℕ => p.1.graph.edges.length) encWordInput encUnary := by
    polytime [encWordInput]
  unfold recoverWord
  apply ComputableInPolyTime.iterateWith_of_bounded_growth
    (par := fun p : FixedRotationInput × ℕ => p)
    (step := fun p state => advance p.1 p.2 state)
    (by polytime) (by polytime [encWordInput]) (by polytime [encWordInput]) advance_polyTime
    (((PolyBounded.const 4).mul hm.polyBounded).add (.const 1))
  intro p state
  exact (length_enc_advance p.1 p.2 state).trans (by omega)

/-- Replacement of a complete order is native; supplied vertex labels stay binary. -/
theorem prescribe_polyTime : ComputableInPolyTime
    (fun p : (FixedRotationInput × ℕ) × List ℕ => prescribe p.1.1 p.1.2 p.2)
    encBlockInput encFixedRotationInput := by
  unfold prescribe encBlockInput encWordInput
  apply encFixedRotationInput_mk_polyTime (by polytime)
  apply ComputableInPolyTime.mapWithInput (by polytime)
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp (by polytime)) (by polytime))
    (by polytime) (by polytime)

/-- A complete-vertex step uses only the current optional state and a binary vertex. -/
theorem completeVertex_polyTime : ComputableInPolyTime
    (fun p : Option FixedRotationInput × ℕ => completeVertex p.1 p.2)
    (encProd (encSilentOption encFixedRotationInput) encNat)
      (encSilentOption encFixedRotationInput) := by
  unfold completeVertex
  apply ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime)
  apply ComputableInPolyTime.ite' (encC := encBool) (by polytime) (by polytime)
  apply ComputableInPolyTime.optionElimWithInput
    (recoverWord_polyTime.comp
      (g := fun p : (Option FixedRotationInput × ℕ) × FixedRotationInput => (p.2, p.1.2))
      (by polytime [encWordInput])) (by polytime)
  simpa only [Function.comp_def] using
    (ComputableInPolyTime.optionSome encFixedRotationInput).comp
      (prescribe_polyTime.comp
        (g := fun p : ((Option FixedRotationInput × ℕ) × FixedRotationInput) × List ℕ =>
          ((p.1.2, p.1.1.2), p.2)) (by polytime [encBlockInput, encWordInput]))

/-- Native outer recovery stores only original-graph orders. The prefix bound is proved from
the actual implementation, with no resource-provider premise. -/
theorem recoverOrders_polyTime : ComputableInPolyTime recoverOrders
    encFixedRotationInput (encSilentOption encFixedRotationInput) := by
  have hb : PolyBounded (fun I => (encFixedRotationInput I).length)
      (fun I => (encFixedRotationInput I).length + 1 +
        I.graph.vertices.length * outerGrowth I) := by
    growth_poly
  unfold recoverOrders
  apply ComputableInPolyTime.foldl' (by polytime) (by polytime) completeVertex_polyTime hb
  intro I i hi
  rcases completeVertex_fold I ((List.range I.graph.vertices.length).take i) with
    hn | ⟨J, hj, _, _, hb⟩
  · rw [hn, encSilentOption_none, List.length_nil]
    exact Nat.zero_le _
  · rw [hj, encSilentOption_some, List.length_cons]
    have hlen : ((List.range I.graph.vertices.length).take i).length ≤
        I.graph.vertices.length := by simp
    exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (outerGrowth I) hlen) _)

/-- Native cyclic successor lookup, with unary word position and binary word entries. -/
theorem nextInWord_polyTime : ComputableInPolyTime
    (fun p : List ℕ × ℕ => nextInWord p.1 p.2)
    (encProd (encList encNat) encUnary) encNat := by
  polytime [nextInWord]

private theorem nextInWord_polyTime' {α : Type} {enc : α ↪ List Bool}
    {word : α → List ℕ} {i : α → ℕ}
    (hw : ComputableInPolyTime word enc (encList encNat))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => nextInWord (word x) (i x)) enc encNat := by
  simpa only [Function.comp_def] using nextInWord_polyTime.comp (hw.prod hi)

attribute [local fun_prop] nextInWord_polyTime'

/-- Assemble one binary successor per original dart using saturating binary endpoint lookup. -/
theorem certificate_polyTime : ComputableInPolyTime certificate
    encFixedRotationInput encRotationCertificate := by
  unfold certificate
  apply encRotationCertificate_mk_polyTime
  apply ComputableInPolyTime.mapWithInput (encA := encNat) (by polytime)
  exact nextInWord_polyTime' (by fun_prop)
    (ComputableInPolyTime.idxOfWithInput (by fun_prop) (by polytime))

/-- Framed fixed/free input followed by an existing binary successor certificate. -/
abbrev encFixedCertificate := encProd encFixedRotationInput encRotationCertificate

/-- The supplied complete-word guard is native on all raw words and successor tables. -/
theorem verifyFixed_polyTime : ComputableInPolyTime
    (fun p : FixedRotationInput × RotationCertificate => verifyFixed p.1 p.2)
    encFixedCertificate encBool := by
  unfold verifyFixed encFixedCertificate
  apply ComputableInPolyTime.allWithInput (by polytime)
  apply ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime)
  apply ComputableInPolyTime.allWithInput (by polytime)
  polytime

/-- The complete concrete candidate driver has native polynomial time on every raw input.
Its sound guard uses the existing numerical checker; completeness remains separate. -/
theorem recover_polyTime : ComputableInPolyTime recover encFixedRotationInput
    (encSilentOption encRotationCertificate) := by
  unfold recover
  apply ComputableInPolyTime.ite' (encC := encBool) query_polyTime _ (by polytime)
  apply ComputableInPolyTime.optionElimWithInput recoverOrders_polyTime (by polytime)
  have hc : ComputableInPolyTime
      (fun p : FixedRotationInput × FixedRotationInput => certificate p.2)
      (encProd encFixedRotationInput encFixedRotationInput) encRotationCertificate :=
    certificate_polyTime.comp (by polytime)
  have _ : ComputableInPolyTime
      (fun p : FixedRotationInput × FixedRotationInput => verifyFixed p.1 (certificate p.2))
      (encProd encFixedRotationInput encFixedRotationInput) encBool := by
    refine verifyFixed_polyTime.comp'
      (g := fun p : FixedRotationInput × FixedRotationInput => (p.1, certificate p.2)) ?_
    polytime [encFixedCertificate]
  exact ComputableInPolyTime.ite' (encC := encBool) (by polytime) (by polytime) (by polytime)

private theorem numVars_binary_polyTime {Rel V : Type} [DecidableEq V]
    (encRel : Rel ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun F : Cslib.Logic.PL.CSP Rel V => F.numVars)
      (encCSP encRel encV) encNat := by
  have hu := (Cslib.Logic.PL.CNF.computableInPolyTime_numVars encV).comp
    (CSP.computableInPolyTime_varCNF encRel encV)
  simpa only [Function.comp_def, Cslib.Logic.PL.CSP.numVars_varCNF] using
    ComputableInPolyTime.unary_to_binary.comp hu

/-- Fixing the full orders after a free vertex prefix scans the listed graph only. Its raw
binary cutoff is compared with labels, never converted into a unary scan bound. -/
theorem freePrefix_polyTime : ComputableInPolyTime
    (fun p : Graph × ℕ => freePrefix p.1 p.2)
    (encProd encGraph encNat) encFixedRotationInput := by
  unfold freePrefix
  apply encFixedRotationInput_mk_polyTime (by polytime)
  apply ComputableInPolyTime.mapWithInput (by polytime)
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.binary_lt' (by polytime) (by polytime)) (by polytime) (by polytime)

/-- Original CSP scopes compile through the existing dense incidence graph. Binary source
names are compared as bit strings; relation semantics and declared arity fund no scans. -/
theorem ofCSP_polyTime {Rel V : Type} [DecidableEq V]
    (encRel : Rel ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (ofCSP (Rel := Rel) (V := V))
      (encCSP encRel encV) encFixedRotationInput := by
  unfold ofCSP
  exact freePrefix_polyTime.comp'
    ((CSP.computableInPolyTime_incidenceGraph encRel encV).prod (numVars_binary_polyTime _ _))

/-- Bare original CSP recovery is a native polynomial-time program using the concrete XOR
solver and the existing original-position certificate checker, on every raw encoded CSP. -/
theorem recoverCSP_polyTime {Rel V : Type} [DecidableEq V]
    (encRel : Rel ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (recoverCSP (Rel := Rel) (V := V))
      (encCSP encRel encV) (encSilentOption encRotationCertificate) := by
  have hc := CSP.computableInPolyTime_verifyRotationCertificate encRel encV
  unfold recoverCSP
  apply ComputableInPolyTime.optionElimWithInput
    (recover_polyTime.comp (ofCSP_polyTime encRel encV)) (by polytime)
  exact ComputableInPolyTime.ite' (encC := encBool) hc (by polytime) (by polytime)

end Cslib.Complexity.Graph.RotationRecognition
