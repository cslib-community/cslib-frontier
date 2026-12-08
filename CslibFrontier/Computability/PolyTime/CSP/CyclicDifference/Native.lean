/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.CyclicDifference.Program
import CslibFrontier.Computability.PolyTime.CSP.CyclicDifference.Parity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Native supplied-rotation cyclic-difference compilation

All certificates cover every raw typed input under the original framed CSP/certificate encoding.
Fixed finite relation lookups may depend on the language, including exponentially large static
truth tables. No computability assumption on a solver, recognizer, or arbitrary semantic function
is used. Natural source labels and external certificate indices remain binary throughout.
-/

public section

namespace Cslib.Complexity.CSP.CyclicCompiler

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Table Turing.MultiTapeTM
open Graph.RotationCertificate

variable {Rel : Type}

/-- Unary fresh offset followed by a framed list of binary boundary names. -/
abbrev encParityChain := encProd encUnary (encList encNat)

/-- Native construction of the actual chain, including empty and malformed boundary lists. -/
theorem computableInPolyTime_parityChain :
    ComputableInPolyTime (fun p : ℕ × List ℕ => parityChain p.1 p.2)
      encParityChain (encCSP encTable encNat) := by
  have heq (p : ℕ × List ℕ) : parityChain p.1 p.2 =
      if p.2.isEmpty then [Constraint.mk (evenTable 0) []]
      else parityChainTail p.1 (p.2.headD 0) p.2.tail := by
    cases p.2 <;> rfl
  simp only [heq]
  exact ComputableInPolyTime.ite (by polytime [encParityChain]) (by polytime)
    (computableInPolyTime_parityChainTail.comp
      (g := fun p : ℕ × List ℕ => (p.1, p.2.headD 0, p.2.tail))
      (by polytime [encParityChain, encParityTail]))

private theorem argumentTable_polyTime (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (argumentTable (Rel := Rel)) (encCSP encRel encNat)
      (encList encNat) := by
  unfold argumentTable
  apply ComputableInPolyTime.mapWithInput (computableInPolyTime_occurrences encRel encNat)
  exact ComputableInPolyTime.unary_to_binary.comp
    ((argumentNextIndex_polyTime encRel encNat).comp
      (g := fun p : CSP Rel ℕ × (ℕ × ℕ × ℕ) => ((p.1, p.2.1), p.2.2.1))
      (by polytime [encOccurrenceRecord]))

private theorem whiteTable_polyTime (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : CSP Rel ℕ × Graph.RotationCertificate => whiteTable p.1 p.2)
      (encCSPRotationCertificate encRel encNat) (encList encNat) := by
  have ha := argumentTable_polyTime encRel
  have _ := computableInPolyTime_occurrences encRel encNat
  have _ := computableInPolyTime_successor
  unfold whiteTable
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    (by polytime [encCSPRotationCertificate])
  have hinv : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × Graph.RotationCertificate) × ℕ =>
        p.1.2.successor.idxOf (2 * p.2))
      (encProd (encCSPRotationCertificate encRel encNat) encUnary) encUnary :=
    ComputableInPolyTime.idxOfWithInput (by polytime [encCSPRotationCertificate])
      (ComputableInPolyTime.unary_to_binary.comp (by polytime [encCSPRotationCertificate]))
  have hhalf : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × Graph.RotationCertificate) × ℕ =>
        p.1.2.successor.idxOf (2 * p.2) / 2)
      (encProd (encCSPRotationCertificate encRel encNat) encUnary) encNat := by
    have _ := ComputableInPolyTime.unary_to_binary.comp' hinv
    polytime
  exact ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.idxOfWithInput (ha.comp' (by polytime)) hhalf)

private theorem whiteScope_polyTime (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : (CSP Rel ℕ × Graph.RotationCertificate) × ℕ =>
      whiteScope p.1.1 p.1.2 p.2)
      (encProd (encCSPRotationCertificate encRel encNat) encNat) (encList encNat) := by
  have _ := computableInPolyTime_occurrences encRel encNat
  have ht := whiteTable_polyTime encRel
  unfold whiteScope
  apply ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range_binary.comp
    (by polytime [encCSPRotationCertificate]))
  exact orbitBool_polyTime (by polytime [encCSPRotationCertificate])
    (ht.comp' (by polytime)) (by polytime) (by polytime)

private theorem whiteScopes_polyTime (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : CSP Rel ℕ × Graph.RotationCertificate => whiteScopes p.1 p.2)
      (encCSPRotationCertificate encRel encNat) (encList (encList encNat)) := by
  have _ := computableInPolyTime_occurrences encRel encNat
  have ht := whiteTable_polyTime encRel
  have hr : ComputableInPolyTime (fun p : CSP Rel ℕ × Graph.RotationCertificate =>
      List.range p.1.occurrences.length) (encCSPRotationCertificate encRel encNat)
      (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime [encCSPRotationCertificate])
  have hrep : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × Graph.RotationCertificate) × ℕ =>
        faceRepBool p.1.1.occurrences.length (whiteTable p.1.1 p.1.2) p.2)
      (encProd (encCSPRotationCertificate encRel encNat) encNat) encBool := by
    unfold faceRepBool
    apply ComputableInPolyTime.allWithInput (by polytime)
    have _ : ComputableInPolyTime
        (fun p : ((CSP Rel ℕ × Graph.RotationCertificate) × ℕ) × ℕ =>
          orbitBool p.1.1.1.occurrences.length (whiteTable p.1.1.1 p.1.1.2) p.1.2 p.2)
        (encProd (encProd (encCSPRotationCertificate encRel encNat) encNat) encNat) encBool :=
      orbitBool_polyTime (by polytime [encCSPRotationCertificate])
        (ht.comp' (by polytime)) (by polytime) (by polytime)
    have _ := ComputableInPolyTime.binary_le'
      (by polytime : ComputableInPolyTime
        (fun p : ((CSP Rel ℕ × Graph.RotationCertificate) × ℕ) × ℕ => p.1.2)
        (encProd (encProd (encCSPRotationCertificate encRel encNat) encNat) encNat) encNat)
      (ComputableInPolyTime.snd _ _)
    polytime
  unfold whiteScopes
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.filterWithInput hr hrep) (whiteScope_polyTime encRel)

private theorem blackScope_polyTime (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : (CSP Rel ℕ × ℕ) × List ℕ =>
      blackScope p.1.1 p.1.2 p.2)
      (encProd (encProd (encCSP encRel encNat) encUnary) (encList encNat)) (encList encNat) := by
  have hp := argumentPositions_polyTime encRel encNat
  unfold blackScope
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by polytime)
  exact ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.idxOfWithInput (hp.comp' (by polytime)) (by polytime))

private theorem blackConstraints_polyTime [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ComputableInPolyTime (blackConstraints arity sem) (encCSP encRel encNat)
      (encCSP encTable encNat) := by
  have ht : ComputableInPolyTime (differenceTable arity sem) encRel encTable := .of_finite _
  have hscope := blackScope_polyTime encRel
  unfold blackConstraints encCSP
  apply ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.filterWithInput (ComputableInPolyTime.zipIdx _) (by polytime))
  exact encConstraint_mk_polyTime (ht.comp' (by polytime))
    (hscope.comp' (g := fun p : CSP Rel ℕ × (Constraint Rel ℕ × ℕ) =>
      ((p.1, p.2.2), p.2.1.scope)) (by polytime))

private theorem auxiliaryPrefix_polyTime :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => auxiliaryPrefix p.1 p.2)
      (encProd (encList (encList encNat)) encUnary) encUnary := by
  have heq (p : List (List ℕ) × ℕ) : auxiliaryPrefix p.1 p.2 =
      ((p.1.take p.2).flatMap fun scope => scope.drop 3).length := by
    simp only [auxiliaryPrefix, List.length_flatMap, List.length_drop]
  simp only [heq]
  polytime

private theorem whiteConstraints_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => whiteConstraints p.1 p.2)
      (encProd encUnary (encList (encList encNat))) (encCSP encTable encNat) := by
  have hz : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => p.2.zipIdx)
      (encProd encUnary (encList (encList encNat)))
      (encList (encProd (encList encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encNat)).comp (by polytime)
  unfold whiteConstraints
  apply ComputableInPolyTime.flatMapWithInput hz
  have _ : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × (List ℕ × ℕ) => auxiliaryPrefix p.1.2 p.2.2)
      (encProd (encProd encUnary (encList (encList encNat))) (encProd (encList encNat) encUnary))
      encUnary := by
    refine auxiliaryPrefix_polyTime.comp'
      (g := fun p : (ℕ × List (List ℕ)) × (List ℕ × ℕ) => (p.1.2, p.2.2)) ?_
    polytime
  exact computableInPolyTime_parityChain.comp
    (g := fun p : (ℕ × List (List ℕ)) × (List ℕ × ℕ) =>
      (p.1.1 + auxiliaryPrefix p.1.2 p.2.2, p.2.1)) (by polytime [encParityChain])

/-- The complete body is native polynomial time on every raw CSP/certificate pair. Fixed
finite language preprocessing is a constant of this theorem, rather than a uniform algorithm
on relation descriptions. All white-face construction cost is charged to actual input lists. -/
theorem computableInPolyTime_body [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ComputableInPolyTime (fun p : CSP Rel ℕ × Graph.RotationCertificate =>
      body arity sem p.1 p.2) (encCSPRotationCertificate encRel encNat)
      (encCSP encTable encNat) := by
  have _ := blackConstraints_polyTime encRel arity sem
  have _ := whiteScopes_polyTime encRel
  have _ := computableInPolyTime_occurrences encRel encNat
  have _ : ComputableInPolyTime
      (fun p : CSP Rel ℕ × Graph.RotationCertificate =>
        whiteConstraints p.1.occurrences.length (whiteScopes p.1 p.2))
      (encCSPRotationCertificate encRel encNat) (encCSP encTable encNat) := by
    refine whiteConstraints_polyTime.comp'
      (g := fun p : CSP Rel ℕ × Graph.RotationCertificate =>
        (p.1.occurrences.length, whiteScopes p.1 p.2)) ?_
    polytime [encCSPRotationCertificate]
  polytime [body, encCSPRotationCertificate]

/-- Total ordinary native polynomial-time compiler under the original framed input and
explicit-table output encodings. No input-validity, positivity, semantic, or runtime premise
appears: malformed arities/rotations and huge binary names/indices are included. -/
theorem computableInPolyTime_compile [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ComputableInPolyTime (compile arity sem) (encCSPRotationCertificate encRel encNat)
      (encCSP encTable encNat) := by
  have _ := computableInPolyTime_validArity encRel arity
  have _ := computableInPolyTime_verifyRotationCertificate encRel encNat
  have hn : ComputableInPolyTime (nonemptySymbol arity sem) encRel encBool := .of_finite _
  have _ : ComputableInPolyTime (fun p : CSP Rel ℕ × Graph.RotationCertificate =>
      p.1.all (fun c => nonemptySymbol arity sem c.rel))
      (encCSPRotationCertificate encRel encNat) encBool := by
    unfold encCSPRotationCertificate encCSP
    exact ComputableInPolyTime.allWithInput (by polytime) (hn.comp' (by polytime))
  have _ := computableInPolyTime_body encRel arity sem
  unfold compile
  exact ComputableInPolyTime.ite (by polytime [encCSPRotationCertificate])
    (computableInPolyTime_body encRel arity sem) (by polytime)

/-- Full framed output length is polynomial in full framed input length, including all
explicit table rows, binary arities, dense auxiliary names and pair/list framing. -/
theorem polyBounded_length_compile [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    PolyBounded (fun p : CSP Rel ℕ × Graph.RotationCertificate =>
      (encCSPRotationCertificate encRel encNat p).length)
      (fun p => (encCSP encTable encNat (compile arity sem p)).length) :=
  (computableInPolyTime_compile encRel arity sem).polyBounded_length

end Cslib.Complexity.CSP.CyclicCompiler
