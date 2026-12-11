/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.CyclicDifference.Program
public import CslibFrontier.Computability.PolyTime.CSP.Table
import CslibFrontier.Computability.PolyTime.CSP.Boolean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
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

/-- Constant-size parity lookup, with a total width-three fallback. -/
@[expose] def smallEvenTable (n : ℕ) : Table :=
  if n = 0 then evenTable 0 else if n = 1 then evenTable 1
  else if n = 2 then evenTable 2 else evenTable 3

/-- Scope of one chain cell. The row index and fresh offset are internally unary. -/
@[expose] def chainScope (fresh first : ℕ) (rest : List ℕ) (i : ℕ) : List ℕ :=
  if rest.length ≤ 2 then first :: rest else
    [if i = 0 then first else fresh + (i - 1), rest.getD i 0,
      if i + 2 = rest.length then rest.getD (i + 1) 0 else fresh + i]

private theorem chainScope_step (fresh first b c d : ℕ) (rest : List ℕ) (i : ℕ)
    (hi : i < (c :: d :: rest).length - 1) :
    chainScope fresh first (b :: c :: d :: rest) (i + 1) =
      chainScope (fresh + 1) fresh (c :: d :: rest) i := by
  cases rest with
  | nil =>
    obtain rfl : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    simp [chainScope]
  | cons e rest =>
    unfold chainScope
    simp only [List.length_cons] at hi ⊢
    simp only [show ¬ i + 1 = 0 by omega,
      show ¬ (rest.length + 1 + 1 + 1 + 1 ≤ 2) by omega,
      show ¬ (rest.length + 1 + 1 + 1 ≤ 2) by omega, ↓reduceIte,
      Nat.add_sub_cancel, List.getD_cons_succ]
    rw [show fresh + i = if i = 0 then fresh else fresh + 1 + (i - 1) by split_ifs <;> omega]
    simp only [show i + 1 + 2 = rest.length + 1 + 1 + 1 + 1 ↔
      i + 2 = rest.length + 1 + 1 + 1 by omega, Nat.add_assoc, Nat.add_comm 1 i]

/-- Exact bounded-map implementation of the recursive chain tail. -/
theorem parityChainTail_eq_map (fresh first : ℕ) (rest : List ℕ) :
    parityChainTail fresh first rest =
      (List.range (max 1 (rest.length - 1))).map fun i => Constraint.mk
        (smallEvenTable (min 3 (rest.length + 1))) (chainScope fresh first rest i) := by
  induction rest using List.twoStepInduction generalizing fresh first with
  | nil | singleton _ => simp [parityChainTail, smallEvenTable, chainScope]
  | cons_cons b c rest _ ih =>
    cases rest with
    | nil => simp [parityChainTail, smallEvenTable, chainScope]
    | cons d rest =>
      have hlen : max 1 ((b :: c :: d :: rest).length - 1) =
          max 1 ((c :: d :: rest).length - 1) + 1 := by simp only [List.length_cons]; omega
      rw [parityChainTail, ih c, hlen, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.cons.injEq]
      refine ⟨by simp [chainScope, smallEvenTable], List.map_congr_left fun i hi => ?_⟩
      have hb : i < (c :: d :: rest).length - 1 := by
        simp only [List.mem_range, List.length_cons] at hi ⊢; omega
      rw [show min 3 ((c :: d :: rest).length + 1) = 3 by simp only [List.length_cons]; omega,
        show min 3 ((b :: c :: d :: rest).length + 1) = 3 by simp only [List.length_cons]; omega]
      exact congrArg (Constraint.mk (smallEvenTable 3))
        (chainScope_step fresh first b c d rest i hb).symm

/-- Framed unary fresh offset, framed binary first name and binary remaining scope. -/
abbrev encParityTail := encProd encUnary (encProd encNat (encList encNat))

/-- Ordinary native polynomial-time construction of an arbitrary long parity chain tail. -/
theorem computableInPolyTime_parityChainTail :
    ComputableInPolyTime (fun p : ℕ × ℕ × List ℕ => parityChainTail p.1 p.2.1 p.2.2)
      encParityTail (encCSP encTable encNat) := by
  have _ : ComputableInPolyTime smallEvenTable encUnary encTable := by
    polytime [smallEvenTable]
  simp only [parityChainTail_eq_map]
  exact ComputableInPolyTime.mapWithInput (encA := encUnary)
    (by polytime [encParityTail]) (by polytime [chainScope, encParityTail])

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
      (g := fun p : CSP Rel ℕ × CSP.OccurrenceRecord ℕ => ((p.1, p.2.constraint), p.2.pos))
      (by polytime))

private theorem whiteTable_polyTime (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : CSP Rel ℕ × Graph.RotationCertificate => whiteTable p.1 p.2)
      (encCSPRotationCertificate encRel encNat) (encList encNat) := by
  have _ := argumentTable_polyTime encRel
  have _ := computableInPolyTime_occurrences encRel encNat
  have _ := computableInPolyTime_successor
  polytime [whiteTable, encCSPRotationCertificate]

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
    have _ : ComputableInPolyTime
        (fun p : ((CSP Rel ℕ × Graph.RotationCertificate) × ℕ) × ℕ =>
          orbitBool p.1.1.1.occurrences.length (whiteTable p.1.1.1 p.1.1.2) p.1.2 p.2)
        (encProd (encProd (encCSPRotationCertificate encRel encNat) encNat) encNat) encBool :=
      orbitBool_polyTime (by polytime [encCSPRotationCertificate])
        (ht.comp' (by polytime)) (by polytime) (by polytime)
    polytime [faceRepBool]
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
  have _ := auxiliaryPrefix_polyTime
  have _ := computableInPolyTime_parityChain
  polytime [whiteConstraints]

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
  have _ := whiteConstraints_polyTime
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
  have _ : ComputableInPolyTime (nonemptySymbol arity sem) encRel encBool := .of_finite _
  have _ := computableInPolyTime_body encRel arity sem
  polytime [compile, encCSPRotationCertificate, encCSP]

/-- Full framed output length is polynomial in full framed input length, including all
explicit table rows, binary arities, dense auxiliary names and pair/list framing. -/
theorem polyBounded_length_compile [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    PolyBounded (fun p : CSP Rel ℕ × Graph.RotationCertificate =>
      (encCSPRotationCertificate encRel encNat p).length)
      (fun p => (encCSP encTable encNat (compile arity sem p)).length) :=
  (computableInPolyTime_compile encRel arity sem).polyBounded_length

end Cslib.Complexity.CSP.CyclicCompiler
