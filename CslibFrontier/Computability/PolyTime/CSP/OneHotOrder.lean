/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.OneHot3.Order
public import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem.Reindex
import CslibFrontier.Tactic.PolyTime

/-!
# Native ternary scope alignment and certificate conjugation

The programs retain binary variables, successor entries and arithmetic indices. Only actual
list positions are generated in unary and converted to binary before lookup. In particular,
a malformed successor entry of arbitrary binary magnitude never funds an iteration.

These certificates cover every raw scope and table. Acceptance of the reordered output is
a separate geometric and positional correctness result for the exact ternary base source.
-/

public section

namespace Cslib.Complexity.CSP.OneHot3

open Cslib.Logic.PL Graph Turing.MultiTapeTM
open scoped RotationCertificate

/-- Framed binary CSP followed by its supplied binary successor table. -/
abbrev encOrderInput := encProd (encCSP encUnit encNat) encRotationCertificate

/-- A binary rotation table followed by a binary index, with no unary clock conversion. -/
abbrev encTableIndex := encProd encRotationCertificate encNat

private theorem swapTail3_polyTime :
    ComputableInPolyTime swapTail3 (encList encNat) (encList encNat) := by
  have he (xs : List ℕ) : swapTail3 xs =
      if 3 ≤ xs.length then xs.getD 0 0 :: xs.getD 2 0 :: xs.getD 1 0 :: xs.drop 3 else xs := by
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;> rfl
  rw [funext he]
  exact ComputableInPolyTime.ite_decide (by polytime) (by polytime) (by polytime)

private theorem forward_polyTime :
    ComputableInPolyTime (fun p : RotationCertificate × ℕ => forward p.1 p.2)
      encTableIndex encBool := by
  have _ := RotationCertificate.listGetD_binary_encList 0
    (by polytime : ComputableInPolyTime (fun p : RotationCertificate × ℕ => p.1.successor)
      encTableIndex (encList encNat))
    (by polytime : ComputableInPolyTime (fun p : RotationCertificate × ℕ => 6 * p.2 + 1)
      encTableIndex encNat)
  polytime [forward, encTableIndex]

/-- The exact conditional scope exchange is native polynomial time on all raw input lists. -/
theorem computableInPolyTime_orderedConstraints :
    ComputableInPolyTime (fun p : CSP Unit ℕ × RotationCertificate =>
      orderedConstraints p.1 p.2) encOrderInput (encCSP encUnit encNat) := by
  simp only [orderedConstraints, List.mapIdx_eq_zipIdx_map]
  apply ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.zipIdx _).comp (by polytime))
  let encRow := encProd (encConstraint encUnit encNat) encUnary
  have _ : ComputableInPolyTime
      (fun p : (CSP Unit ℕ × RotationCertificate) × (Constraint Unit ℕ × ℕ) => p.2.2)
      (encProd encOrderInput encRow) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have _ := forward_polyTime.comp'
    (g := fun p : (CSP Unit ℕ × RotationCertificate) × (Constraint Unit ℕ × ℕ) => (p.1.2, p.2.2))
    (by polytime)
  have _ := swapTail3_polyTime
  polytime [encOrderInput]

private theorem dartReindex_polyTime :
    ComputableInPolyTime (fun p : RotationCertificate × ℕ => dartReindex p.1 p.2)
      encTableIndex encNat := by
  unfold encTableIndex
  have hi := ComputableInPolyTime.snd encRotationCertificate encNat
  have hrow := hi.binary_div' (.const 6)
  have hport := ComputableInPolyTime.binary_mod' (hi.binary_div' (.const 2)) (.const 3)
  have hsw := (forward_polyTime.comp' ((ComputableInPolyTime.fst _ _).prod hrow)).ite hport
    ((by polytime : ComputableInPolyTime
      (fun x : ℕ => if x = 1 then 2 else if x = 2 then 1 else x) encNat encNat).comp' hport)
  exact (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => 6 * q.1 + 2 * q.2.1 + q.2.2)
    (encProd encNat (encProd encNat encNat)) encNat).comp'
    (hrow.prod (hsw.prod (ComputableInPolyTime.binary_mod' hi (.const 2))))

/-- Conjugating the supplied binary table executes a polynomial-time program on all raw
inputs, even when lookups or table entries have enormous binary indices. -/
theorem computableInPolyTime_orderedCertificate :
    ComputableInPolyTime (fun p : CSP Unit ℕ × RotationCertificate =>
      orderedCertificate p.1 p.2) encOrderInput encRotationCertificate := by
  unfold orderedCertificate
  have _ := computableInPolyTime_incidenceGraph encUnit encNat
  have hr : ComputableInPolyTime (fun p : (CSP Unit ℕ × RotationCertificate) × ℕ =>
      dartReindex p.1.2 p.2) (encProd encOrderInput encNat) encNat := by
    refine dartReindex_polyTime.comp'
      (g := fun p : (CSP Unit ℕ × RotationCertificate) × ℕ => (p.1.2, p.2)) ?_
    polytime [encOrderInput, encTableIndex]
  exact RotationCertificate.computableInPolyTime_reindex
    (by polytime [encOrderInput]) (by polytime [encOrderInput]) hr hr

end Cslib.Complexity.CSP.OneHot3
