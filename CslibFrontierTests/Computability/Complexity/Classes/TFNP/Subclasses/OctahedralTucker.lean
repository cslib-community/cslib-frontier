/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker

/-!
# Tests for `OctahedralTucker`

Exercises `OctahedralTuckerInstance`, `encOctahedralTucker`, sign-vector encoding, concrete
solution and non-solution witnesses, and antipodality and magnitude bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker

open Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

-- `encOctahedralTucker` preserves the encoded words of `encProd encUnary encCode`.
example (inst : OctahedralTuckerInstance) :
    encOctahedralTucker inst = encProd encUnary encCode (inst.dim, inst.circuit) :=
  rfl

-- Concrete sign-vector encoding, round-trip decoding, antipodality, and `label` on `dim = 0`.
example :
    let inst : OctahedralTuckerInstance := ⟨0, ([], [])⟩
    let vecPos : Fin 2 → Option Bool := ![some true, none]
    let vecNeg : Fin 2 → Option Bool := ![none, some false]
    let vecPosFlip : Fin 2 → Option Bool := ![some false, none]
    let vecBoth : Fin 2 → Option Bool := ![some true, some false]
    encodeSignVec 2 vecNeg = [false, false, true, false] ∧
      decodeSignVec 2 (encodeSignVec 2 vecBoth) 1 = some false ∧
      inst.label vecPos = 1 ∧
      inst.label vecPosFlip = -1 ∧
      inst.label vecNeg = -1 ∧
      inst.label vecBoth = 1 := by
  intro inst vecPos vecNeg vecPosFlip vecBoth
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [encodeSignVec_eq]
    decide
  · rw [congrFun (decodeSignVec_encodeSignVec 2 vecBoth) 1]
    rfl
  · simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide
  · simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide
  · simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide
  · simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide

private def dim0Inst : OctahedralTuckerInstance := ⟨0, ([], [])⟩
private def vecPos : Fin 2 → Option Bool := ![some true, none]
private def vecNeg : Fin 2 → Option Bool := ![none, some false]
private def vecBoth : Fin 2 → Option Bool := ![some true, some false]

private theorem decode_vecPos : decodeSignVec 2 [true, true, false, false] = vecPos := by
  funext i
  rw [decodeSignVec_eq]
  fin_cases i <;> decide

private theorem decode_vecNeg : decodeSignVec 2 [false, false, true, false] = vecNeg := by
  funext i
  rw [decodeSignVec_eq]
  fin_cases i <;> decide

private theorem decode_vecBoth : decodeSignVec 2 [true, true, true, false] = vecBoth := by
  funext i
  rw [decodeSignVec_eq]
  fin_cases i <;> decide

private theorem label_vecPos : dim0Inst.label vecPos = 1 := by
  simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq, dim0Inst, vecPos]
  decide

private theorem label_vecNeg : dim0Inst.label vecNeg = -1 := by
  simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq, dim0Inst, vecNeg]
  decide

private theorem label_vecBoth : dim0Inst.label vecBoth = 1 := by
  simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq, dim0Inst, vecBoth]
  decide

-- Concrete valid solution (`vecNeg ≼ vecBoth`, labels `-1` and `1`).
example : OctahedralTucker dim0Inst [false, false, true, false, true, true, true, false] := by
  rw [OctahedralTucker_iff]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h 1
    change decodeSignVec 2 [false, false, true, false] 1 = none at h1
    rw [decode_vecNeg] at h1
    cases h1
  · intro h
    have h0 := congrFun h 0
    change decodeSignVec 2 [true, true, true, false] 0 = none at h0
    rw [decode_vecBoth] at h0
    cases h0
  · intro i hi
    change decodeSignVec 2 [false, false, true, false] i ≠ none at hi
    change decodeSignVec 2 [false, false, true, false] i =
      decodeSignVec 2 [true, true, true, false] i
    rw [decode_vecNeg] at hi ⊢
    rw [decode_vecBoth]
    fin_cases i
    · exact absurd rfl hi
    · rfl
  · change dim0Inst.label (decodeSignVec 2 [false, false, true, false]) +
      dim0Inst.label (decodeSignVec 2 [true, true, true, false]) = 0
    rw [decode_vecNeg, decode_vecBoth, label_vecNeg, label_vecBoth]
    rfl

-- Concrete non-solution (`1 + 1 ≠ 0`), non-comparable pair (`vecPos ⋠ vecNeg`), and wrong-length
-- rejection.
example :
    ¬ OctahedralTucker dim0Inst [true, true, false, false, true, true, true, false] ∧
      ¬ OctahedralTucker dim0Inst [true, true, false, false, false, false, true, false] ∧
      ¬ OctahedralTucker dim0Inst [] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [OctahedralTucker_iff]
    rintro ⟨_, _, _, _, hsum⟩
    change dim0Inst.label (decodeSignVec 2 [true, true, false, false]) +
      dim0Inst.label (decodeSignVec 2 [true, true, true, false]) = 0 at hsum
    rw [decode_vecPos, decode_vecBoth, label_vecPos, label_vecBoth] at hsum
    exact absurd hsum (by decide)
  · rw [OctahedralTucker_iff]
    rintro ⟨_, _, _, hsub, _⟩
    have h0 := hsub 0 (by
      change decodeSignVec 2 [true, true, false, false] 0 ≠ none
      rw [decode_vecPos]
      decide)
    change decodeSignVec 2 [true, true, false, false] 0 =
      decodeSignVec 2 [false, false, true, false] 0 at h0
    rw [decode_vecPos, decode_vecNeg] at h0
    cases h0
  · rw [OctahedralTucker_iff]
    rintro ⟨hlen, _⟩
    exact absurd hlen (by decide)

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker
