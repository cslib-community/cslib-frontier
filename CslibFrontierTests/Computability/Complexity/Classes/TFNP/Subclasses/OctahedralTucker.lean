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
solution and non-solution witnesses, antipodality and magnitude bounds, and totality / `PPA`
reduction endpoints.
-/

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

-- Concrete valid solution (`vecNeg ≼ vecBoth`, labels `-1` and `1`), non-solution (`1 + 1 ≠ 0`),
-- non-comparable pair (`vecPos ⋠ vecNeg`), and wrong-length rejection.
example :
    let inst : OctahedralTuckerInstance := ⟨0, ([], [])⟩
    OctahedralTucker inst [false, false, true, false, true, true, true, false] ∧
      ¬ OctahedralTucker inst [true, true, false, false, true, true, true, false] ∧
      ¬ OctahedralTucker inst [true, true, false, false, false, false, true, false] ∧
      ¬ OctahedralTucker inst [] := by
  intro inst
  let vecPos : Fin 2 → Option Bool := ![some true, none]
  let vecNeg : Fin 2 → Option Bool := ![none, some false]
  let vecBoth : Fin 2 → Option Bool := ![some true, some false]
  have hpos : decodeSignVec 2 [true, true, false, false] = vecPos := by
    funext i
    rw [decodeSignVec_eq]
    fin_cases i <;> decide
  have hneg : decodeSignVec 2 [false, false, true, false] = vecNeg := by
    funext i
    rw [decodeSignVec_eq]
    fin_cases i <;> decide
  have hboth : decodeSignVec 2 [true, true, true, false] = vecBoth := by
    funext i
    rw [decodeSignVec_eq]
    fin_cases i <;> decide
  have hLpos : inst.label vecPos = 1 := by
    simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide
  have hLneg : inst.label vecNeg = -1 := by
    simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide
  have hLboth : inst.label vecBoth = 1 := by
    simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [OctahedralTucker_iff]
    dsimp only [inst]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro h
      have h1 := congrFun h 1
      change decodeSignVec 2 [false, false, true, false] 1 = none at h1
      rw [hneg] at h1
      cases h1
    · intro h
      have h0 := congrFun h 0
      change decodeSignVec 2 [true, true, true, false] 0 = none at h0
      rw [hboth] at h0
      cases h0
    · intro i hi
      change decodeSignVec 2 [false, false, true, false] i ≠ none at hi
      change decodeSignVec 2 [false, false, true, false] i =
        decodeSignVec 2 [true, true, true, false] i
      rw [hneg] at hi ⊢
      rw [hboth]
      fin_cases i
      · exact absurd rfl hi
      · rfl
    · change inst.label (decodeSignVec 2 [false, false, true, false]) +
        inst.label (decodeSignVec 2 [true, true, true, false]) = 0
      rw [hneg, hboth, hLneg, hLboth]
      rfl
  · rw [OctahedralTucker_iff]
    dsimp only [inst]
    rintro ⟨_, _, _, _, hsum⟩
    change inst.label (decodeSignVec 2 [true, true, false, false]) +
      inst.label (decodeSignVec 2 [true, true, true, false]) = 0 at hsum
    rw [hpos, hboth, hLpos, hLboth] at hsum
    exact absurd hsum (by decide)
  · rw [OctahedralTucker_iff]
    dsimp only [inst]
    rintro ⟨_, _, _, hsub, _⟩
    have h0 := hsub 0 (by
      change decodeSignVec 2 [true, true, false, false] 0 ≠ none
      rw [hpos]
      decide)
    change decodeSignVec 2 [true, true, false, false] 0 =
      decodeSignVec 2 [false, false, true, false] 0 at h0
    rw [hpos, hneg] at h0
    cases h0
  · rw [OctahedralTucker_iff]
    rintro ⟨hlen, _⟩
    exact absurd hlen (by decide)

-- Concrete totality witness on a higher-dimensional (`dim = 2`) instance and `PPA` membership.
example : ∃ w, OctahedralTucker ⟨2, ([], [])⟩ w :=
  OctahedralTucker_isTotalSearch ⟨2, ([], [])⟩

example : OctahedralTucker ∈ PPA encOctahedralTucker ∧
    SearchReducible encOctahedralTucker encLeaf OctahedralTucker Leaf :=
  ⟨OctahedralTucker_mem_PPA, OctahedralTucker_searchReducible_Leaf⟩

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker
