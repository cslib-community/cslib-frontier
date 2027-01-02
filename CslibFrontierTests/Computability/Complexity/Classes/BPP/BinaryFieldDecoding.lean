/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.HintDecode
import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Kernel
import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.LineListDecode
import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.SelfCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD

/-!
# Tests for `Classes.BPP.BinaryFieldDecoding`

Strict `module` client checks (ordinary `import`, zero `native_decide`) providing concrete
boundary checks on the public bit-block / coordinate interface and non-vacuous instantiations of
`bfKernelVec_spec`, `coeffWeight_eq_pow_charTwo`, `card_bfHintDecode_ne_le`,
`sum_card_filter_bfLineListDecode_ne_le`, `two_pow_mul_card_filter_bfSelfCorrect_ne_le`, and the
polynomial-time certificates over `BinaryField 2`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.BinaryFieldDecoding

open Cslib Cslib.BinaryField Cslib.Code Cslib.Complexity
open Turing Turing.MultiTapeTM Finset Polynomial Matrix

/-! ### 1. Concrete Boundary Checks on `bitsToPoint` and `listsToPoint` -/

/-- Concrete `bitsToPoint` boundary checks, including `w = 0`, `m = 0`, truncated input blocks,
and 2×2 bit-block splitting. -/
example :
    bitsToPoint 2 2 [true, false, false, true] = [[true, false], [false, true]] ∧
    bitsToPoint 2 2 [true] = [[true], []] ∧
    bitsToPoint 0 2 [true, false] = [[], []] ∧
    bitsToPoint 2 0 [true, false] = [] := by
  decide

/-- `listsToPoint` is a left inverse to `pointToLists` on concrete `(BinaryField 2)^2` points. -/
example (x : Fin 2 → BinaryField 2) :
    listsToPoint 2 (by decide) (pointToLists (by decide) x) = x :=
  listsToPoint_pointToLists (by decide) x

/-! ### 2. Concrete Non-Vacuous `bfKernelVec_spec` Witnesses over `BinaryField 2` -/

/-- On the single-row system `x₀ + x₁ = 0` over `BinaryField 2`, `bfKernelVec` returns a length-2
list of 2-bit words decoding to a nonzero kernel vector (`v₀ = v₁ ≠ 0`). -/
example :
    let rows := [[[true, false], [true, false]]]
    let v := bfKernelVec (fieldTable 2) 2 2 rows
    let vf : Fin 2 → BinaryField 2 :=
      fun col => fieldOfBits (BinaryField.basis (by decide)) (v.getD col [])
    v.length = 2 ∧ (∀ x ∈ v, x.length = 2) ∧ vf 0 = vf 1 ∧ vf ≠ 0 := by
  have hw : 2 ≤ 2 := le_rfl
  have hw0 : (2 : ℕ) ≠ 0 := by decide
  have hone : fieldOfBits (BinaryField.basis hw0) [true, false] = 1 := by
    rw [← fieldOfBits_one hw0, fieldOfBits_basis, fieldOfBits_basis]
    congr 1
    funext j
    fin_cases j <;> rfl
  let rows := [[[true, false], [true, false]]]
  have hrows : ∀ a ∈ rows, a.length = 2 := by simp [rows]
  obtain ⟨hlen, hbits, hker, hnz⟩ := bfKernelVec_spec hw hrows
  set v := bfKernelVec (fieldTable 2) 2 2 rows
  set vf : Fin 2 → BinaryField 2 :=
    fun col => fieldOfBits (BinaryField.basis hw0) (v.getD col [])
  have hdot := hker [[true, false], [true, false]] (by simp [rows])
  have hrow_eq : (fun col : Fin 2 =>
      fieldOfBits (BinaryField.basis hw0) (([[true, false], [true, false]]).getD col [])) =
      fun _ => 1 := by
    funext col
    fin_cases col <;> exact hone
  have hsum0 : vf 0 + vf 1 = 0 := by
    rw [hrow_eq, dotProduct, Fin.sum_univ_two] at hdot
    simpa only [one_mul] using hdot
  have heq : vf 0 = vf 1 := CharTwo.add_eq_zero.1 hsum0
  have hne0 : vf ≠ 0 := hnz ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), fun a ha => by
    have ha' : a = [[true, false], [true, false]] := by simpa [rows] using ha
    subst ha'
    rw [hrow_eq, dotProduct, Fin.sum_univ_two]
    simp [CharTwo.add_self_eq_zero]⟩
  exact ⟨hlen, hbits, heq, hne0⟩

/-- On the full-rank 2×2 identity system over `BinaryField 2`, `bfKernelVec_spec` certifies that the
returned vector decodes to `0`. -/
example :
    let rows := [[[true, false], [false, false]], [[false, false], [true, false]]]
    let v := bfKernelVec (fieldTable 2) 2 2 rows
    (fun col : Fin 2 =>
      fieldOfBits (BinaryField.basis (by decide : (2 : ℕ) ≠ 0)) (v.getD col [])) = 0 := by
  have hw0 : (2 : ℕ) ≠ 0 := by decide
  have hzero : fieldOfBits (BinaryField.basis hw0) [false, false] = 0 := by
    rw [fieldOfBits_basis]
    convert map_zero (BinaryField.equivBits hw0).symm
    rename_i j
    fin_cases j <;> rfl
  have hone : fieldOfBits (BinaryField.basis hw0) [true, false] = 1 := by
    rw [← fieldOfBits_one hw0, fieldOfBits_basis, fieldOfBits_basis]
    congr 1
    funext j
    fin_cases j <;> rfl
  let rows := [[[true, false], [false, false]], [[false, false], [true, false]]]
  obtain ⟨_, _, hker, _⟩ := bfKernelVec_spec (w := 2) (n := 2) le_rfl (rows := rows)
    (by simp [rows])
  funext col
  fin_cases col
  · have h0 := hker [[true, false], [false, false]] (by simp [rows])
    rw [dotProduct, Fin.sum_univ_two] at h0
    simpa only [Fin.val_zero, Fin.val_one, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hone, hzero,
      one_mul, zero_mul, add_zero, Pi.zero_apply] using h0
  · have h1 := hker [[false, false], [true, false]] (by simp [rows])
    rw [dotProduct, Fin.sum_univ_two] at h1
    simpa only [Fin.val_zero, Fin.val_one, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hone, hzero,
      one_mul, zero_mul, zero_add, Pi.zero_apply] using h1

/-! ### 3. Concrete `coeffWeight_eq_pow_charTwo` Check over `BinaryField 2` -/

/-- Over `BinaryField 2` (`q = 4`), `coeffWeight k s = s ^ (3 - k)` for `k = 1, 2, 3`, including
the `k = q - 1, s = 0` boundary (`0 ^ 0 = 1`). -/
example (s : BinaryField 2) :
    Code.coeffWeight 1 s = s ^ 2 ∧
    Code.coeffWeight 2 s = s ∧
    Code.coeffWeight 3 (0 : BinaryField 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using coeffWeight_eq_pow_charTwo (w := 2) (by decide) (k := 1) le_rfl (by decide) s
  · simpa using coeffWeight_eq_pow_charTwo (w := 2) (by decide) (k := 2) (by decide) (by decide) s
  · simpa using coeffWeight_eq_pow_charTwo (w := 2) (by decide) (k := 3) (by decide) (by decide) 0

/-! ### 4. Non-Vacuous `BinaryField 2` Witnesses for Hint, Line, and Self-Correction Bounds -/

/-- Concrete `card_bfHintDecode_ne_le` and `sum_card_filter_bfLineListDecode_ne_le` instantiations
over `BinaryField 2` (`w = 2, m = 1, d = 1, D = 2`): at most `D - d = 1` hint fails for `P = X`
with exact word `BitString.enumList 2`, and the average line-decoding bound holds on the zero
Reed–Muller codeword with constant-zero oracle. -/
example :
    let hw0 : (2 : ℕ) ≠ 0 := by decide
    let p : (Fin 1 → BinaryField 2) → BinaryField 2 := fun _ => 0
    let evalG : List (List Bool) → List Bool := fun _ => [false, false]
    let A : Finset (Fin 1 → BinaryField 2) :=
      Finset.univ.filter fun y =>
        fieldOfBits (BinaryField.basis hw0) (evalG (pointToLists hw0 y)) = p y
    (#{τ : BinaryField 2 |
      fieldOfBits (BinaryField.basis hw0)
        (bfHintDecode (fieldTable 2) 2 1 2 (BitString.enumList 2)
          (List.ofFn (BinaryField.equivBits hw0 τ))
          (List.ofFn (BinaryField.equivBits hw0
            ((Polynomial.X : (BinaryField 2)[X]).eval τ)))) ≠
        (Polynomial.X : (BinaryField 2)[X]).eval 0} ≤ 1) ∧
    ((∑ z : Fin 1 → BinaryField 2, (#{x : Fin 1 → BinaryField 2 |
      fieldOfBits (BinaryField.basis hw0) (bfLineListDecode (fieldTable 2) 2 1 1 2 evalG
        (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
        (pointToLists hw0 x)) ≠ p x} : ℝ)) ≤
      (2 ^ 2 : ℝ) ^ 1 +
        #{xu : (Fin 1 → BinaryField 2) × (Fin 1 → BinaryField 2) |
          xu.2 ≠ 0 ∧ (Code.lineAgree A xu.1 xu.2 : ℝ) ≤ (2 : ℝ)} +
        (2 ^ 2 : ℝ) ^ 1 * ((((2 ^ 2 : ℝ) ^ 1 - 1) / ((2 ^ 2 : ℝ) - 1)) * (2 - 1 : ℕ))) := by
  have hw0 : (2 : ℕ) ≠ 0 := by decide
  have hmon : 2 ^ 2 < #(Sudan.monomials 1 2) := by
    have hsub : ({(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) ⊆
        Sudan.monomials 1 2 := by
      intro ab hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl <;>
        exact Sudan.mem_monomials.2 (by decide)
    exact lt_of_lt_of_le (by decide) (Finset.card_le_card hsub)
  refine ⟨?_, ?_⟩
  · have hagree : 2 < #{t : BinaryField 2 |
        (Polynomial.X : (BinaryField 2)[X]).eval t =
          fieldOfBits (BinaryField.basis hw0) ((BitString.enumList 2).getD
            (BitString.equivFin 2 (BinaryField.equivBits hw0 t)) [])} := by
      have hall : (Finset.univ.filter fun t : BinaryField 2 =>
          (Polynomial.X : (BinaryField 2)[X]).eval t =
            fieldOfBits (BinaryField.basis hw0) ((BitString.enumList 2).getD
              (BitString.equivFin 2 (BinaryField.equivBits hw0 t)) [])) = Finset.univ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Polynomial.eval_X]
        set idx := BitString.equivFin 2 (BinaryField.equivBits hw0 t)
        have hidx : (idx : ℕ) < (BitString.enumList 2).length := by
          rw [BitString.length_enumList]
          exact idx.isLt
        rw [List.getD_eq_getElem _ [] hidx]
        have hget : (BitString.enumList 2)[idx.val]'hidx =
            List.ofFn ((BitString.equivFin 2).symm idx) := by
          simp only [BitString.enumList_eq_map_ofFn, BitString.enum_eq_ofFn, List.getElem_map,
            List.getElem_ofFn, Fin.eta]
        rw [hget, fieldOfBits_ofFn hw0]
        simp [idx]
      rw [hall, Finset.card_univ, BinaryField.card hw0]
      decide
    simpa using card_bfHintDecode_ne_le (w := 2) (d := 1) (D := 2) le_rfl le_rfl hmon (by decide)
      (BitString.enumList 2) (P := Polynomial.X) (by simp) hagree
  · have hp : (fun _ : Fin 1 → BinaryField 2 => (0 : BinaryField 2)) ∈
        reedMuller (BinaryField 2) 1 1 :=
      mem_reedMuller.2 ⟨0, by simp, by ext; simp⟩
    exact sum_card_filter_bfLineListDecode_ne_le (w := 2) (m := 1) (d := 1) (D := 2)
      le_rfl le_rfl hmon (by decide) hp (fun _ => [false, false]) (fun _ _ _ => rfl)

/-- Concrete `two_pow_mul_card_filter_bfSelfCorrect_ne_le` instantiation over `BinaryField 2`
(`w = 2, m = 1, d = 1, e = 0`) on the zero codeword and agreeing zero oracle. -/
example :
    let hw0 : (2 : ℕ) ≠ 0 := by decide
    let R := 2 * (6 * (1 * 2 + 0 + 4))
    2 ^ (0 + 4) * #{r : BitString (R * (1 * 2)) | ∃ x : Fin 1 → BinaryField 2,
      fieldOfBits (BinaryField.basis hw0)
        (bfSelfCorrect (fieldTable 2) 2 1 1 (fun _ => [false, false])
          ((List.range R).map fun j =>
            bitsToPoint 2 1 (BitString.listBlock (1 * 2) (List.ofFn r) j))
          (pointToLists hw0 x)) ≠ (0 : BinaryField 2)} ≤ 2 ^ (R * (1 * 2)) := by
  have hw0 : (2 : ℕ) ≠ 0 := by decide
  have hzero : fieldOfBits (BinaryField.basis hw0) [false, false] = 0 := by
    rw [fieldOfBits_basis]
    convert map_zero (BinaryField.equivBits hw0).symm
    rename_i j
    fin_cases j <;> rfl
  have hp : (fun _ : Fin 1 → BinaryField 2 => (0 : BinaryField 2)) ∈
      reedMuller (BinaryField 2) 1 1 :=
    mem_reedMuller.2 ⟨0, by simp, by ext; simp⟩
  have herr : 3 * ((1 + 1) * #{y : Fin 1 → BinaryField 2 |
      fieldOfBits (BinaryField.basis hw0) [false, false] ≠ (0 : BinaryField 2)}) ≤
      2 ^ (1 * 2) := by
    simp only [hzero, ne_eq, not_true_eq_false, Finset.filter_false,
      Finset.card_empty, mul_zero, Nat.zero_le]
  convert two_pow_mul_card_filter_bfSelfCorrect_ne_le (w := 2) (m := 1) (d := 1) (e := 0)
    le_rfl (by decide) hp (fun _ => [false, false]) (fun _ _ _ => rfl) herr

/-! ### 5. Concrete Polynomial-Time Certificate Instantiations -/

/-- All four headline polynomial-time certificates (`bfKernelVec`, `bfHintDecode`,
`bfLineListDecode`, `bfSelfCorrect`) plus `computableInPolyTime_bitsToPoint` compose cleanly for
fixed `w = 2, m = 1, d = 1, D = 2`. -/
example (tab : List (List (List Bool))) :
    ComputableInPolyTime (fun x : List Bool => bitsToPoint 2 2 x) encBits (encList encBits) ∧
    ComputableInPolyTime (fun x : List Bool => bfKernelVec tab 2 2 [[x, [true, false]]])
      encBits (encList encBits) ∧
    ComputableInPolyTime (fun x : List Bool => bfHintDecode tab 2 1 2 [x] x [true, false])
      encBits encBits ∧
    ComputableInPolyTime
      (fun x : List Bool => bfLineListDecode tab 2 1 1 2 (fun _ => [false, false]) [x] x
        [[false, false]])
      encBits encBits ∧
    ComputableInPolyTime
      (fun x : List Bool => bfSelfCorrect tab 2 1 1 (fun _ => [false, false]) [[x]]
        [[false, false]])
      encBits encBits := by
  have h2w : PolyBounded (fun x : List Bool => (encBits x).length) (fun _ => 2 ^ 2) :=
    .const 4
  have hevalG : ComputableInPolyTime (fun _ : List Bool × List (List Bool) => [false, false])
      (encInputPoint encBits) encBits :=
    ComputableInPolyTime.const [false, false]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact computableInPolyTime_bitsToPoint (.const 2) (.const 2) ComputableInPolyTime.id'
  · exact computableInPolyTime_bfKernelVec (.const tab) (.const 2) (.const 2) (by fun_prop)
  · exact computableInPolyTime_bfHintDecode (.const tab) (.const 2) h2w (.const 1) (.const 2)
      (by fun_prop) ComputableInPolyTime.id' (.const [true, false])
  · exact computableInPolyTime_bfLineListDecode (.const tab) (.const 2) h2w (.const 1) (.const 1)
      (.const 2) hevalG (by fun_prop) ComputableInPolyTime.id' (.const [[false, false]])
  · exact computableInPolyTime_bfSelfCorrect (.const tab) (.const 2) h2w (.const 1) (.const 1)
      hevalG (by fun_prop) (.const [[false, false]])

end CslibFrontierTests.Computability.Complexity.Classes.BPP.BinaryFieldDecoding
