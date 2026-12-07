/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for `CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad`

Exercises unrestricted-weight Zero-Weight Triangle (`chanDomZeroTriangleProgram`),
unrestricted Convolution-3SUM (`unrestrictedConv3SumProgram`), 200-bit superpolynomial signed
weights, all-zeros tie floods, odd no-instances, and distinct-position 3SUM combinatorial
witnesses (`insertSortByCmp_spec`, `exists_distinct_triple_of_four_pairs`).
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open Cslib.Algorithms.ExactTriangle (HasZeroTriangle)
open Cslib.Algorithms.ThreeSum (Convolution)
open Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

/-- A 2×2 Zero-Weight Triangle instance with 200-bit superpolynomial signed weights. -/
@[expose] def bigZeroTriYes : ZeroTriangleInstance where
  t := 2
  wAB := fun i j => if i.val = 0 ∧ j.val = 1 then (2 ^ 200 : ℤ) else 7
  wBC := fun j k => if j.val = 1 ∧ k.val = 0 then (3 : ℤ) else 11
  wAC := fun i k => if i.val = 0 ∧ k.val = 0 then -((2 ^ 200 : ℤ) + 3) else 13

/-- `bigZeroTriYes` is admissible at `W = 210` and accepted by `chanDomZeroTriangleProgram`. -/
theorem chanDomZeroTriangle_accepts_big200bit :
    chanDomZeroTriangleProgram.Answers 210 bigZeroTriYes.encode True
      (chanDomZeroTriangleSteps 2 + 1) := by
  have hadm : bigZeroTriYes.Admissible 210 := by
    refine ⟨by decide, fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [bigZeroTriYes]
  have hyes : HasZeroTriangle bigZeroTriYes.wAB bigZeroTriYes.wBC bigZeroTriYes.wAC :=
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, by simp [bigZeroTriYes]⟩
  have h := chanDomZeroTriangleProgram_decidesInTime bigZeroTriYes 210 hadm
    (ZeroTriangleInstance.inputFits_of_admissible hadm)
  simpa only [WordSizeDependentProgram.const, Set.mem_ofPred_eq, eq_true hyes,
    show bigZeroTriYes.t = 2 from rfl] using h

/-- All-zeros 2×2 Zero-Weight Triangle instance (worst-case tie flood). -/
@[expose] def allZeroTri : ZeroTriangleInstance :=
  ⟨2, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

/-- `chanDomZeroTriangleProgram` accepts the all-zeros tie-flood instance at `W = 16`. -/
theorem chanDomZeroTriangle_accepts_allZeros :
    chanDomZeroTriangleProgram.Answers 16 allZeroTri.encode True
      (chanDomZeroTriangleSteps 2 + 1) := by
  have hadm : allZeroTri.Admissible 16 := ⟨by decide, fun _ _ => by simp [allZeroTri]⟩
  have hyes : HasZeroTriangle allZeroTri.wAB allZeroTri.wBC allZeroTri.wAC :=
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by simp [allZeroTri]⟩
  have h := chanDomZeroTriangleProgram_decidesInTime allZeroTri 16 hadm
    (ZeroTriangleInstance.inputFits_of_admissible hadm)
  simpa only [WordSizeDependentProgram.const, Set.mem_ofPred_eq, eq_true hyes,
    show allZeroTri.t = 2 from rfl] using h

/-- A 200-bit signed Convolution-3SUM yes-instance (`x[1] + x[2] = x[3]`). -/
@[expose] def bigConvYes : List ℤ := [1, (2 ^ 200 : ℤ), 5, (2 ^ 200 : ℤ) + 5]

/-- `unrestrictedConv3SumProgram` accepts `bigConvYes` at `W = 210` within its step bound. -/
theorem unrestrictedConv3Sum_accepts_big200bit :
    unrestrictedConv3SumProgram.Answers 210 (bigConvYes.map Signed.encode) True
      (unrestrictedConv3SumSteps 4 + 1) := by
  have hadm : conv3SumAdmissible bigConvYes 210 := by
    refine ⟨by decide, fun z hz => ?_⟩
    simp only [bigConvYes, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> decide
  have hyes : Convolution 4 (fun i => bigConvYes.getD i 0) :=
    ⟨1, 2, by decide, by simp [bigConvYes]⟩
  have h := unrestrictedConv3SumProgram_decidesInTime bigConvYes 210 hadm
    (inputFits_of_conv3SumAdmissible hadm)
  simpa only [WordSizeDependentProgram.const, Set.mem_ofPred_eq,
    show bigConvYes.length = 4 from rfl, eq_true hyes] using h

/-- A Convolution-3SUM no-instance (all odd entries: odd + odd ≠ odd). -/
@[expose] def oddConvNo : List ℤ := [1, 3, 5, 7]

/-- `unrestrictedConv3SumProgram` rejects `oddConvNo` at `W = 24`. -/
theorem unrestrictedConv3Sum_rejects_odd :
    unrestrictedConv3SumProgram.Answers 24 (oddConvNo.map Signed.encode) False
      (unrestrictedConv3SumSteps 4 + 1) := by
  have hadm : conv3SumAdmissible oddConvNo 24 := by
    refine ⟨by decide, fun z hz => ?_⟩
    simp only [oddConvNo, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> decide
  have hno : ¬Convolution 4 (fun i => oddConvNo.getD i 0) := by
    rintro ⟨i, j, hij, hsum⟩
    have hi4 : i < 4 := by omega
    have hj4 : j < 4 := by omega
    interval_cases i <;> interval_cases j <;> simp [oddConvNo] at hij hsum
  have h := unrestrictedConv3SumProgram_decidesInTime oddConvNo 24 hadm
    (inputFits_of_conv3SumAdmissible hadm)
  simpa only [WordSizeDependentProgram.const, Set.mem_ofPred_eq,
    show oddConvNo.length = 4 from rfl, eq_false hno] using h

/-- Adversarial directed 3-cycle among equal valuations (`val 0 = val 1 = val 2 = 1`) mixed with a
smaller element (`val 3 = 0`) still yields a non-decreasing permutation under `insertSortByCmp`. -/
theorem insertSortByCmp_tieCycle_witness :
    let val : Fin 4 → ℕ := fun i => if i.val = 3 then 0 else 1
    let cmp : Fin 4 → Fin 4 → Bool := fun a b =>
      if val a < val b then true
      else if val b < val a then false
      else decide ((a.val + 1) % 3 = b.val)
    (insertSortByCmp cmp [0, 1, 2, 3]).Pairwise (fun a b => val a ≤ val b) ∧
      (insertSortByCmp cmp [0, 1, 2, 3]).Perm [0, 1, 2, 3] :=
  insertSortByCmp_spec (fun i : Fin 4 => if i.val = 3 then 0 else 1) _
    (fun a b hlt => by fin_cases a <;> fin_cases b <;> simp_all) [0, 1, 2, 3]

/-- Four pairs summing to `10` on `V i = i` contain a pairwise-distinct triple with `k = 5`. -/
theorem exists_distinct_triple_witness :
    ∃ p ∈ ({(0, 10), (5, 5), (2, 8), (3, 7)} : Finset (ℕ × ℕ)),
      p.1 ≠ p.2 ∧ p.2 ≠ 5 ∧ p.1 ≠ 5 :=
  exists_distinct_triple_of_four_pairs (r := 11) (target := 10) (k := 5) (V := id)
    (fun _ _ _ _ h => h) _ (by decide) (by decide)

/-- Run-length compression witness with unsorted duplicate-free `V` (`[2, -1]` for
`[-1, 2, -1]`). -/
theorem hasSolution_compressed_witness :
    Cslib.Algorithms.ThreeSum.HasSolution (fun i : Fin 3 => ([-1, 2, -1] : List ℤ)[i.val]) := by
  refine (hasSolution_iff_compressed (xs := [-1, 2, -1]) (V := [2, -1]) (cnt := [1, 2])
    (by decide) (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    (by decide)).mpr ?_
  exact Or.inr (Or.inl ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by decide, by decide, by decide⟩)

end CslibFrontierTests.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
