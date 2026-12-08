/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.ThresholdFormula
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for Monotone Threshold Formula Span Programs

Executable evaluation checks, concrete Vandermonde row witnesses, coalition null-vector
refutations, explicit share-recovery checks, and boundary counterexamples for
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/ThresholdFormula.lean`.
-/

namespace CslibFrontierTests.Crypto.ThresholdFormulaMSP

open scoped Matrix
open Cslib.Circuits
open Cslib.Circuits.MonotoneSpanProgram
open Cslib.Crypto.Protocols.SecretSharing

public section

section NestedZMod5

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Nested threshold formula `(2-of-3 {0, 1, 2}) AND (1-of-2 {1, 3})`, with party `1`
appearing in two distinct leaves. -/
def nestedFormula : ThresholdFormula (Fin 4) :=
  .threshold 2
    [ .threshold 2 [.leaf 0, .leaf 1, .leaf 2]
    , .threshold 1 [.leaf 1, .leaf 3] ]

/-- Distinct nonzero evaluation points in `ZMod 5`. -/
def pts5 : Fin 3 → ZMod 5 := ![1, 2, 3]

/-- Compiled monotone span program for `nestedFormula` over `ZMod 5`. -/
def nestedMSP5 : MonotoneSpanProgram (ZMod 5) (Fin 4) :=
  nestedFormula.toMonotoneSpanProgram pts5 (by decide)

example : nestedFormula.IsValid := by decide
example : nestedFormula.leafCount = 5 := rfl
example : nestedFormula.leafCountOf 0 = 1 := rfl
example : nestedFormula.leafCountOf 1 = 2 := rfl
example : nestedFormula.leafCountOf 2 = 1 := rfl
example : nestedFormula.leafCountOf 3 = 1 := rfl
example : nestedFormula.maxFanin = 3 := rfl

example : nestedMSP5.tailDim = 2 := rfl
example : nestedMSP5.rowDim 1 = 2 := rfl
example : ∑ p : Fin 4, nestedMSP5.rowDim p = 5 := rfl

-- Executable matrix row verification for the compiled Vandermonde/block-diagonal MSP.
example : ∀ c, nestedMSP5.matrix 0 ⟨0, by decide⟩ c = (![1, 1, 1] : Fin 3 → ZMod 5) c := by
  intro c; fin_cases c <;> decide
example : ∀ c, nestedMSP5.matrix 1 ⟨0, by decide⟩ c = (![1, 1, 2] : Fin 3 → ZMod 5) c := by
  intro c; fin_cases c <;> decide
example : ∀ c, nestedMSP5.matrix 1 ⟨1, by decide⟩ c = (![1, 2, 0] : Fin 3 → ZMod 5) c := by
  intro c; fin_cases c <;> decide
example : ∀ c, nestedMSP5.matrix 2 ⟨0, by decide⟩ c = (![1, 1, 3] : Fin 3 → ZMod 5) c := by
  intro c; fin_cases c <;> decide
example : ∀ c, nestedMSP5.matrix 3 ⟨0, by decide⟩ c = (![1, 2, 0] : Fin 3 → ZMod 5) c := by
  intro c; fin_cases c <;> decide

-- Executable formula evaluation on minimal authorized and maximal unauthorized coalitions.
example : nestedFormula.eval {0, 1} = true := by decide
example : nestedFormula.eval {0, 2, 3} = true := by decide
example : nestedFormula.eval {0, 2} = false := by decide
example : nestedFormula.eval {1, 3} = false := by decide

/-- Minimal authorized coalition `{0, 1}` for `nestedFormula`. -/
def authSet01 : Finset (Fin 4) := {0, 1}

/-- Explicit row-weight witness combining child `0` (Lagrange `{0, 1}`) and child `1` (`{1}`). -/
def weights01 :
    (p : authSet01) → Fin (nestedMSP5.rowDim p.val) → ZMod 5 := fun p r =>
  if p.val = 0 then 4
  else if r.val = 0 then 3
  else 4

/-- Explicit `vecMul` check witnessing acceptance of `{0, 1}` by `nestedMSP5`. -/
theorem nestedMSP5_explicit_vecMul_01 :
    ∑ p : authSet01, weights01 p ᵥ* nestedMSP5.matrix p.val = nestedMSP5.target := by
  decide

/-- Concrete witness-based proof that `nestedMSP5` accepts `{0, 1}`. -/
theorem nestedMSP5_accepts_01_witness : nestedMSP5.Accepts authSet01 :=
  (nestedMSP5.accepts_iff_exists_vecMul authSet01).mpr
    ⟨weights01, nestedMSP5_explicit_vecMul_01⟩

-- Explicit LSSS share recovery on `{0, 1}` using Construction 22.2 (`linearShare`).
/-- Concrete randomness key in `LinearKey nestedMSP5`. -/
def key5 : LinearKey nestedMSP5 := ![3, 2]

example :
    ∑ p : authSet01,
        dotProduct (weights01 p) (linearShare nestedMSP5 key5 4 p.val) = 4 := by
  decide

/-- Unauthorized coalition `{1, 3}` containing repeated party `1`. -/
def unauthSet13 : Finset (Fin 4) := {1, 3}

/-- Explicit null vector separating party `1`'s two rows across blocks. -/
def nullVec13 : Fin (nestedMSP5.tailDim + 1) → ZMod 5 := ![1, 2, 1]

/-- Null-vector refutation showing `nestedMSP5` rejects `{1, 3}`. -/
theorem nestedMSP5_not_accepts_13 : ¬ nestedMSP5.Accepts unauthSet13 := by
  refine nestedMSP5.not_accepts_of_exists_nullVector nullVec13 rfl ?_
  decide

/-- Unauthorized coalition `{0, 2}` (satisfies `2-of-3` gate, fails `OR` gate). -/
def unauthSet02 : Finset (Fin 4) := {0, 2}

/-- Explicit null vector for `{0, 2}`. -/
def nullVec02 : Fin (nestedMSP5.tailDim + 1) → ZMod 5 := ![1, 4, 0]

/-- Null-vector refutation showing `nestedMSP5` rejects `{0, 2}`. -/
theorem nestedMSP5_not_accepts_02 : ¬ nestedMSP5.Accepts unauthSet02 := by
  refine nestedMSP5.not_accepts_of_exists_nullVector nullVec02 rfl ?_
  decide

end NestedZMod5

section Boundaries

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Invalid threshold-`0` formula accepting `∅`. -/
def zeroThreshold : ThresholdFormula (Fin 1) :=
  .threshold 0 [.leaf 0]

/-- Executable check that `zeroThreshold` fails `IsValid`. -/
theorem zeroThreshold_not_valid : ¬ zeroThreshold.IsValid := by
  decide

/-- Executable check that `zeroThreshold` accepts `∅`. -/
theorem zeroThreshold_eval_empty : zeroThreshold.eval ∅ = true := by
  decide

/-- Necessity of `1 ≤ k` in `IsValid`: no `MonotoneSpanProgram` can recognize `zeroThreshold`. -/
theorem no_msp_realizes_zeroThreshold (F : Type*) [Field F] (P : MonotoneSpanProgram F (Fin 1)) :
    P.accessStructure ≠ zeroThreshold.accessStructure := by
  intro h
  have hemp : zeroThreshold.accessStructure.authorized ∅ := zeroThreshold_eval_empty
  rw [← h] at hemp
  exact P.not_accepts_empty hemp

-- Boundary 2: `k > args.length` (`threshold 3` on `2` leaves) exceeds the `leafCount` column
-- bound when compiled directly (`tailDim + 1 = 3 > 2 = leafCount`).
private def overThreshold : ThresholdFormula (Fin 2) :=
  .threshold 3 [.leaf 0, .leaf 1]

example : overThreshold.IsValid = false := by decide
example : overThreshold.leafCount = 2 := rfl
example : (overThreshold.toMonotoneSpanProgram (![1, 2] : Fin 2 → ZMod 5) (by decide)).tailDim + 1 =
    3 :=
  rfl

/-- `2`-of-`2` AND formula demonstrating sharpness of `maxFanin < Fintype.card F`. -/
def andFormula : ThresholdFormula (Fin 2) :=
  .threshold 2 [.leaf 0, .leaf 1]

/-- Over `ZMod 3`, `andFormula` compiles with `![1, 2]` and accepts `{0, 1}`. -/
theorem andFormula_zmod3_accepts_full :
    (andFormula.toMonotoneSpanProgram (![1, 2] : Fin 2 → ZMod 3) (by decide)).Accepts
      {0, 1} := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun _ _ => 2, ?_⟩
  decide

/-- Over `ZMod 3`, `andFormula` rejects `{0}` via explicit null vector `![1, 2]`. -/
theorem andFormula_zmod3_rejects_singleton :
    ¬ (andFormula.toMonotoneSpanProgram (![1, 2] : Fin 2 → ZMod 3) (by decide)).Accepts
      {0} := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector _ ![1, 2] rfl ?_
  decide

end Boundaries

end

end CslibFrontierTests.Crypto.ThresholdFormulaMSP
