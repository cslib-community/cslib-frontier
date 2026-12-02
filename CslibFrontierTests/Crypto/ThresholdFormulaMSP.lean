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
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for Monotone Threshold Formula Span Programs

Executable evaluation checks, concrete Vandermonde row witnesses, coalition null-vector proofs,
LSSS reconstruction/privacy witnesses, and boundary counterexamples for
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

/-- Correctness of `linearUniformAccessScheme` on `nestedMSP5` and coalition `{0, 1}`. -/
theorem nestedMSP5_lsss_correct_01 :
    (linearUniformAccessScheme nestedMSP5).reconstruct authSet01
      (fun p => linearShare nestedMSP5 key5 4 p.val) = 4 := by
  have hauth : (linearUniformAccessScheme nestedMSP5).access.authorized authSet01 := by
    rw [linearUniformAccessScheme_access]
    exact nestedMSP5_accepts_01_witness
  exact (linearUniformAccessScheme nestedMSP5).correct key5 4 authSet01 hauth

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

/-- View indistinguishability on the concrete unauthorized coalition `{1, 3}`. -/
theorem nestedMSP5_lsss_private_13 (secret₀ secret₁ : ZMod 5) :
    AccessStructure.viewDistOf
        (Cslib.Probability.PMF.uniformOfFintype (LinearKey nestedMSP5))
        (linearShare nestedMSP5) unauthSet13 secret₀ =
      AccessStructure.viewDistOf
        (Cslib.Probability.PMF.uniformOfFintype (LinearKey nestedMSP5))
        (linearShare nestedMSP5) unauthSet13 secret₁ := by
  have hmem :
      Cslib.Probability.PMF.uniformOfFintype (LinearKey nestedMSP5) ∈
        (linearUniformAccessScheme nestedMSP5).sources :=
    rfl
  exact (linearUniformAccessScheme nestedMSP5).view_indist _ hmem unauthSet13
    nestedMSP5_not_accepts_13 secret₀ secret₁

end NestedZMod5

section Boundaries

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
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

/-- Field size sharpness: `ZMod 2` lacks `2` distinct nonzero evaluation points. -/
theorem no_two_injective_nonzero_zmod2 :
    ¬ ∃ pts : Fin 2 → ZMod 2, Function.Injective pts ∧ ∀ i, pts i ≠ 0 := by
  rintro ⟨pts, hinj, hnz⟩
  have hval : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact absurd (hinj ((hval (pts 0) (hnz 0)).trans (hval (pts 1) (hnz 1)).symm)) (by decide)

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

section InfiniteRat

/-- Infinite field realization (`ℚ`): compiled MSP for `nestedFormula` over `ℚ`. -/
def ratMSP : MonotoneSpanProgram ℚ (Fin 4) :=
  nestedFormula.toMonotoneSpanProgram ![1, 2, 3] (by decide)

/-- Rational reconstruction row weights witnessing `{0, 1}` acceptance over `ℚ`. -/
def ratWeights01 (p : Fin 4) (r : Fin (ratMSP.rowDim p)) : ℚ :=
  if p = 0 then 4
  else if p = 1 then if r.val = 0 then -2 else -1
  else 0

private theorem ratMSP_row_00 (r : Fin (ratMSP.rowDim 0)) (hr : r.val = 0)
    (c : Fin (ratMSP.tailDim + 1)) :
    ratMSP.matrix 0 r c = (![1, 1, 1] : Fin 3 → ℚ) ⟨c.val, c.isLt⟩ := by
  have hreq : r = ⟨0, by decide⟩ := Fin.ext hr
  subst hreq
  fin_cases c
  · decide
  · change (1 : ℚ) * (1 : ℚ) ^ (0 + 1) = 1; norm_num
  · change (1 : ℚ) * (1 : ℚ) ^ (0 + 1) = 1; norm_num

private theorem ratMSP_row_10 (r : Fin (ratMSP.rowDim 1)) (hr : r.val = 0)
    (c : Fin (ratMSP.tailDim + 1)) :
    ratMSP.matrix 1 r c = (![1, 1, 2] : Fin 3 → ℚ) ⟨c.val, c.isLt⟩ := by
  have hreq : r = ⟨0, by decide⟩ := Fin.ext hr
  subst hreq
  fin_cases c
  · decide
  · change (1 : ℚ) * (1 : ℚ) ^ (0 + 1) = 1; norm_num
  · change (1 : ℚ) * (2 : ℚ) ^ (0 + 1) = 2; norm_num

private theorem ratMSP_row_11 (r : Fin (ratMSP.rowDim 1)) (hr : r.val = 1)
    (c : Fin (ratMSP.tailDim + 1)) :
    ratMSP.matrix 1 r c = (![1, 2, 0] : Fin 3 → ℚ) ⟨c.val, c.isLt⟩ := by
  have hreq : r = ⟨1, by decide⟩ := Fin.ext hr
  subst hreq
  fin_cases c
  · decide
  · change (1 : ℚ) * (2 : ℚ) ^ (0 + 1) = 2; norm_num
  · decide

private theorem ratMSP_row_30 (r : Fin (ratMSP.rowDim 3)) (hr : r.val = 0)
    (c : Fin (ratMSP.tailDim + 1)) :
    ratMSP.matrix 3 r c = (![1, 2, 0] : Fin 3 → ℚ) ⟨c.val, c.isLt⟩ := by
  have hreq : r = ⟨0, by decide⟩ := Fin.ext hr
  subst hreq
  fin_cases c
  · decide
  · change (1 : ℚ) * (2 : ℚ) ^ (0 + 1) = 2; norm_num
  · decide

private theorem ratMSP_target (c : Fin (ratMSP.tailDim + 1)) :
    ratMSP.target c = (![1, 0, 0] : Fin 3 → ℚ) ⟨c.val, c.isLt⟩ := by
  fin_cases c <;> decide

/-- Rational reconstruction witness showing `ratMSP` accepts `{0, 1}`. -/
theorem ratMSP_accepts_01 : ratMSP.Accepts ({0, 1} : Finset (Fin 4)) := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun p => ratWeights01 p.val, ?_⟩
  ext c
  rw [Finset.sum_apply, Finset.sum_coe_sort ({0, 1} : Finset (Fin 4))
    (fun p => (ratWeights01 p ᵥ* ratMSP.matrix p) c), Finset.sum_pair (by decide)]
  simp only [Matrix.vecMul, dotProduct]
  have hsum0 :
      (∑ x : Fin (ratMSP.rowDim 0), ratWeights01 0 x * ratMSP.matrix 0 x c) =
        ratWeights01 0 ⟨0, by decide⟩ * ratMSP.matrix 0 ⟨0, by decide⟩ c :=
    (Fin.sum_univ_one fun x : Fin 1 =>
      ratWeights01 0 x * ratMSP.matrix 0 x c).trans rfl
  have hsum1 :
      (∑ x : Fin (ratMSP.rowDim 1), ratWeights01 1 x * ratMSP.matrix 1 x c) =
        ratWeights01 1 ⟨0, by decide⟩ * ratMSP.matrix 1 ⟨0, by decide⟩ c +
          ratWeights01 1 ⟨1, by decide⟩ * ratMSP.matrix 1 ⟨1, by decide⟩ c :=
    (Fin.sum_univ_two fun x : Fin 2 =>
      ratWeights01 1 x * ratMSP.matrix 1 x c).trans rfl
  rw [hsum0, hsum1, ratMSP_row_00 _ rfl c, ratMSP_row_10 _ rfl c, ratMSP_row_11 _ rfl c,
    ratMSP_target c]
  fin_cases c <;> norm_num [ratWeights01]

/-- Rational null-vector refutation showing `ratMSP` rejects `{1, 3}`. -/
theorem ratMSP_rejects_13 : ¬ ratMSP.Accepts ({1, 3} : Finset (Fin 4)) := by
  refine ratMSP.not_accepts_of_exists_nullVector ![1, -(1 / 2 : ℚ), -(1 / 4 : ℚ)] rfl ?_
  intro p hp
  ext row
  have hp' : p = 1 ∨ p = 3 := by simpa using hp
  rcases hp' with rfl | rfl
  · fin_cases row
    · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      trans ∑ x : Fin (ratMSP.tailDim + 1),
          (![1, 1, 2] : Fin 3 → ℚ) ⟨x.val, x.isLt⟩ * ![1, -(1 / 2 : ℚ), -(1 / 4 : ℚ)] x
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [ratMSP_row_10 _ rfl x]
        rfl
      · exact (Fin.sum_univ_three fun x : Fin 3 =>
          (![1, 1, 2] : Fin 3 → ℚ) x * ![1, -(1 / 2 : ℚ), -(1 / 4 : ℚ)] x).trans (by norm_num)
    · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      trans ∑ x : Fin (ratMSP.tailDim + 1),
          (![1, 2, 0] : Fin 3 → ℚ) ⟨x.val, x.isLt⟩ * ![1, -(1 / 2 : ℚ), -(1 / 4 : ℚ)] x
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [ratMSP_row_11 _ rfl x]
        rfl
      · exact (Fin.sum_univ_three fun x : Fin 3 =>
          (![1, 2, 0] : Fin 3 → ℚ) x * ![1, -(1 / 2 : ℚ), -(1 / 4 : ℚ)] x).trans (by norm_num)
  · fin_cases row
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    trans ∑ x : Fin (ratMSP.tailDim + 1),
        (![1, 2, 0] : Fin 3 → ℚ) ⟨x.val, x.isLt⟩ * ![1, -(1 / 2 : ℚ), -(1 / 4 : ℚ)] x
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [ratMSP_row_30 _ rfl x]
      rfl
    · exact (Fin.sum_univ_three fun x : Fin 3 =>
        (![1, 2, 0] : Fin 3 → ℚ) x * ![1, -(1 / 2 : ℚ), -(1 / 4 : ℚ)] x).trans (by norm_num)

end InfiniteRat

end

end CslibFrontierTests.Crypto.ThresholdFormulaMSP
