/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonEncodedBasis
public import CslibFrontier.Computability.PCP.ReedSolomonWordOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Data.Finset.Sort

/-!
# Encoded additive Reed–Solomon path transition

Given a branch bit and coefficient mask, the transition computes the selected
label, records the parent frame for later query routing, and returns the ordered
basis of the child. The row coefficients range over the parent suffix, and the
column coefficients range over the prefix ending just before the fallback vector.
-/

public section

namespace Cslib.PCP

open Module Turing.MultiTapeTM

/-- The frame for routing back to the parent and the basis for proceeding to the child. -/
structure ReedSolomonPathStep where
  /-- The parent and selected branch, in the word representation. -/
  frame : ReedSolomonPathFrame
  /-- The ordered ambient coordinate words of the child basis. -/
  child : List (List Bool)

namespace ReedSolomonPathStep

/-- The framed path frame followed by the framed child-basis list. -/
enc_structure enc : ReedSolomonPathStep where
  frame : ReedSolomonPathFrame.enc, child : (encList encBits)

end ReedSolomonPathStep

/-- Compute one descent given the ambient width, multiplication table, parent basis, and
branch bit and mask. True selects a row, and false selects a column. -/
def reedSolomonPathStep (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (row : Bool) (mask : List Bool) : ReedSolomonPathStep :=
  let half := parent.length / 2
  let vectors := if row then parent.drop half else parent.take (half + 2)
  let label := BitString.listXorSelected width mask vectors
  ⟨⟨parent, row, label⟩,
    if row then reedSolomonRowBasisWords parent label else reedSolomonColumnBasisWords table parent⟩

open ComputableInPolyTime in
/-- The encoded transition is polynomial time in the supplied unary width, multiplication
table, framed parent basis, branch bit and mask. -/
theorem computableInPolyTime_reedSolomonPathStep {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {row : γ → Bool} {mask : γ → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (hrow : ComputableInPolyTime row input encBool)
    (hmask : ComputableInPolyTime mask input encBits) :
    ComputableInPolyTime
      (fun x => reedSolomonPathStep (width x) (table x) (parent x) (row x) (mask x))
      input ReedSolomonPathStep.enc := by
  have hhalf := unary_div' ((length_list encBits).comp hparent) (const 2)
  have hcount := unary_add.comp (hhalf.prod (const 2))
  have hvectors := ite hrow (listDropWithInput hparent hhalf) (listTakeWithInput hparent hcount)
  have hlabel := bitsXorSelected.comp (hwidth.prod (hmask.prod hvectors))
  exact ReedSolomonPathStep.enc_mk_polyTime
    (ReedSolomonPathFrame.enc_mk_polyTime hparent hrow hlabel)
    (ite hrow (computableInPolyTime_reedSolomonRowBasisWords hparent hlabel)
      (computableInPolyTime_reedSolomonColumnBasisWords htable hparent))

private theorem ofFn_orderEmbOfFin_Ici {α : Type*} {k : ℕ} (cut : Fin k) (values : Fin k → α) :
    List.ofFn (values ∘ (Finset.Ici cut).orderEmbOfFin rfl) = (List.ofFn values).drop cut := by
  let index (i : Fin (Finset.Ici cut).card) : Fin k :=
    ⟨cut + (i : ℕ), by
      have hi := i.isLt.trans_le (Fin.card_Ici cut).le
      omega⟩
  have horder : index = (Finset.Ici cut).orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl
      (fun i => Finset.mem_Ici.mpr (show (cut : ℕ) ≤ (cut : ℕ) + i by omega))
      (fun i j h => Nat.add_lt_add_left h _)
  apply List.ext_getElem (by simp [Fin.card_Ici])
  intro i hi hj
  simp only [List.getElem_ofFn, List.getElem_drop, Function.comp_apply, ← horder, index]

private theorem ofFn_orderEmbOfFin_Iio {α : Type*} {k : ℕ} (cut : Fin k) (values : Fin k → α) :
    List.ofFn (values ∘ (Finset.Iio cut).orderEmbOfFin rfl) = (List.ofFn values).take cut := by
  have hcard : (Finset.Iio cut).card = (cut : ℕ) := Fin.card_Iio cut
  let index := Fin.castLE (hcard.le.trans cut.isLt.le)
  have horder : index = (Finset.Iio cut).orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl
      (fun i => Finset.mem_Iio.mpr (show (i : ℕ) < (cut : ℕ) from i.isLt.trans_le hcard.le))
      (fun _ _ h => h)
  apply List.ext_getElem (by simp [Fin.card_Iio])
  intro i hi hj
  simp only [List.getElem_ofFn, List.getElem_take, Function.comp_apply, ← horder, index]
  rfl

section Typed

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {n k : ℕ}

/-- The row transition records the label obtained by decoding the mask in the typed suffix
basis and returns the ordered basis words for that row. -/
theorem reedSolomonPathStep_row_of_basis (B : Basis (Fin n) (ZMod 2) F)
    (table : List (List (List Bool))) (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v)
    (hk : 5 ≤ k) (mask : BitString (Finset.Ici (⟨k / 2, by omega⟩ : Fin k)).card) :
    let split := reedSolomonSplitOfBasis v hk
    let labels := AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Ici (⟨k / 2, by omega⟩ : Fin k))
    let label := (BinaryField.basisEquivBits labels).symm mask
    let encode := fun x : F => List.ofFn (BinaryField.basisEquivBits B x)
    let step := reedSolomonPathStep n table (List.ofFn (encode ∘ v)) true (List.ofFn mask)
    step.frame.choice = encode label.val ∧
      ∃ b : Basis (Fin (k / 2 + 3)) (ZMod 2) (split.rowSpace label.val),
        step.child = List.ofFn fun i => encode (b i).val := by
  dsimp only
  simp only [reedSolomonPathStep, ite_true, List.length_ofFn]
  rw [← ofFn_orderEmbOfFin_Ici (⟨k / 2, by omega⟩ : Fin k)]
  simp only [Function.comp_def, ← AdditiveReedSolomonPath.coe_basisSpanIndices_apply hv]
  rw [BinaryField.listXorSelected_basisEquivBits]
  exact ⟨rfl, reedSolomonRowBasisWords_of_basis B v hv hk _⟩

/-- The column transition records the label obtained by decoding the mask in the typed
prefix basis and returns the ordered basis words for that column. -/
theorem reedSolomonPathStep_column_of_basis [FiniteDimensional (ZMod 2) F]
    (B : Basis (Fin n) (ZMod 2) F) {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable B table) (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v)
    (hk : 5 ≤ k) (mask : BitString (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k)).card) :
    let split := reedSolomonSplitOfBasis v hk
    let labels := AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k))
    let label := (BinaryField.basisEquivBits labels).symm mask
    let encode := fun x : F => List.ofFn (BinaryField.basisEquivBits B x)
    let step := reedSolomonPathStep n table (List.ofFn (encode ∘ v)) false (List.ofFn mask)
    step.frame.choice = encode label.val ∧
      ∃ b : Basis (Fin (k - k / 2)) (ZMod 2) split.columnSpace,
        step.child = List.ofFn fun i => encode (b i).val := by
  dsimp only
  simp only [reedSolomonPathStep, Bool.false_eq_true, ite_false, List.length_ofFn]
  rw [← ofFn_orderEmbOfFin_Iio (⟨k / 2 + 2, by omega⟩ : Fin k)]
  simp only [Function.comp_def, ← AdditiveReedSolomonPath.coe_basisSpanIndices_apply hv]
  rw [BinaryField.listXorSelected_basisEquivBits]
  exact ⟨rfl, reedSolomonColumnBasisWords_of_basis B htable v hv hk⟩

end Typed

end Cslib.PCP
