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
public import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import Mathlib.Data.Finset.Sort

/-!
# Encoded additive Reed–Solomon path transition

Given a branch bit and coefficient mask, the transition computes the selected
label, records the parent frame for later query routing, and returns the ordered
basis of the child. The row coefficients range over the parent suffix, and the
column coefficients range over the prefix ending just before the fallback vector.
The sampled transition draws the branch bit and then exactly one bit per label
coordinate.
-/

public section

namespace Cslib.PCP

open Module Probability Turing.MultiTapeTM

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

/-- The child count depends only on the parent count and the branch. -/
theorem length_reedSolomonPathStep_child (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (row : Bool) (mask : List Bool) :
    (reedSolomonPathStep width table parent row mask).child.length =
      if row then min (parent.length / 2 + 2) parent.length + 1
      else parent.length - parent.length / 2 := by
  cases row <;> simp [reedSolomonPathStep, length_reedSolomonRowBasisWords,
    length_reedSolomonColumnBasisWords]

/-- The raw transition records its parent, bounds the choice word by the requested width,
and shrinks a nonterminal basis. Every child word fits within a shared bound on the inputs.
These bounds require neither an independent basis nor a valid field table. -/
theorem reedSolomonPathStep_bounds (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (row : Bool) (mask : List Bool) {wordBound : ℕ}
    (hparent : ∀ word ∈ parent, word.length ≤ wordBound)
    (hwidth : width ≤ wordBound) (htable : table.length ≤ wordBound) :
    let step := reedSolomonPathStep width table parent row mask
    step.frame.parent = parent ∧ step.frame.choice.length ≤ width ∧
      step.child.length ≤ parent.length / 2 + 3 ∧
      ∀ word ∈ step.child, word.length ≤ wordBound := by
  refine ⟨rfl, BitString.length_listXorSelected_le _ _ _, ?_, ?_⟩
  · rw [length_reedSolomonPathStep_child]
    split
    · exact Nat.add_le_add_right (Nat.min_le_left _ _) 1
    · omega
  dsimp only [reedSolomonPathStep]
  split
  · intro _ hword
    exact length_le_of_mem_reedSolomonRowBasisWords parent _ hparent
      ((BitString.length_listXorSelected_le _ _ _).trans hwidth) hword
  · intro _ hword
    exact (length_le_of_mem_reedSolomonColumnBasisWords table parent hparent hword).trans
      (max_le htable le_rfl)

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

/-- Number of label bits drawn from the available suffix (row) or prefix (column). -/
@[expose] def reedSolomonMaskLength (parentSize : ℕ) (row : Bool) : ℕ :=
  if row then parentSize - parentSize / 2 else min (parentSize / 2 + 2) parentSize

open ComputableInPolyTime in
/-- Compute the number of mask bits from the unary basis size and branch bit. -/
theorem computableInPolyTime_reedSolomonMaskLength {γ : Type} {input : γ ↪ List Bool}
    {size : γ → ℕ} {row : γ → Bool}
    (hsize : ComputableInPolyTime size input encUnary)
    (hrow : ComputableInPolyTime row input encBool) :
    ComputableInPolyTime (fun x => reedSolomonMaskLength (size x) (row x)) input encUnary := by
  have hhalf := (unary_div_const 2).comp hsize
  exact ite hrow (unary_sub' hsize hhalf)
    (unary_min.comp ((unary_add.comp (hhalf.prod (const 2))).prod hsize))

/-- Draw the branch and all its label coefficients using fair bits, then run one encoded
descent step. The caller decides whether the current basis is already terminal. -/
noncomputable def sampleReedSolomonPathStep (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) : ProbComp ReedSolomonPathStep := do
  let row ← ProbComp.uniform Bool
  (reedSolomonPathStep width table parent row) <$>
    BitString.sampleList (reedSolomonMaskLength parent.length row)

/-- The sampled transition has the law of a fair branch followed by a uniform mask of
that branch's width, including on arbitrary encoded inputs. -/
theorem eval_sampleReedSolomonPathStep (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) :
    ProbComp.eval (sampleReedSolomonPathStep width table parent) =
      (Probability.PMF.uniformOfFintype Bool).bind fun row =>
        (BitString.uniformList (reedSolomonMaskLength parent.length row)).map
          (reedSolomonPathStep width table parent row) := by
  simp only [sampleReedSolomonPathStep, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_uniform, BitString.eval_sampleList]

/-- Every supported sample is a deterministic transition for some branch and mask. -/
theorem mem_support_sampleReedSolomonPathStep {width : ℕ} {table : List (List (List Bool))}
    {parent : List (List Bool)} {step : ReedSolomonPathStep}
    (h : step ∈ (ProbComp.eval (sampleReedSolomonPathStep width table parent)).support) :
    ∃ (row : Bool) (mask : List Bool), step = reedSolomonPathStep width table parent row mask := by
  simp only [eval_sampleReedSolomonPathStep, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at h
  obtain ⟨row, _, mask, _, hstep⟩ := h
  exact ⟨row, mask, hstep.symm⟩

open ComputableInPolyTime in
/-- Sampling a transition is strict PPT in the supplied unary width, multiplication table
and framed parent basis. -/
theorem isPPTOn_sampleReedSolomonPathStep {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits)) :
    IsPPTOn input ReedSolomonPathStep.enc
      (fun x => sampleReedSolomonPathStep (width x) (table x) (parent x)) := by
  unfold sampleReedSolomonPathStep
  apply (isPPTOn_uniform_bool input).bind_with
  let encBranch := encProd input encBool
  have hsize := ((length_list encBits).comp hparent).comp (fst input encBool)
  have hcount := computableInPolyTime_reedSolomonMaskLength hsize (snd input encBool)
  have hargs := fst encBranch encBits
  have hroot := (fst input encBool).comp hargs
  exact IsPPTOn.of_seeded hcount
    (computableInPolyTime_reedSolomonPathStep (hwidth.comp hroot) (htable.comp hroot)
      (hparent.comp hroot) ((snd input encBool).comp hargs) (snd encBranch encBits))

/-- Charge each branch its own mask length and continuation budget, plus one branch bit.
Both branches must fit in the budget left after drawing the branch bit. -/
theorem isCostBounded_bind_sampleReedSolomonPathStep {α : Type} (cost : ℕ → ℕ)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool))
    {next : ReedSolomonPathStep → ProbComp α} {budget : ℕ} {tailCost : Bool → ℕ}
    (hbudget : ∀ row, reedSolomonMaskLength parent.length row * cost 1 + tailCost row ≤ budget)
    (hnext : ∀ row mask,
      OracleComp.IsCostBounded cost (next (reedSolomonPathStep width table parent row mask))
        (tailCost row)) :
    OracleComp.IsCostBounded cost (sampleReedSolomonPathStep width table parent >>= next)
      (cost 1 + budget) := by
  have hcoin : OracleComp.IsCostBounded cost (ProbComp.uniform Bool) (cost 1) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query 1)
  unfold sampleReedSolomonPathStep
  simp only [bind_assoc, bind_map_left]
  exact hcoin.bind fun row =>
    ((BitString.isCostBounded_sampleList cost _).bind (hnext row)).mono (hbudget row)

/-- The transition uses one branch bit and at most the column mask length. Each draw is
charged at the cost of a binary request. -/
theorem isCostBounded_sampleReedSolomonPathStep (cost : ℕ → ℕ) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) :
    OracleComp.IsCostBounded cost (sampleReedSolomonPathStep width table parent)
      ((1 + min (parent.length / 2 + 2) parent.length) * cost 1) := by
  rw [Nat.add_mul, Nat.one_mul]
  have h := isCostBounded_bind_sampleReedSolomonPathStep cost width table parent
    (next := pure) (tailCost := fun _ => 0)
    (budget := min (parent.length / 2 + 2) parent.length * cost 1)
    (fun row => by
      rw [Nat.add_zero]
      apply Nat.mul_le_mul_right
      cases row
      · exact le_rfl
      · exact le_min (by simp only [reedSolomonMaskLength, ite_true]; omega)
          (Nat.sub_le _ _))
    (fun _ _ => .pure _ _)
  simpa only [bind_pure] using h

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
    let labels := AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Ici (⟨k / 2, by omega⟩ : Fin k))
    let label := (BinaryField.basisEquivBits labels).symm mask
    let encode := fun x : F => List.ofFn (BinaryField.basisEquivBits B x)
    let step := reedSolomonPathStep n table (List.ofFn (encode ∘ v)) true (List.ofFn mask)
    step.frame.choice = encode label.val ∧
      step.child = List.ofFn fun i => encode (reedSolomonRowBasis v hv hk label.val i).val := by
  dsimp only
  simp only [reedSolomonPathStep, ite_true, List.length_ofFn]
  rw [← ofFn_orderEmbOfFin_Ici (⟨k / 2, by omega⟩ : Fin k)]
  simp only [Function.comp_def, ← AdditiveReedSolomonPath.coe_basisSpanIndices_apply hv]
  rw [BinaryField.listXorSelected_basisEquivBits]
  exact ⟨rfl, reedSolomonRowBasisWords_of_basis B v hv hk _⟩

/-- The column transition records the label obtained by decoding the mask in the typed
prefix basis and returns the ordered basis words for that column. -/
theorem reedSolomonPathStep_column_of_basis
    (B : Basis (Fin n) (ZMod 2) F) {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable B table) (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v)
    (hk : 5 ≤ k) (mask : BitString (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k)).card) :
    let labels := AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k))
    let label := (BinaryField.basisEquivBits labels).symm mask
    let encode := fun x : F => List.ofFn (BinaryField.basisEquivBits B x)
    let step := reedSolomonPathStep n table (List.ofFn (encode ∘ v)) false (List.ofFn mask)
    step.frame.choice = encode label.val ∧
      step.child = List.ofFn fun i => encode (reedSolomonColumnBasis v hv hk i).val := by
  dsimp only
  simp only [reedSolomonPathStep, Bool.false_eq_true, ite_false, List.length_ofFn]
  rw [← ofFn_orderEmbOfFin_Iio (⟨k / 2 + 2, by omega⟩ : Fin k)]
  simp only [Function.comp_def, ← AdditiveReedSolomonPath.coe_basisSpanIndices_apply hv]
  rw [BinaryField.listXorSelected_basisEquivBits]
  exact ⟨rfl, reedSolomonColumnBasisWords_of_basis B htable v hv hk⟩

/-- One encoded descent has the law of drawing the branch and its typed label, then
recording that label and computing the corresponding ordered child basis words. -/
theorem eval_sampleReedSolomonPathStep_of_basis
    (B : Basis (Fin n) (ZMod 2) F) {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable B table) (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v)
    (hk : 7 ≤ k) :
    let encode := fun x : F => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ v)
    let rowBasis := AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Ici (⟨k / 2, by omega⟩ : Fin k))
    let columnBasis := AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k))
    ProbComp.eval (sampleReedSolomonPathStep n table parent) =
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun row =>
        if row then (ProbComp.eval (AdditiveReedSolomonPath.uniformBasisBits rowBasis)).map
          (fun label => ⟨⟨parent, true, encode label.val⟩,
            reedSolomonRowBasisWords parent (encode label.val)⟩)
        else (ProbComp.eval (AdditiveReedSolomonPath.uniformBasisBits columnBasis)).map
          (fun label => ⟨⟨parent, false, encode label.val⟩,
            reedSolomonColumnBasisWords table parent⟩) := by
  let encode := fun x : F => List.ofFn (BinaryField.basisEquivBits B x)
  let parent := List.ofFn (encode ∘ v)
  have branch {d : ℕ} {S : Submodule (ZMod 2) F} (basis : Basis (Fin d) (ZMod 2) S)
      (row : Bool) (hcount : reedSolomonMaskLength parent.length row = d)
      (next : S → ReedSolomonPathStep) (hstep : ∀ mask : BitString d,
        reedSolomonPathStep n table parent row (List.ofFn mask) =
          next ((BinaryField.basisEquivBits basis).symm mask)) :
      (BitString.uniformList (reedSolomonMaskLength parent.length row)).map
          (reedSolomonPathStep n table parent row) =
        (ProbComp.eval (AdditiveReedSolomonPath.uniformBasisBits basis)).map next := by
    rw [hcount]
    simp only [AdditiveReedSolomonPath.uniformBasisBits, ProbComp.eval_freeMMap,
      BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
    congr 1
    funext mask
    simp only [Function.comp_apply, BinaryField.fieldOfBits_ofFn_eq_basisEquivBits_symm]
    exact hstep mask
  dsimp only
  simp only [eval_sampleReedSolomonPathStep, ProbComp.eval_uniform]
  congr 1
  funext row
  cases row
  · have hcount : reedSolomonMaskLength parent.length false =
        (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k)).card := by
      simp [parent, reedSolomonMaskLength, Fin.card_Iio, min_eq_left (by omega : k / 2 + 2 ≤ k)]
    refine branch _ false hcount _ fun mask => ?_
    have hlabel := (reedSolomonPathStep_column_of_basis B htable v hv (by omega) mask).1
    exact congrArg (fun choice => (⟨⟨parent, false, choice⟩,
      reedSolomonColumnBasisWords table parent⟩ : ReedSolomonPathStep)) hlabel
  · have hcount : reedSolomonMaskLength parent.length true =
        (Finset.Ici (⟨k / 2, by omega⟩ : Fin k)).card := by
      simp [parent, reedSolomonMaskLength, Fin.card_Ici]
    refine branch _ true hcount _ fun mask => ?_
    have hlabel := (reedSolomonPathStep_row_of_basis B table v hv (by omega) mask).1
    exact congrArg (fun choice => (⟨⟨parent, true, choice⟩,
      reedSolomonRowBasisWords parent choice⟩ : ReedSolomonPathStep)) hlabel

/-- The encoded sampler has the same joint law of branch and label as the typed sampler
at an internal node. The label is represented in the ambient bit basis. -/
theorem eval_sampleReedSolomonPathStep_choice
    (B : Basis (Fin n) (ZMod 2) F) {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable B table) (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v)
    (hk : 7 ≤ k) :
    let encode := fun x : F => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ v)
    let rowBasis := AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Ici (⟨k / 2, by omega⟩ : Fin k))
    let columnBasis := AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k))
    (ProbComp.eval (sampleReedSolomonPathStep n table parent)).map
        (fun step => (step.frame.row, step.frame.choice)) =
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun row =>
        if row then (ProbComp.eval (AdditiveReedSolomonPath.uniformBasisBits rowBasis)).map
          (fun label => (true, encode label.val))
        else (ProbComp.eval (AdditiveReedSolomonPath.uniformBasisBits columnBasis)).map
          (fun label => (false, encode label.val)) := by
  dsimp only
  rw [eval_sampleReedSolomonPathStep_of_basis B htable v hv hk, PMF.map_bind]
  congr 1
  funext row
  cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true, PMF.map_comp, Function.comp_def]

end Typed

end Cslib.PCP
