/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandProgram
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.SplitDigits
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BandBounds
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.StrideOmega

/-!
# Digit semantics, memory framing, snapshot copies and guarded matrix reads

This module bridges the flat base-seven native band indices to the mathematical `bandArrayL/R`
definitions, proves the charged base-seven digit-splitting loop, establishes disjointness and fit
bounds for the concrete memory layout, proves snapshot save/restore copies, and verifies the
guarded native row-major matrix read used to populate each band array.

## Main definitions

* `BandPreparation.bandValue`: numeric specification of one guarded band-array read.
* `BandPreparation.matrixAddress`: real row-major matrix addresses in the protected input.

## Main results

* `BandPreparation.bandValue_left`, `BandPreparation.bandValue_right`: numeric band reads match
  the mathematical `bandArrayL/R` arrays for the deterministic layout.
* `BandPreparation.exec_split`: charged base-seven digit-splitting loop.
* `BandPreparation.memory_fits`, `BandPreparation.tables_fit`, `BandPreparation.split_fits`,
  `BandPreparation.encoder_fits`: concrete layout fits derived from `wordBudget`.
* `BandPreparation.exec_copyKernel`, `BandPreparation.exec_saveInput`,
  `BandPreparation.exec_restoreInput`: native array copies for snapshot save and restore.
* `BandPreparation.exec_readCell`: guarded native matrix read returning one encoded band value.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Meaning of the native band indices -/

section
open Encoding BandDigits

/-- Digits three through six are exactly the inner left variables. -/
theorem leftAt_isInner (d : Fin 7) : (leftAt d).IsInner ↔ ¬d.val < 3 := by decide +revert

/-- The same four digits classify the inner right variables. -/
theorem rightAt_isInner (d : Fin 7) : (rightAt d).IsInner ↔ ¬d.val < 3 := by decide +revert

/-- An outer left digit is its ordinary base-three value. -/
theorem leftAt_outer (d : Fin 7) (h : d.val < 3) :
    (leftAt d).outerIndex.val = d.val := by decide +revert

/-- An outer right digit is its ordinary base-three value. -/
theorem rightAt_outer (d : Fin 7) (h : d.val < 3) :
    (rightAt d).outerIndex.val = d.val := by decide +revert

/-- The four inner left digits use the existing row-major pair numbering. -/
theorem leftAt_inner (d : Fin 7) (h : ¬d.val < 3) :
    (finProdFinEquiv (leftAt d).innerIndex).val = d.val - 3 := by decide +revert

/-- The four inner right digits use the same pair numbering. -/
theorem rightAt_inner (d : Fin 7) (h : ¬d.val < 3) :
    (finProdFinEquiv (rightAt d).innerIndex).val = d.val - 3 := by decide +revert

private theorem filter_outer {L : ℕ} (u : Fin L → Fin 7)
    (Q : Finset (Fin L)) (hQ : ∀ ℓ, ℓ ∈ Q ↔ (u ℓ).val < 3)
    (n : ℕ) (hn : Q.card = n) (f : Fin L → ℕ)
    (hf : ∀ ℓ ∈ Q, f ℓ = (u ℓ).val) :
    (List.ofFn fun ℓ => (u ℓ).val).filter (fun d => d < 3) =
      List.ofFn (fun k => f (Q.orderEmbOfFin hn k)) := by
  rw [Finset.ofFn_orderEmbOfFin, Finset.sort_eq_filter_finRange,
    List.ofFn_eq_map, List.filter_map]
  have hp : (fun ℓ : Fin L => decide ((u ℓ).val < 3)) = (fun ℓ => decide (ℓ ∈ Q)) :=
    funext fun ℓ => by simp only [hQ]
  simp only [Function.comp_def, hp]
  exact List.map_congr_left fun ℓ hℓ => (hf ℓ (by simpa using hℓ)).symm

/-- Base-three compression follows the increasing outer positions used by `outerPartL`. -/
theorem outer_digits_left {L m : ℕ} (u : Fin L → Fin 7)
    (h : (innerSetL (fun ℓ => leftAt (u ℓ))).card = m) :
    (List.ofFn fun ℓ => (u ℓ).val).filter (fun d => d < 3) =
      List.ofFn (fun k => (outerPartL (fun ℓ => leftAt (u ℓ)) h k).val) := by
  have hQ (ℓ : Fin L) : ℓ ∈ (innerSetL (fun ℓ => leftAt (u ℓ)))ᶜ ↔ (u ℓ).val < 3 := by
    simp [innerSetL, leftAt_isInner]
  exact filter_outer u _ hQ (L - m) (Finset.card_compl_of_card_eq _ h)
    (fun ℓ => (leftAt (u ℓ)).outerIndex.val) fun ℓ hℓ => leftAt_outer _ ((hQ ℓ).mp hℓ)

/-- Base-three compression follows the increasing outer positions used by `outerPartR`. -/
theorem outer_digits_right {L m : ℕ} (u : Fin L → Fin 7)
    (h : (innerSetR (fun ℓ => rightAt (u ℓ))).card = m) :
    (List.ofFn fun ℓ => (u ℓ).val).filter (fun d => d < 3) =
      List.ofFn (fun k => (outerPartR (fun ℓ => rightAt (u ℓ)) h k).val) := by
  have hQ (ℓ : Fin L) : ℓ ∈ (innerSetR (fun ℓ => rightAt (u ℓ)))ᶜ ↔ (u ℓ).val < 3 := by
    simp [innerSetR, rightAt_isInner]
  exact filter_outer u _ hQ (L - m) (Finset.card_compl_of_card_eq _ h)
    (fun ℓ => (rightAt (u ℓ)).outerIndex.val) fun ℓ hℓ => rightAt_outer _ ((hQ ℓ).mp hℓ)

private theorem filter_inner {L : ℕ} (u : Fin L → Fin 7)
    (Q : Finset (Fin L)) (hQ : ∀ ℓ, ℓ ∈ Q ↔ ¬(u ℓ).val < 3)
    (n : ℕ) (hn : Q.card = n) (f : Fin L → ℕ)
    (hf : ∀ ℓ ∈ Q, f ℓ = (u ℓ).val - 3) :
    (((List.ofFn fun ℓ => (u ℓ).val).filter (fun d => ¬d < 3)).map fun d => d - 3) =
      List.ofFn (fun k => f (Q.orderEmbOfFin hn k)) := by
  rw [Finset.ofFn_orderEmbOfFin, Finset.sort_eq_filter_finRange,
    List.ofFn_eq_map, List.filter_map, List.map_map]
  have hp : (fun ℓ : Fin L => decide (¬(u ℓ).val < 3)) = (fun ℓ => decide (ℓ ∈ Q)) :=
    funext fun ℓ => by simp only [hQ]
  simp only [Function.comp_def, hp]
  exact List.map_congr_left fun ℓ hℓ => (hf ℓ (by simpa using hℓ)).symm

/-- Base-four compression follows the increasing inner positions used by `innerPartL`. -/
theorem inner_digits_left {L m : ℕ} (u : Fin L → Fin 7)
    (h : (innerSetL (fun ℓ => leftAt (u ℓ))).card = m) :
    (((List.ofFn fun ℓ => (u ℓ).val).filter (fun d => ¬d < 3)).map fun d => d - 3) =
      List.ofFn (fun k => (finProdFinEquiv (innerPartL (fun ℓ => leftAt (u ℓ)) h k)).val) := by
  have hQ (ℓ : Fin L) : ℓ ∈ innerSetL (fun ℓ => leftAt (u ℓ)) ↔ ¬(u ℓ).val < 3 := by
    simp [innerSetL, leftAt_isInner]
  exact filter_inner u _ hQ m h (fun ℓ => (finProdFinEquiv (leftAt (u ℓ)).innerIndex).val)
    fun ℓ hℓ => leftAt_inner _ ((hQ ℓ).mp hℓ)

/-- The right inner index uses the identical four pair digits. -/
theorem inner_digits_right {L m : ℕ} (u : Fin L → Fin 7)
    (h : (innerSetR (fun ℓ => rightAt (u ℓ))).card = m) :
    (((List.ofFn fun ℓ => (u ℓ).val).filter (fun d => ¬d < 3)).map fun d => d - 3) =
      List.ofFn (fun k => (finProdFinEquiv (innerPartR (fun ℓ => rightAt (u ℓ)) h k)).val) := by
  have hQ (ℓ : Fin L) : ℓ ∈ innerSetR (fun ℓ => rightAt (u ℓ)) ↔ ¬(u ℓ).val < 3 := by
    simp [innerSetR, rightAt_isInner]
  exact filter_inner u _ hQ m h (fun ℓ => (finProdFinEquiv (rightAt (u ℓ)).innerIndex).val)
    fun ℓ hℓ => rightAt_inner _ ((hQ ℓ).mp hℓ)

/-- Native mask compression agrees with the exact inner level set of the original array. -/
theorem parts_mask_left {L : ℕ} (a : Fin (7 ^ L)) :
    (parts L a.val).mask =
      (MaskTable.maskCode (innerSetL (fun ℓ => leftAt (finFunctionFinEquiv.symm a ℓ)))).val := by
  rw [(parts_lists L a.val).1, sevenDigits_eq_ofFn]
  change _ = (finFunctionFinEquiv (fun ℓ =>
    if ℓ ∈ innerSetL (fun ℓ => leftAt (finFunctionFinEquiv.symm a ℓ))
      then (1 : Fin 2) else 0)).val
  rw [← Nat.ofDigits_finFunctionFinEquiv, List.map_ofFn]
  refine congrArg _ (congrArg List.ofFn (funext fun ℓ => ?_))
  change (if (finFunctionFinEquiv.symm a ℓ).val < 3 then 0 else 1) = _
  by_cases h : (finFunctionFinEquiv.symm a ℓ).val < 3 <;>
    simp only [innerSetL, Finset.mem_filter, Finset.mem_univ, true_and,
      leftAt_isInner, h, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      Fin.val_zero, Fin.val_one]

/-- The right mask is classified identically, without changing the encoder numbering. -/
theorem parts_mask_right {L : ℕ} (a : Fin (7 ^ L)) :
    (parts L a.val).mask =
      (MaskTable.maskCode (innerSetR (fun ℓ => rightAt (finFunctionFinEquiv.symm a ℓ)))).val := by
  rw [(parts_lists L a.val).1, sevenDigits_eq_ofFn]
  change _ = (finFunctionFinEquiv (fun ℓ =>
    if ℓ ∈ innerSetR (fun ℓ => rightAt (finFunctionFinEquiv.symm a ℓ))
      then (1 : Fin 2) else 0)).val
  rw [← Nat.ofDigits_finFunctionFinEquiv, List.map_ofFn]
  refine congrArg _ (congrArg List.ofFn (funext fun ℓ => ?_))
  change (if (finFunctionFinEquiv.symm a ℓ).val < 3 then 0 else 1) = _
  by_cases h : (finFunctionFinEquiv.symm a ℓ).val < 3 <;>
    simp only [innerSetR, Finset.mem_filter, Finset.mem_univ, true_and,
      rightAt_isInner, h, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      Fin.val_zero, Fin.val_one]

private theorem parts_outer_eq_ofDigits {L : ℕ} (a : Fin (7 ^ L)) :
    (parts L a.val).outer = Nat.ofDigits 3
      ((List.ofFn fun ℓ => (finFunctionFinEquiv.symm a ℓ).val).filter (fun d => d < 3)) := by
  rw [(parts_lists L a.val).2.1, sevenDigits_eq_ofFn]
  rfl

private theorem parts_inner_eq_ofDigits {L : ℕ} (a : Fin (7 ^ L)) :
    (parts L a.val).inner = Nat.ofDigits 4
      (((List.ofFn fun ℓ => (finFunctionFinEquiv.symm a ℓ).val).filter
        (fun d => ¬d < 3)).map fun d => d - 3) := by
  rw [(parts_lists L a.val).2.2, sevenDigits_eq_ofFn]
  rfl

/-- Native left outer offset, with the exact public mathematical string interface. -/
theorem parts_outer_left {L m : ℕ} (a : Fin (7 ^ L))
    (h : (innerSetL (fun ℓ => leftAt (finFunctionFinEquiv.symm a ℓ))).card = m) :
    (parts L a.val).outer =
      (finFunctionFinEquiv
        (outerPartL (fun ℓ => leftAt (finFunctionFinEquiv.symm a ℓ)) h)).val := by
  rw [parts_outer_eq_ofDigits, outer_digits_left _ h, Nat.ofDigits_finFunctionFinEquiv]

/-- Native right outer offset in the same least-significant-first convention. -/
theorem parts_outer_right {L m : ℕ} (a : Fin (7 ^ L))
    (h : (innerSetR (fun ℓ => rightAt (finFunctionFinEquiv.symm a ℓ))).card = m) :
    (parts L a.val).outer =
      (finFunctionFinEquiv
        (outerPartR (fun ℓ => rightAt (finFunctionFinEquiv.symm a ℓ)) h)).val := by
  rw [parts_outer_eq_ofDigits, outer_digits_right _ h, Nat.ofDigits_finFunctionFinEquiv]

/-- Native left thin-dimension offset agrees with the row-major pair digits of `Layout`. -/
theorem parts_inner_left {L m : ℕ} (a : Fin (7 ^ L))
    (h : (innerSetL (fun ℓ => leftAt (finFunctionFinEquiv.symm a ℓ))).card = m) :
    (parts L a.val).inner = (finFunctionFinEquiv fun k =>
      finProdFinEquiv (innerPartL (fun ℓ => leftAt (finFunctionFinEquiv.symm a ℓ)) h k)).val := by
  rw [parts_inner_eq_ofDigits, inner_digits_left _ h, Nat.ofDigits_finFunctionFinEquiv]

/-- Native right thin-dimension offset uses the same `Layout` equivalence. -/
theorem parts_inner_right {L m : ℕ} (a : Fin (7 ^ L))
    (h : (innerSetR (fun ℓ => rightAt (finFunctionFinEquiv.symm a ℓ))).card = m) :
    (parts L a.val).inner = (finFunctionFinEquiv fun k =>
      finProdFinEquiv (innerPartR (fun ℓ => rightAt (finFunctionFinEquiv.symm a ℓ)) h k)).val := by
  rw [parts_inner_eq_ofDigits, inner_digits_right _ h, Nat.ofDigits_finFunctionFinEquiv]

/-- Numeric specification of one guarded band-array read. `matrix r k` denotes an original
matrix cell (or the transposed indexing of the right matrix); the native implementation
computes its actual row-major address and loads it. -/
@[expose] def bandValue (L m N β : ℕ) (rightSide : Bool) (matrix : ℕ → ℕ → ℤ) (a : ℕ) : ℤ :=
  let p := parts L a
  let q := MaskTable.lookup L m p.mask
  if q = 0 then 0 else
    let b := if rightSide then (q - 1) % K0 L m else (q - 1) / K0 L m
    let r := (β * K0 L m + b) * N0 L m + p.outer
    if r < N then matrix r p.inner else 0

/-- No table entry has a mask whose inverse-table word is zero. -/
private theorem table_ne_of_lookup_eq_zero {L m c : ℕ} (hm : m ≤ L) {S : Finset (Fin L)}
    (hc : c = (MaskTable.maskCode S).val) (hz : MaskTable.lookup L m c = 0)
    (gh : Fin (K0 L m) × Fin (K0 L m)) : (MaskTable.layout hm).table gh ≠ S := by
  intro heq
  have h := congrArg (fun Q => (MaskTable.maskCode Q).val) heq
  change (MaskTable.maskCode (MaskTable.maskSet (MaskTable.selectedMask gh))).val = _ at h
  rw [MaskTable.maskCode_maskSet, ← hc] at h
  have := MaskTable.lookup_selectedMask gh
  rw [h] at this
  omega

/-- A nonzero inverse-table word selects the table entry with that mask. -/
private theorem exists_table_eq_of_lookup_ne_zero {L m c : ℕ} (hm : m ≤ L)
    {S : Finset (Fin L)} (hc : c = (MaskTable.maskCode S).val)
    (hz : MaskTable.lookup L m c ≠ 0) :
    ∃ gh, (MaskTable.selectedMask gh).val = c ∧ (MaskTable.layout hm).table gh = S := by
  obtain ⟨gh, hs⟩ := MaskTable.exists_selectedMask_of_lookup hz
  refine ⟨gh, hs, ?_⟩
  change MaskTable.maskSet (MaskTable.selectedMask gh) = _
  rw [show MaskTable.selectedMask gh = MaskTable.maskCode S from Fin.ext (hs.trans hc),
    MaskTable.maskSet_maskCode]

/-- The numeric left-band specification is the unchanged mathematical `bandArrayL` for
the computed deterministic layout, including all unselected strings and padding. -/
theorem bandValue_left {L m N : ℕ} (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (matrix : ℕ → ℕ → ℤ)
    (hX : ∀ i k, matrix i.val k.val = X i k) (β : ℕ) (a : Fin (7 ^ L)) :
    bandValue L m N β false matrix a.val =
      bandArrayL (MaskTable.layout hm) X β (fun ℓ => leftAt (finFunctionFinEquiv.symm a ℓ)) := by
  let u : LeftStr L := fun ℓ => leftAt (finFunctionFinEquiv.symm a ℓ)
  let lay := MaskTable.layout hm
  have hmask : (parts L a.val).mask = (MaskTable.maskCode (innerSetL u)).val :=
    parts_mask_left a
  by_cases hz : MaskTable.lookup L m (parts L a.val).mask = 0
  · have hf := bandFamilyL_eq_zero lay X β (table_ne_of_lookup_eq_zero hm hmask hz)
    simp only [bandValue, ↓reduceIte, hz]
    change 0 = (arrayL m (bandFamilyL lay X β)) u
    unfold arrayL
    split <;> simp only [hf, Matrix.zero_apply]
  · obtain ⟨gh, hs, hset⟩ := exists_table_eq_of_lookup_ne_zero hm hmask hz
    have hcard : (innerSetL u).card = m := hset ▸ lay.table_card gh
    have hf : bandFamilyL lay X β (innerSetL u) = rowBlock lay X (β * K0 L m + gh.1) :=
      hset ▸ bandFamilyL_table lay X β gh.1 gh.2
    have ho : (parts L a.val).outer = (lay.rowIdx.symm (outerPartL u hcard)).val :=
      parts_outer_left a hcard
    have hi : (parts L a.val).inner = (lay.innerIdx.symm (innerPartL u hcard)).val :=
      parts_inner_left a hcard
    have hg : (MaskTable.lookup L m (parts L a.val).mask - 1) / K0 L m = gh.1.val :=
      hs ▸ (MaskTable.lookup_blockPair gh).1
    change bandValue L m N β false matrix a.val = (arrayL m (bandFamilyL lay X β)) u
    rw [arrayL, dite_eq_left hcard, hf]
    simp only [bandValue, hz, ↓reduceIte, Bool.false_eq_true, hg, ho, hi,
      rowBlock, padRows]
    split_ifs with hr
    · exact hX ⟨_, hr⟩ _
    · rfl

/-- The numeric right-band specification is the unchanged mathematical `bandArrayR`.
Its natural row parameter refers to a column of the original right matrix. -/
theorem bandValue_right {L m N : ℕ} (hm : m ≤ L)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (matrix : ℕ → ℕ → ℤ)
    (hY : ∀ i k, matrix i.val k.val = Y k i) (β : ℕ) (a : Fin (7 ^ L)) :
    bandValue L m N β true matrix a.val =
      bandArrayR (MaskTable.layout hm) Y β (fun ℓ => rightAt (finFunctionFinEquiv.symm a ℓ)) := by
  let u : RightStr L := fun ℓ => rightAt (finFunctionFinEquiv.symm a ℓ)
  let lay := MaskTable.layout hm
  have hmask : (parts L a.val).mask = (MaskTable.maskCode (innerSetR u)).val :=
    parts_mask_right a
  by_cases hz : MaskTable.lookup L m (parts L a.val).mask = 0
  · have hf := bandFamilyR_eq_zero lay Y β (table_ne_of_lookup_eq_zero hm hmask hz)
    simp only [bandValue, ↓reduceIte, hz]
    change 0 = (arrayR m (bandFamilyR lay Y β)) u
    unfold arrayR
    split <;> simp only [hf, Matrix.zero_apply]
  · obtain ⟨gh, hs, hset⟩ := exists_table_eq_of_lookup_ne_zero hm hmask hz
    have hcard : (innerSetR u).card = m := hset ▸ lay.table_card gh
    have hf : bandFamilyR lay Y β (innerSetR u) = colBlock lay Y (β * K0 L m + gh.2) :=
      hset ▸ bandFamilyR_table lay Y β gh.1 gh.2
    have ho : (parts L a.val).outer = (lay.colIdx.symm (outerPartR u hcard)).val :=
      parts_outer_right a hcard
    have hi : (parts L a.val).inner = (lay.innerIdx.symm (innerPartR u hcard)).val :=
      parts_inner_right a hcard
    have hg : (MaskTable.lookup L m (parts L a.val).mask - 1) % K0 L m = gh.2.val :=
      hs ▸ (MaskTable.lookup_blockPair gh).2
    change bandValue L m N β true matrix a.val = (arrayR m (bandFamilyR lay Y β)) u
    rw [arrayR, dite_eq_left hcard, hf]
    simp only [bandValue, hz, ↓reduceIte, hg, ho, hi, colBlock, padCols]
    split_ifs with hr
    · exact hY ⟨_, hr⟩ _
    · rfl

/-- A selected native mask ensures that its compressed offsets fit the actual matrix
dimensions, rather than merely the coarser depth-based bounds. -/
theorem selected_parts_bounds {L m : ℕ} (a : Fin (7 ^ L))
    (hz : MaskTable.lookup L m (parts L a.val).mask ≠ 0) :
    (parts L a.val).outer < N0 L m ∧ (parts L a.val).inner < D m := by
  obtain ⟨gh, hs⟩ := MaskTable.exists_selectedMask_of_lookup hz
  let u : LeftStr L := fun ℓ => leftAt (finFunctionFinEquiv.symm a ℓ)
  have hset : MaskTable.maskSet (MaskTable.selectedMask gh) = innerSetL u := by
    rw [Fin.ext (hs.trans (parts_mask_left a)), MaskTable.maskSet_maskCode]
  have hcard : (innerSetL u).card = m := hset ▸ MaskTable.card_selectedMask gh
  exact ⟨parts_outer_left a hcard ▸ (finFunctionFinEquiv (outerPartL u hcard)).isLt,
    parts_inner_left a hcard ▸
      (finFunctionFinEquiv (fun k => finProdFinEquiv (innerPartL u hcard k))).isLt⟩

end

/-! ### Charged native splitting of tensor-string digits -/

section
open BandDigits

/-- Fixed scalar inputs to a digit loop, without execution or fit assumptions. -/
structure SplitParameters (L : ℕ) (x : Data 96) : Prop where
  /-- Original depth. -/
  levels : x.regs levels = L
  /-- Constant one. -/
  one : x.regs one = 1
  /-- Constant two. -/
  two : x.regs two = 2
  /-- Constant three. -/
  three : x.regs three = 3
  /-- Constant four. -/
  four : x.regs four = 4
  /-- Constant seven. -/
  seven : x.regs seven = 7

/-- Remaining-digit equations and elementary counter bounds during the native scan. -/
structure SplitProgress (L a : ℕ) (x : Data 96) : Prop where
  /-- Parameters are retained. -/
  fixed : SplitParameters L x
  /-- Number of consumed levels. -/
  level_le : x.regs level ≤ L
  /-- Division only decreases the residual index. -/
  residue_le : x.regs residue ≤ a
  /-- Binary place weight. -/
  mask_power : x.regs maskPower = 2 ^ x.regs level
  /-- At most one outer place is consumed per level. -/
  outer_power : x.regs outerPower ≤ 3 ^ x.regs level
  /-- At most one inner place is consumed per level. -/
  inner_power : x.regs innerPower ≤ 4 ^ x.regs level
  /-- Partial binary value is below its next place. -/
  mask_acc : x.regs maskAcc < x.regs maskPower
  /-- Partial base-three value is below its next place. -/
  outer_acc : x.regs outerAcc < x.regs outerPower
  /-- Partial base-four value is below its next place. -/
  inner_acc : x.regs innerAcc < x.regs innerPower
  /-- The binary accumulator and remaining digits give the complete mask. -/
  mask_value : x.regs maskAcc + x.regs maskPower *
    (parts (L - x.regs level) (x.regs residue)).mask = (parts L a).mask
  /-- The outer accumulator and remaining digits give the complete outer offset. -/
  outer_value : x.regs outerAcc + x.regs outerPower *
    (parts (L - x.regs level) (x.regs residue)).outer = (parts L a).outer
  /-- The inner accumulator and remaining digits give the complete inner offset. -/
  inner_value : x.regs innerAcc + x.regs innerPower *
    (parts (L - x.regs level) (x.regs residue)).inner = (parts L a).inner

/-- One native digit iteration, using only bounds derived from the original index/depth. -/
theorem exec_splitBody {w : ℕ} (L a : ℕ) (x : Data 96) (hx : SplitProgress L a x)
    (hc : (Cond.lt level levels).Holds x) (hfit : Fits w (a + L + 16 * 10 ^ L + 16)) :
    ∃ y, ExecWithin w splitBody x y 11 ∧ SplitProgress L a y ∧ y.mem = x.mem ∧
      L - y.regs level < L - x.regs level := by
  have hj : x.regs level < L := by simpa only [Cond.holds_lt, hx.fixed.levels] using hc
  have hd : x.regs residue % 7 < 7 := Nat.mod_lt _ (by decide)
  have hpow (b : ℕ) (hb : b ≤ 10) : b ^ x.regs level ≤ 10 ^ L :=
    (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by decide) hx.level_le)
  have h2pow : 2 ^ x.regs level ≤ 10 ^ L := hpow 2 (by decide)
  have hop : x.regs outerPower ≤ 10 ^ L := hx.outer_power.trans (hpow 3 (by decide))
  have hip : x.regs innerPower ≤ 10 ^ L := hx.inner_power.trans (hpow 4 (by decide))
  have hdiv : x.regs residue / 7 ≤ a := (Nat.div_le_self _ _).trans hx.residue_le
  have hsuble : x.regs residue % 7 - 3 < 4 := by omega
  have hmulO : x.regs residue % 7 * x.regs outerPower ≤ 6 * 10 ^ L := by nlinarith
  have hmulI : (x.regs residue % 7 - 3) * x.regs innerPower ≤ 4 * 10 ^ L := by
    nlinarith only [hip, hsuble]
  have haccO := hx.outer_acc
  have haccI := hx.inner_acc
  have haccM : x.regs maskAcc < 2 ^ x.regs level := hx.mask_power ▸ hx.mask_acc
  have hrest : L - x.regs level = L - (x.regs level + 1) + 1 := by omega
  wram_exec * [splitBody]
  · have hmval := hx.mask_value
    have hoval := hx.outer_value
    have hival := hx.inner_value
    rw [hrest, parts, ite_eq_left hc] at hmval hoval hival
    dsimp only at hmval hoval hival
    rw [hx.mask_power] at hmval
    refine ⟨?_, rfl, by wram_simp; omega⟩
    refine ⟨by regs_frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals wram_simp
    · omega
    · exact hdiv
    · rw [pow_succ]
    · rw [pow_succ]; exact Nat.mul_le_mul_right 3 hx.outer_power
    · exact hx.inner_power.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · omega
    · nlinarith only [haccO, hc]
    · exact haccI
    · nlinarith only [hmval]
    · nlinarith only [hoval]
    · exact hival
  · have hmval := hx.mask_value
    have hoval := hx.outer_value
    have hival := hx.inner_value
    rw [hrest, parts, ite_eq_right hc] at hmval hoval hival
    dsimp only at hmval hoval hival
    rw [hx.mask_power] at hmval
    refine ⟨?_, rfl, by wram_simp; omega⟩
    refine ⟨by regs_frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals wram_simp
    · omega
    · exact hdiv
    · rw [pow_succ]
    · exact hx.outer_power.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [pow_succ]; exact Nat.mul_le_mul_right 4 hx.inner_power
    · omega
    · exact haccO
    · nlinarith only [haccI, hsuble]
    · nlinarith only [hmval]
    · exact hoval
    · nlinarith only [hival]

/-- All digits are split by the fixed native loop. Scratch need not start at zero: every
accumulator and place weight is explicitly initialized and its initialization is charged. -/
theorem exec_split {w : ℕ} (L a : ℕ) (x : Data 96) (hx : SplitParameters L x)
    (ha : x.regs index = a) (hfit : Fits w (a + L + 16 * 10 ^ L + 16)) :
    ∃ y, ExecWithin w splitCode x y (13 * L + 10) ∧ SplitParameters L y ∧
      y.regs maskAcc = (parts L a).mask ∧ y.regs outerAcc = (parts L a).outer ∧
      y.regs innerAcc = (parts L a).inner ∧ y.mem = x.mem := by
  wram_exec * [splitCode, splitHead]
  wram_loop_invariant (fun y => SplitProgress L a y ∧ y.mem = x.mem)
    measure (fun y => L - y.regs level) cost 11 [hx.levels]
  · refine ⟨by regs_frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals wram_simp [ha, pow_zero, Nat.one_mul]
    all_goals omega
  · intro v m ⟨hy, hym⟩ hc
    wram_call (exec_splitBody L a _ hy (by wram_simp [Cond.holds_lt, hx.levels]; omega) hfit)
      with z ⟨hz, hm, ht⟩
    exact ⟨le_rfl, ⟨hz, by wram_simp [hm, hym]⟩, by wram_simp at ht; exact ht⟩
  · intro v m ⟨hy, hym⟩ hc
    have hlevel : v level = L := by
      have := hy.level_le
      wram_simp at this
      omega
    refine ⟨by omega, hy.fixed, ?_, ?_, ?_, hym⟩
    · have hmv := hy.mask_value
      wram_simp [hlevel, parts] at hmv
      exact hmv
    · have hov := hy.outer_value
      wram_simp [hlevel, parts] at hov
      exact hov
    · have hiv := hy.inner_value
      wram_simp [hlevel, parts] at hiv
      exact hiv

end

/-! ### Disjoint memory regions and derived native fits -/

/-- The native input prefix is disjoint from its protected copy. -/
theorem input_le_snapshot (L m N : ℕ) : inputEnd m N ≤ snapshotBase L m N := by
  unfold snapshotBase
  exact (Nat.le_add_right (inputEnd m N) (Encoding.scratchBase L)).trans
    (Nat.le_add_right _ (10 ^ L))

/-- The encoder's complete low workspace is below the protected original input. -/
theorem workspace_le_snapshot (L m N : ℕ) :
    Encoding.scratchBase L + 10 ^ L ≤ snapshotBase L m N := by
  unfold snapshotBase
  omega

/-- The protected original-input copy ends exactly at the inverse table. -/
theorem snapshot_end (L m N : ℕ) :
    snapshotBase L m N + inputEnd m N = inverseBase L m N := rfl

/-- The inverse table ends exactly at the selected-mask table. -/
theorem inverse_end (L m N : ℕ) : inverseBase L m N + 2 ^ L = tableBase L m N := rfl

/-- The selected-mask table ends exactly at the shared output catalogue. -/
theorem table_end (L m N : ℕ) : tableBase L m N + 2 ^ L = catalogueBase L m N := rfl

/-- The catalogue base is below the complete allocation end, including an empty catalogue. -/
theorem catalogue_le_memoryEnd (L m N : ℕ) : catalogueBase L m N ≤ memoryEnd L m N :=
  Nat.le_add_right _ _

/-- Each table block precedes the complete allocation end. -/
theorem table_le_memoryEnd (L m N : ℕ) : tableBase L m N ≤ memoryEnd L m N :=
  (Nat.le_add_right _ _ : tableBase L m N ≤ tableBase L m N + 2 ^ L).trans
    (catalogue_le_memoryEnd L m N)

/-- The protected prefix ends below every table/output allocation. -/
theorem inverse_le_memoryEnd (L m N : ℕ) : inverseBase L m N ≤ memoryEnd L m N :=
  (Nat.le_add_right _ _ : inverseBase L m N ≤ inverseBase L m N + 2 ^ L).trans
    (table_le_memoryEnd L m N)

/-- The snapshot base is within the complete allocation. -/
theorem snapshot_le_memoryEnd (L m N : ℕ) : snapshotBase L m N ≤ memoryEnd L m N :=
  (Nat.le_add_right _ _ : snapshotBase L m N ≤ snapshotBase L m N + inputEnd m N).trans
    (inverse_le_memoryEnd L m N)

/-- Every original input address also fits the complete allocation. -/
theorem input_le_memoryEnd (L m N : ℕ) : inputEnd m N ≤ memoryEnd L m N :=
  (input_le_snapshot L m N).trans (snapshot_le_memoryEnd L m N)

/-- The constant margin in the original budget covers all fixed program constants. -/
theorem small_fits {w L m N v : ℕ} (hfit : Fits w (wordBudget L m N)) (hv : v ≤ 256) :
    Fits w v :=
  hfit.of_le (hv.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

/-- The entire real allocation, including both catalogue halves, fits the original numerical
word-budget inequality. The sizes of unreachable padded row-major products are irrelevant. -/
theorem memory_fits {w L m N : ℕ} (hfit : Fits w (wordBudget L m N)) :
    Fits w (memoryEnd L m N) := by
  have _ : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  simp only [memoryEnd, catalogueBase, tableBase, inverseBase, snapshotBase, inputEnd,
    Encoding.scratchBase, Encoding.outputBase, wordBudget] at hfit ⊢
  fits

/-- Both table-store addresses and all population/count arithmetic fit before table execution. -/
theorem tables_fit {w L m N : ℕ} (hfit : Fits w (wordBudget L m N)) :
    Fits w (inverseBase L m N + tableBase L m N + 2 ^ L + L + 4) := by
  have _ : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  simp only [tableBase, inverseBase, snapshotBase, inputEnd, Encoding.scratchBase,
    Encoding.outputBase, wordBudget] at hfit ⊢
  fits

/-- Every original band index admits the already proved native digit-loop fits. -/
theorem split_fits {w L m N a : ℕ} (hfit : Fits w (wordBudget L m N)) (ha : a < 7 ^ L) :
    Fits w (a + L + 16 * 10 ^ L + 16) := by
  have _ : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  unfold wordBudget at hfit
  fits

/-- The unchanged native encoder's arithmetic/address premise follows from this client's
explicit original-parameter bound. Its signed magnitude premise remains separate. -/
theorem encoder_fits {w L m N : ℕ} (hfit : Fits w (wordBudget L m N)) :
    Fits w (Encoding.addressBound L) := by
  have _ : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
  simp only [Encoding.addressBound, wordBudget] at hfit ⊢
  fits

/-! ### Native copies for snapshot save and restore -/

/-- The seven low copy registers are embedded injectively. -/
theorem copyRegisters_injective : Function.Injective copyRegisters := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 96 => i.val) h)

/-- The unchanged encoder occupies precisely its original low register bank. -/
theorem encoderRegisters_injective : Function.Injective encoderRegisters := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 96 => i.val) h)

/-- Copying uses only the original seven-register routine and its actual native cost.
The persistent high register bank is untouched; arbitrary outside memory is preserved
by the explicit `copyPrefix` result. -/
theorem exec_copyKernel {w : ℕ} (x : Data 96) (h1 : Fits w 1)
    (hs : Fits w (x.regs copySrc + x.regs copyLen))
    (hd : Fits w (x.regs copyDst + x.regs copyLen))
    (hsep : x.regs copySrc + x.regs copyLen ≤ x.regs copyDst ∨
      x.regs copyDst + x.regs copyLen ≤ x.regs copySrc ∨ x.regs copySrc = x.regs copyDst) :
    ∃ y, ExecWithin w (ArrayCopy.program.rename copyRegisters) x y (7 * x.regs copyLen + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem (x.regs copySrc) (x.regs copyDst) (x.regs copyLen) ∧
      (∀ i, 7 ≤ i.val → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hm, _, _, _⟩, frame⟩ := ExecWithin.rename_post copyRegisters_injective
    (ArrayCopy.exec_of_separated_or_eq (x.comap copyRegisters) h1 hs hd hsep)
  refine ⟨y, he, hm, ?_⟩
  intro i hi
  exact frame i (by
    intro j hj
    have hv := congrArg Fin.val hj
    have := j.isLt
    change j.val = i.val at hv
    omega)

/-- Protect the entire original initialized prefix, including header zero, with the actual
native copy. Source words and all memory outside the snapshot block remain untouched. -/
theorem exec_saveInput {w L m N : ℕ} (x : Data 96) (hx : HeaderPost L m N x)
    (hfit : Fits w (wordBudget L m N)) :
    ∃ y, ExecWithin w saveInput x y (7 * inputEnd m N + 7) ∧
      y.mem = ArrayCopy.copyPrefix x.mem 0 (snapshotBase L m N) (inputEnd m N) ∧
      (∀ i, 7 ≤ i.val → y.regs i = x.regs i) := by
  have hb : Fits w (inputEnd m N) := (memory_fits hfit).of_le (input_le_memoryEnd L m N)
  have hi : Fits w (snapshotBase L m N + inputEnd m N) :=
    (memory_fits hfit).of_le (inverse_le_memoryEnd L m N)
  wram_exec * [saveInput]
  wram_call (exec_copyKernel _ (small_fits hfit (by decide)) (by wram_simp; exact hb)
    (by wram_simp; exact hi) (Or.inl (by wram_simp; exact input_le_snapshot L m N)))
    with y ⟨hm, hf⟩
  refine ⟨by wram_simp; omega, by wram_simp at hm; exact hm, ?_⟩
  intro i hi'
  rw [hf i hi']
  have hne : i ≠ copySrc ∧ i ≠ copyDst ∧ i ≠ copyLen := by
    simp only [copySrc, copyDst, copyLen, ne_eq, Fin.ext_iff]
    omega
  wram_simp [hne.1, hne.2.1, hne.2.2]

/-- Restore the complete original input using the reverse disjoint-copy case. This copies
the actual protected words rather than reconstructing or assuming the input is unchanged. -/
theorem exec_restoreInput {w L m N : ℕ} (x : Data 96) (hx : HeaderPost L m N x)
    (hfit : Fits w (wordBudget L m N)) :
    ∃ y, ExecWithin w restoreInput x y (7 * inputEnd m N + 7) ∧
      y.mem = ArrayCopy.copyPrefix x.mem (snapshotBase L m N) 0 (inputEnd m N) ∧
      (∀ i, 7 ≤ i.val → y.regs i = x.regs i) := by
  have hb : Fits w (inputEnd m N) := (memory_fits hfit).of_le (input_le_memoryEnd L m N)
  have hi : Fits w (snapshotBase L m N + inputEnd m N) :=
    (memory_fits hfit).of_le (inverse_le_memoryEnd L m N)
  wram_exec * [restoreInput]
  wram_call (exec_copyKernel _ (small_fits hfit (by decide)) (by wram_simp; exact hi)
    (by wram_simp; exact hb) (Or.inr (Or.inl (by wram_simp; exact input_le_snapshot L m N))))
    with y ⟨hm, hf⟩
  refine ⟨by wram_simp; omega, by wram_simp at hm; exact hm, ?_⟩
  intro i hi'
  rw [hf i hi']
  have hne : i ≠ copySrc ∧ i ≠ copyDst ∧ i ≠ copyLen := by
    simp only [copySrc, copyDst, copyLen, ne_eq, Fin.ext_iff]
    omega
  wram_simp [hne.1, hne.2.1, hne.2.2]

/-! ### Guarded native matrix reads for band arrays -/

section
open Cslib.WordRAM.Signed BandDigits

/-- Offset in the concatenated original matrix inputs. The right matrix has `D` rows and
`N` columns, while its band specification labels a column by `r`. -/
@[expose] def matrixOffset (m N : ℕ) (rightSide : Bool) (r k : ℕ) : ℕ :=
  if rightSide then k * N + r + N * D m else r * D m + k

/-- Address of an original signed input word in its protected snapshot. -/
@[expose] def matrixAddress (L m N : ℕ) (rightSide : Bool) (r k : ℕ) : ℕ :=
  snapshotBase L m N + (matrixOffset m N rightSide r k + 4)

private theorem matrix_indices_lt {m N r k : ℕ} (hr : r < N) (hk : k < D m) :
    r * D m + k < N * D m ∧ k * N + r < N * D m :=
  ⟨by stride_omega, by rw [Nat.mul_comm N (D m)]; stride_omega⟩

/-- A real matrix cell lies strictly inside its protected snapshot. This uses the
real row/column guard, before constructing its flat address. -/
theorem matrixAddress_lt_inverse {L m N r k : ℕ} (side : Bool)
    (hr : r < N) (hk : k < D m) :
    matrixAddress L m N side r k < inverseBase L m N := by
  obtain ⟨hl, hr'⟩ := matrix_indices_lt hr hk
  unfold matrixAddress matrixOffset inverseBase inputEnd
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The complete guarded load uses at most twenty-four actual target instructions.
All intermediate products are bounded using the original parameters and the real `r<N`
guard. No hypothesis bounds an arbitrary intermediate machine state. -/
theorem exec_readCell {w L m N : ℕ} (side : Bool) (a : Fin (7 ^ L)) (β : ℕ)
    (x : Data 96) (hx : BandParameters L m N x) (hβ : β < numBands L m N)
    (hb : x.regs band = β) (hm : x.regs maskAcc = (parts L a.val).mask)
    (ho : x.regs outerAcc = (parts L a.val).outer)
    (hi : x.regs innerAcc = (parts L a.val).inner)
    (htable : ∀ t < 2 ^ L, x.mem (inverseBase L m N + t) = MaskTable.lookup L m t)
    (matrix : ℕ → ℕ → ℤ)
    (hmat : ∀ r < N, ∀ k < D m,
      x.mem (matrixAddress L m N side r k) = encode (matrix r k))
    (hfit : Fits w (wordBudget L m N)) :
    ∃ y, ExecWithin w (readCell side) x y 24 ∧
      y.regs value = encode (bandValue L m N β side matrix a.val) ∧ y.mem = x.mem := by
  let p := parts L a.val
  let q := MaskTable.lookup L m p.mask
  change x.regs maskAcc = p.mask at hm
  change x.regs outerAcc = p.outer at ho
  change x.regs innerAcc = p.inner at hi
  have hp : p.mask < 2 ^ L ∧ p.outer < 3 ^ L ∧ p.inner < 4 ^ L := parts_bounds L a.val
  have hlookup : x.mem (inverseBase L m N + p.mask) = q := htable _ hp.1
  have haddr : Fits w (inverseBase L m N + p.mask) :=
    ((memory_fits hfit).of_le (table_le_memoryEnd L m N)).of_le (by
      unfold tableBase; have := hp.1; omega)
  have hsmall : Fits w 256 := small_fits hfit le_rfl
  by_cases hq : q = 0
  · wram_exec * [readCell, hq]
    refine ⟨?_, rfl⟩
    change _ = encode (if q = 0 then 0 else _)
    rw [ite_eq_left hq]
    wram_simp
    rfl
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    let b := if side then (q - 1) % K0 L m else (q - 1) / K0 L m
    let r := (β * K0 L m + b) * N0 L m + p.outer
    have hb_lt : b < K0 L m := MaskTable.lookup_block_lt hq side
    have hparts : p.outer < N0 L m ∧ p.inner < D m := selected_parts_bounds a hq
    have hbounds := band_position_bounds hβ hb_lt hparts.1
    have h7 : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
    have hlocal : Fits w (N + 7 ^ L + 2 ^ L + 4) := by fits [local_fits hfit]
    have hqbound : q ≤ p.mask + 1 := MaskTable.lookup_le L m p.mask
    by_cases hr : r < N
    · obtain ⟨hleft, hright⟩ := matrix_indices_lt hr hparts.2
      have hinvFit : Fits w (snapshotBase L m N + (4 + 2 * (N * D m))) :=
        (memory_fits hfit).of_le (inverse_le_memoryEnd L m N)
      have hcell := hmat r hr p.inner hparts.2
      dsimp only [matrixAddress, matrixOffset] at hcell
      unfold readCell
      cases side <;> (
        simp only [b, r, Bool.false_eq_true, ↓reduceIte] at hbounds hr hleft hright hcell ⊢
        wram_exec * [hcell]
        refine ⟨?_, rfl⟩
        change _ = encode (if q = 0 then 0 else _)
        simp only [p, q, hq, hr, Bool.false_eq_true, ↓reduceIte]
        wram_simp)
    · unfold readCell
      cases side <;> (
        simp only [b, r, Bool.false_eq_true, ↓reduceIte] at hbounds hr ⊢
        wram_exec *
        refine ⟨?_, rfl⟩
        change _ = encode (if q = 0 then 0 else _)
        simp only [p, q, hq, hr, Bool.false_eq_true, ↓reduceIte]
        wram_simp
        rfl)

end

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation
