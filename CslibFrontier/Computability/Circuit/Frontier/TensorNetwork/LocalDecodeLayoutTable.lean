/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLayoutHistory
public import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeWords

/-!
# Tables indexed by the layout bits of a placement history

A placement history of `k` blocks has one layout bit per block and shrinking level
(`BlockTables.VertexIteration.exists_ofFn_eq_layouts`), so the layout bits of all its blocks,
concatenated, form a word of `k * T.degrees.length` bits. Read least significant bit first, this
word is a number below `2 ^ (k * T.degrees.length)`, and the number determines the layout bits.

A head that does not know the placement history can therefore store one row per value of the
layout bits and look the row up by that value. Given a family of placement histories of `k`
blocks and a row for each layout, `BlockTables.layoutTable` lists, for every number below
`2 ^ (k * T.degrees.length)`, the row of the layouts of the histories in the family with that
value, or a blank where no history of the family has that value. In the other direction,
`BlockTables.layoutIndex` recovers from such a number a member of the family with that value.

## Main definitions

* `BlockTables.VertexIteration.layoutNumber`: the value of the layout bits of a placement
  history, as a number below `2 ^ (k * T.degrees.length)`.
* `BlockTables.layoutTable`: the table of rows indexed by the value of the layout bits.
* `BlockTables.layoutIndex`: a member of a family whose layout bits have a given value.

## Main results

* `BlockTables.layoutTable_getElem?`: the entry at the value of the layout bits of a history of
  the family is the row of its layout bits.
* `BlockTables.mem_layoutTable`: every entry is the blank or the row of a history of the family.
* `BlockTables.layouts_layoutIndex`: the history recovered from the value of the layout bits of a
  history of the family has the same layout bits.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

variable {K D : Type} [Fintype D] {T : BlockTables K D}

namespace VertexIteration

variable {r k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
  {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}

/-- Every block of a placement history has one layout bit per shrinking level. -/
private theorem map_length_layouts (history : VertexIteration T r k L F) :
    history.layouts.map List.length = List.replicate k T.degrees.length := by
  obtain ⟨f, hf⟩ := history.exists_ofFn_eq_layouts
  simp [← hf, List.map_ofFn, Function.comp_def]

/-- The layout bits of a placement history of `k` blocks, concatenated, have
`k * T.degrees.length` bits. -/
private theorem length_flatten_layouts (history : VertexIteration T r k L F) :
    history.layouts.flatten.length = k * T.degrees.length := by
  simp [List.length_flatten, history.map_length_layouts]

/-- **The value of the layout bits determines them.** Two placement histories of `k` blocks
whose concatenated layout bits have the same value, read least significant bit first, have the
same layout bits. -/
private theorem layouts_eq_of_lsbValue {r₁ r₂ n₁ n₂ : ℕ}
    {L₁ : Level n₁ (2 ^ T.degrees.headD T.port) (T.inputLanes r₁ k)}
    {L₂ : Level n₂ (2 ^ T.degrees.headD T.port) (T.inputLanes r₂ k)}
    {F₁ : Level (T.outputBases k n₁) (2 ^ T.degrees.headD T.port) r₁}
    {F₂ : Level (T.outputBases k n₂) (2 ^ T.degrees.headD T.port) r₂}
    (h₁ : VertexIteration T r₁ k L₁ F₁) (h₂ : VertexIteration T r₂ k L₂ F₂)
    (h : BitString.lsbValue h₁.layouts.flatten = BitString.lsbValue h₂.layouts.flatten) :
    h₁.layouts = h₂.layouts :=
  List.eq_iff_flatten_eq.mpr ⟨BitString.lsbValue_injective
    (by rw [h₁.length_flatten_layouts, h₂.length_flatten_layouts]) h,
    by rw [h₁.map_length_layouts, h₂.map_length_layouts]⟩

/-- **The layout number of a placement history**: the value of its concatenated layout bits,
read least significant bit first, as a number below `2 ^ (k * T.degrees.length)`. -/
def layoutNumber (history : VertexIteration T r k L F) :
    Fin (2 ^ (k * T.degrees.length)) :=
  ⟨BitString.lsbValue history.layouts.flatten,
    history.length_flatten_layouts ▸ BitString.lsbValue_lt _⟩

/-- The layout number of a placement history is the value of its concatenated layout bits. -/
@[simp] theorem val_layoutNumber (history : VertexIteration T r k L F) :
    (history.layoutNumber : ℕ) = BitString.lsbValue history.layouts.flatten := by
  rw [layoutNumber]

end VertexIteration

section Family

variable {k : ℕ} {I : Type*} {r n : I → ℕ}
  {L : (i : I) → Level (n i) (2 ^ T.degrees.headD T.port) (T.inputLanes (r i) k)}
  {F : (i : I) → Level (T.outputBases k (n i)) (2 ^ T.degrees.headD T.port) (r i)}
  (paths : (i : I) → VertexIteration T (r i) k (L i) (F i)) {α : Type*}

/-- **The layout table of a family of placement histories.** For every number `i` below
`2 ^ (k * T.degrees.length)`, the row of the layout bits of the histories of the family whose
layout bits have the value `i`, or `blank` if no history of the family has that value. -/
noncomputable def layoutTable (row : List (List Bool) → α) (blank : α) : List α :=
  List.ofFn fun i : Fin (2 ^ (k * T.degrees.length)) =>
    Function.extend (fun j => BitString.lsbValue (paths j).layouts.flatten)
      (fun j => row (paths j).layouts) (fun _ => blank) i

/-- A row depends on a history of the family only through the value of its layout bits. -/
private theorem factorsThrough_lsbValue (row : List (List Bool) → α) :
    (fun j => row (paths j).layouts).FactorsThrough
      fun j => BitString.lsbValue (paths j).layouts.flatten :=
  fun j₁ j₂ h => congrArg row ((paths j₁).layouts_eq_of_lsbValue (paths j₂) h)

/-- **The layout bits of a history select its row.** The entry at the value of the layout bits
of a member of the family is the row of those bits. -/
theorem layoutTable_getElem? (row : List (List Bool) → α) (blank : α) (j : I) :
    (layoutTable paths row blank)[BitString.lsbValue (paths j).layouts.flatten]? =
      some (row (paths j).layouts) := by
  have hlt : BitString.lsbValue (paths j).layouts.flatten < 2 ^ (k * T.degrees.length) :=
    (paths j).layoutNumber.isLt
  simp only [layoutTable, List.getElem?_ofFn, hlt, dite_true]
  exact congrArg some ((factorsThrough_lsbValue paths row).extend_apply _ j)

variable {paths} in
/-- **Every entry is the blank or the row of a history of the family.** -/
theorem mem_layoutTable {row : List (List Bool) → α} {blank a : α}
    (h : a ∈ layoutTable paths row blank) :
    a = blank ∨ ∃ j, a = row (paths j).layouts := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  by_cases hi : ∃ j, BitString.lsbValue (paths j).layouts.flatten = i
  · obtain ⟨j, hj⟩ := hi
    exact .inr ⟨j, by rw [← hj, (factorsThrough_lsbValue paths row).extend_apply]⟩
  · exact .inl (Function.extend_apply' _ _ _ hi)

variable {paths} in
/-- **Rows that agree on the family give the same table.** -/
theorem layoutTable_congr {row row' : List (List Bool) → α} {blank : α}
    (h : ∀ j, row (paths j).layouts = row' (paths j).layouts) :
    layoutTable paths row blank = layoutTable paths row' blank := by
  refine List.ofFn_inj.mpr (funext fun i => ?_)
  by_cases hi : ∃ j, BitString.lsbValue (paths j).layouts.flatten = i
  · obtain ⟨j, hj⟩ := hi
    rw [← hj, (factorsThrough_lsbValue paths row).extend_apply,
      (factorsThrough_lsbValue paths row').extend_apply, h]
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]

/-- **A member of the family with a given layout number.** For a number `lam` below
`2 ^ (k * T.degrees.length)`, an index `j` such that the history `paths j` has the layout number
`lam` if there is one, and an arbitrary index otherwise. -/
noncomputable def layoutIndex [Nonempty I] (lam : Fin (2 ^ (k * T.degrees.length))) : I :=
  Function.invFun (fun j => (paths j).layoutNumber) lam

/-- **Looking up the layout number of a history recovers its layout bits.** The member found
from the layout number of `paths j` has the layout bits of `paths j`. -/
theorem layouts_layoutIndex (j : I) :
    (paths (haveI : Nonempty I := ⟨j⟩; layoutIndex paths (paths j).layoutNumber)).layouts =
      (paths j).layouts :=
  VertexIteration.layouts_eq_of_lsbValue _ _ (congrArg Fin.val
    (Function.apply_invFun_apply (f := fun j => (paths j).layoutNumber) (a := j)))

end Family

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
