/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Balance
import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Descend
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.FinIndex

/-!
# Path-copying persistent AVL insertion (`mSet`) for `CostedIR` on the word RAM

Implements and verifies `mSetCode`, the path-copying, AVL-rebalancing persistent map insertion
routine over `MapAVL.Rep` in the append-only bump arena (`PersistentMap.{AVL, Descend, Balance}`),
parameterized by a capacity `cap` (with width precondition `Fits w cap`), a width-independent
`OrdCode` comparator bundle for code generation, and an `OrdRealization` for `(eqE, ltE)`
satisfying `LawfulMapOrd` in `mSet_execWithin` (part of #2205).

## Main definitions

- `mSetHpReg`, `mSetResReg`, `mSetRootReg`, `mSetKeyReg`, `mSetValReg`, `mSetZeroReg`,
  `mSetOneReg`: caller register indices of `mSetCode` on `Fin (42 + rOrd)`.
- `mSetTimeBudget`, `mSetSpaceBudget`: instruction bound
  `(2 * RAM.bitLength cap) * (eqTime + ltTime + 230) + 36` and arena-word bound
  `(2 * RAM.bitLength cap) * (eqSpace + ltSpace + 21) + 6`.
- `mSetCode`: compiled Word-RAM persistent AVL insertion routine on `Fin (42 + rOrd)`.

## Main results

- `mSet_preserves`, `mSet_not_readsWidth`, `mSet_isRandFree`: register-preservation,
  width-independence, and randomness-freeness of `mSetCode`.
- `mSet_execWithin`: execution certificate assuming `Fits w cap`, showing `mSetCode cap R.toOrdCode`
  terminates within `mSetTimeBudget` instructions and `mSetSpaceBudget` arena words, extends memory
  via `PrefixFrame`, preserves `MapAVL.Valid` and capacity `t'.numNodes ≤ cap`, preserves key width
  bounds, and produces both `MapAVL.Rep` and `ValRep (.map cap k v) t'.toList` for a balanced tree
  `t'` satisfying `MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val)`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM
open Cslib.DataStructure (AVLTree)

/-! ## 1. Registers, Budgets, Program Definition (`mSetCode`), and Structural Properties -/

section MapSet

/-- `mSetCode` frontier register index. -/
@[expose] def mSetHpReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨0, by omega⟩
/-- `mSetCode` output register index (receives new map root pointer). -/
@[expose] def mSetResReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨1, by omega⟩
/-- `mSetCode` input map-root register index. -/
@[expose] def mSetRootReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨2, by omega⟩
/-- `mSetCode` input key register index. -/
@[expose] def mSetKeyReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨3, by omega⟩
/-- `mSetCode` input value register index. -/
@[expose] def mSetValReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨4, by omega⟩
/-- `mSetCode` constant-`0` register index. -/
@[expose] def mSetZeroReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨5, by omega⟩
/-- `mSetCode` constant-`1` register index. -/
@[expose] def mSetOneReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨6, by omega⟩

private abbrev mSetCur (rOrd : ℕ) : Fin (42 + rOrd) := ⟨7, by omega⟩
private abbrev mSetCurPtr (rOrd : ℕ) : Fin (42 + rOrd) := ⟨8, by omega⟩
private abbrev mSetStack (rOrd : ℕ) : Fin (42 + rOrd) := ⟨9, by omega⟩
private abbrev mSetFound (rOrd : ℕ) : Fin (42 + rOrd) := ⟨10, by omega⟩
private abbrev mSetFoundNode (rOrd : ℕ) : Fin (42 + rOrd) := ⟨11, by omega⟩
private abbrev mSetCmp (rOrd : ℕ) : Fin (42 + rOrd) := ⟨12, by omega⟩
private abbrev mSetDir (rOrd : ℕ) : Fin (42 + rOrd) := ⟨13, by omega⟩
private abbrev mSetTmpL (rOrd : ℕ) : Fin (42 + rOrd) := ⟨14, by omega⟩
private abbrev mSetTmpR (rOrd : ℕ) : Fin (42 + rOrd) := ⟨15, by omega⟩
private abbrev mSetTmpH (rOrd : ℕ) : Fin (42 + rOrd) := ⟨16, by omega⟩
private abbrev mSetTmpSz (rOrd : ℕ) : Fin (42 + rOrd) := ⟨17, by omega⟩

private abbrev mSetBalMap (rOrd : ℕ) : Fin 24 → Fin (42 + rOrd) :=
  fun i => ⟨18 + i.val, by omega⟩

local macro "fin_set" : tactic =>
  `(tactic| (try dsimp only [mSetHpReg, mSetResReg, mSetRootReg, mSetKeyReg, mSetValReg,
    mSetZeroReg, mSetOneReg]) <;>
    (first | fin_index |
      (simp (discharger := omega) only [Fin.ext_iff, ne_eq, Fin.val_natAdd, Fin.val_mk,
        Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] at * <;> omega) |
      (simp (discharger := omega) only [Fin.ext_iff, ne_eq, Fin.val_natAdd, Fin.val_mk,
        Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] <;> omega) |
      ((try simp only [Fin.ext_iff, ne_eq, Fin.val_natAdd, Fin.val_mk, Fin.coe_ofNat_eq_mod]) <;>
        (repeat rw [Nat.mod_eq_of_lt (by omega)]) <;> omega)))

private theorem mSetHpReg_eq (rOrd : ℕ) : mSetHpReg rOrd = 0 := by fin_set
private theorem mSetResReg_eq (rOrd : ℕ) : mSetResReg rOrd = 1 := by fin_set
private theorem mSetRootReg_eq (rOrd : ℕ) : mSetRootReg rOrd = 2 := by fin_set
private theorem mSetKeyReg_eq (rOrd : ℕ) : mSetKeyReg rOrd = 3 := by fin_set
private theorem mSetValReg_eq (rOrd : ℕ) : mSetValReg rOrd = 4 := by fin_set
private theorem mSetZeroReg_eq (rOrd : ℕ) : mSetZeroReg rOrd = 5 := by fin_set
private theorem mSetOneReg_eq (rOrd : ℕ) : mSetOneReg rOrd = 6 := by fin_set
private theorem mSetCur_eq (rOrd : ℕ) : mSetCur rOrd = 7 := by fin_set
private theorem mSetCurPtr_eq (rOrd : ℕ) : mSetCurPtr rOrd = 8 := by fin_set
private theorem mSetStack_eq (rOrd : ℕ) : mSetStack rOrd = 9 := by fin_set
private theorem mSetFound_eq (rOrd : ℕ) : mSetFound rOrd = 10 := by fin_set
private theorem mSetFoundNode_eq (rOrd : ℕ) : mSetFoundNode rOrd = 11 := by fin_set
private theorem mSetCmp_eq (rOrd : ℕ) : mSetCmp rOrd = 12 := by fin_set
private theorem mSetDir_eq (rOrd : ℕ) : mSetDir rOrd = 13 := by fin_set
private theorem mSetTmpL_eq (rOrd : ℕ) : mSetTmpL rOrd = 14 := by fin_set
private theorem mSetTmpR_eq (rOrd : ℕ) : mSetTmpR rOrd = 15 := by fin_set
private theorem mSetTmpH_eq (rOrd : ℕ) : mSetTmpH rOrd = 16 := by fin_set
private theorem mSetTmpSz_eq (rOrd : ℕ) : mSetTmpSz rOrd = 17 := by fin_set

private theorem mSetBalMap_val_ge {rOrd : ℕ} (a : Fin 24) : 18 ≤ (mSetBalMap rOrd a).val := by
  dsimp only [mSetBalMap]
  omega

private theorem mSetBalMap_inj (rOrd : ℕ) : Function.Injective (mSetBalMap rOrd) := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [mSetBalMap, Fin.val_mk] at hv
  omega

private theorem fin_lt_18_ne_bal {rOrd : ℕ} {j : Fin (42 + rOrd)} (hj : j.val < 18)
    (a : Fin 24) : j ≠ mSetBalMap rOrd a := by
  intro h
  have hv := mSetBalMap_val_ge (rOrd := rOrd) a
  rw [← h] at hv
  omega

private theorem preserves_op_ge7 {rOrd : ℕ} {o : Op .standard (42 + rOrd)}
    {d j : Fin (42 + rOrd)} (hne : ∀ k : Fin (42 + rOrd), 7 ≤ k.val → k ≠ j)
    (hdest : o.dest = some d) (hd : 7 ≤ d.val) :
    Code.Preserves j (Code.op o) :=
  Code.preserves_op fun h => hne d hd (Option.some.inj (hdest.symm.trans h))

private theorem not_loadRecordLocal {k rOrd : ℕ} {j cur : Fin (42 + rOrd)}
    {fields : Fin k → Fin (42 + rOrd)} (hj : j.val ≤ 6) (hcur : 7 ≤ cur.val)
    (hf : ∀ i, 7 ≤ (fields i).val) : ¬LoadRecordLocal cur fields j := by
  rintro (rfl | ⟨i, rfl⟩)
  · omega
  · exact absurd (hf i) (by omega)

/-- Instruction upper bound for `mSetCode` at capacity `cap` and comparator times
`(eqTime, ltTime)`. -/
@[expose] def mSetTimeBudget (cap eqTime ltTime : ℕ) : ℕ :=
  (2 * RAM.bitLength cap) * (eqTime + ltTime + 230) + 36

/-- Arena-word upper bound for `mSetCode` at capacity `cap` and comparator spaces
`(eqSpace, ltSpace)`. -/
@[expose] def mSetSpaceBudget (cap eqSpace ltSpace : ℕ) : ℕ :=
  (2 * RAM.bitLength cap) * (eqSpace + ltSpace + 21) + 6

private def mSetPhase1Body {rOrd : ℕ} (C : OrdCode rOrd) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let key := mSetKeyReg rOrd; let zero := mSetZeroReg rOrd
  let one := mSetOneReg rOrd; let cur := mSetCur rOrd; let curPtr := mSetCurPtr rOrd
  let stack := mSetStack rOrd; let found := mSetFound rOrd; let foundNode := mSetFoundNode rOrd
  let cmp := mSetCmp rOrd; let dir := mSetDir rOrd; let tmpL := mSetTmpL rOrd
  let tmpR := mSetTmpR rOrd
  ram[ ⟪descendEqCheckCode C (base := 42) hp one key curPtr tmpL cmp⟫;
       if cmp = one then [
         found ← one; foundNode ← curPtr; curPtr ← zero
       ] else [
         ⟪C.callBank (base := 42) false hp one key tmpL cmp⟫;
         if cmp = one then [ dir ← zero ] else [ dir ← one ];
         ⟪allocWords hp tmpR cur one ![curPtr, dir, stack]⟫;
         stack ← tmpR;
         ⟪branchReadChild (.eq dir zero) curPtr cur⟫
       ] ]

private def mSetPhase2Code (cap rOrd : ℕ) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let res := mSetResReg rOrd; let root := mSetRootReg rOrd
  let key := mSetKeyReg rOrd; let val := mSetValReg rOrd; let zero := mSetZeroReg rOrd
  let one := mSetOneReg rOrd; let cur := mSetCur rOrd; let stack := mSetStack rOrd
  let found := mSetFound rOrd; let foundNode := mSetFoundNode rOrd; let tmpL := mSetTmpL rOrd
  let tmpR := mSetTmpR rOrd; let tmpH := mSetTmpH rOrd; let tmpSz := mSetTmpSz rOrd
  ram[ if found = one then [
         tmpR ← foundNode + one;
         tmpR ← tmpR + one;
         ⟪loadRecord tmpR cur one ![tmpL, tmpR, tmpH, tmpSz]⟫;
         ⟪allocWords hp res cur one ![key, val, tmpL, tmpR, tmpH, tmpSz]⟫
       ] else [
         ⟪mapTreeSize tmpSz root cur zero⟫;
         tmpH ← #cap;
         if tmpSz < tmpH then [
           tmpH ← one; tmpSz ← one;
           ⟪allocWords hp res cur one ![key, val, zero, zero, tmpH, tmpSz]⟫
         ] else [ stack ← zero; res ← root ]
       ] ]

private def mSetPhase3PopCode (rOrd : ℕ) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd
  let res := mSetResReg rOrd
  let zero := mSetZeroReg rOrd
  let one := mSetOneReg rOrd
  let cur := mSetCur rOrd
  let stack := mSetStack rOrd
  let dir := mSetDir rOrd
  let tmpL := mSetTmpL rOrd
  let tmpR := mSetTmpR rOrd
  let fBal := mSetBalMap rOrd
  let bal0 := fBal 0
  let bal2 := fBal 2
  let bal3 := fBal 3
  let bal6 := fBal 6
  let bal7 := fBal 7
  ram[ ⟪loadRecord stack cur one ![tmpL, dir, tmpR]⟫;
       stack ← tmpR;
       ⟪loadRecord tmpL cur one ![fBal 4, fBal 5, fBal 6, fBal 7]⟫;
       if dir = zero then [ bal6 ← res ] else [ bal7 ← res ];
       bal0 ← hp; bal2 ← zero; bal3 ← one ]

private def mSetPhase3Body (rOrd : ℕ) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd
  let res := mSetResReg rOrd
  let fBal := mSetBalMap rOrd
  let bal0 := fBal 0
  let bal1 := fBal 1
  ram[ ⟪mSetPhase3PopCode rOrd⟫; ⟪balanceCode.rename fBal⟫; hp ← bal0; res ← bal1 ]

/-- Compiled path-copying persistent AVL `mSet` routine on `Fin (42 + rOrd)`. -/
def mSetCode {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd) : Code .standard (42 + rOrd) :=
  let root := mSetRootReg rOrd; let zero := mSetZeroReg rOrd; let curPtr := mSetCurPtr rOrd
  let stack := mSetStack rOrd; let found := mSetFound rOrd; let foundNode := mSetFoundNode rOrd
  ram[ curPtr ← root; stack ← zero; found ← zero; foundNode ← zero;
       while zero < curPtr do [ ⟪mSetPhase1Body C⟫ ];
       ⟪mSetPhase2Code cap rOrd⟫;
       while zero < stack do [ ⟪mSetPhase3Body rOrd⟫ ] ]

private theorem mSetPhase1Body_preserves {rOrd : ℕ} (C : OrdCode rOrd)
    {j : Fin (42 + rOrd)} (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) :
    (mSetPhase1Body C).Preserves j := by
  have hj6 : j.val ≤ 6 := by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      simp (discharger := omega) only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] <;> omega
  have hlow : j.val < 42 ∨ 42 + rOrd ≤ j.val := Or.inl (by omega)
  have hne : ∀ k : Fin (42 + rOrd), 7 ≤ k.val → k ≠ j := fun k hk h => by
    rw [← h] at hj6
    omega
  have h0 : j ≠ mSetHpReg rOrd := by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> fin_set
  refine ⟨descendEqCheck_preserves C _ _ _ _ _ _ hlow h0 (hne _ (by fin_set)).symm
      (hne _ (by fin_set)).symm,
    ⟨⟨preserves_op_ge7 hne rfl (by fin_set),
      preserves_op_ge7 hne rfl (by fin_set),
      preserves_op_ge7 hne rfl (by fin_set)⟩,
     ⟨C.callBank_preserves false _ _ _ _ _ hlow h0 (hne _ (by fin_set)).symm,
      ⟨preserves_op_ge7 hne rfl (by fin_set),
       preserves_op_ge7 hne rfl (by fin_set)⟩,
      allocWords_preserves _ _ _ _ ![_, _, _] h0 (hne _ (by fin_set)).symm
        (hne _ (by fin_set)).symm,
      preserves_op_ge7 hne rfl (by fin_set),
      branchReadChild_preserves _ _ _ (hne _ (by fin_set)).symm (hne _ (by fin_set)).symm⟩⟩⟩

private theorem mSetPhase3PopCode_preserves (rOrd : ℕ)
    {j : Fin (42 + rOrd)} (hj6 : j.val ≤ 6)
    (hne : ∀ k : Fin (42 + rOrd), 7 ≤ k.val → k ≠ j) :
    (mSetPhase3PopCode rOrd).Preserves j := by
  have hbal : ∀ a : Fin 24, mSetBalMap rOrd a ≠ j := fun a =>
    (fin_lt_18_ne_bal (by omega) a).symm
  refine ⟨loadRecord_preserves _ _ _ _ (not_loadRecordLocal hj6 (by fin_set) fun i => by
      fin_cases i <;> dsimp <;> fin_set),
    preserves_op_ge7 hne rfl (by fin_set),
    loadRecord_preserves _ _ _ _ (not_loadRecordLocal hj6 (by fin_set) fun i => by
      fin_cases i <;> dsimp <;> fin_set),
    ⟨Code.preserves_op fun h => hbal 6 (Option.some.inj h),
     Code.preserves_op fun h => hbal 7 (Option.some.inj h)⟩,
    Code.preserves_op fun h => hbal 0 (Option.some.inj h),
    Code.preserves_op fun h => hbal 2 (Option.some.inj h),
    Code.preserves_op fun h => hbal 3 (Option.some.inj h)⟩

private theorem mSetPhase23_preserves (cap rOrd : ℕ)
    {j : Fin (42 + rOrd)} (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) :
    (mSetPhase2Code cap rOrd).Preserves j ∧ (mSetPhase3Body rOrd).Preserves j := by
  have hj6 : j.val ≤ 6 := by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      simp (discharger := omega) only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] <;> omega
  have hne : ∀ k : Fin (42 + rOrd), 7 ≤ k.val → k ≠ j := fun k hk h => by
    rw [← h] at hj6
    omega
  have h01 : j ≠ mSetHpReg rOrd ∧ j ≠ mSetResReg rOrd := by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact ⟨(by fin_set), (by fin_set)⟩
  have hbal : ∀ a : Fin 24, mSetBalMap rOrd a ≠ j := fun a =>
    (fin_lt_18_ne_bal (by omega) a).symm
  refine ⟨⟨⟨preserves_op_ge7 hne rfl (by fin_set),
      preserves_op_ge7 hne rfl (by fin_set),
      loadRecord_preserves _ _ _ _
        (not_loadRecordLocal hj6 (by fin_set) fun i => by fin_cases i <;> dsimp <;> fin_set),
      allocWords_preserves _ _ _ _ ![_, _, _, _, _, _] h01.1 h01.2 (hne _ (by fin_set)).symm⟩,
     ⟨readNullableField_preserves _ _ _ _ 5 (hne _ (by fin_set)).symm (hne _ (by fin_set)).symm,
      preserves_op_ge7 hne rfl (by fin_set),
      ⟨⟨preserves_op_ge7 hne rfl (by fin_set),
        preserves_op_ge7 hne rfl (by fin_set),
        allocWords_preserves _ _ _ _ ![_, _, _, _, _, _] h01.1 h01.2 (hne _ (by fin_set)).symm⟩,
       ⟨preserves_op_ge7 hne rfl (by fin_set),
        Code.preserves_op fun h => h01.2 (Option.some.inj h).symm⟩⟩⟩⟩,
    ⟨mSetPhase3PopCode_preserves rOrd hj6 hne,
      Code.preserves_rename_of_forall_ne balanceCode _ j hbal,
      Code.preserves_op fun h => h01.1 (Option.some.inj h).symm,
      Code.preserves_op fun h => h01.2 (Option.some.inj h).symm⟩⟩

/-- `mSetCode cap C` preserves the caller input registers `(root, key, val, zero, one)`. -/
theorem mSet_preserves {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd) :
    (mSetCode cap C).Preserves (mSetRootReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetKeyReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetValReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetZeroReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetOneReg rOrd) := by
  have step : ∀ {j : Fin (42 + rOrd)}, (j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) →
      (mSetCode cap C).Preserves j := fun {j} hj => by
    have hj6 : j.val ≤ 6 := by
      rcases hj with rfl | rfl | rfl | rfl | rfl <;>
        simp (discharger := omega) only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] <;> omega
    have ⟨hp2, hp3⟩ := mSetPhase23_preserves cap rOrd hj
    have hne : ∀ k : Fin (42 + rOrd), 7 ≤ k.val → k ≠ j := fun k hk h => by
      rw [← h] at hj6
      omega
    exact ⟨preserves_op_ge7 hne rfl (by fin_set), preserves_op_ge7 hne rfl (by fin_set),
      preserves_op_ge7 hne rfl (by fin_set), preserves_op_ge7 hne rfl (by fin_set),
      mSetPhase1Body_preserves C hj, hp2, hp3⟩
  exact ⟨step (Or.inl (mSetRootReg_eq rOrd)),
    step (Or.inr (Or.inl (mSetKeyReg_eq rOrd))),
    step (Or.inr (Or.inr (Or.inl (mSetValReg_eq rOrd)))),
    step (Or.inr (Or.inr (Or.inr (Or.inl (mSetZeroReg_eq rOrd))))),
    step (Or.inr (Or.inr (Or.inr (Or.inr (mSetOneReg_eq rOrd)))))⟩

/-- `mSetCode cap C` does not inspect the physical word width `w` when `C.eqCode` and `C.ltCode`
do not. -/
theorem mSet_not_readsWidth {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd)
    (heq : ¬C.eqCode.ReadsWidth) (hlt : ¬C.ltCode.ReadsWidth) :
    ¬(mSetCode cap C).ReadsWidth := by
  have heqB := descendEqCheck_not_readsWidth C (mSetHpReg rOrd) (mSetOneReg rOrd)
    (mSetKeyReg rOrd) (mSetCurPtr rOrd) (mSetTmpL rOrd) (mSetCmp rOrd) (base := 42) heq
  have hltB := C.callBank_not_readsWidth false (mSetHpReg rOrd) (mSetOneReg rOrd)
    (mSetKeyReg rOrd) (mSetTmpL rOrd) (mSetCmp rOrd) (base := 42) hlt
  have hbal : ¬(balanceCode.rename (mSetBalMap rOrd)).ReadsWidth :=
    mt (Code.readsWidth_rename _ _).mp balanceCode_not_readsWidth
  simp [mSetCode, mSetPhase1Body, mSetPhase2Code, mSetPhase3Body, mSetPhase3PopCode, mapTreeSize,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, heqB, hltB, hbal, allocWords_not_readsWidth,
    branchReadChild_not_readsWidth, readNullableField_not_readsWidth, loadRecord_not_readsWidth]

/-- `mSetCode cap C` is deterministic (`rand`-free) when `C.eqCode` and `C.ltCode` are. -/
theorem mSet_isRandFree {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd)
    (heq : C.eqCode.IsRandFree) (hlt : C.ltCode.IsRandFree) :
    (mSetCode cap C).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial,
   ⟨descendEqCheck_isRandFree _ _ _ _ _ _ _ (base := 42) heq,
    ⟨⟨trivial, trivial, trivial⟩,
     ⟨C.callBank_isRandFree false _ _ _ _ _ (base := 42) hlt, ⟨trivial, trivial⟩,
      allocWords_isRandFree .., trivial,
      branchReadChild_isRandFree ..⟩⟩⟩,
   ⟨⟨trivial, trivial, loadRecord_isRandFree .., allocWords_isRandFree ..⟩,
    ⟨readNullableField_isRandFree .., trivial,
     ⟨⟨trivial, trivial, allocWords_isRandFree ..⟩, ⟨trivial, trivial⟩⟩⟩⟩,
   ⟨⟨loadRecord_isRandFree .., trivial, loadRecord_isRandFree .., ⟨trivial, trivial⟩,
     trivial, trivial, trivial⟩,
    Code.isRandFree_rename _ balanceCode_isRandFree, trivial, trivial⟩⟩

/-! ## 2. Private Path Stack Representation and Zipper Helpers -/

private inductive PathStackRep {α β : Type} (w : ℕ) :
    ℕ → (ℕ → ℕ) → (α → ℕ → Prop) → (β → ℕ → Prop) →
    List (MapAVL.ZipperFrame α β) → MapAVL α β → ℕ → Prop
  | nil {hp : ℕ} {mem : ℕ → ℕ} {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} (hole : MapAVL α β) :
      PathStackRep w hp mem Rk Rv [] hole 0
  | cons {hp : ℕ} {mem : ℕ → ℕ} {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop}
      {f : MapAVL.ZipperFrame α β} {rest : List (MapAVL.ZipperFrame α β)}
      {hole : MapAVL α β} {ptr parentPtr tailPtr : ℕ} :
      1 ≤ ptr → ptr + 3 ≤ hp → Fits w ptr →
      (Block.mk ptr 3).Realizes mem ![parentPtr, if f.right then 1 else 0, tailPtr] →
      MapAVL.Rep w hp mem Rk Rv (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling)
        parentPtr →
      PathStackRep w hp mem Rk Rv rest (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling)
        tailPtr →
      PathStackRep w hp mem Rk Rv (f :: rest) hole ptr

private theorem PathStackRep.nil_ptr {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} {hole : MapAVL α β} {ptr : ℕ}
    (h : PathStackRep w hp mem Rk Rv [] hole ptr) : ptr = 0 := by cases h; rfl

private theorem PathStackRep.frame {α β : Type} {w hp hp' : ℕ} {mem mem' : ℕ → ℕ}
    {Rk Rk' : α → ℕ → Prop} {Rv Rv' : β → ℕ → Prop} (hext : PrefixFrame hp hp hp' mem mem')
    (hRk : ∀ a p, Rk a p → Rk' a p) (hRv : ∀ b p, Rv b p → Rv' b p) :
    ∀ {stack : List (MapAVL.ZipperFrame α β)} {hole : MapAVL α β} {ptr : ℕ},
      PathStackRep w hp mem Rk Rv stack hole ptr →
      PathStackRep w hp' mem' Rk' Rv' stack hole ptr
  | _, _, _, .nil hole => .nil hole
  | _, _, _, .cons h1 hbd hfit hcell hpar htl =>
    .cons h1 (hbd.trans hext.le) hfit (hext.realizes_block hbd hcell)
      (hpar.frame hext hRk hRv) (htl.frame hext hRk hRv)

private abbrev MapRepAt {B : Type} {S : SortInterp B} {w : ℕ} (BRep : BaseRepr S w)
    (k v : Ty B) (hp : ℕ) (mem : ℕ → ℕ) (t : MapAVL (k.denote S) (v.denote S))
    (ptr : ℕ) : Prop :=
  MapAVL.Rep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) t ptr

private abbrev StackRepAt {B : Type} {S : SortInterp B} {w : ℕ} (BRep : BaseRepr S w)
    (k v : Ty B) (hp : ℕ) (mem : ℕ → ℕ)
    (stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S)))
    (hole : MapAVL (k.denote S) (v.denote S)) (ptr : ℕ) : Prop :=
  PathStackRep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) stack hole ptr

private theorem PathStackRep.frame_eq {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {k v : Ty B} {hp hp' : ℕ} {mem mem' : ℕ → ℕ} (hext : PrefixFrame hp hp hp' mem mem')
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {hole : MapAVL (k.denote S) (v.denote S)} {ptr ptr' : ℕ} (hptr : ptr' = ptr)
    (h : PathStackRep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) stack hole ptr) :
    PathStackRep w hp' mem' (ValRep BRep hp' mem' k) (ValRep BRep hp' mem' v) stack hole ptr' := by
  rw [hptr]
  exact h.frame hext (fun _ _ => ValRep.frame hext) (fun _ _ => ValRep.frame hext)

private theorem zipper_toList_mkNodeAt {α β : Type} (f : MapAVL.ZipperFrame α β)
    (hole : MapAVL α β) :
    MapAVL.toList (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) =
      if f.right then f.sibling.toList ++ (f.key, f.val) :: hole.toList
      else hole.toList ++ (f.key, f.val) :: f.sibling.toList := by
  cases f.right <;> simp [AVLTree.mkNodeAt, AVLTree.mkNode, MapAVL.toList_node]

section ZipperProps

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O} {k v : Ty B}
  {eqE ltE : Expr O [k, k] .bool}

private theorem zipper_hole_subset {key : k.denote S} :
    ∀ {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
      {hole origRoot : MapAVL (k.denote S) (v.denote S)},
      MapAVL.ZipperValid OI ltE key stack hole origRoot → ∀ p ∈ hole.toList, p ∈ origRoot.toList
  | [], _, _, rfl, _, hp => hp
  | f :: _, hole, _, ⟨_, _, hz⟩, p, hp =>
    zipper_hole_subset hz p (by rw [zipper_toList_mkNodeAt]; cases f.right <;> simp [hp])

private theorem zipper_hole_numNodes_le {key : k.denote S} :
    ∀ {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
      {hole origRoot : MapAVL (k.denote S) (v.denote S)},
      MapAVL.ZipperValid OI ltE key stack hole origRoot → hole.numNodes ≤ origRoot.numNodes
  | [], _, _, rfl => le_rfl
  | f :: _, hole, _, ⟨_, _, hz⟩ => by
    have hle := zipper_hole_numNodes_le hz
    rw [AVLTree.numNodes_mkNodeAt] at hle; omega

private theorem zipper_origRoot_get_eq_none (hord : LawfulMapOrd OI eqE ltE) {key : k.denote S} :
    ∀ {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
      {hole origRoot : MapAVL (k.denote S) (v.denote S)},
      MapAVL.ZipperValid OI ltE key stack hole origRoot →
      hole.get OI eqE ltE key = none → origRoot.get OI eqE ltE key = none
  | [], _, _, rfl, hget => hget
  | f :: _, hole, _, ⟨hpV, hlt, hz⟩, hget => by
    refine zipper_origRoot_get_eq_none hord hz ?_
    rw [MapAVL.Ordered.get_eq_mapLookup hord key hpV.1, zipper_toList_mkNodeAt]
    have hpOrd := hpV.1
    cases hdir : f.right
    · simp only [AVLTree.mkNodeAt, AVLTree.mkNode, hdir, Bool.false_eq_true, ↓reduceIte]
        at hlt hpOrd ⊢
      obtain ⟨hol, _, _, hpk_r⟩ := hpOrd
      have hne := (hord.eq_symm _ _).symm ▸ hord.lt_not_eq hlt
      have hr := mapLookup_eq_none_of_gt hord fun q hq => hord.lt_trans _ _ _ hlt (hpk_r q hq)
      have hl := (MapAVL.Ordered.get_eq_mapLookup hord key hol).symm.trans hget
      simp [mapLookup_append, mapLookup_cons, hl, hne, hr]
    · simp only [AVLTree.mkNodeAt, AVLTree.mkNode, hdir, ↓reduceIte] at hlt hpOrd ⊢
      obtain ⟨_, hor, hl_pk, _⟩ := hpOrd
      have hne := hord.lt_not_eq hlt
      have hl := mapLookup_eq_none_of_lt hord fun q hq => hord.lt_trans _ _ _ (hl_pk q hq) hlt
      have hr := (MapAVL.Ordered.get_eq_mapLookup hord key hor).symm.trans hget
      simp [mapLookup_append, mapLookup_cons, hl, hne, hr]

private theorem zipper_rebuildBalance_keys_mem {key : k.denote S} :
    ∀ {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
      {hole origRoot newHole : MapAVL (k.denote S) (v.denote S)},
      MapAVL.ZipperValid OI ltE key stack hole origRoot →
      (∀ p ∈ newHole.toList, p.1 = key ∨ ∃ q ∈ hole.toList, p.1 = q.1) →
      ∀ p ∈ (MapAVL.rebuildBalance stack newHole).toList,
        p.1 = key ∨ ∃ q ∈ origRoot.toList, p.1 = q.1
  | [], _, _, _, rfl, hnew, p, hp => hnew p hp
  | f :: rest, hole, _, newHole, ⟨_, _, hz⟩, hnew, p, hp => by
    refine zipper_rebuildBalance_keys_mem (stack := rest) hz (fun a ha => ?_) p hp
    rw [MapAVL.toList_balanceAt] at ha
    have hmem : ∀ q ∈ (f.key, f.val) :: f.sibling.toList,
        q ∈ MapAVL.toList (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) :=
      fun q hq => by
        rw [zipper_toList_mkNodeAt]
        cases f.right <;> (rcases List.mem_cons.1 hq with rfl | hq <;> simp [hq])
    cases hdir : f.right <;> simp only [hdir, Bool.false_eq_true, ↓reduceIte,
      List.mem_append, List.mem_cons] at ha
    · rcases ha with ha | rfl | ha
      · rcases hnew a ha with ha1 | ⟨q, hq, haq⟩
        · exact Or.inl ha1
        · exact Or.inr ⟨q, by rw [← hdir, zipper_toList_mkNodeAt, hdir]; simp [hq], haq⟩
      · exact Or.inr ⟨(f.key, f.val), by rw [← hdir]; exact hmem _ List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨a, by rw [← hdir]; exact hmem _ (List.mem_cons_of_mem _ ha), rfl⟩
    · rcases ha with ha | rfl | ha
      · exact Or.inr ⟨a, by rw [← hdir]; exact hmem _ (List.mem_cons_of_mem _ ha), rfl⟩
      · exact Or.inr ⟨(f.key, f.val), by rw [← hdir]; exact hmem _ List.mem_cons_self, rfl⟩
      · rcases hnew a ha with ha1 | ⟨q, hq, haq⟩
        · exact Or.inl ha1
        · exact Or.inr ⟨q, by rw [← hdir, zipper_toList_mkNodeAt, hdir]; simp [hq], haq⟩

private theorem valid_replace_root_key (hord : LawfulMapOrd OI eqE ltE) {key k₀ : k.denote S}
    (val v₀ : v.denote S) {h₀ : ℕ} {l₀ r₀ : MapAVL (k.denote S) (v.denote S)}
    (hv : MapAVL.Valid OI ltE (.node (k₀, v₀) h₀ l₀ r₀))
    (heq : eqE.eval OI (.cons k₀ (.cons key .nil)) = true) :
    MapAVL.Valid OI ltE (.node (key, val) h₀ l₀ r₀) ∧
      (∀ z, MapAVL.get OI eqE ltE z (.node (key, val) h₀ l₀ r₀) =
        if eqE.eval OI (.cons z (.cons key .nil)) then some val
        else MapAVL.get OI eqE ltE z (.node (k₀, v₀) h₀ l₀ r₀)) := by
  obtain ⟨⟨hol, hor, hl, hr⟩, hhc, hbal⟩ := hv
  refine ⟨⟨⟨hol, hor, fun p hp => (hord.lt_congr_right p.1 k₀ key heq) ▸ hl p hp,
      fun p hp => (hord.lt_congr_left k₀ key p.1 heq) ▸ hr p hp⟩, hhc, hbal⟩, fun z => ?_⟩
  have heqZ : eqE.eval OI (.cons key (.cons z .nil)) = eqE.eval OI (.cons z (.cons key .nil)) :=
    hord.eq_symm _ _
  have heqK : eqE.eval OI (.cons k₀ (.cons z .nil)) = eqE.eval OI (.cons z (.cons key .nil)) := by
    rw [hord.eq_symm k₀ z]
    exact Bool.eq_iff_iff.2 ⟨fun h => hord.eq_trans _ _ _ h heq,
      fun h => hord.eq_trans _ _ _ h ((hord.eq_symm _ _).trans heq)⟩
  have hltZ : ltE.eval OI (.cons z (.cons key .nil)) = ltE.eval OI (.cons z (.cons k₀ .nil)) :=
    (hord.lt_congr_right z k₀ key heq).symm
  by_cases hc : eqE.eval OI (.cons z (.cons key .nil)) = true <;>
    simp only [MapAVL.get, heqZ, heqK, hltZ, hc, ↓reduceIte, Bool.false_eq_true]

end ZipperProps

/-! ## 3. Phase 1: Binary-Search Descent and Path Stack Construction -/

section Phase1

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O} {w rOrd W : ℕ}
  {BRep : BaseRepr S w} {k v : Ty B} {eqE ltE : Expr O [k, k] .bool}

private theorem mSetPhase1_push_step (key : k.denote S) (dirBit : Bool)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hone : x.regs 6 = 1) (hSpace : Fits w (x.regs 0 + 3))
    (hdir : x.regs 13 = if dirBit then 1 else 0)
    (hlt : if dirBit then ltE.eval OI (.cons k₀ (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons k₀ .nil)) = true)
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hcurRep : MapRepAt BRep k v (x.regs 0) x.mem (.node (k₀, v₀) h l r) (x.regs 8))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem stack (.node (k₀, v₀) h l r) (x.regs 9)) :
    let hp := mSetHpReg rOrd
    let one := mSetOneReg rOrd
    let cur := mSetCur rOrd
    let curPtr := mSetCurPtr rOrd
    let stackR := mSetStack rOrd
    let dir := mSetDir rOrd
    let tmpR := mSetTmpR rOrd
    let frame : MapAVL.ZipperFrame (k.denote S) (v.denote S) :=
      ⟨k₀, v₀, dirBit, if dirBit then l else r⟩
    let next := if dirBit then r else l
    ∃ x₂, Exec w (ram[ ⟪allocWords hp tmpR cur one ![curPtr, dir, stackR]⟫; stackR ← tmpR ])
        x x₂ 10 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (x₂.regs 0) x.mem x₂.mem ∧
      x₂.regs 0 = x.regs 0 + 3 ∧ x₂.regs 8 = x.regs 8 ∧ x₂.regs 13 = x.regs 13 ∧
      MapAVL.ZipperValid OI ltE key (frame :: stack) next origRoot ∧
      StackRepAt BRep k v (x₂.regs 0) x₂.mem (frame :: stack) next (x₂.regs 9) ∧
      MapRepAt BRep k v (x₂.regs 0) x₂.mem (.node (k₀, v₀) h l r) (x₂.regs 8) ∧
      ∀ j : Fin (42 + rOrd), j ≠ 0 → j ≠ 7 → j ≠ 9 → j ≠ 15 → x₂.regs j = x.regs j := by
  have hcur' := hcurRep
  cases hcur' with
  | node hptr_pos hptr_bd hptr_fit _ _ _ hcell _ _ hlRep hrRep =>
    obtain ⟨x₁, hx₁, hx₁tr, hx₁hp, -, hext₁, hcell₁, hx₁r⟩ :=
      allocWords_exec (mSetHpReg rOrd) (mSetTmpR rOrd) (mSetCur rOrd) (mSetOneReg rOrd)
        ![mSetCurPtr rOrd, mSetDir rOrd, mSetStack rOrd] x (by fin_set)
        (fun i => by fin_cases i <;> dsimp <;> fin_set) (by fin_set) (by fin_set) (by fin_set)
        (by fin_set) (by rw [mSetOneReg_eq]; exact hone) (by rw [mSetHpReg_eq]; exact hSpace)
    rw [mSetTmpR_eq] at hx₁tr
    rw [mSetHpReg_eq] at hx₁hp hext₁ hx₁tr
    set x₂ := x₁.set (mSetStack rOrd) (x₁.regs (mSetTmpR rOrd))
    have hx₂0 : x₂.regs 0 = x.regs 0 + 3 := by simp [x₂, hx₁hp]
    have hx₂k : ∀ j : Fin (42 + rOrd), j ≠ 0 → j ≠ 7 → j ≠ 9 → j ≠ 15 → x₂.regs j = x.regs j :=
      fun j j0 j7 j9 j15 => by
        rw [Data.set_regs, Function.update_of_ne (by fin_set : j ≠ mSetStack rOrd)]
        exact hx₁r j (by rwa [mSetHpReg_eq]) (by rwa [mSetTmpR_eq]) (by rwa [mSetCur_eq])
    have hx₂9 : x₂.regs 9 = x.regs 0 := by
      simp [x₂, mSetStack_eq, mSetTmpR_eq, hx₁tr]
    have hpar : AVLTree.mkNodeAt dirBit (k₀, v₀) (if dirBit then r else l)
        (if dirBit then l else r) = .node (k₀, v₀) h l r := by
      obtain ⟨rfl, _⟩ := hcurV.2.1
      cases dirBit <;> simp [AVLTree.mkNodeAt, AVLTree.mkNode]
    have hx₁ext : PrefixFrame (x.regs 0) (x.regs 0) (x₂.regs 0) x.mem x₂.mem := by
      rw [hx₂0, ← hx₁hp]
      exact hext₁
    have hparR := MapAVL.Rep.frame_eq hx₁ext
      (hx₂k 8 (by fin_set) (by fin_set) (by fin_set) (by fin_set)) hcurRep
    have harr : (fun i : Fin 3 => x.regs (![8, 13, 9] i)) =
        ![x.regs 8, if dirBit then 1 else 0, x.regs 9] := by
      funext i
      fin_cases i <;> simp [hdir]
    rw [mSetCurPtr_eq, mSetDir_eq, mSetStack_eq, mSetTmpR_eq, hx₁tr, harr, ← hx₂9] at hcell₁
    refine ⟨x₂, hx₁.seq Exec.copy, hx₁ext, hx₂0,
      hx₂k 8 (by fin_set) (by fin_set) (by fin_set) (by fin_set),
      hx₂k 13 (by fin_set) (by fin_set) (by fin_set) (by fin_set),
      ⟨by simpa only [hpar] using hcurV, hlt, by simpa only [hpar] using hz⟩, ?_, hparR, hx₂k⟩
    refine .cons (by rw [hx₂9]; exact hpos) (by rw [hx₂9, hx₂0])
      (hSpace.of_le (by omega)) hcell₁
      (by
        dsimp only
        rw [hpar]
        exact MapAVL.Rep.frame_eq hx₁ext rfl hcurRep)
      ?_
    rw [hpar]
    exact hstk.frame_eq hx₁ext rfl

private theorem mSetPhase1_push_alloc (key : k.denote S) (dirBit : Bool)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1)
    (hSpace : Fits w (x.regs 0 + 3)) (hdir : x.regs 13 = if dirBit then 1 else 0)
    (hlt : if dirBit then ltE.eval OI (.cons k₀ (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons k₀ .nil)) = true)
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hcurRep : MapRepAt BRep k v (x.regs 0) x.mem (.node (k₀, v₀) h l r) (x.regs 8))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem stack (.node (k₀, v₀) h l r) (x.regs 9)) :
    let hp := mSetHpReg rOrd
    let zero := mSetZeroReg rOrd
    let one := mSetOneReg rOrd
    let cur := mSetCur rOrd
    let curPtr := mSetCurPtr rOrd
    let stackR := mSetStack rOrd
    let dir := mSetDir rOrd
    let tmpR := mSetTmpR rOrd
    let seg : Code .standard (42 + rOrd) := ram[
      ⟪allocWords hp tmpR cur one ![curPtr, dir, stackR]⟫; stackR ← tmpR;
      ⟪branchReadChild (.eq dir zero) curPtr cur⟫ ]
    let frame : MapAVL.ZipperFrame (k.denote S) (v.denote S) :=
      ⟨k₀, v₀, dirBit, if dirBit then l else r⟩
    let next := if dirBit then r else l
    ∃ y, ExecWithin w seg x y 15 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧ y.regs 0 = x.regs 0 + 3 ∧
      MapAVL.ZipperValid OI ltE key (frame :: stack) next origRoot ∧
      StackRepAt BRep k v (y.regs 0) y.mem (frame :: stack) next (y.regs 9) ∧
      MapRepAt BRep k v (y.regs 0) y.mem next (y.regs 8) ∧
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 10 →
        y.regs j = x.regs j := by
  obtain ⟨x₂, hx₂, hext₂, hx₂0, -, hx₂13, hz', hstk', hparR, hx₂k⟩ :=
    mSetPhase1_push_step key dirBit x hpos hone hSpace hdir hlt hz hcurV hcurRep hstk
  have hx₂5 := (hx₂k 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hzero
  have hx₂13' : x₂.regs 13 = if dirBit then 1 else 0 := hx₂13.trans hdir
  have hcond : if !dirBit then Cond.Holds (.eq (mSetDir rOrd) (mSetZeroReg rOrd)) x₂
      else ¬Cond.Holds (.eq (mSetDir rOrd) (mSetZeroReg rOrd)) x₂ := by
    cases dirBit <;> simp [Cond.Holds, mSetDir_eq, mSetZeroReg_eq, hx₂13', hx₂5]
  obtain ⟨y, hy, hym, hy0, hnext, hyk⟩ := branchReadChild_execWithin
    (.eq (mSetDir rOrd) (mSetZeroReg rOrd)) (mSetHpReg rOrd) (mSetCurPtr rOrd) (mSetCur rOrd)
    (!dirBit) x₂ (by fin_set) (by fin_set) (by fin_set)
    (by rw [mSetHpReg_eq, hx₂0]; exact hSpace) hcond
    (by rw [mSetHpReg_eq, mSetCurPtr_eq]; exact hparR)
  rw [mSetHpReg_eq] at hy0 hnext
  rw [mSetCurPtr_eq] at hnext
  have hy0' : y.regs 0 = x.regs 0 + 3 := hy0.trans hx₂0
  have hchildEq : (if !dirBit then l else r) = (if dirBit then r else l) := by
    cases dirBit <;> rfl
  rw [hchildEq] at hnext
  have hextFin : PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem := by
    simpa only [hym, hy0', hx₂0] using hext₂
  refine ⟨y, by simpa only [ExecWithin.seq_assoc] using (hx₂.within.seq hy).mono (by omega),
    hextFin, hy0', hz', ?_, hnext, fun j hj => ?_⟩
  · rw [hyk 9 (by fin_set) (by fin_set), hym, hy0]
    exact hstk'
  · have hj' : j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 0 ∧ j ≠ 9 ∧ j ≠ 15 := by
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set), (by fin_set)⟩
    exact (hyk j (by rw [mSetCurPtr_eq]; exact hj'.2.1) (by rw [mSetCur_eq]; exact hj'.1)).trans
      (hx₂k j hj'.2.2.1 hj'.1 hj'.2.2.2.1 hj'.2.2.2.2)

private theorem mSetPhase1_dir_branch {rOrd w : ℕ} (hltBool : Bool) (x₃ : Data (42 + rOrd))
    (hzero : x₃.regs 5 = 0) (hone : x₃.regs 6 = 1)
    (hcmp₃ : x₃.regs 12 = if hltBool then 1 else 0) :
    let dirBit := !hltBool
    let x₄ := x₃.set (mSetDir rOrd) (if dirBit then 1 else 0)
    ExecWithin (B := .standard) w (Code.branch (.eq (mSetCmp rOrd) (mSetOneReg rOrd))
      (.op (.copy (mSetDir rOrd) (mSetZeroReg rOrd)))
      (.op (.copy (mSetDir rOrd) (mSetOneReg rOrd)))) x₃ x₄ 3 := by
  intro dirBit x₄
  cases hltBool
  · have hne : ¬Cond.Holds (.eq (mSetCmp rOrd) (mSetOneReg rOrd)) x₃ := by
      simp [Cond.Holds, mSetCmp_eq, mSetOneReg_eq, hcmp₃, hone]
    have hx₄eq : x₃.set (mSetDir rOrd) (x₃.regs (mSetOneReg rOrd)) = x₄ := by
      simp [x₄, dirBit, mSetOneReg_eq, hone]
    exact (by rw [← hx₄eq]; exact Exec.copy : Exec (B := .standard) w _ x₃ x₄ 1).within.branch_neg
      hne
  · have hc : Cond.Holds (.eq (mSetCmp rOrd) (mSetOneReg rOrd)) x₃ := by
      simp [Cond.Holds, mSetCmp_eq, mSetOneReg_eq, hcmp₃, hone]
    have hx₄eq : x₃.set (mSetDir rOrd) (x₃.regs (mSetZeroReg rOrd)) = x₄ := by
      simp [x₄, dirBit, mSetZeroReg_eq, hzero]
    exact ((by rw [← hx₄eq]; exact Exec.copy : Exec (B := .standard) w _ x₃ x₄ 1).within.branch_pos
      hc).mono (by omega)

private theorem mSetPhase1_step_ne (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x₂ : Data (42 + rOrd))
    (hpos : 1 ≤ x₂.regs 0) (hzero : x₂.regs 5 = 0) (hone : x₂.regs 6 = 1)
    (hW : W + max eqE.cost ltE.cost ≤ w) (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x₂.regs 0 + R.ltSpace + 3))
    (heqf : eqE.eval OI (.cons k₀ (.cons key .nil)) = false)
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hk0Rep : ValRep BRep (x₂.regs 0) x₂.mem k k₀ (x₂.regs 14))
    (hcurRep : MapRepAt BRep k v (x₂.regs 0) x₂.mem (.node (k₀, v₀) h l r) (x₂.regs 8))
    (hstk : StackRepAt BRep k v (x₂.regs 0) x₂.mem stack (.node (k₀, v₀) h l r) (x₂.regs 9)) :
    let hp := mSetHpReg rOrd
    let keyR := mSetKeyReg rOrd
    let zero := mSetZeroReg rOrd
    let one := mSetOneReg rOrd
    let cur := mSetCur rOrd
    let curPtr := mSetCurPtr rOrd
    let stackR := mSetStack rOrd
    let cmp := mSetCmp rOrd
    let dir := mSetDir rOrd
    let tmpL := mSetTmpL rOrd
    let tmpR := mSetTmpR rOrd
    let body : Code .standard (42 + rOrd) := ram[
      ⟪R.toOrdCode.callBank (base := 42) false hp one keyR tmpL cmp⟫;
      if cmp = one then [ dir ← zero ] else [ dir ← one ];
      ⟪allocWords hp tmpR cur one ![curPtr, dir, stackR]⟫; stackR ← tmpR;
      ⟪branchReadChild (.eq dir zero) curPtr cur⟫ ]
    let dirBit := !ltE.eval OI (.cons key (.cons k₀ .nil))
    let frame : MapAVL.ZipperFrame (k.denote S) (v.denote S) :=
      ⟨k₀, v₀, dirBit, if dirBit then l else r⟩
    ∃ y, ExecWithin w body x₂ y (R.ltTime + 24) ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      y.regs 0 ≤ x₂.regs 0 + R.ltSpace + 3 ∧
      MapAVL.ZipperValid OI ltE key (frame :: stack) (if dirBit then r else l) origRoot ∧
      StackRepAt BRep k v (y.regs 0) y.mem (frame :: stack) (if dirBit then r else l) (y.regs 9) ∧
      MapRepAt BRep k v (y.regs 0) y.mem (if dirBit then r else l) (y.regs 8) ∧
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 10 →
        y.regs j = x₂.regs j := by
  obtain ⟨x₃, hx₃, hext₃, hsp₃, hcmp₃, hcur₃, hx₃keep⟩ := descendLtCheck_execWithin R
    (mSetHpReg rOrd) (mSetOneReg rOrd) (mSetKeyReg rOrd) (mSetCurPtr rOrd) (mSetTmpL rOrd)
    (mSetCmp rOrd) key x₂ (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set) (by fin_set) (by fin_set) (mSetHpReg_eq rOrd ▸ hpos) (mSetOneReg_eq rOrd ▸ hone)
    (Nat.le_trans (Nat.add_le_add_left (le_max_right _ _) _) hW) hkFits hk0Fits
    (mSetHpReg_eq rOrd ▸ hSpace.of_le (by omega))
    (mSetHpReg_eq rOrd ▸ mSetKeyReg_eq rOrd ▸ hkeyRep)
    (mSetHpReg_eq rOrd ▸ mSetTmpL_eq rOrd ▸ hk0Rep)
    (mSetHpReg_eq rOrd ▸ mSetCurPtr_eq rOrd ▸ hcurRep)
  rw [mSetHpReg_eq] at hext₃ hsp₃ hcur₃
  rw [mSetCurPtr_eq] at hcur₃
  rw [mSetCmp_eq] at hcmp₃
  have hkeep₃ : ∀ j : Fin (42 + rOrd), j.val < 42 → j ≠ 0 → j ≠ 12 → x₃.regs j = x₂.regs j :=
    fun j hj j0 j12 => hx₃keep j hj (by rwa [mSetHpReg_eq]) (by rwa [mSetCmp_eq])
  have hx₃5 := (hkeep₃ 5 (by fin_set) (by fin_set) (by fin_set)).trans hzero
  have hx₃6 := (hkeep₃ 6 (by fin_set) (by fin_set) (by fin_set)).trans hone
  have hdirCond : if !ltE.eval OI (.cons key (.cons k₀ .nil)) then
      ltE.eval OI (.cons k₀ (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons k₀ .nil)) = true := by
    cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil))
    · rcases hord.trichotomy key k₀ with h1 | h1 | h1
      · exact absurd h1 (by simp [hlt])
      · exact absurd ((hord.eq_symm _ _).trans h1) (by simp [heqf])
      · exact h1
    · rfl
  let dirBit := !ltE.eval OI (.cons key (.cons k₀ .nil))
  set x₄ := x₃.set (mSetDir rOrd) (if dirBit then 1 else 0)
  have hx₄r : ∀ j : Fin (42 + rOrd), j ≠ 13 → x₄.regs j = x₃.regs j := fun j hj => by
    simp [x₄, mSetDir_eq, Function.update_of_ne hj]
  have hx₄0 : x₄.regs 0 = x₃.regs 0 := hx₄r 0 (by fin_set)
  obtain ⟨y, hy, hext₄, hy0, hz', hstk', hnext, hykeep⟩ := mSetPhase1_push_alloc key dirBit x₄
    (hx₄0 ▸ hext₃.le.trans' hpos) ((hx₄r 5 (by fin_set)).trans hx₃5)
    ((hx₄r 6 (by fin_set)).trans hx₃6) (by rw [hx₄0]; exact hSpace.of_le (by omega))
    (by simp [x₄, mSetDir_eq]) hdirCond hz hcurV
    (by simpa only [hx₄0, show x₄.mem = x₃.mem from rfl, hx₄r 8 (by fin_set)] using hcur₃)
    (by
      rw [hx₄0, hx₄r 9 (by fin_set), hkeep₃ 9 (by fin_set) (by fin_set) (by fin_set)]
      exact hstk.frame_eq hext₃ rfl)
  have hx₄_dir := mSetPhase1_dir_branch (rOrd := rOrd) (w := w)
    (ltE.eval OI (.cons key (.cons k₀ .nil))) x₃ hx₃5 hx₃6 hcmp₃
  refine ⟨y, by simpa only [ExecWithin.seq_assoc] using (hx₃.seq (hx₄_dir.seq hy)).mono (by omega),
    by simpa only [hx₄0, show x₄.mem = x₃.mem from rfl] using hext₃.trans_frontier hext₄,
    by omega, hz', hstk', hnext, fun j hj => ?_⟩
  have hj' : j.val < 42 ∧ j ≠ 0 ∧ j ≠ 12 ∧ j ≠ 13 := by
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by fin_set, (by fin_set), (by fin_set), (by fin_set)⟩
  exact (hykeep j hj).trans ((hx₄r j hj'.2.2.2).trans (hkeep₃ j hj'.1 hj'.2.1 hj'.2.2.1))

private theorem mSetPhase1_step_eqCheck (R : OrdRealization OI BRep eqE ltE rOrd)
    (key : k.denote S) {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ}
    {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hone : x.regs 6 = 1) (hW : W + max eqE.cost ltE.cost ≤ w)
    (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀) (hSpace : Fits w (x.regs 0 + R.eqSpace))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hcurRep : MapRepAt BRep k v (x.regs 0) x.mem (.node (k₀, v₀) h l r) (x.regs 8))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem stack (.node (k₀, v₀) h l r) (x.regs 9)) :
    let hp := mSetHpReg rOrd
    let keyR := mSetKeyReg rOrd
    let one := mSetOneReg rOrd
    let cmp := mSetCmp rOrd
    let tmpL := mSetTmpL rOrd
    let curPtr := mSetCurPtr rOrd
    ∃ x₂, ExecWithin w (descendEqCheckCode R.toOrdCode (base := 42) hp one keyR curPtr tmpL cmp)
        x x₂ (R.eqTime + 7) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (x₂.regs 0) x.mem x₂.mem ∧
      x₂.regs 0 ≤ x.regs 0 + R.eqSpace ∧
      x₂.regs 12 = (if eqE.eval OI (.cons k₀ (.cons key .nil)) then 1 else 0) ∧
      ValRep BRep (x₂.regs 0) x₂.mem k k₀ (x₂.regs 14) ∧
      MapRepAt BRep k v (x₂.regs 0) x₂.mem (.node (k₀, v₀) h l r) (x₂.regs 8) ∧
      StackRepAt BRep k v (x₂.regs 0) x₂.mem stack (.node (k₀, v₀) h l r) (x₂.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j.val < 42 → j ≠ 0 → j ≠ 12 → j ≠ 14 → x₂.regs j = x.regs j := by
  obtain ⟨x₂, hx₂, hext₂, hsp₂, hcmp₂, hk0₂, hcur₂, hkeep₂⟩ := descendEqCheck_execWithin R
    (mSetHpReg rOrd) (mSetOneReg rOrd) (mSetKeyReg rOrd) (mSetCurPtr rOrd) (mSetTmpL rOrd)
    (mSetCmp rOrd) key x (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set) (mSetHpReg_eq rOrd ▸ hpos) (mSetOneReg_eq rOrd ▸ hone)
    (Nat.le_trans (Nat.add_le_add_left (le_max_left _ _) _) hW) hkFits hk0Fits
    (mSetHpReg_eq rOrd ▸ hSpace) (mSetHpReg_eq rOrd ▸ mSetKeyReg_eq rOrd ▸ hkeyRep)
    (mSetHpReg_eq rOrd ▸ mSetCurPtr_eq rOrd ▸ hcurRep)
  rw [mSetHpReg_eq] at hext₂ hsp₂ hk0₂ hcur₂
  rw [mSetCmp_eq] at hcmp₂
  rw [mSetTmpL_eq] at hk0₂
  rw [mSetCurPtr_eq] at hcur₂
  have hkeep₂' : ∀ j : Fin (42 + rOrd), j.val < 42 → j ≠ 0 → j ≠ 12 → j ≠ 14 →
      x₂.regs j = x.regs j := fun j hj j0 j12 j14 =>
    hkeep₂ j hj (by rwa [mSetHpReg_eq]) (by rwa [mSetCmp_eq]) (by rwa [mSetTmpL_eq])
  exact ⟨x₂, hx₂, hext₂, hsp₂, hcmp₂, hk0₂, hcur₂,
    by rw [hkeep₂' 9 (by fin_set) (by fin_set) (by fin_set) (by fin_set)]
       exact hstk.frame_eq hext₂ rfl, hkeep₂'⟩

private theorem mSetPhase1_step_found {rOrd w : ℕ} (x₂ : Data (42 + rOrd))
    (hzero : x₂.regs 5 = 0) (hone : x₂.regs 6 = 1) :
    let zero := mSetZeroReg rOrd
    let one := mSetOneReg rOrd
    let curPtr := mSetCurPtr rOrd
    let found := mSetFound rOrd
    let foundNode := mSetFoundNode rOrd
    ∃ x₃, Exec (B := .standard) w ram[ found ← one; foundNode ← curPtr; curPtr ← zero ] x₂ x₃ 3 ∧
      x₃.mem = x₂.mem ∧ x₃.regs 10 = 1 ∧ x₃.regs 8 = 0 ∧ x₃.regs 11 = x₂.regs 8 ∧
      ∀ j : Fin (42 + rOrd), j ≠ 8 → j ≠ 10 → j ≠ 11 → x₃.regs j = x₂.regs j := by
  set x₃a := x₂.set (mSetFound rOrd) (x₂.regs (mSetOneReg rOrd))
  set x₃b := x₃a.set (mSetFoundNode rOrd) (x₃a.regs (mSetCurPtr rOrd))
  set x₃ := x₃b.set (mSetCurPtr rOrd) (x₃b.regs (mSetZeroReg rOrd))
  have hx₃r : ∀ j : Fin (42 + rOrd), j ≠ 8 → j ≠ 10 → j ≠ 11 → x₃.regs j = x₂.regs j :=
    fun j j8 j10 j11 => by
      simp [x₃, x₃b, x₃a, mSetCurPtr_eq, mSetFound_eq, mSetFoundNode_eq,
        Function.update_of_ne j8, Function.update_of_ne j11, Function.update_of_ne j10]
  have hx₃10 : x₃.regs 10 = 1 := by
    simp [x₃, x₃b, x₃a, mSetOneReg_eq, mSetCurPtr_eq, mSetFound_eq, mSetFoundNode_eq, hone,
      Function.update_of_ne (by fin_set : (10 : Fin (42 + rOrd)) ≠ 8),
      Function.update_of_ne (by fin_set : (10 : Fin (42 + rOrd)) ≠ 11)]
  have hx₃11 : x₃.regs 11 = x₂.regs 8 := by
    simp [x₃, x₃b, x₃a, mSetCurPtr_eq, mSetFound_eq, mSetFoundNode_eq,
      Function.update_of_ne (by fin_set : (11 : Fin (42 + rOrd)) ≠ 8),
      Function.update_of_ne (by fin_set : (8 : Fin (42 + rOrd)) ≠ 10)]
  have hx₃8 : x₃.regs 8 = 0 := by
    simp [x₃, mSetCurPtr_eq, x₃b, x₃a, mSetZeroReg_eq, mSetFound_eq, mSetFoundNode_eq, hzero,
      Function.update_of_ne (by fin_set : (5 : Fin (42 + rOrd)) ≠ 11),
      Function.update_of_ne (by fin_set : (5 : Fin (42 + rOrd)) ≠ 10)]
  exact ⟨x₃, Exec.copy.seq (Exec.copy.seq Exec.copy), rfl, hx₃10, hx₃8, hx₃11, hx₃r⟩

private theorem mSetPhase1_step (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1)
    (hW : W + max eqE.cost ltE.cost ≤ w) (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x.regs 0 + R.eqSpace + R.ltSpace + 3))
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hcurRep : MapRepAt BRep k v (x.regs 0) x.mem (.node (k₀, v₀) h l r) (x.regs 8))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem stack (.node (k₀, v₀) h l r) (x.regs 9)) :
    ∃ y, ExecWithin w (mSetPhase1Body R.toOrdCode) x y (R.eqTime + R.ltTime + 33) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + R.eqSpace + R.ltSpace + 3 ∧
      (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j) ∧
      (if eqE.eval OI (.cons k₀ (.cons key .nil)) then
        y.regs 10 = 1 ∧ y.regs 8 = 0 ∧ y.regs 11 = x.regs 8 ∧
        MapRepAt BRep k v (y.regs 0) y.mem (.node (k₀, v₀) h l r) (y.regs 11) ∧
        StackRepAt BRep k v (y.regs 0) y.mem stack (.node (k₀, v₀) h l r) (y.regs 9)
      else
        let dirBit := !ltE.eval OI (.cons key (.cons k₀ .nil))
        let frame : MapAVL.ZipperFrame (k.denote S) (v.denote S) :=
          ⟨k₀, v₀, dirBit, if dirBit then l else r⟩
        y.regs 10 = x.regs 10 ∧
        MapAVL.ZipperValid OI ltE key (frame :: stack) (if dirBit then r else l) origRoot ∧
        StackRepAt BRep k v (y.regs 0) y.mem (frame :: stack) (if dirBit then r else l) (y.regs 9) ∧
        MapRepAt BRep k v (y.regs 0) y.mem (if dirBit then r else l) (y.regs 8)) := by
  obtain ⟨x₂, hx₂, hext₂, hsp₂, hcmp₂, hk0₂, hcur₂, hstk₂, hkeep₂⟩ := mSetPhase1_step_eqCheck R
    key x hpos hone hW hkFits hk0Fits (hSpace.of_le (by omega)) hkeyRep hcurRep hstk
  have hx₂5 := (hkeep₂ 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hzero
  have hx₂6 := (hkeep₂ 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hone
  cases heq : eqE.eval OI (.cons k₀ (.cons key .nil))
  · obtain ⟨y, hy, hext₃, hsp₃, hz', hstk', hnext, hykeep⟩ := mSetPhase1_step_ne R hord key x₂
      (hext₂.le.trans' hpos) hx₂5 hx₂6 hW hkFits hk0Fits (hSpace.of_le (by omega)) heq hz hcurV
      (ValRep.frame_eq hext₂ (hkeep₂ 3 (by fin_set) (by fin_set) (by fin_set) (by fin_set))
        hkeyRep)
      hk0₂ hcur₂ hstk₂
    have hnc : ¬Cond.Holds (.eq (mSetCmp rOrd) (mSetOneReg rOrd)) x₂ := by
      simp [Cond.Holds, mSetCmp_eq, mSetOneReg_eq, hcmp₂, heq, hx₂6]
    refine ⟨y, by simpa only [mSetPhase1Body] using (hx₂.seq (hy.branch_neg hnc)).mono (by omega),
      hext₂.trans_frontier hext₃, by omega, fun j hj => ?_, ?_⟩
    · have hj' : j.val < 42 ∧ j ≠ 0 ∧ j ≠ 12 ∧ j ≠ 14 := by
        rcases hj with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set)⟩
      exact (hykeep j (by rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp)).trans
        (hkeep₂ j hj'.1 hj'.2.1 hj'.2.2.1 hj'.2.2.2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨(hykeep 10 (by simp)).trans
        (hkeep₂ 10 (by fin_set) (by fin_set) (by fin_set) (by fin_set)), hz', hstk', hnext⟩
  · obtain ⟨x₃, hx₃, hx₃m, hx₃10, hx₃8, hx₃11, hx₃r⟩ := mSetPhase1_step_found x₂ hx₂5 hx₂6
    have hc : Cond.Holds (.eq (mSetCmp rOrd) (mSetOneReg rOrd)) x₂ := by
      simp [Cond.Holds, mSetCmp_eq, mSetOneReg_eq, hcmp₂, heq, hx₂6]
    have hx₃0 := hx₃r 0 (by fin_set) (by fin_set) (by fin_set)
    have hx₃11' : x₃.regs 11 = x.regs 8 :=
      hx₃11.trans (hkeep₂ 8 (by fin_set) (by fin_set) (by fin_set) (by fin_set))
    refine ⟨x₃, by simpa only [mSetPhase1Body] using
        (hx₂.seq (hx₃.within.branch_pos hc)).mono (by omega),
      by simpa only [hx₃0, hx₃m] using hext₂, by rw [hx₃0]; omega, fun j hj => ?_, ?_⟩
    · have hj' : j.val < 42 ∧ j ≠ 0 ∧ j ≠ 8 ∧ j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 14 := by
        rcases hj with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set), (by fin_set),
            (by fin_set), (by fin_set)⟩
      exact (hx₃r j hj'.2.2.1 hj'.2.2.2.1 hj'.2.2.2.2.1).trans
        (hkeep₂ j hj'.1 hj'.2.1 hj'.2.2.2.2.2.1 hj'.2.2.2.2.2.2)
    · simp only [↓reduceIte, hx₃0, hx₃m]
      refine ⟨hx₃10, hx₃8, hx₃11', by rw [hx₃11]; exact hcur₂, ?_⟩
      rw [hx₃r 9 (by fin_set) (by fin_set) (by fin_set)]
      exact hstk₂

private theorem mSetPhase1_loop_child (dirBit : Bool) {k₀ : k.denote S} {v₀ : v.denote S}
    {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    (hV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hkeys : ∀ p ∈ MapAVL.toList (.node (k₀, v₀) h l r), k.Fits S W p.1) :
    let child := if dirBit then r else l
    child.cachedHeight + 1 ≤ h ∧ MapAVL.Valid OI ltE child ∧
      (∀ p ∈ child.toList, k.Fits S W p.1) := by
  obtain ⟨hhc, hhcL, hhcR⟩ := hV.2.1
  cases dirBit <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨by omega, ⟨hV.1.1, hhcL, hV.2.2.2.2.1⟩, fun p hp => ?_⟩
    exact hkeys p (by rw [MapAVL.toList_node]; exact List.mem_append.2 (Or.inl hp))
  · refine ⟨by omega, ⟨hV.1.2.1, hhcR, hV.2.2.2.2.2⟩, fun p hp => ?_⟩
    exact hkeys p (by
      rw [MapAVL.toList_node]
      exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hp)))

private theorem le_add_cons_length {α : Type} {x : α} {xs : List α} {n c h : ℕ}
    (hn : n ≤ c + (x :: xs).length) (hc : c + 1 ≤ h) : n ≤ h + xs.length := by
  rw [List.length_cons] at hn
  omega

private theorem mSetPhase1_loop_hit {rOrd : ℕ} (C : OrdCode rOrd)
    {x x₁ : Data (42 + rOrd)} {T : ℕ}
    (hcond : Cond.Holds (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd)) x)
    (hx₁ : ExecWithin w (mSetPhase1Body C) x x₁ T)
    (hx₁5 : x₁.regs 5 = 0) (hx₁8 : x₁.regs 8 = 0) :
    ExecWithin w (.loop (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd)) (mSetPhase1Body C)) x x₁
      (T + 4) := by
  have hcondExit : ¬Cond.Holds (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd)) x₁ := by
    simp [Cond.Holds, mSetZeroReg_eq, mSetCurPtr_eq, hx₁5, hx₁8]
  exact ExecWithin.loop_iter hcond hx₁ (ExecWithin.loop_exit hcondExit)

private theorem mSetPhase1_loop (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S) :
    ∀ (t : MapAVL (k.denote S) (v.denote S))
      {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
      {origRoot : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd)),
      1 ≤ x.regs 0 → x.regs 5 = 0 → x.regs 6 = 1 → x.regs 10 = 0 →
      W + max eqE.cost ltE.cost ≤ w → k.Fits S W key → (∀ p ∈ t.toList, k.Fits S W p.1) →
      MapAVL.ZipperValid OI ltE key stack t origRoot → MapAVL.Valid OI ltE t →
      Fits w (x.regs 0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3)) →
      ValRep BRep (x.regs 0) x.mem k key (x.regs 3) →
      MapRepAt BRep k v (x.regs 0) x.mem t (x.regs 8) →
      StackRepAt BRep k v (x.regs 0) x.mem stack t (x.regs 9) →
      ∃ y, ExecWithin w (.loop (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd))
          (mSetPhase1Body R.toOrdCode)) x y (t.cachedHeight * (R.eqTime + R.ltTime + 35) + 2) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3) ∧
        (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j) ∧
        ((y.regs 10 = 1 ∧ ∃ k₀ v₀ h₀ l₀ r₀ stack',
          MapAVL.ZipperValid OI ltE key stack' (.node (k₀, v₀) h₀ l₀ r₀) origRoot ∧
          stack'.length ≤ t.cachedHeight + stack.length ∧
          MapAVL.Valid OI ltE (.node (k₀, v₀) h₀ l₀ r₀) ∧
          eqE.eval OI (.cons k₀ (.cons key .nil)) = true ∧
          MapRepAt BRep k v (y.regs 0) y.mem (.node (k₀, v₀) h₀ l₀ r₀) (y.regs 11) ∧
          StackRepAt BRep k v (y.regs 0) y.mem stack' (.node (k₀, v₀) h₀ l₀ r₀) (y.regs 9)) ∨
         (y.regs 10 = 0 ∧ ∃ stack', MapAVL.ZipperValid OI ltE key stack' .nil origRoot ∧
          stack'.length ≤ t.cachedHeight + stack.length ∧
          StackRepAt BRep k v (y.regs 0) y.mem stack' .nil (y.regs 9)))
  | .nil, stack, _, x, _, hzero, _, h10, _, _, _, hz, _, _, _, hcurRep, hstk => by
    have hcond : ¬Cond.Holds (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd)) x := by
      simp [Cond.Holds, mSetZeroReg_eq, mSetCurPtr_eq, hzero, hcurRep.nil_ptr]
    refine ⟨x, (ExecWithin.loop_exit hcond).mono (by simp), PrefixFrame.refl le_rfl,
      by simp, fun _ _ => rfl, Or.inr ⟨h10, stack, hz, by simp, hstk⟩⟩
  | .node (k₀, v₀) h l r, stack, _, x, hpos, hzero, hone, h10, hW, hkFits, hkeys, hz, hV,
      hSpace, hkeyRep, hcurRep, hstk => by
    have hx8 : 1 ≤ x.regs 8 := match hcurRep with
      | .node hp .. => hp
    have hcond : Cond.Holds (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd)) x := by
      simp only [Cond.Holds, mSetZeroReg_eq, mSetCurPtr_eq, hzero]
      exact hx8
    obtain ⟨hhc, _, _⟩ := hV.2.1
    dsimp only [AVLTree.cachedHeight] at hSpace ⊢
    have hSp1 : Fits w (x.regs 0 + R.eqSpace + R.ltSpace + 3) := hSpace.of_le (by
      have := Nat.mul_le_mul_right (R.eqSpace + R.ltSpace + 3) (show 1 ≤ h by omega)
      omega)
    obtain ⟨x₁, hx₁, hext₁, hx₁sp, hx₁keep, hstep⟩ := mSetPhase1_step R hord key x hpos hzero hone
      hW hkFits (hkeys (k₀, v₀) (by simp [MapAVL.toList_node])) hSp1 hz hV hkeyRep hcurRep hstk
    cases heq : eqE.eval OI (.cons k₀ (.cons key .nil))
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨hx₁10, hz', hstk', hnext⟩ := hstep
      obtain ⟨hchBd, hchV, hchKeys⟩ :=
        mSetPhase1_loop_child (!ltE.eval OI (.cons key (.cons k₀ .nil))) hV hkeys
      have hSpMul := Nat.mul_le_mul_right (R.eqSpace + R.ltSpace + 3) hchBd
      rw [Nat.add_mul, Nat.one_mul] at hSpMul
      have hSpC : Fits w (x₁.regs 0 +
          (if (!ltE.eval OI (.cons key (.cons k₀ .nil))) then r else l).cachedHeight *
            (R.eqSpace + R.ltSpace + 3)) := hSpace.of_le (by omega)
      obtain ⟨y, hy, hext₂, hysp, hykeep, hyres⟩ := mSetPhase1_loop R hord key _ x₁
        (hext₁.le.trans' hpos) ((hx₁keep 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hzero)
        ((hx₁keep 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hone) (hx₁10.trans h10)
        hW hkFits hchKeys hz' hchV hSpC
        (ValRep.frame_eq hext₁ (hx₁keep 3 (Or.inr (Or.inl rfl))) hkeyRep) hnext hstk'
      refine ⟨y, (ExecWithin.loop_iter hcond hx₁ hy).mono ?_, hext₁.trans_frontier hext₂,
        by omega, fun j hj => (hykeep j hj).trans (hx₁keep j hj), ?_⟩
      · have := Nat.mul_le_mul_right (R.eqTime + R.ltTime + 35) hchBd
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · rcases hyres with ⟨h10', a, b, c, d, e, s', hz'', hl', hv', heq', hrep', hstk''⟩ |
            ⟨h10', s', hz'', hl', hstk''⟩
        · exact Or.inl ⟨h10', a, b, c, d, e, s', hz'', le_add_cons_length hl' hchBd,
            hv', heq', hrep', hstk''⟩
        · exact Or.inr ⟨h10', s', hz'', le_add_cons_length hl' hchBd, hstk''⟩
    · simp only [heq, ↓reduceIte] at hstep
      obtain ⟨hx₁10, hx₁8, _, hx₁rep, hx₁stk⟩ := hstep
      have hhit := mSetPhase1_loop_hit R.toOrdCode hcond hx₁
        ((hx₁keep 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hzero) hx₁8
      have hspMul := Nat.mul_le_mul_right (R.eqSpace + R.ltSpace + 3) (show 1 ≤ h by omega)
      have htmMul := Nat.mul_le_mul_right (R.eqTime + R.ltTime + 35) (show 1 ≤ h by omega)
      exact ⟨x₁, hhit.mono (by omega), hext₁, hx₁sp.trans (by omega), hx₁keep,
        Or.inl ⟨hx₁10, k₀, v₀, h, l, r, stack, hz, Nat.le_add_left _ _, hV, heq, hx₁rep, hx₁stk⟩⟩
termination_by t => t.cachedHeight
decreasing_by
  cases hdir : (!ltE.eval OI (.cons key (.cons k₀ .nil))) <;>
    simp only [hdir, Bool.false_eq_true, ↓reduceIte, AVLTree.cachedHeight] at hchBd ⊢ <;> omega

end Phase1

/-! ## 4. Phase 2 Base-Node Updates and Phase 3 Zipper Rebalancing -/

section Phase23

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O} {w rOrd cap : ℕ}
  {BRep : BaseRepr S w} {k v : Ty B} {eqE ltE : Expr O [k, k] .bool}

private theorem mSetPhase2_found_addr {rOrd w : ℕ} (x : Data (42 + rOrd))
    (hone : x.regs 6 = 1) (hSpace : Fits w (x.regs 0 + 6)) (hbd : x.regs 11 + 6 ≤ x.regs 0) :
    let one := mSetOneReg rOrd
    let tmpR := mSetTmpR rOrd
    let foundNode := mSetFoundNode rOrd
    ∃ x₂, ExecWithin (B := .standard) w ram[ tmpR ← foundNode + one; tmpR ← tmpR + one ]
        x x₂ 2 ∧
      x₂.mem = x.mem ∧ x₂.regs 15 = x.regs 11 + 2 ∧
      ∀ j : Fin (42 + rOrd), j ≠ 15 → x₂.regs j = x.regs j := by
  set x₁ := x.set (mSetTmpR rOrd)
    (BinOp.add.eval (x.regs (mSetFoundNode rOrd)) (x.regs (mSetOneReg rOrd)))
  set x₂ := x₁.set (mSetTmpR rOrd)
    (BinOp.add.eval (x₁.regs (mSetTmpR rOrd)) (x₁.regs (mSetOneReg rOrd)))
  have hx₂r : ∀ j : Fin (42 + rOrd), j ≠ 15 → x₂.regs j = x.regs j := fun j hj => by
    simp [x₂, x₁, mSetTmpR_eq, Function.update_of_ne hj]
  have hx₂15 : x₂.regs 15 = x.regs 11 + 2 := by
    simp [x₂, x₁, mSetFoundNode_eq, mSetOneReg_eq, mSetTmpR_eq, hone, BinOp.eval,
      Function.update_of_ne (by fin_set : (6 : Fin (42 + rOrd)) ≠ 15)]
  have hbin1 : Exec w (.op (.bin .add (mSetTmpR rOrd) (mSetFoundNode rOrd)
      (mSetOneReg rOrd))) x x₁ 1 :=
    Exec.bin (by
      simpa [mSetFoundNode_eq, mSetOneReg_eq, hone, BinOp.eval] using hSpace.of_le (by omega))
  have hbin2 : Exec w (.op (.bin .add (mSetTmpR rOrd) (mSetTmpR rOrd)
      (mSetOneReg rOrd))) x₁ x₂ 1 :=
    Exec.bin (by
      simpa [x₁, mSetFoundNode_eq, mSetOneReg_eq, mSetTmpR_eq, hone, BinOp.eval,
        Function.update_of_ne (by fin_set : (6 : Fin (42 + rOrd)) ≠ 15)] using
        hSpace.of_le (by omega))
  exact ⟨x₂, hbin1.within.seq hbin2.within, rfl, hx₂15, hx₂r⟩

private theorem mSetPhase2_found_load {k₀ : k.denote S} {v₀ : v.denote S} {h₀ : ℕ}
    {l₀ r₀ : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hone : x.regs 6 = 1) (hSpace : Fits w (x.regs 0 + 6))
    (hrep₀ : MapRepAt BRep k v (x.regs 0) x.mem (.node (k₀, v₀) h₀ l₀ r₀) (x.regs 11)) :
    let cur := mSetCur rOrd
    let one := mSetOneReg rOrd
    let tmpL := mSetTmpL rOrd
    let tmpR := mSetTmpR rOrd
    let tmpH := mSetTmpH rOrd
    let tmpSz := mSetTmpSz rOrd
    let foundNode := mSetFoundNode rOrd
    ∃ x₃,
      (∀ {tail : Code .standard (42 + rOrd)} {y : Data (42 + rOrd)} {T : ℕ},
        ExecWithin w tail x₃ y T →
        ExecWithin w ram[
          tmpR ← foundNode + one;
          tmpR ← tmpR + one;
          ⟪loadRecord tmpR cur one ![tmpL, tmpR, tmpH, tmpSz]⟫;
          ⟪tail⟫ ] x y (10 + T)) ∧
      x₃.mem = x.mem ∧ Fits w (l₀.numNodes + 1 + r₀.numNodes) ∧
      h₀ = max l₀.cachedHeight r₀.cachedHeight + 1 ∧
      x₃.regs tmpH = max l₀.cachedHeight r₀.cachedHeight + 1 ∧
      x₃.regs tmpSz = l₀.numNodes + 1 + r₀.numNodes ∧
      MapRepAt BRep k v (x.regs 0) x₃.mem l₀ (x₃.regs tmpL) ∧
      MapRepAt BRep k v (x.regs 0) x₃.mem r₀ (x₃.regs tmpR) ∧
      ∀ j : Fin (42 + rOrd), j.val ≤ 11 → j ≠ 7 → x₃.regs j = x.regs j := by
  cases hrep₀ with
  | node _ hbd _ _ hfitSz hh hcell _ _ hlRep hrRep =>
    obtain ⟨x₂, hx₂, hx₂m, hx₂15, hx₂r⟩ := mSetPhase2_found_addr x hone hSpace hbd
    obtain ⟨_, _, _, hbin1, hbin2, _⟩ := ExecWithin.seq_iff.mp hx₂
    obtain ⟨x₃, hx₃, hx₃m, hx₃f, _, hx₃r⟩ := loadRecord_exec (mSetTmpR rOrd) (mSetCur rOrd)
      (mSetOneReg rOrd) ![mSetTmpL rOrd, mSetTmpR rOrd, mSetTmpH rOrd, mSetTmpSz rOrd] x₂
      (by fin_set) (fun i => by fin_cases i <;> dsimp <;> fin_set)
      (fun i => by fin_cases i <;> dsimp <;> fin_set)
      (fun i j h => by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact absurd h (by
              dsimp
              fin_set))
      (by simpa only [mSetOneReg_eq, hx₂r 6 (by fin_set)] using hone)
      (by rw [mSetTmpR_eq, hx₂15]; exact hSpace.of_le (by omega))
    have h2 := hcell 2
    have h3 := hcell 3
    have h4 := hcell 4
    have h5 := hcell 5
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h2 h3 h4 h5
    dsimp at h2 h3 h4 h5
    have hf0 := hx₃f 0
    have hf1 := hx₃f 1
    have hf2 := hx₃f 2
    have hf3 := hx₃f 3
    simp only [mSetTmpR_eq, hx₂15, hx₂m, Fin.coe_ofNat_eq_mod] at hf0 hf1 hf2 hf3
    dsimp at hf0 hf1 hf2 hf3
    have h2' : x.regs 11 + 2 + 1 = x.regs 11 + 3 := by omega
    have h3' : x.regs 11 + 2 + 2 = x.regs 11 + 4 := by omega
    have h4' : x.regs 11 + 2 + 3 = x.regs 11 + 5 := by omega
    refine ⟨x₃, fun h => (hbin1.seq (hbin2.seq (hx₃.within.seq h))).mono (by omega),
      hx₃m.trans hx₂m, hfitSz, hh, (hf2.trans (h3' ▸ h4)).trans hh, hf3.trans (h4' ▸ h5),
      by rw [hx₃m, hx₂m, hf0.trans h2]; exact hlRep,
      by rw [hx₃m, hx₂m, mSetTmpR_eq, hf1.trans (h2' ▸ h3)]; exact hrRep, fun j hj j7 => ?_⟩
    have hj7 : j ≠ mSetCur rOrd := by rwa [mSetCur_eq]
    have hj15 : j ≠ 15 := fun h => by
      have : (15 : Fin (42 + rOrd)).val = 15 := by fin_set
      rw [h, this] at hj
      omega
    have hnl : ¬LoadRecordLocal (mSetCur rOrd)
        ![mSetTmpL rOrd, mSetTmpR rOrd, mSetTmpH rOrd, mSetTmpSz rOrd] j := by
      rintro (rfl | ⟨i, rfl⟩)
      · exact hj7 rfl
      · have hi : 14 ≤ (![mSetTmpL rOrd, mSetTmpR rOrd, mSetTmpH rOrd, mSetTmpSz rOrd] i).val := by
          fin_cases i <;> simp
        omega
    exact (hx₃r j hnl).trans (hx₂r j hj15)

private theorem mSetPhase2_found (key : k.denote S) (val : v.denote S)
    {k₀ : k.denote S} {v₀ : v.denote S} {h₀ : ℕ} {l₀ r₀ : MapAVL (k.denote S) (v.denote S)}
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hone : x.regs 6 = 1) (h10 : x.regs 10 = 1)
    (hSpace : Fits w (x.regs 0 + 6))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hvalRep : ValRep BRep (x.regs 0) x.mem v val (x.regs 4))
    (hrep₀ : MapRepAt BRep k v (x.regs 0) x.mem (.node (k₀, v₀) h₀ l₀ r₀) (x.regs 11))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem stack (.node (k₀, v₀) h₀ l₀ r₀) (x.regs 9)) :
    ∃ y, ExecWithin w (mSetPhase2Code cap rOrd) x y 26 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧ y.regs 0 ≤ x.regs 0 + 6 ∧
      (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j) ∧
      MapRepAt BRep k v (y.regs 0) y.mem (.node (key, val) h₀ l₀ r₀) (y.regs 1) ∧
      StackRepAt BRep k v (y.regs 0) y.mem stack (.node (k₀, v₀) h₀ l₀ r₀) (y.regs 9) := by
  obtain ⟨x₃, hpre, hx₃m, hfitSz, hh, hH, hSz, hlRep, hrRep, hx₃k⟩ :=
    mSetPhase2_found_load x hone hSpace hrep₀
  obtain ⟨y, hy, hy0, hext, hyRep, hyr⟩ := MapAVL.Rep.allocWords_node
    (mSetHpReg rOrd) (mSetResReg rOrd) (mSetCur rOrd) (mSetOneReg rOrd)
    (mSetKeyReg rOrd) (mSetValReg rOrd) (mSetTmpL rOrd) (mSetTmpR rOrd)
    (mSetTmpH rOrd) (mSetTmpSz rOrd) x₃
    (by rw [mSetHpReg_eq, hx₃k 0 (by fin_set) (by fin_set)]; exact hpos)
    (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by rw [mSetOneReg_eq, hx₃k 6 (by fin_set) (by fin_set)]; exact hone)
    (by rw [mSetHpReg_eq, hx₃k 0 (by fin_set) (by fin_set)]; exact hSpace) hfitSz hH hSz
    (by rw [mSetHpReg_eq, hx₃k 0 (by fin_set) (by fin_set), hx₃m, mSetKeyReg_eq,
        hx₃k 3 (by fin_set) (by fin_set)]
        exact hkeyRep)
    (by rw [mSetHpReg_eq, hx₃k 0 (by fin_set) (by fin_set), hx₃m, mSetValReg_eq,
        hx₃k 4 (by fin_set) (by fin_set)]
        exact hvalRep)
    (by rw [mSetHpReg_eq, hx₃k 0 (by fin_set) (by fin_set)]; exact hlRep)
    (by rw [mSetHpReg_eq, hx₃k 0 (by fin_set) (by fin_set)]; exact hrRep)
  rw [mSetHpReg_eq] at hy0 hext hyRep
  rw [mSetResReg_eq] at hyRep
  rw [← hh] at hyRep
  have hc : Cond.Holds (.eq (mSetFound rOrd) (mSetOneReg rOrd)) x := by
    simp [Cond.Holds, mSetFound_eq, mSetOneReg_eq, h10, hone]
  refine ⟨y, ((hpre hy.within).branch_pos hc).mono (by omega),
    by simpa only [hx₃k 0 (by fin_set) (by fin_set), hx₃m] using hext,
    by rw [hy0, hx₃k 0 (by fin_set) (by fin_set)], fun j hj => ?_, hyRep, ?_⟩
  · have hj7 : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 7 ∧ j.val ≤ 11 := by
      rcases hj with rfl | rfl | rfl <;>
        exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set)⟩
    exact (hyr j (mSetHpReg_eq rOrd ▸ hj7.1) (mSetResReg_eq rOrd ▸ hj7.2.1)
      (mSetCur_eq rOrd ▸ hj7.2.2.1)).trans (hx₃k j hj7.2.2.2 hj7.2.2.1)
  · rw [hyr 9 (by fin_set) (by fin_set) (by fin_set), hx₃k 9 (by fin_set) (by fin_set)]
    exact hstk.frame_eq (by simpa only [hx₃k 0 (by fin_set) (by fin_set), hx₃m] using hext) rfl

private theorem mSetPhase2_notFound_prep
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hzero : x.regs 5 = 0) (hSpace : Fits w (x.regs 0 + 6)) (hfitCap : Fits w cap)
    (htRep : MapRepAt BRep k v (x.regs 0) x.mem origRoot (x.regs 2)) :
    let root := mSetRootReg rOrd
    let zero := mSetZeroReg rOrd
    let cur := mSetCur rOrd
    let tmpH := mSetTmpH rOrd
    let tmpSz := mSetTmpSz rOrd
    ∃ x₂,
      (∀ {tail : Code .standard (42 + rOrd)} {y : Data (42 + rOrd)} {T : ℕ},
        ExecWithin w tail x₂ y T →
        ExecWithin w ram[
          ⟪mapTreeSize tmpSz root cur zero⟫;
          tmpH ← #cap;
          ⟪tail⟫ ] x y (6 + T)) ∧
      x₂.mem = x.mem ∧ x₂.regs 17 = origRoot.numNodes ∧ x₂.regs 16 = cap ∧
      ∀ j : Fin (42 + rOrd), j ≠ 7 → j ≠ 16 → j ≠ 17 → x₂.regs j = x.regs j := by
  obtain ⟨x₁, hx₁, hx₁sz, hx₁m, hx₁r⟩ := MapTreeRep.size_execWithin (hp := x.regs 0)
    (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
    (mSetTmpSz rOrd) (mSetRootReg rOrd) (mSetCur rOrd) (mSetZeroReg rOrd) x (by fin_set)
    (by rw [mSetZeroReg_eq]; exact hzero) (hSpace.of_le (by omega))
    ⟨origRoot, by rw [mSetRootReg_eq]; exact htRep, rfl, rfl⟩
  set x₂ := x₁.set (mSetTmpH rOrd) cap
  have hx₂r : ∀ j : Fin (42 + rOrd), j ≠ 7 → j ≠ 16 → j ≠ 17 → x₂.regs j = x.regs j :=
    fun j j7 j16 j17 => by
      rw [Data.set_regs, Function.update_of_ne (by fin_set : j ≠ mSetTmpH rOrd)]
      exact hx₁r j (by fin_set) (by fin_set)
  have hx₂17 : x₂.regs 17 = origRoot.numNodes := by
    rw [Data.set_regs, Function.update_of_ne (by fin_set : (17 : Fin (42 + rOrd)) ≠ mSetTmpH rOrd),
      ← mSetTmpSz_eq, hx₁sz, MapAVL.numNodes_eq_length_toList origRoot]
  exact ⟨x₂, fun h => (hx₁.seq ((Exec.const hfitCap).within.seq h)).mono (by omega),
    hx₁m, hx₂17, by simp [x₂, mSetTmpH_eq], hx₂r⟩

private theorem mSetPhase2_notFound_leaf (key : k.denote S) (val : v.denote S)
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x₂ : Data (42 + rOrd))
    (hpos : 1 ≤ x₂.regs 0) (hzero : x₂.regs 5 = 0) (hone : x₂.regs 6 = 1)
    (hSpace : Fits w (x₂.regs 0 + 6)) (hfitCap : Fits w cap) (hlt : origRoot.numNodes < cap)
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hvalRep : ValRep BRep (x₂.regs 0) x₂.mem v val (x₂.regs 4))
    (hstk : StackRepAt BRep k v (x₂.regs 0) x₂.mem stack .nil (x₂.regs 9)) :
    let hp := mSetHpReg rOrd
    let res := mSetResReg rOrd
    let keyR := mSetKeyReg rOrd
    let valR := mSetValReg rOrd
    let zero := mSetZeroReg rOrd
    let one := mSetOneReg rOrd
    let cur := mSetCur rOrd
    let tmpH := mSetTmpH rOrd
    let tmpSz := mSetTmpSz rOrd
    ∃ y, ExecWithin w ram[
        tmpH ← one; tmpSz ← one;
        ⟪allocWords hp res cur one ![keyR, valR, zero, zero, tmpH, tmpSz]⟫ ] x₂ y 17 ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧ y.regs 0 ≤ x₂.regs 0 + 6 ∧
      (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → y.regs j = x₂.regs j) ∧
      MapRepAt BRep k v (y.regs 0) y.mem (.node (key, val) 1 .nil .nil) (y.regs 1) ∧
      StackRepAt BRep k v (y.regs 0) y.mem stack .nil (y.regs 9) := by
  set x₃a := x₂.set (mSetTmpH rOrd) (x₂.regs (mSetOneReg rOrd))
  set x₃ := x₃a.set (mSetTmpSz rOrd) (x₃a.regs (mSetOneReg rOrd))
  have hx₃r : ∀ j : Fin (42 + rOrd), j ≠ 16 → j ≠ 17 → x₃.regs j = x₂.regs j :=
    fun j j16 j17 => by
      simp [x₃, x₃a, mSetTmpH_eq, mSetTmpSz_eq, Function.update_of_ne j17,
        Function.update_of_ne j16]
  have hx₃0 := hx₃r 0 (by fin_set) (by fin_set)
  have hx₃6 := (hx₃r 6 (by fin_set) (by fin_set)).trans hone
  obtain ⟨y, hy, hy0, hext, hyRep, hyr⟩ := MapAVL.Rep.allocWords_node
    (BRep := BRep) (k := k) (v := v) (kVal := key) (vVal := val) (l := .nil) (rT := .nil)
    (mSetHpReg rOrd) (mSetResReg rOrd) (mSetCur rOrd) (mSetOneReg rOrd)
    (mSetKeyReg rOrd) (mSetValReg rOrd) (mSetZeroReg rOrd) (mSetZeroReg rOrd)
    (mSetTmpH rOrd) (mSetTmpSz rOrd) x₃ (by rw [mSetHpReg_eq, hx₃0]; exact hpos) (by fin_set)
    (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set) (by fin_set) (by fin_set) (by rw [mSetOneReg_eq]; exact hx₃6)
    (by rw [mSetHpReg_eq, hx₃0]; exact hSpace) (hfitCap.of_le (by simp [AVLTree.numNodes]; omega))
    (by simp [x₃, x₃a, mSetOneReg_eq, mSetTmpH_eq, mSetTmpSz_eq, hone,
      Function.update_of_ne (by fin_set : (16 : Fin (42 + rOrd)) ≠ 17),
      Function.update_of_ne (by fin_set : (6 : Fin (42 + rOrd)) ≠ 16)])
    (by simp [x₃, x₃a, mSetOneReg_eq, mSetTmpSz_eq, mSetTmpH_eq, hone,
      Function.update_of_ne (by fin_set : (6 : Fin (42 + rOrd)) ≠ 16)])
    (by rw [mSetHpReg_eq, hx₃0, mSetKeyReg_eq, hx₃r 3 (by fin_set) (by fin_set)]; exact hkeyRep)
    (by rw [mSetHpReg_eq, hx₃0, mSetValReg_eq, hx₃r 4 (by fin_set) (by fin_set)]; exact hvalRep)
    (by rw [mSetZeroReg_eq, hx₃r 5 (by fin_set) (by fin_set), hzero]; exact .nil)
    (by rw [mSetZeroReg_eq, hx₃r 5 (by fin_set) (by fin_set), hzero]; exact .nil)
  rw [mSetHpReg_eq] at hy0 hext hyRep
  rw [mSetResReg_eq] at hyRep
  refine ⟨y, (Exec.copy.within.seq (Exec.copy.within.seq hy.within)).mono (by omega),
    by simpa only [hx₃0, show x₃.mem = x₂.mem from rfl] using hext, by rw [hy0, hx₃0],
    fun j hj => ?_, hyRep, ?_⟩
  · have hj' : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 7 ∧ j ≠ 16 ∧ j ≠ 17 := by
      rcases hj with rfl | rfl | rfl <;>
        exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set), (by fin_set)⟩
    exact (hyr j (mSetHpReg_eq rOrd ▸ hj'.1) (mSetResReg_eq rOrd ▸ hj'.2.1)
      (mSetCur_eq rOrd ▸ hj'.2.2.1)).trans (hx₃r j hj'.2.2.2.1 hj'.2.2.2.2)
  · rw [hyr 9 (by fin_set) (by fin_set) (by fin_set), hx₃r 9 (by fin_set) (by fin_set)]
    exact hstk.frame_eq (by simpa only [hx₃0, show x₃.mem = x₂.mem from rfl] using hext) rfl

private theorem mSetPhase2_notFound_full (x₂ : Data (42 + rOrd)) (hzero : x₂.regs 5 = 0) :
    let res := mSetResReg rOrd
    let root := mSetRootReg rOrd
    let zero := mSetZeroReg rOrd
    let stack := mSetStack rOrd
    ∃ y, ExecWithin (B := .standard) w ram[ stack ← zero; res ← root ] x₂ y 2 ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧ y.regs 0 ≤ x₂.regs 0 + 6 ∧
      (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → y.regs j = x₂.regs j) ∧
      y.regs 9 = 0 ∧ y.regs 1 = x₂.regs 2 := by
  set y₀ := x₂.set (mSetStack rOrd) (x₂.regs (mSetZeroReg rOrd))
  set y := y₀.set (mSetResReg rOrd) (y₀.regs (mSetRootReg rOrd))
  have hyr : ∀ j : Fin (42 + rOrd), j ≠ 1 → j ≠ 9 → y.regs j = x₂.regs j := fun j j1 j9 => by
    simp [y, y₀, mSetResReg_eq, mSetStack_eq, Function.update_of_ne j1, Function.update_of_ne j9]
  refine ⟨y, Exec.copy.within.seq Exec.copy.within,
    by rw [hyr 0 (by fin_set) (by fin_set)]; exact PrefixFrame.refl le_rfl,
    by rw [hyr 0 (by fin_set) (by fin_set)]; omega, fun j hj => ?_,
    by simp [y, y₀, mSetStack_eq, mSetResReg_eq, mSetZeroReg_eq, hzero,
      Function.update_of_ne (by fin_set : (9 : Fin (42 + rOrd)) ≠ 1)],
    by simp [y, y₀, mSetResReg_eq, mSetStack_eq, mSetRootReg_eq,
      Function.update_of_ne (by fin_set : (2 : Fin (42 + rOrd)) ≠ 9)]⟩
  have hj' : j ≠ 1 ∧ j ≠ 9 := by
    rcases hj with rfl | rfl | rfl <;> exact ⟨(by fin_set), (by fin_set)⟩
  exact hyr j hj'.1 hj'.2

private theorem mSetPhase2_notFound (hord : LawfulMapOrd OI eqE ltE)
    (key : k.denote S) (val : v.denote S)
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1) (h10 : x.regs 10 = 0)
    (hSpace : Fits w (x.regs 0 + 6)) (hfitCap : Fits w cap) (hcap : origRoot.numNodes ≤ cap)
    (hz : MapAVL.ZipperValid OI ltE key stack .nil origRoot)
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hvalRep : ValRep BRep (x.regs 0) x.mem v val (x.regs 4))
    (htRep : MapRepAt BRep k v (x.regs 0) x.mem origRoot (x.regs 2))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem stack .nil (x.regs 9)) :
    ∃ y, ExecWithin w (mSetPhase2Code cap rOrd) x y 26 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧ y.regs 0 ≤ x.regs 0 + 6 ∧
      (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j) ∧
      ((origRoot.numNodes < cap ∧
        MapRepAt BRep k v (y.regs 0) y.mem (.node (key, val) 1 .nil .nil) (y.regs 1) ∧
        StackRepAt BRep k v (y.regs 0) y.mem stack .nil (y.regs 9)) ∨
       (origRoot.numNodes = cap ∧ y.regs 9 = 0 ∧ y.regs 1 = x.regs 2 ∧
        origRoot.get OI eqE ltE key = none)) := by
  have hnf : ¬Cond.Holds (.eq (mSetFound rOrd) (mSetOneReg rOrd)) x := by
    simp [Cond.Holds, mSetFound_eq, mSetOneReg_eq, h10, hone]
  obtain ⟨x₂, hpre, hx₂m, hx₂17, hx₂16, hx₂r⟩ :=
    mSetPhase2_notFound_prep x hzero hSpace hfitCap htRep
  have hx₂0 := hx₂r 0 (by fin_set) (by fin_set) (by fin_set)
  have hx₂5 := (hx₂r 5 (by fin_set) (by fin_set) (by fin_set)).trans hzero
  have hx₂6 := (hx₂r 6 (by fin_set) (by fin_set) (by fin_set)).trans hone
  have hkeep : ∀ {y : Data (42 + rOrd)},
      (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → y.regs j = x₂.regs j) →
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j := fun hy j hj => by
    have hj' : j ≠ 7 ∧ j ≠ 16 ∧ j ≠ 17 := by
      rcases hj with rfl | rfl | rfl <;> exact ⟨(by fin_set), (by fin_set), (by fin_set)⟩
    exact (hy j hj).trans (hx₂r j hj'.1 hj'.2.1 hj'.2.2)
  by_cases hlt : origRoot.numNodes < cap
  · obtain ⟨y, hy, hext, hy0, hyk, hyRep, hystk⟩ := mSetPhase2_notFound_leaf key val x₂
      (hx₂0 ▸ hpos) hx₂5 hx₂6 (hx₂0 ▸ hSpace) hfitCap hlt
      (by simpa only [hx₂0, hx₂m, hx₂r 3 (by fin_set) (by fin_set) (by fin_set)] using hkeyRep)
      (by simpa only [hx₂0, hx₂m, hx₂r 4 (by fin_set) (by fin_set) (by fin_set)] using hvalRep)
      (by simpa only [hx₂0, hx₂m, hx₂r 9 (by fin_set) (by fin_set) (by fin_set)] using hstk)
    have hcLt : Cond.Holds (.lt (mSetTmpSz rOrd) (mSetTmpH rOrd)) x₂ := by
      simp [Cond.Holds, mSetTmpSz_eq, mSetTmpH_eq, hx₂17, hx₂16, hlt]
    exact ⟨y, ((hpre (hy.branch_pos hcLt)).branch_neg hnf).mono (by omega),
      by simpa only [hx₂0, hx₂m] using hext, by omega, hkeep hyk, Or.inl ⟨hlt, hyRep, hystk⟩⟩
  · obtain ⟨y, hy, hext, hy0, hyk, hy9, hy1⟩ := mSetPhase2_notFound_full x₂ hx₂5
    have hcNlt : ¬Cond.Holds (.lt (mSetTmpSz rOrd) (mSetTmpH rOrd)) x₂ := by
      simp [Cond.Holds, mSetTmpSz_eq, mSetTmpH_eq, hx₂17, hx₂16, hlt]
    exact ⟨y, ((hpre (hy.branch_neg hcNlt)).branch_neg hnf).mono (by omega),
      by simpa only [hx₂0, hx₂m] using hext, by omega, hkeep hyk,
      Or.inr ⟨by omega, hy9, by rw [hy1, hx₂r 2 (by fin_set) (by fin_set) (by fin_set)],
        zipper_origRoot_get_eq_none hord hz rfl⟩⟩

private theorem mSetPhase3_pop_frame {f : MapAVL.ZipperFrame (k.denote S) (v.denote S)}
    {rest : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {hole : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hone : x.regs 6 = 1) (hfit0 : Fits w (x.regs 0))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem (f :: rest) hole (x.regs 9)) :
    let cur := mSetCur rOrd
    let one := mSetOneReg rOrd
    let stack := mSetStack rOrd
    let dir := mSetDir rOrd
    let tmpL := mSetTmpL rOrd
    let tmpR := mSetTmpR rOrd
    ∃ x₂, ExecWithin w ram[ ⟪loadRecord stack cur one ![tmpL, dir, tmpR]⟫; stack ← tmpR ]
        x x₂ 7 ∧
      x₂.mem = x.mem ∧ x₂.regs 13 = (if f.right then 1 else 0) ∧
      MapRepAt BRep k v (x.regs 0) x₂.mem
        (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) (x₂.regs tmpL) ∧
      StackRepAt BRep k v (x.regs 0) x₂.mem rest
        (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) (x₂.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 → j ≠ 15 →
        x₂.regs j = x.regs j := by
  cases hstk with
  | cons _ hbd _ hcell hpar hrest =>
    obtain ⟨x₁, hx₁, hx₁m, hx₁f, _, hx₁r⟩ := loadRecord_exec (mSetStack rOrd) (mSetCur rOrd)
      (mSetOneReg rOrd) ![mSetTmpL rOrd, mSetDir rOrd, mSetTmpR rOrd] x (by fin_set)
      (fun i => by fin_cases i <;> dsimp <;> fin_set)
      (fun i => by fin_cases i <;> dsimp <;> fin_set)
      (fun i j h => by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact absurd h (by
              dsimp
              fin_set))
      (by rw [mSetOneReg_eq]; exact hone) (by rw [mSetStack_eq]; exact hfit0.of_le (by omega))
    have h0 := hcell 0
    have h1 := hcell 1
    have h2 := hcell 2
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    have hx0 : x₁.regs (mSetTmpL rOrd) = x.mem (x.regs 9) := by
      simpa [mSetStack_eq] using hx₁f 0
    have hx1 : x₁.regs (mSetDir rOrd) = x.mem (x.regs 9 + 1) := by
      simpa [mSetStack_eq] using hx₁f 1
    have hx2 : x₁.regs (mSetTmpR rOrd) = x.mem (x.regs 9 + 2) := by
      simpa [mSetStack_eq] using hx₁f 2
    set x₂ := x₁.set (mSetStack rOrd) (x₁.regs (mSetTmpR rOrd))
    have hx₂k : ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 → j ≠ 15 →
        x₂.regs j = x.regs j := fun j hj j7 j9 j13 j14 j15 => by
      rw [Data.set_regs, Function.update_of_ne (by fin_set : j ≠ mSetStack rOrd)]
      exact hx₁r j (by
        rintro (rfl | ⟨i, rfl⟩)
        · exact j7 (by fin_set)
        · have hmem : ![mSetTmpL rOrd, mSetDir rOrd, mSetTmpR rOrd] i = 14 ∨
              ![mSetTmpL rOrd, mSetDir rOrd, mSetTmpR rOrd] i = 13 ∨
              ![mSetTmpL rOrd, mSetDir rOrd, mSetTmpR rOrd] i = 15 := by
            fin_cases i <;> simp [mSetTmpL_eq, mSetDir_eq, mSetTmpR_eq]
          rcases hmem with h | h | h
          · exact j14 h
          · exact j13 h
          · exact j15 h)
    refine ⟨x₂, hx₁.within.seq Exec.copy.within, hx₁m, ?_, ?_, ?_, hx₂k⟩
    · rw [Data.set_regs, Function.update_of_ne (by fin_set : (13 : Fin (42 + rOrd)) ≠ _),
        ← mSetDir_eq]
      exact hx1.trans h1
    · rw [Data.set_regs, Function.update_of_ne (by fin_set : mSetTmpL rOrd ≠ mSetStack rOrd),
        show x₂.mem = x₁.mem from rfl, hx₁m, hx0.trans h0]
      exact hpar
    · rw [Data.set_regs, mSetStack_eq, Function.update_self, show x₂.mem = x₁.mem from rfl,
        hx₁m, hx2.trans h2]
      exact hrest

private theorem mSetPhase3_pop_read {f : MapAVL.ZipperFrame (k.denote S) (v.denote S)}
    {rest : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {hole : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hone : x.regs 6 = 1) (hfit0 : Fits w (x.regs 0))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem (f :: rest) hole (x.regs 9)) :
    let cur := mSetCur rOrd
    let one := mSetOneReg rOrd
    let stack := mSetStack rOrd
    let dir := mSetDir rOrd
    let tmpL := mSetTmpL rOrd
    let tmpR := mSetTmpR rOrd
    let fBal := mSetBalMap rOrd
    ∃ x₃,
      (∀ {tail : Code .standard (42 + rOrd)} {y : Data (42 + rOrd)} {T : ℕ},
        ExecWithin w tail x₃ y T →
        ExecWithin w ram[
          ⟪loadRecord stack cur one ![tmpL, dir, tmpR]⟫; stack ← tmpR;
          ⟪loadRecord tmpL cur one ![fBal 4, fBal 5, fBal 6, fBal 7]⟫;
          ⟪tail⟫ ] x y (15 + T)) ∧
      x₃.mem = x.mem ∧ x₃.regs 13 = (if f.right then 1 else 0) ∧
      ValRep BRep (x.regs 0) x₃.mem k f.key (x₃.regs (fBal 4)) ∧
      ValRep BRep (x.regs 0) x₃.mem v f.val (x₃.regs (fBal 5)) ∧
      MapRepAt BRep k v (x.regs 0) x₃.mem f.sibling
        (x₃.regs (if f.right then fBal 6 else fBal 7)) ∧
      StackRepAt BRep k v (x.regs 0) x₃.mem rest
        (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) (x₃.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 → j ≠ 15 →
        x₃.regs j = x.regs j := by
  obtain ⟨x₂, hx₂, hx₂m, hx₂13, hpar, hrest, hk₂⟩ := mSetPhase3_pop_frame x hone hfit0 hstk
  obtain ⟨_, _, _, ha₂, hb₂, _⟩ := ExecWithin.seq_iff.mp hx₂
  have hx₂6 : x₂.regs 6 = 1 :=
    (hk₂ 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans
      hone
  have hparNode : ∃ n, AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling =
      .node (f.key, f.val) n (if f.right then f.sibling else hole)
        (if f.right then hole else f.sibling) := by
    cases f.right <;> exact ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := hparNode
  rw [hn] at hpar
  cases hpar with
  | node _ hparBd _ _ _ _ hparCell hk hv hl hr =>
    obtain ⟨x₃, hx₃, hx₃m, hx₃f, _, hx₃r⟩ := loadRecord_exec (mSetTmpL rOrd) (mSetCur rOrd)
      (mSetOneReg rOrd) ![mSetBalMap rOrd 4, mSetBalMap rOrd 5, mSetBalMap rOrd 6,
        mSetBalMap rOrd 7] x₂ (by fin_set) (fun i => by fin_cases i <;> dsimp <;> fin_set)
      (fun i => by fin_cases i <;> dsimp <;> fin_set)
      (fun i j h => by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact absurd h (by
              dsimp
              fin_set))
      (by rw [mSetOneReg_eq]; exact hx₂6) (hfit0.of_le (by omega))
    have hp0 := hparCell 0
    have hp1 := hparCell 1
    have hp2 := hparCell 2
    have hp3 := hparCell 3
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_zero] at hp0 hp1 hp2 hp3
    dsimp at hp0 hp1 hp2 hp3
    have h30 := hx₃f 0
    have h31 := hx₃f 1
    have h32 := hx₃f 2
    have h33 := hx₃f 3
    simp only [Fin.coe_ofNat_eq_mod] at h30 h31 h32 h33
    dsimp at h30 h31 h32 h33
    have hnl : ∀ {j : Fin (42 + rOrd)}, j.val < 18 → j ≠ 7 →
        ¬LoadRecordLocal (mSetCur rOrd) ![mSetBalMap rOrd 4, mSetBalMap rOrd 5,
          mSetBalMap rOrd 6, mSetBalMap rOrd 7] j := by
      intro j hj j7 h
      rcases h with rfl | ⟨i, rfl⟩
      · exact j7 (by fin_set)
      · fin_cases i <;> exact fin_lt_18_ne_bal hj _ rfl
    refine ⟨x₃, fun h => (ha₂.seq (hb₂.seq (hx₃.within.seq h))).mono (by omega),
      hx₃m.trans hx₂m, by rw [hx₃r 13 (hnl (by fin_set) (by fin_set))]; exact hx₂13,
      by rw [h30, hp0, hx₃m]; exact hk, by rw [h31, hp1, hx₃m]; exact hv, ?_,
      by rw [hx₃r 9 (hnl (by fin_set) (by fin_set)), hx₃m]; exact hrest,
      fun j hj j7 j9 j13 j14 j15 => (hx₃r j (hnl hj j7)).trans (hk₂ j hj j7 j9 j13 j14 j15)⟩
    cases hdir : f.right
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      rw [h33, hp3, hx₃m]
      exact hr
    · simp only [hdir, ↓reduceIte] at hl ⊢
      rw [h32, hp2, hx₃m]
      exact hl

private theorem mSetPhase3_pop_branch {f : MapAVL.ZipperFrame (k.denote S) (v.denote S)}
    {acc : MapAVL (k.denote S) (v.denote S)} {hp resPtr : ℕ} (x₃ : Data (42 + rOrd))
    (hx₃1 : x₃.regs 1 = resPtr) (hx₃5 : x₃.regs 5 = 0)
    (hx₃13 : x₃.regs 13 = if f.right then 1 else 0)
    (hk₃ : ValRep BRep hp x₃.mem k f.key (x₃.regs (mSetBalMap rOrd 4)))
    (hv₃ : ValRep BRep hp x₃.mem v f.val (x₃.regs (mSetBalMap rOrd 5)))
    (hsib₃ : MapRepAt BRep k v hp x₃.mem f.sibling
      (x₃.regs (if f.right then mSetBalMap rOrd 6 else mSetBalMap rOrd 7)))
    (hacc : MapRepAt BRep k v hp x₃.mem acc resPtr) :
    let fBal := mSetBalMap rOrd
    let x₄ := x₃.set (if f.right then fBal 7 else fBal 6) (x₃.regs (mSetResReg rOrd))
    ExecWithin (B := .standard) w (Code.branch (.eq (mSetDir rOrd) (mSetZeroReg rOrd))
        (.op (.copy (fBal 6) (mSetResReg rOrd)))
        (.op (.copy (fBal 7) (mSetResReg rOrd)))) x₃ x₄ 3 ∧
      (∀ j : Fin (42 + rOrd), j.val < 18 → x₄.regs j = x₃.regs j) ∧
      ValRep BRep hp x₄.mem k f.key (x₄.regs (fBal 4)) ∧
      ValRep BRep hp x₄.mem v f.val (x₄.regs (fBal 5)) ∧
      MapRepAt BRep k v hp x₄.mem (if f.right then f.sibling else acc) (x₄.regs (fBal 6)) ∧
      MapRepAt BRep k v hp x₄.mem (if f.right then acc else f.sibling) (x₄.regs (fBal 7)) := by
  have hfBal := mSetBalMap_inj rOrd
  let dst := if f.right then mSetBalMap rOrd 7 else mSetBalMap rOrd 6
  let x₄ := x₃.set dst (x₃.regs (mSetResReg rOrd))
  have hx₄low : ∀ j : Fin (42 + rOrd), j.val < 18 → x₄.regs j = x₃.regs j := fun j hj => by
    have hdst : j ≠ dst := by
      dsimp only [dst]
      cases f.right <;> exact fin_lt_18_ne_bal hj _
    simp only [x₄, Data.set_regs, Function.update_of_ne hdst]
  have h4ne : mSetBalMap rOrd 4 ≠ dst := by
    dsimp only [dst]
    cases f.right <;> exact hfBal.ne (by decide)
  have h5ne : mSetBalMap rOrd 5 ≠ dst := by
    dsimp only [dst]
    cases f.right <;> exact hfBal.ne (by decide)
  dsimp only [dst] at h4ne h5ne
  have hcp : ExecWithin (B := .standard) w (.op (.copy dst (mSetResReg rOrd))) x₃ x₄ 1 :=
    Exec.copy.within
  have hbr : ExecWithin (B := .standard) w (Code.branch (.eq (mSetDir rOrd) (mSetZeroReg rOrd))
      (.op (.copy (mSetBalMap rOrd 6) (mSetResReg rOrd)))
      (.op (.copy (mSetBalMap rOrd 7) (mSetResReg rOrd)))) x₃ x₄ 3 := by
    cases hdir : f.right
    · simp only [dst, hdir, Bool.false_eq_true, ↓reduceIte] at hcp
      exact (hcp.branch_pos (by
        simp [Cond.Holds, mSetDir_eq, mSetZeroReg_eq, hx₃13, hdir, hx₃5])).mono (by omega)
    · simp only [dst, hdir, ↓reduceIte] at hcp
      exact (hcp.branch_neg (by
        simp [Cond.Holds, mSetDir_eq, mSetZeroReg_eq, hx₃13, hdir, hx₃5])).mono (by omega)
  refine ⟨hbr, hx₄low,
    by simpa only [x₄, dst, Data.set_mem, Data.set_regs, Function.update_of_ne h4ne] using hk₃,
    by simpa only [x₄, dst, Data.set_mem, Data.set_regs, Function.update_of_ne h5ne]
        using hv₃, ?_, ?_⟩
  · cases hdir : f.right
    · simpa only [hdir, Bool.false_eq_true, ↓reduceIte, x₄, dst, Data.set_mem, Data.set_regs,
        Function.update_self, mSetResReg_eq, hx₃1] using hacc
    · simp only [↓reduceIte, Data.set_mem, Data.set_regs]
      rw [Function.update_of_ne (hfBal.ne (by decide : (6 : Fin 24) ≠ 7))]
      simpa only [hdir, ↓reduceIte] using hsib₃
  · cases hdir : f.right
    · simp only [Bool.false_eq_true, ↓reduceIte, Data.set_mem, Data.set_regs]
      rw [Function.update_of_ne (hfBal.ne (by decide : (7 : Fin 24) ≠ 6))]
      simpa only [hdir, Bool.false_eq_true, ↓reduceIte] using hsib₃
    · simpa only [hdir, ↓reduceIte, x₄, dst, Data.set_mem, Data.set_regs,
        Function.update_self, mSetResReg_eq, hx₃1] using hacc

private theorem mSetPhase3_pop_pack {hp : ℕ} (x₃ x₄ : Data (42 + rOrd))
    (hx₃0 : x₃.regs 0 = hp) (hx₃5 : x₃.regs 5 = 0) (hx₃6 : x₃.regs 6 = 1)
    (hx₄low : ∀ j : Fin (42 + rOrd), j.val < 18 → x₄.regs j = x₃.regs j) :
    let zero := mSetZeroReg rOrd
    let one := mSetOneReg rOrd
    let hpR := mSetHpReg rOrd
    let fBal := mSetBalMap rOrd
    let bal0 := fBal 0
    let bal2 := fBal 2
    let bal3 := fBal 3
    ∃ x₅, ExecWithin (B := .standard) w ram[ bal0 ← hpR; bal2 ← zero; bal3 ← one ] x₄ x₅ 3 ∧
      x₅.mem = x₄.mem ∧ x₅.regs (fBal 0) = hp ∧ x₅.regs (fBal 2) = 0 ∧
      x₅.regs (fBal 3) = 1 ∧
      (∀ j : Fin (42 + rOrd), j.val < 18 → x₅.regs j = x₃.regs j) ∧
      (∀ i : Fin 24, 4 ≤ i.val → x₅.regs (fBal i) = x₄.regs (fBal i)) := by
  have hfBal := mSetBalMap_inj rOrd
  set x₅a := x₄.set (mSetBalMap rOrd 0) (x₄.regs (mSetHpReg rOrd))
  set x₅b := x₅a.set (mSetBalMap rOrd 2) (x₅a.regs (mSetZeroReg rOrd))
  set x₅ := x₅b.set (mSetBalMap rOrd 3) (x₅b.regs (mSetOneReg rOrd))
  have hx₅low : ∀ j : Fin (42 + rOrd), j.val < 18 → x₅.regs j = x₃.regs j := fun j hj => by
    rw [Data.set_regs, Function.update_of_ne (fin_lt_18_ne_bal hj 3),
      Data.set_regs, Function.update_of_ne (fin_lt_18_ne_bal hj 2),
      Data.set_regs, Function.update_of_ne (fin_lt_18_ne_bal hj 0)]
    exact hx₄low j hj
  have hx₅map : ∀ i : Fin 24, 4 ≤ i.val →
      x₅.regs (mSetBalMap rOrd i) = x₄.regs (mSetBalMap rOrd i) := fun i hi => by
    have hb : ∀ a : Fin 24, a.val < 4 → mSetBalMap rOrd i ≠ mSetBalMap rOrd a := fun a ha =>
      hfBal.ne (fun e => by rw [e] at hi; omega)
    simp only [x₅, x₅b, x₅a, Data.set_regs,
      Function.update_of_ne (hb 3 (by decide)), Function.update_of_ne (hb 2 (by decide)),
      Function.update_of_ne (hb 0 (by decide))]
  have hcopy := (Exec.copy (B := .standard) (w := w) (d := mSetBalMap rOrd 0)
    (s := mSetHpReg rOrd) (x := x₄)).within.seq
      ((Exec.copy (B := .standard) (w := w) (d := mSetBalMap rOrd 2) (s := mSetZeroReg rOrd)
        (x := x₅a)).within.seq (Exec.copy (B := .standard) (w := w) (d := mSetBalMap rOrd 3)
          (s := mSetOneReg rOrd) (x := x₅b)).within)
  refine ⟨x₅, hcopy, rfl, ?_, ?_, ?_, hx₅low, hx₅map⟩
  · rw [Data.set_regs, Function.update_of_ne (hfBal.ne (by decide)),
      Data.set_regs, Function.update_of_ne (hfBal.ne (by decide)), Data.set_regs,
      Function.update_self, mSetHpReg_eq, hx₄low 0 (by fin_set), hx₃0]
  · rw [Data.set_regs, Function.update_of_ne (hfBal.ne (by decide)),
      Data.set_regs, Function.update_self, Data.set_regs,
      Function.update_of_ne (by fin_set : mSetZeroReg rOrd ≠ mSetBalMap rOrd 0),
      mSetZeroReg_eq, hx₄low 5 (by fin_set), hx₃5]
  · rw [Data.set_regs, Function.update_self, Data.set_regs,
      Function.update_of_ne (by fin_set : mSetOneReg rOrd ≠ mSetBalMap rOrd 2),
      Data.set_regs, Function.update_of_ne (by fin_set : mSetOneReg rOrd ≠ mSetBalMap rOrd 0),
      mSetOneReg_eq, hx₄low 6 (by fin_set), hx₃6]

private theorem mSetPhase3_pop {f : MapAVL.ZipperFrame (k.denote S) (v.denote S)}
    {rest : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {hole acc : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1) (hfit0 : Fits w (x.regs 0))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem (f :: rest) hole (x.regs 9))
    (hacc : MapRepAt BRep k v (x.regs 0) x.mem acc (x.regs 1)) :
    let fBal := mSetBalMap rOrd
    ∃ x₅, ExecWithin w (mSetPhase3PopCode rOrd) x x₅ 21 ∧ x₅.mem = x.mem ∧
      x₅.regs (fBal 0) = x.regs 0 ∧ x₅.regs (fBal 2) = 0 ∧ x₅.regs (fBal 3) = 1 ∧
      ValRep BRep (x.regs 0) x₅.mem k f.key (x₅.regs (fBal 4)) ∧
      ValRep BRep (x.regs 0) x₅.mem v f.val (x₅.regs (fBal 5)) ∧
      MapRepAt BRep k v (x.regs 0) x₅.mem (if f.right then f.sibling else acc) (x₅.regs (fBal 6)) ∧
      MapRepAt BRep k v (x.regs 0) x₅.mem (if f.right then acc else f.sibling) (x₅.regs (fBal 7)) ∧
      StackRepAt BRep k v (x.regs 0) x₅.mem rest
        (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) (x₅.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 → j ≠ 15 →
        x₅.regs j = x.regs j := by
  obtain ⟨x₃, hpre, hx₃m, hx₃13, hk₃, hv₃, hsib₃, hrest₃, hk₃low⟩ :=
    mSetPhase3_pop_read x hone hfit0 hstk
  have hx₃0 := hk₃low 0 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set)
  have hx₃1 := hk₃low 1 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set)
  have hx₃5 := (hk₃low 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set)).trans hzero
  have hx₃6 := (hk₃low 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set)).trans hone
  obtain ⟨hbr, hx₄low, hk₄, hv₄, hl₄, hr₄⟩ := mSetPhase3_pop_branch x₃ hx₃1 hx₃5 hx₃13 hk₃ hv₃
    hsib₃ (by rw [hx₃m]; exact hacc)
  set x₄ := x₃.set (if f.right then mSetBalMap rOrd 7 else mSetBalMap rOrd 6)
    (x₃.regs (mSetResReg rOrd))
  obtain ⟨x₅, hcopy, hx₅m4, hx₅_0, hx₅_2, hx₅_3, hx₅low, hx₅map⟩ :=
    mSetPhase3_pop_pack x₃ x₄ hx₃0 hx₃5 hx₃6 hx₄low
  refine ⟨x₅, hpre (hbr.seq hcopy), hx₅m4.trans hx₃m, hx₅_0, hx₅_2, hx₅_3,
    by simpa only [hx₅m4, hx₅map 4 (by decide)] using hk₄,
    by simpa only [hx₅m4, hx₅map 5 (by decide)] using hv₄,
    by simpa only [hx₅m4, hx₅map 6 (by decide)] using hl₄,
    by simpa only [hx₅m4, hx₅map 7 (by decide)] using hr₄,
    by rw [hx₅low 9 (by fin_set), hx₅m4]; exact hrest₃,
    fun j hj j7 j9 j13 j14 j15 => (hx₅low j hj).trans (hk₃low j hj j7 j9 j13 j14 j15)⟩

private theorem mSetPhase3_step {f : MapAVL.ZipperFrame (k.denote S) (v.denote S)}
    {rest : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {hole acc : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1)
    (hSpace : Fits w (x.regs 0 + 18))
    (hfitSz : Fits w ((if f.right then f.sibling else acc).numNodes + 1 +
      (if f.right then acc else f.sibling).numNodes))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem (f :: rest) hole (x.regs 9))
    (hacc : MapRepAt BRep k v (x.regs 0) x.mem acc (x.regs 1)) :
    ∃ y, ExecWithin w (mSetPhase3Body rOrd) x y 191 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      MapRepAt BRep k v (y.regs 0) y.mem
        (AVLTree.balanceAt f.right (f.key, f.val) acc f.sibling) (y.regs 1) ∧
      StackRepAt BRep k v (y.regs 0) y.mem rest
        (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) (y.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j := by
  apply WP.exists_execWithin
  dsimp only [mSetPhase3Body]
  apply WP.seq
  wram_call (mSetPhase3_pop x hzero hone (hSpace.of_le (by omega)) hstk hacc) with
    x₅ ⟨hx₅m, hb0, hb2, hb3, hbk, hbv, hbl, hbr, hrest₅, hk₅⟩
  have hfBal := mSetBalMap_inj rOrd
  apply WP.seq
  wram_call (balanceCode_execWithin (BRep := BRep) (k := k) (v := v)
      (x₅.comap (mSetBalMap rOrd))
      (by rwa [Data.comap_regs, hb0]) (by rwa [Data.comap_regs]) (by rwa [Data.comap_regs])
      (by rwa [Data.comap_regs, hb0]) hfitSz
      (by rwa [Data.comap_regs, hb0, Data.comap_mem])
      (by rwa [Data.comap_regs, hb0, Data.comap_mem])
      (by rwa [Data.comap_regs, hb0, Data.comap_mem])
      (by rwa [Data.comap_regs, hb0, Data.comap_mem]))
    renamed hfBal with b ⟨⟨hbsp, hbext, hbrep⟩, hbframe⟩
  rw [hb0] at hbsp hbext
  apply WP.seq
  refine WP.of_execWithin Exec.copy.within ?_
  set y₀ := b.set (mSetHpReg rOrd) (b.regs (mSetBalMap rOrd 0))
  refine WP.of_execWithin Exec.copy.within ?_
  set y := y₀.set (mSetResReg rOrd) (y₀.regs (mSetBalMap rOrd 1))
  have hy0 : y.regs 0 = b.regs (mSetBalMap rOrd 0) := by
    simp [y, y₀, mSetHpReg_eq,
      Function.update_of_ne (by fin_set : (0 : Fin (42 + rOrd)) ≠ mSetResReg rOrd)]
  have hy1 : y.regs 1 = b.regs (mSetBalMap rOrd 1) := by
    simp [y, y₀, mSetResReg_eq,
      Function.update_of_ne (show mSetBalMap rOrd 1 ≠ mSetHpReg rOrd by fin_set)]
  have hylow : ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 0 → j ≠ 1 → y.regs j = x₅.regs j :=
    fun j hj j0 j1 => by
      rw [Data.set_regs, Function.update_of_ne (by rwa [mSetResReg_eq]),
        Data.set_regs, Function.update_of_ne (by rwa [mSetHpReg_eq])]
      exact hbframe j fun a => (fin_lt_18_ne_bal hj a).symm
  have hextFin : PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem := by
    simpa only [hy0, show y.mem = b.mem from rfl, hx₅m] using hbext
  have hbalAt : AVLTree.balanceAt f.right (f.key, f.val) acc f.sibling =
      AVLTree.balance (f.key, f.val) (if f.right then f.sibling else acc)
        (if f.right then acc else f.sibling) := by
    cases f.right <;> rfl
  refine ⟨by omega, hextFin, by simpa only [hy0] using hbsp,
    by simpa only [hbalAt, hy0, hy1, show y.mem = b.mem from rfl] using hbrep, ?_, fun j hj => ?_⟩
  · rw [hylow 9 (by fin_set) (by fin_set) (by fin_set)]
    exact (hx₅m ▸ hrest₅).frame_eq hextFin rfl
  · have hj' : j.val < 18 ∧ j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 7 ∧ j ≠ 9 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by
      rcases hj with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set),
          (by fin_set), (by fin_set), (by fin_set), (by fin_set)⟩
    exact (hylow j hj'.1 hj'.2.1 hj'.2.2.1).trans
      (hk₅ j hj'.1 hj'.2.2.2.1 hj'.2.2.2.2.1 hj'.2.2.2.2.2.1 hj'.2.2.2.2.2.2.1 hj'.2.2.2.2.2.2.2)

private theorem mSetPhase3_loop {key : k.denote S} {δ : ℕ}
    {origRoot : MapAVL (k.denote S) (v.denote S)} :
    ∀ (stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S)))
      {hole acc : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd)),
      1 ≤ x.regs 0 → x.regs 5 = 0 → x.regs 6 = 1 →
      origRoot.numNodes + δ ≤ cap → Fits w cap → Fits w (x.regs 0 + stack.length * 18) →
      acc.numNodes = hole.numNodes + δ → MapAVL.ZipperValid OI ltE key stack hole origRoot →
      StackRepAt BRep k v (x.regs 0) x.mem stack hole (x.regs 9) →
      MapRepAt BRep k v (x.regs 0) x.mem acc (x.regs 1) →
      ∃ y, ExecWithin w (.loop (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) (mSetPhase3Body rOrd))
          x y (stack.length * 193 + 2) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + stack.length * 18 ∧
        MapRepAt BRep k v (y.regs 0) y.mem (MapAVL.rebuildBalance stack acc) (y.regs 1) ∧
        ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j
  | [], _, _, x, _, hzero, _, _, _, _, _, _, hstk, hacc => by
    have hcond : ¬Cond.Holds (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) x := by
      simp [Cond.Holds, mSetZeroReg_eq, mSetStack_eq, hzero, hstk.nil_ptr]
    exact ⟨x, ExecWithin.loop_exit hcond, PrefixFrame.refl le_rfl, by omega, hacc, fun _ _ => rfl⟩
  | f :: rest, hole, acc, x, hpos, hzero, hone, hcapδ, hfitCap, hSpace, hsz, hz, hstk, hacc => by
    obtain ⟨_, _, hz'⟩ := hz
    have h9pos : 1 ≤ x.regs 9 := match hstk with
      | .cons h1 .. => h1
    have hcond : Cond.Holds (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) x := by
      simp only [Cond.Holds, mSetZeroReg_eq, mSetStack_eq, hzero]
      exact h9pos
    have hpSize := zipper_hole_numNodes_le hz'
    have hfitSz : Fits w ((if f.right then f.sibling else acc).numNodes + 1 +
        (if f.right then acc else f.sibling).numNodes) := hfitCap.of_le (by
      rw [AVLTree.numNodes_mkNodeAt] at hpSize
      cases f.right <;> simp <;> omega)
    obtain ⟨x₁, hx₁, hext₁, hx₁sp, hx₁rep, hx₁stk, hx₁keep⟩ := mSetPhase3_step x hpos hzero hone
      (hSpace.of_le (by simp only [List.length_cons]; omega)) hfitSz hstk hacc
    have hsz' : (AVLTree.balanceAt f.right (f.key, f.val) acc f.sibling).numNodes =
        (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling).numNodes + δ := by
      rw [AVLTree.numNodes_balanceAt, AVLTree.numNodes_mkNodeAt, hsz]
      omega
    obtain ⟨y, hy, hext₂, hsp₂, hyrep, hykeep⟩ := mSetPhase3_loop (origRoot := origRoot) rest x₁
      (hext₁.le.trans' hpos) ((hx₁keep 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hzero)
      ((hx₁keep 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hone) hcapδ hfitCap
      (hSpace.of_le (by
        rw [List.length_cons]
        omega))
      hsz' hz' hx₁stk hx₁rep
    exact ⟨y, (ExecWithin.loop_iter hcond hx₁ hy).mono (by
        rw [List.length_cons]
        omega),
      hext₁.trans_frontier hext₂, by
        rw [List.length_cons]
        omega,
      hyrep, fun j hj => (hykeep j hj).trans (hx₁keep j hj)⟩

end Phase23

/-! ## 5. Top-Level `mSetCode` Execution Certificate (`mSet_execWithin`) -/

section TopLevel

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O} {w rOrd cap W : ℕ}
  {BRep : BaseRepr S w} {k v : Ty B} {eqE ltE : Expr O [k, k] .bool}

private abbrev MSetFinishPost {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O)
    {w rOrd : ℕ} (cap W : ℕ) (BRep : BaseRepr S w) {k v : Ty B}
    (eqE ltE : Expr O [k, k] .bool) (key : k.denote S) (val : v.denote S)
    (t : MapAVL (k.denote S) (v.denote S)) (x₂ : Data (42 + rOrd))
    (hInit boundT boundSp : ℕ) : Prop :=
  ∃ (y : Data (42 + rOrd)) (t' : MapAVL (k.denote S) (v.denote S)),
    ExecWithin w (Code.seq (mSetPhase2Code cap rOrd)
      (.loop (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) (mSetPhase3Body rOrd))) x₂ y boundT ∧
    PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
    y.regs 0 ≤ hInit + boundSp ∧
    MapAVL.Valid OI ltE t' ∧ t'.numNodes ≤ cap ∧ (∀ p ∈ t'.toList, k.Fits S W p.1) ∧
    MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val) ∧
    MapRepAt BRep k v (y.regs 0) y.mem t' (y.regs 1)

private theorem mSet_rebuild_and_loop (hord : LawfulMapOrd OI eqE ltE)
    (key : k.denote S) (val : v.denote S)
    {stack' : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {hole newHole t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t)
    (hcap : t.numNodes ≤ cap) (x₂ x₃ : Data (42 + rOrd))
    (hx₂0 : 1 ≤ x₂.regs 0) (hx₂5 : x₂.regs 5 = 0) (hx₂6 : x₂.regs 6 = 1)
    (hx₃ : ExecWithin w (mSetPhase2Code cap rOrd) x₂ x₃ 26)
    (hext₃ : PrefixFrame (x₂.regs 0) (x₂.regs 0) (x₃.regs 0) x₂.mem x₃.mem)
    (hx₃sp : x₃.regs 0 ≤ x₂.regs 0 + 6)
    (hx₃keep : ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → x₃.regs j = x₂.regs j)
    (hfitCap : Fits w cap) (hkFits : k.Fits S W key) (hkeys : ∀ p ∈ t.toList, k.Fits S W p.1)
    (hSpace : Fits w (x₂.regs 0 + 6 + stack'.length * 18))
    (hz' : MapAVL.ZipperValid OI ltE key stack' hole t)
    (hnewV : MapAVL.Valid OI ltE newHole) {δ : ℕ} (hsz : newHole.numNodes = hole.numNodes + δ)
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hkeyFitNew : ∀ p ∈ newHole.toList, p.1 = key ∨ ∃ q ∈ hole.toList, p.1 = q.1)
    (hget : ∀ z, newHole.get OI eqE ltE z =
      if eqE.eval OI (.cons z (.cons key .nil)) then some val else hole.get OI eqE ltE z)
    (hroom : (mapLookup OI eqE t.toList key).isSome ∨ t.numNodes < cap) (hδ : t.numNodes + δ ≤ cap)
    (hnewRep : MapRepAt BRep k v (x₃.regs 0) x₃.mem newHole (x₃.regs 1))
    (hstk₃ : StackRepAt BRep k v (x₃.regs 0) x₃.mem stack' hole (x₃.regs 9)) :
    MSetFinishPost OI cap W BRep eqE ltE key val t x₂ (x₂.regs 0)
      (stack'.length * 193 + 28) (6 + stack'.length * 18) := by
  set t' := MapAVL.rebuildBalance stack' newHole
  obtain ⟨ht'V, ht'Sz, ht'Eq⟩ := MapAVL.rebuildBalance_spec hord key val hz' ht.1 hcap hnewV
    hsz hhLo hhHi hget hroom
  have ht'Keys : ∀ p ∈ t'.toList, k.Fits S W p.1 := fun p hp => by
    rcases zipper_rebuildBalance_keys_mem hz' hkeyFitNew p hp with hp1 | ⟨q, hq, hpq⟩
    · rw [hp1]
      exact hkFits
    · rw [hpq]
      exact hkeys q hq
  obtain ⟨y, hy, hext₄, hysp, hyrep, _⟩ := mSetPhase3_loop (origRoot := t) (δ := δ)
    stack' x₃ (hext₃.le.trans' hx₂0) ((hx₃keep 5 (Or.inr (Or.inl rfl))).trans hx₂5)
    ((hx₃keep 6 (Or.inr (Or.inr rfl))).trans hx₂6) hδ hfitCap (hSpace.of_le (by omega))
    hsz hz' hstk₃ hnewRep
  exact ⟨y, t', (hx₃.seq hy).mono (by omega), hext₃.trans_frontier hext₄, by omega,
    ht'V, by dsimp only [t']; omega, ht'Keys, ht'Eq, hyrep⟩

private theorem mSet_notFound_finish (hord : LawfulMapOrd OI eqE ltE)
    (key : k.denote S) (val : v.denote S)
    {stack' : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t) (hcap : t.numNodes ≤ cap)
    (x₂ : Data (42 + rOrd))
    (hx₂0 : 1 ≤ x₂.regs 0) (hx₂5 : x₂.regs 5 = 0) (hx₂6 : x₂.regs 6 = 1) (h10 : x₂.regs 10 = 0)
    (hfitCap : Fits w cap) (hkFits : k.Fits S W key) (hkeys : ∀ p ∈ t.toList, k.Fits S W p.1)
    (hSpace : Fits w (x₂.regs 0 + 6 + stack'.length * 18))
    (hz' : MapAVL.ZipperValid OI ltE key stack' .nil t)
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hvalRep : ValRep BRep (x₂.regs 0) x₂.mem v val (x₂.regs 4))
    (htRep : MapRepAt BRep k v (x₂.regs 0) x₂.mem t (x₂.regs 2))
    (hstk₀ : StackRepAt BRep k v (x₂.regs 0) x₂.mem stack' .nil (x₂.regs 9)) :
    MSetFinishPost OI cap W BRep eqE ltE key val t x₂ (x₂.regs 0)
      (stack'.length * 193 + 28) (6 + stack'.length * 18) := by
  obtain ⟨x₃, hx₃, hext₃, hx₃sp, hx₃keep, hres2⟩ := mSetPhase2_notFound hord key val x₂ hx₂0
    hx₂5 hx₂6 h10 (hSpace.of_le (by omega)) hfitCap hcap hz' hkeyRep hvalRep htRep hstk₀
  rcases hres2 with ⟨hroom, hnewRep, hstk₃⟩ | ⟨hfull, hy9, hy1, hnone⟩
  · have hnewV : MapAVL.Valid OI ltE (.node (key, val) 1 .nil .nil) :=
      ⟨⟨trivial, trivial, fun _ h => by simp at h, fun _ h => by simp at h⟩,
        ⟨rfl, trivial, trivial⟩, ⟨by simp, by simp, trivial, trivial⟩⟩
    exact mSet_rebuild_and_loop hord key val ht hcap x₂ x₃ hx₂0 hx₂5 hx₂6 hx₃ hext₃
      hx₃sp hx₃keep hfitCap hkFits hkeys hSpace hz' hnewV (δ := 1) rfl (by simp) (by simp)
      (fun q hq => by
        simp only [MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl
        exact Or.inl rfl)
      (fun z => by
        simp only [MapAVL.get]
        rw [hord.eq_symm z key]
        split <;> simp)
      (Or.inr hroom) (by omega) hnewRep hstk₃
  · have hdone : ¬Cond.Holds (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) x₃ := by
      simp [Cond.Holds, mSetZeroReg_eq, mSetStack_eq, (hx₃keep 5 (Or.inr (Or.inl rfl))).trans hx₂5,
        hy9]
    have hresRep : MapRepAt BRep k v (x₃.regs 0) x₃.mem t (x₃.regs 1) := by
      rw [hy1]
      exact MapAVL.Rep.frame_eq hext₃ rfl htRep
    have heqv : MapEquiv OI eqE t.toList (mSetVal OI cap eqE t.toList key val) := fun z => by
      rw [mapLookup_mSetVal hord.toLawfulMapEq (t.numNodes_eq_length_toList ▸ hcap)]
      have hl0 := (MapAVL.Ordered.get_eq_mapLookup hord key ht.1).symm.trans hnone
      by_cases hzk : eqE.eval OI (.cons z (.cons key .nil)) = true
      · simp only [hzk, ↓reduceIte, hl0, Option.isSome_none, Bool.false_eq_true,
          ← t.numNodes_eq_length_toList, hfull, lt_self_iff_false, or_self]
        exact (mapLookup_congr hord.toLawfulMapEq hzk t.toList).trans hl0
      · simp [hzk]
    exact ⟨x₃, t, (hx₃.seq (ExecWithin.loop_exit hdone)).mono (by omega), hext₃, by omega,
      ht, hcap, hkeys, heqv, hresRep⟩

private theorem mSet_found_finish (hord : LawfulMapOrd OI eqE ltE)
    (key : k.denote S) (val : v.denote S) {k₀ : k.denote S} {v₀ : v.denote S} {h₀ : ℕ}
    {l₀ r₀ : MapAVL (k.denote S) (v.denote S)}
    {stack' : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t) (hcap : t.numNodes ≤ cap)
    (x₂ : Data (42 + rOrd))
    (hx₂0 : 1 ≤ x₂.regs 0) (hx₂5 : x₂.regs 5 = 0) (hx₂6 : x₂.regs 6 = 1) (h10 : x₂.regs 10 = 1)
    (hfitCap : Fits w cap) (hkFits : k.Fits S W key) (hkeys : ∀ p ∈ t.toList, k.Fits S W p.1)
    (hSpace : Fits w (x₂.regs 0 + 6 + stack'.length * 18))
    (hz' : MapAVL.ZipperValid OI ltE key stack' (.node (k₀, v₀) h₀ l₀ r₀) t)
    (hv₀ : MapAVL.Valid OI ltE (.node (k₀, v₀) h₀ l₀ r₀))
    (heq' : eqE.eval OI (.cons k₀ (.cons key .nil)) = true)
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hvalRep : ValRep BRep (x₂.regs 0) x₂.mem v val (x₂.regs 4))
    (hrep₀ : MapRepAt BRep k v (x₂.regs 0) x₂.mem (.node (k₀, v₀) h₀ l₀ r₀) (x₂.regs 11))
    (hstk₀ : StackRepAt BRep k v (x₂.regs 0) x₂.mem stack' (.node (k₀, v₀) h₀ l₀ r₀) (x₂.regs 9)) :
    MSetFinishPost OI cap W BRep eqE ltE key val t x₂ (x₂.regs 0)
      (stack'.length * 193 + 28) (6 + stack'.length * 18) := by
  obtain ⟨x₃, hx₃, hext₃, hx₃sp, hx₃keep, hnewRep, hstk₃⟩ := mSetPhase2_found key val x₂ hx₂0
    hx₂6 h10 (hSpace.of_le (by omega)) hkeyRep hvalRep hrep₀ hstk₀
  obtain ⟨hnewV, hget'⟩ := valid_replace_root_key hord val v₀ hv₀ heq'
  have hroom : (mapLookup OI eqE t.toList key).isSome ∨ t.numNodes < cap :=
    Or.inl ((isSome_mapLookup OI eqE t.toList key).2
      ⟨(k₀, v₀), zipper_hole_subset hz' _ (by simp), heq'⟩)
  exact mSet_rebuild_and_loop hord key val ht hcap x₂ x₃ hx₂0 hx₂5 hx₂6 hx₃ hext₃ hx₃sp
    hx₃keep hfitCap hkFits hkeys hSpace hz' hnewV (δ := 0) (by simp [AVLTree.numNodes_node]) le_rfl
    (by simp [AVLTree.cachedHeight_node])
    (fun q hq => by
      simp only [MapAVL.toList_node, List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact Or.inr ⟨q, by simp [hq], rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨q, by simp [hq], rfl⟩)
    hget' hroom (by omega) hnewRep hstk₃

private theorem mSet_budget_le (cap eqCost ltCost h s a b c : ℕ)
    (hh : h ≤ 2 * RAM.bitLength cap) (hs : s ≤ 2 * RAM.bitLength cap) :
    h * (eqCost + ltCost + a) + b + s * c ≤
      (2 * RAM.bitLength cap) * (eqCost + ltCost + a + c) + b := by
  have h1 := Nat.mul_le_mul_right (eqCost + ltCost + a) hh
  have h2 := Nat.mul_le_mul_right c hs
  have h3 : (2 * RAM.bitLength cap) * (eqCost + ltCost + a) + (2 * RAM.bitLength cap) * c ≤
      (2 * RAM.bitLength cap) * (eqCost + ltCost + a + c) := by rw [← Nat.mul_add]
  omega

private theorem mSet_init_regs (x : Data (42 + rOrd)) (hzero : x.regs 5 = 0) :
    let root := mSetRootReg rOrd
    let zero := mSetZeroReg rOrd
    let curPtr := mSetCurPtr rOrd
    let stack := mSetStack rOrd
    let found := mSetFound rOrd
    let foundNode := mSetFoundNode rOrd
    ∃ x₁,
      (∀ {tail : Code .standard (42 + rOrd)} {y : Data (42 + rOrd)} {T : ℕ},
        ExecWithin w tail x₁ y T →
        ExecWithin (B := .standard) w ram[
          curPtr ← root; stack ← zero; found ← zero; foundNode ← zero; ⟪tail⟫ ]
          x y (4 + T)) ∧
      x₁.mem = x.mem ∧ (∀ j : Fin (42 + rOrd), j.val ≤ 6 → x₁.regs j = x.regs j) ∧
      x₁.regs 8 = x.regs 2 ∧ x₁.regs 9 = 0 ∧ x₁.regs 10 = 0 := by
  set x₁a := x.set (mSetCurPtr rOrd) (x.regs (mSetRootReg rOrd))
  set x₁b := x₁a.set (mSetStack rOrd) (x₁a.regs (mSetZeroReg rOrd))
  set x₁c := x₁b.set (mSetFound rOrd) (x₁b.regs (mSetZeroReg rOrd))
  set x₁ := x₁c.set (mSetFoundNode rOrd) (x₁c.regs (mSetZeroReg rOrd))
  have hx₁r : ∀ j : Fin (42 + rOrd), j.val ≤ 6 → x₁.regs j = x.regs j := fun j hj => by
    have hne : j ≠ 11 ∧ j ≠ 10 ∧ j ≠ 9 ∧ j ≠ 8 := by
      exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set)⟩
    simp [x₁, x₁c, x₁b, x₁a, mSetCurPtr_eq, mSetStack_eq, mSetFound_eq, mSetFoundNode_eq,
      Function.update_of_ne hne.1, Function.update_of_ne hne.2.1,
      Function.update_of_ne hne.2.2.1, Function.update_of_ne hne.2.2.2]
  refine ⟨x₁, fun h => (Exec.copy.within.seq (Exec.copy.within.seq
      (Exec.copy.within.seq (Exec.copy.within.seq h)))).mono (by omega), rfl, hx₁r, ?_, ?_, ?_⟩
  · simp [x₁, x₁c, x₁b, x₁a, mSetRootReg_eq, mSetCurPtr_eq, mSetStack_eq, mSetFound_eq,
      mSetFoundNode_eq,
      Function.update_of_ne (by fin_set : (8 : Fin (42 + rOrd)) ≠ 11),
      Function.update_of_ne (by fin_set : (8 : Fin (42 + rOrd)) ≠ 10),
      Function.update_of_ne (by fin_set : (8 : Fin (42 + rOrd)) ≠ 9)]
  · simp [x₁, x₁c, x₁b, x₁a, mSetZeroReg_eq, mSetCurPtr_eq, mSetStack_eq, mSetFound_eq,
      mSetFoundNode_eq, hzero,
      Function.update_of_ne (by fin_set : (9 : Fin (42 + rOrd)) ≠ 11),
      Function.update_of_ne (by fin_set : (9 : Fin (42 + rOrd)) ≠ 10),
      Function.update_of_ne (by fin_set : (5 : Fin (42 + rOrd)) ≠ 8)]
  · simp [x₁, x₁c, x₁b, x₁a, mSetZeroReg_eq, mSetCurPtr_eq, mSetStack_eq, mSetFound_eq,
      mSetFoundNode_eq, hzero,
      Function.update_of_ne (by fin_set : (10 : Fin (42 + rOrd)) ≠ 11),
      Function.update_of_ne (by fin_set : (5 : Fin (42 + rOrd)) ≠ 9),
      Function.update_of_ne (by fin_set : (5 : Fin (42 + rOrd)) ≠ 8)]

private theorem mSet_finish_mono (R : OrdRealization OI BRep eqE ltE rOrd)
    {key : k.denote S} {val : v.denote S} {t : MapAVL (k.denote S) (v.denote S)}
    {x₂ : Data (42 + rOrd)} {h0 s : ℕ} (hhBd : t.cachedHeight ≤ 2 * RAM.bitLength cap)
    (hs : s ≤ t.cachedHeight)
    (hx₂sp : x₂.regs 0 ≤ h0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3))
    (h : MSetFinishPost OI cap W BRep eqE ltE key val t x₂ (x₂.regs 0) (s * 193 + 28)
      (6 + s * 18)) :
    MSetFinishPost OI cap W BRep eqE ltE key val t x₂ h0 (t.cachedHeight * 193 + 28)
      (mSetSpaceBudget cap R.eqSpace R.ltSpace) := by
  obtain ⟨y, t', hy, hext, hysp, ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep⟩ := h
  have hspB := mSet_budget_le cap R.eqSpace R.ltSpace t.cachedHeight s 3 6 18 hhBd (hs.trans hhBd)
  have h318 : R.eqSpace + R.ltSpace + 3 + 18 = R.eqSpace + R.ltSpace + 21 := by omega
  simp only [mSetSpaceBudget] at hspB ⊢
  rw [h318] at hspB
  exact ⟨y, t', hy.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _), hext, by omega,
    ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep⟩

private theorem mSet_finish (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S) (val : v.denote S)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t) (hcap : t.numNodes ≤ cap)
    {h0 : ℕ} (x₂ : Data (42 + rOrd)) (hx₂0 : 1 ≤ x₂.regs 0) (hx₂5 : x₂.regs 5 = 0)
    (hx₂6 : x₂.regs 6 = 1) (hfitCap : Fits w cap) (hkFits : k.Fits S W key)
    (hkeys : ∀ p ∈ t.toList, k.Fits S W p.1)
    (hhBd : t.cachedHeight ≤ 2 * RAM.bitLength cap)
    (hx₂sp : x₂.regs 0 ≤ h0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3))
    (hSpace : Fits w (h0 + mSetSpaceBudget cap R.eqSpace R.ltSpace))
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hvalRep : ValRep BRep (x₂.regs 0) x₂.mem v val (x₂.regs 4))
    (htRep : MapRepAt BRep k v (x₂.regs 0) x₂.mem t (x₂.regs 2))
    (hp1 : (x₂.regs 10 = 1 ∧ ∃ k₀ v₀ h₀ l₀ r₀ stack',
        MapAVL.ZipperValid OI ltE key stack' (.node (k₀, v₀) h₀ l₀ r₀) t ∧
        stack'.length ≤ t.cachedHeight ∧
        MapAVL.Valid OI ltE (.node (k₀, v₀) h₀ l₀ r₀) ∧
        eqE.eval OI (.cons k₀ (.cons key .nil)) = true ∧
        MapRepAt BRep k v (x₂.regs 0) x₂.mem (.node (k₀, v₀) h₀ l₀ r₀) (x₂.regs 11) ∧
        StackRepAt BRep k v (x₂.regs 0) x₂.mem stack' (.node (k₀, v₀) h₀ l₀ r₀) (x₂.regs 9)) ∨
      (x₂.regs 10 = 0 ∧ ∃ stack', MapAVL.ZipperValid OI ltE key stack' .nil t ∧
        stack'.length ≤ t.cachedHeight ∧
        StackRepAt BRep k v (x₂.regs 0) x₂.mem stack' .nil (x₂.regs 9))) :
    MSetFinishPost OI cap W BRep eqE ltE key val t x₂ h0 (t.cachedHeight * 193 + 28)
      (mSetSpaceBudget cap R.eqSpace R.ltSpace) := by
  have mkSt : ∀ {s : ℕ}, s ≤ t.cachedHeight → Fits w (x₂.regs 0 + 6 + s * 18) := fun {s} hs =>
    hSpace.of_le (by
      have := mSet_budget_le cap R.eqSpace R.ltSpace t.cachedHeight s 3 6 18 hhBd (hs.trans hhBd)
      simp only [mSetSpaceBudget, show R.eqSpace + R.ltSpace + 3 + 18 =
        R.eqSpace + R.ltSpace + 21 by omega] at this ⊢
      omega)
  rcases hp1 with ⟨h10, k₀, v₀, h₀, l₀, r₀, stack', hz', hlen, hv₀, heq', hrep₀, hstk₀⟩ |
      ⟨h10, stack', hz', hlen, hstk₀⟩
  · exact mSet_finish_mono R hhBd hlen hx₂sp
      (mSet_found_finish hord key val ht hcap x₂ hx₂0 hx₂5 hx₂6 h10 hfitCap hkFits hkeys
        (mkSt hlen) hz' hv₀ heq' hkeyRep hvalRep hrep₀ hstk₀)
  · exact mSet_finish_mono R hhBd hlen hx₂sp
      (mSet_notFound_finish hord key val ht hcap x₂ hx₂0 hx₂5 hx₂6 h10 hfitCap hkFits hkeys
        (mkSt hlen) hz' hkeyRep hvalRep htRep hstk₀)

/-- Execute `mSetCode cap R.toOrdCode` within `mSetTimeBudget cap R.eqTime R.ltTime` instructions
and `mSetSpaceBudget cap R.eqSpace R.ltSpace` arena words, producing a `Valid` `MapAVL` `t'` within
capacity `cap` whose in-order list satisfies `MapEquiv` with `mSetVal`, represented both as
`MapAVL.Rep` and as `ValRep (.map cap k v)`. -/
theorem mSet_execWithin (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S) (val : v.denote S)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t) (hcap : t.numNodes ≤ cap)
    (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs (mSetHpReg rOrd)) (hzero : x.regs (mSetZeroReg rOrd) = 0)
    (hone : x.regs (mSetOneReg rOrd) = 1) (hW : W + max eqE.cost ltE.cost ≤ w)
    (hfitCap : Fits w cap) (hkFits : k.Fits S W key) (hkeys : ∀ p ∈ t.toList, k.Fits S W p.1)
    (hSpace : Fits w (x.regs (mSetHpReg rOrd) + mSetSpaceBudget cap R.eqSpace R.ltSpace))
    (hkeyRep : ValRep BRep (x.regs (mSetHpReg rOrd)) x.mem k key (x.regs (mSetKeyReg rOrd)))
    (hvalRep : ValRep BRep (x.regs (mSetHpReg rOrd)) x.mem v val (x.regs (mSetValReg rOrd)))
    (htRep : MapAVL.Rep w (x.regs (mSetHpReg rOrd)) x.mem
      (ValRep BRep (x.regs (mSetHpReg rOrd)) x.mem k)
      (ValRep BRep (x.regs (mSetHpReg rOrd)) x.mem v) t (x.regs (mSetRootReg rOrd))) :
    ∃ (y : Data (42 + rOrd)) (t' : MapAVL (k.denote S) (v.denote S)),
      ExecWithin w (mSetCode cap R.toOrdCode) x y (mSetTimeBudget cap R.eqTime R.ltTime) ∧
      PrefixFrame (x.regs (mSetHpReg rOrd)) (x.regs (mSetHpReg rOrd)) (y.regs (mSetHpReg rOrd))
        x.mem y.mem ∧
      y.regs (mSetHpReg rOrd) ≤ x.regs (mSetHpReg rOrd) + mSetSpaceBudget cap R.eqSpace R.ltSpace ∧
      MapAVL.Valid OI ltE t' ∧ t'.numNodes ≤ cap ∧ (∀ p ∈ t'.toList, k.Fits S W p.1) ∧
      MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val) ∧
      MapAVL.Rep w (y.regs (mSetHpReg rOrd)) y.mem
        (ValRep BRep (y.regs (mSetHpReg rOrd)) y.mem k)
        (ValRep BRep (y.regs (mSetHpReg rOrd)) y.mem v) t' (y.regs (mSetResReg rOrd)) ∧
      ValRep BRep (y.regs (mSetHpReg rOrd)) y.mem (.map cap k v) t'.toList
        (y.regs (mSetResReg rOrd)) := by
  rw [mSetHpReg_eq] at hpos hSpace hkeyRep hvalRep htRep
  rw [mSetZeroReg_eq] at hzero
  rw [mSetOneReg_eq] at hone
  rw [mSetKeyReg_eq] at hkeyRep
  rw [mSetValReg_eq] at hvalRep
  rw [mSetRootReg_eq] at htRep
  have hhBd := MapAVL.height_le_two_mul_bitLength ht.2.1 ht.2.2 hcap
  obtain ⟨x₁, hpre, hx₁m, hx₁r, hx₁8, hx₁9, hx₁10⟩ := mSet_init_regs x hzero
  have hle6 : ∀ a : ℕ, a ≤ 6 → (OfNat.ofNat a : Fin (42 + rOrd)).val ≤ 6 := fun a ha => by
    simp only [Fin.coe_ofNat_eq_mod]
    exact (Nat.mod_le _ _).trans ha
  have hx₁0 := hx₁r 0 (hle6 0 (by decide))
  have hx₁5 := (hx₁r 5 (hle6 5 (by decide))).trans hzero
  have hx₁6 := (hx₁r 6 (hle6 6 (by decide))).trans hone
  have hSp1 : Fits w (x₁.regs 0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3)) := hSpace.of_le (by
    have := mSet_budget_le cap R.eqSpace R.ltSpace t.cachedHeight 0 3 6 18 hhBd (Nat.zero_le _)
    have h318 : R.eqSpace + R.ltSpace + 3 + 18 = R.eqSpace + R.ltSpace + 21 := by omega
    simp only [mSetSpaceBudget] at this ⊢
    rw [h318] at this
    rw [hx₁0]
    omega)
  obtain ⟨x₂, hx₂, hext₂, hx₂sp, hx₂keep, hp1⟩ := mSetPhase1_loop R hord key t (stack := []) x₁
    (hx₁0 ▸ hpos) hx₁5 hx₁6 hx₁10 hW hkFits hkeys rfl ht hSp1
    (by simpa [hx₁0, hx₁m, hx₁r 3 (hle6 3 (by decide))] using hkeyRep)
    (by simpa [hx₁0, hx₁m, hx₁8] using htRep) (by rw [hx₁9, hx₁m]; exact .nil t)
  obtain ⟨y, t', hy, hext₃, hysp, ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep⟩ :=
    mSet_finish R hord key val ht hcap x₂ (hext₂.le.trans' (hx₁0 ▸ hpos))
      ((hx₂keep 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx₁5)
      ((hx₂keep 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx₁6)
      hfitCap hkFits hkeys hhBd hx₂sp (hx₁0 ▸ hSpace)
      (ValRep.frame_eq hext₂ (hx₂keep 3 (Or.inr (Or.inl rfl)))
        (by simpa [hx₁0, hx₁m, hx₁r 3 (hle6 3 (by decide))] using hkeyRep))
      (ValRep.frame_eq hext₂ (hx₂keep 4 (Or.inr (Or.inr (Or.inl rfl))))
        (by simpa [hx₁0, hx₁m, hx₁r 4 (hle6 4 (by decide))] using hvalRep))
      (MapAVL.Rep.frame_eq hext₂ (hx₂keep 2 (Or.inl rfl))
        (by simpa [hx₁0, hx₁m, hx₁r 2 (hle6 2 (by decide))] using htRep))
      (by simpa only [List.length_nil, Nat.add_zero] using hp1)
  have htB :=
    (mSet_budget_le cap R.eqTime R.ltTime t.cachedHeight t.cachedHeight 35 34 193 hhBd hhBd).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * RAM.bitLength cap)
        (show R.eqTime + R.ltTime + 35 + 193 ≤ R.eqTime + R.ltTime + 230 by omega)) 34)
  simp only [mSetTimeBudget] at htB ⊢
  rw [mSetHpReg_eq, mSetResReg_eq]
  exact ⟨y, t', (hpre (hx₂.seq hy)).mono (by omega),
    by simpa only [hx₁0, hx₁m] using hext₂.trans_frontier hext₃,
    by rw [← hx₁0]; exact hysp, ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep,
    hyrep.to_valRep hord ht'V.1 ht'Cap⟩

end TopLevel

end MapSet

end Cslib.Computability.CostedIR
