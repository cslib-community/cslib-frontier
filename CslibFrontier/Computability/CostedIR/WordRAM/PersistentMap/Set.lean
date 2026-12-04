/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Balance
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.FinIndex

/-!
# Path-copying persistent AVL insertion (`mSet`) for `CostedIR` on the word RAM

Implements and verifies `mSetCode`, the path-copying, AVL-rebalancing persistent map insertion
routine over `MapAVL.Rep` in the append-only bump arena (`PersistentMap.{AVL, Balance}`),
parameterized by a capacity `cap` (with width precondition `Fits w cap`), a width-independent
`OrdCode` comparator bundle for code generation, and an `OrdRealization` for `(eqE, ltE)`
satisfying `LawfulMapOrd` in `mSet_execWithin` (part of #2205).

## Main definitions

- `mSetHpReg`, `mSetResReg`, `mSetRootReg`, `mSetKeyReg`, `mSetValReg`, `mSetZeroReg`,
  `mSetOneReg`: caller register indices of `mSetCode` on `Fin (42 + rOrd)`.
- `mSetCur`..`mSetTmpSz`, `mSetBalMap`: internal scratch registers and `balanceCode` register-bank
  map of `mSetCode` (exposed as `abbrev`s solely so `@[expose] def mSetCode` shares one register
  definition with its proofs and remains reducible for concrete `Code.eval` clients).
- `mSetTimeBudget`, `mSetSpaceBudget`: instruction bound
  `(2 * RAM.bitLength cap) * (eqTime + ltTime + 230) + 36` and arena-word bound
  `(2 * RAM.bitLength cap) * (eqSpace + ltSpace + 21) + 6`.
- `mSetPhase1Body`, `mSetPhase2Code`, `mSetPhase3Body`, `mSetCode`: compiled search-descent loop
  body, leaf-replacement/allocation phase, path-copying rebalance loop body, and top-level
  persistent `mSet` routine (`mSetPhase*` are `@[expose]` solely so `mSetCode` remains reducible
  for concrete `Code.eval`).

## Main results

- `mSet_preserves`, `mSet_not_readsWidth`, `mSet_isRandFree`: register-preservation,
  width-independence, and randomness-freeness of `mSetCode`.
- `mSet_execWithin`: execution certificate assuming `Fits w cap`, showing `mSetCode cap R.toOrdCode`
  terminates within `mSetTimeBudget` instructions and `mSetSpaceBudget` arena words, extends memory
  via `PrefixFrame`, preserves `MapAVL.Valid` and capacity `t'.numNodes ≤ cap`, and produces both
  `MapAVL.Rep` and `ValRep (.map cap k v) t'.toList` for a balanced tree `t'` satisfying
  `MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val)`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM
open Cslib.DataStructure (AVLTree)

/-! ## 1. Registers, Budgets, and Program Definition (`mSetCode`) -/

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

/-- Internal `mSetCode` cursor register (exposed solely for `mSetCode` reducibility). -/
abbrev mSetCur (rOrd : ℕ) : Fin (42 + rOrd) := ⟨7, by omega⟩
/-- Internal `mSetCode` subtree pointer register (exposed solely for `mSetCode` reducibility). -/
abbrev mSetCurPtr (rOrd : ℕ) : Fin (42 + rOrd) := ⟨8, by omega⟩
/-- Internal `mSetCode` path-stack head register (exposed solely for `mSetCode` reducibility). -/
abbrev mSetStack (rOrd : ℕ) : Fin (42 + rOrd) := ⟨9, by omega⟩
/-- Internal `mSetCode` found flag register (exposed solely for `mSetCode` reducibility). -/
abbrev mSetFound (rOrd : ℕ) : Fin (42 + rOrd) := ⟨10, by omega⟩
/-- Internal `mSetCode` matched node pointer (exposed solely for `mSetCode` reducibility). -/
abbrev mSetFoundNode (rOrd : ℕ) : Fin (42 + rOrd) := ⟨11, by omega⟩
/-- Internal `mSetCode` comparator result register (exposed solely for `mSetCode` reducibility). -/
abbrev mSetCmp (rOrd : ℕ) : Fin (42 + rOrd) := ⟨12, by omega⟩
/-- Internal `mSetCode` branch direction register (exposed solely for `mSetCode` reducibility). -/
abbrev mSetDir (rOrd : ℕ) : Fin (42 + rOrd) := ⟨13, by omega⟩
/-- Internal `mSetCode` left temporary register (exposed solely for `mSetCode` reducibility). -/
abbrev mSetTmpL (rOrd : ℕ) : Fin (42 + rOrd) := ⟨14, by omega⟩
/-- Internal `mSetCode` right temporary register (exposed solely for `mSetCode` reducibility). -/
abbrev mSetTmpR (rOrd : ℕ) : Fin (42 + rOrd) := ⟨15, by omega⟩
/-- Internal `mSetCode` height temporary register (exposed solely for `mSetCode` reducibility). -/
abbrev mSetTmpH (rOrd : ℕ) : Fin (42 + rOrd) := ⟨16, by omega⟩
/-- Internal `mSetCode` size temporary register (exposed solely for `mSetCode` reducibility). -/
abbrev mSetTmpSz (rOrd : ℕ) : Fin (42 + rOrd) := ⟨17, by omega⟩

/-- Register bank map embedding `balanceCode` into `mSetCode` (exposed solely for `mSetCode`
reducibility). -/
abbrev mSetBalMap (rOrd : ℕ) : Fin 24 → Fin (42 + rOrd) :=
  fun i => ⟨18 + i.val, by omega⟩

local macro "fin_set" : tactic =>
  `(tactic| (try dsimp only [mSetHpReg, mSetResReg, mSetRootReg, mSetKeyReg, mSetValReg,
    mSetZeroReg, mSetOneReg]) <;>
    (first | fin_index |
      (simp (discharger := omega) only [Fin.ext_iff, ne_eq, Fin.val_natAdd, Fin.val_mk,
        Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] at * <;> omega) |
      (simp (discharger := omega) only [Fin.ext_iff, ne_eq, Fin.val_natAdd, Fin.val_mk,
        Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] <;> omega)))

/-- Instruction upper bound for `mSetCode` at capacity `cap` and comparator times
`(eqTime, ltTime)`. -/
@[expose] def mSetTimeBudget (cap eqTime ltTime : ℕ) : ℕ :=
  (2 * RAM.bitLength cap) * (eqTime + ltTime + 230) + 36

/-- Arena-word upper bound for `mSetCode` at capacity `cap` and comparator spaces
`(eqSpace, ltSpace)`. -/
@[expose] def mSetSpaceBudget (cap eqSpace ltSpace : ℕ) : ℕ :=
  (2 * RAM.bitLength cap) * (eqSpace + ltSpace + 21) + 6

/-- Phase 1 descent loop body of `mSetCode` (exposed solely so `@[expose] def mSetCode` remains
reducible for concrete `Code.eval`). -/
@[expose] def mSetPhase1Body {rOrd : ℕ} (C : OrdCode rOrd) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let key := mSetKeyReg rOrd; let zero := mSetZeroReg rOrd
  let one := mSetOneReg rOrd; let cur := mSetCur rOrd; let curPtr := mSetCurPtr rOrd
  let stack := mSetStack rOrd; let found := mSetFound rOrd; let foundNode := mSetFoundNode rOrd
  let cmp := mSetCmp rOrd; let dir := mSetDir rOrd; let tmpL := mSetTmpL rOrd
  let tmpR := mSetTmpR rOrd; let fOrd : Fin rOrd → Fin (42 + rOrd) := Fin.natAdd 42
  let rHp := fOrd C.hpReg; let rOne := fOrd C.oneReg; let rLhs := fOrd C.lhsReg
  let rRhs := fOrd C.rhsReg; let rRes := fOrd C.resReg
  ram[ tmpL ← *curPtr;
       rHp ← hp; rOne ← one; rLhs ← tmpL; rRhs ← key;
       ⟪C.eqCode.rename fOrd⟫;
       hp ← rHp; cmp ← rRes;
       if cmp = one then [
         found ← one; foundNode ← curPtr; curPtr ← zero
       ] else [
         rHp ← hp; rOne ← one; rLhs ← key; rRhs ← tmpL;
         ⟪C.ltCode.rename fOrd⟫;
         hp ← rHp; cmp ← rRes;
         if cmp = one then [
           dir ← zero;
           ⟪allocWords hp tmpR cur one ![curPtr, dir, stack]⟫;
           stack ← tmpR;
           ⟪readField curPtr curPtr cur 2⟫
         ] else [
           dir ← one;
           ⟪allocWords hp tmpR cur one ![curPtr, dir, stack]⟫;
           stack ← tmpR;
           ⟪readField curPtr curPtr cur 3⟫
         ]
       ] ]

/-- Phase 2 base-node replacement/insertion routine of `mSetCode` (exposed solely so `@[expose] def
mSetCode` remains reducible for concrete `Code.eval`). -/
@[expose] def mSetPhase2Code (cap rOrd : ℕ) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let res := mSetResReg rOrd; let root := mSetRootReg rOrd
  let key := mSetKeyReg rOrd; let val := mSetValReg rOrd; let zero := mSetZeroReg rOrd
  let one := mSetOneReg rOrd; let cur := mSetCur rOrd; let stack := mSetStack rOrd
  let found := mSetFound rOrd; let foundNode := mSetFoundNode rOrd; let tmpL := mSetTmpL rOrd
  let tmpR := mSetTmpR rOrd; let tmpH := mSetTmpH rOrd; let tmpSz := mSetTmpSz rOrd
  ram[ if found = one then [
         ⟪readField tmpL foundNode cur 2⟫;
         ⟪readField tmpR foundNode cur 3⟫;
         ⟪readField tmpH foundNode cur 4⟫;
         ⟪readField tmpSz foundNode cur 5⟫;
         ⟪allocWords hp res cur one ![key, val, tmpL, tmpR, tmpH, tmpSz]⟫
       ] else [
         ⟪mapTreeSize tmpSz root cur zero⟫;
         tmpH ← #cap;
         if tmpSz < tmpH then [
           tmpH ← one; tmpSz ← one;
           ⟪allocWords hp res cur one ![key, val, zero, zero, tmpH, tmpSz]⟫
         ] else [
           stack ← zero; res ← root
         ]
       ] ]

/-- Phase 3 zipper pop and `balanceCode` step of `mSetCode` (exposed solely so `@[expose] def
mSetCode` remains reducible for concrete `Code.eval`). -/
@[expose] def mSetPhase3Body (rOrd : ℕ) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let res := mSetResReg rOrd; let zero := mSetZeroReg rOrd
  let one := mSetOneReg rOrd; let cur := mSetCur rOrd; let stack := mSetStack rOrd
  let dir := mSetDir rOrd; let tmpL := mSetTmpL rOrd; let fBal := mSetBalMap rOrd
  let bHp := fBal 0; let bDst := fBal 1; let bZero := fBal 2; let bOne := fBal 3
  let bK := fBal 4; let bV := fBal 5; let bL := fBal 6; let bR := fBal 7
  ram[ tmpL ← *stack;
       ⟪readField dir stack cur 1⟫;
       ⟪readField stack stack cur 2⟫;
       ⟪loadNode4 bK bV bL bR tmpL cur⟫;
       if dir = zero then [ bL ← res ] else [ bR ← res ];
       bHp ← hp; bZero ← zero; bOne ← one;
       ⟪balanceCode.rename fBal⟫;
       hp ← bHp; res ← bDst ]

/-- Compiled path-copying persistent AVL `mSet` routine on `Fin (42 + rOrd)`. -/
@[expose] def mSetCode {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd) : Code .standard (42 + rOrd) :=
  let root := mSetRootReg rOrd; let zero := mSetZeroReg rOrd; let curPtr := mSetCurPtr rOrd
  let stack := mSetStack rOrd; let found := mSetFound rOrd; let foundNode := mSetFoundNode rOrd
  ram[ curPtr ← root; stack ← zero; found ← zero; foundNode ← zero;
       while zero < curPtr do [ ⟪mSetPhase1Body C⟫ ];
       ⟪mSetPhase2Code cap rOrd⟫;
       while zero < stack do [ ⟪mSetPhase3Body rOrd⟫ ] ]

private theorem mSetPhase1Body_preserves {rOrd : ℕ} (C : OrdCode rOrd)
    {j : Fin (42 + rOrd)} (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) :
    (mSetPhase1Body C).Preserves j := by
  have hf : ∀ a : Fin rOrd, Fin.natAdd 42 a ≠ j := fun a => by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact (by fin_set)
  have hneq : j ≠ mSetHpReg rOrd ∧ j ≠ mSetCur rOrd ∧ j ≠ mSetCurPtr rOrd ∧
      j ≠ mSetStack rOrd ∧ j ≠ mSetFound rOrd ∧ j ≠ mSetFoundNode rOrd ∧ j ≠ mSetCmp rOrd ∧
      j ≠ mSetDir rOrd ∧ j ≠ mSetTmpL rOrd ∧ j ≠ mSetTmpR rOrd := by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set), (by fin_set),
        (by fin_set), (by fin_set), (by fin_set), (by fin_set), (by fin_set)⟩
  rcases hneq with ⟨j0, j7, j8, j9, j10, j11, j12, j13, j14, j15⟩
  refine ⟨by simp [Code.Preserves, Op.dest, j14.symm],
    by simp [Code.Preserves, Op.dest, hf C.hpReg], by simp [Code.Preserves, Op.dest, hf C.oneReg],
    by simp [Code.Preserves, Op.dest, hf C.lhsReg], by simp [Code.Preserves, Op.dest, hf C.rhsReg],
    Code.preserves_rename_of_forall_ne C.eqCode _ j hf,
    by simp [Code.Preserves, Op.dest, j0.symm], by simp [Code.Preserves, Op.dest, j12.symm],
    ⟨⟨by simp [Code.Preserves, Op.dest, j10.symm],
      by simp [Code.Preserves, Op.dest, j11.symm], by simp [Code.Preserves, Op.dest, j8.symm]⟩,
     ⟨by simp [Code.Preserves, Op.dest, hf C.hpReg],
      by simp [Code.Preserves, Op.dest, hf C.oneReg],
      by simp [Code.Preserves, Op.dest, hf C.lhsReg],
      by simp [Code.Preserves, Op.dest, hf C.rhsReg],
      Code.preserves_rename_of_forall_ne C.ltCode _ j hf,
      by simp [Code.Preserves, Op.dest, j0.symm], by simp [Code.Preserves, Op.dest, j12.symm],
      ⟨⟨by simp [Code.Preserves, Op.dest, j13.symm],
        allocWords_preserves _ _ _ _ ![_, _, _] j0 j15 j7,
        by simp [Code.Preserves, Op.dest, j9.symm], readField_preserves _ _ _ 2 j8 j7⟩,
       ⟨by simp [Code.Preserves, Op.dest, j13.symm],
        allocWords_preserves _ _ _ _ ![_, _, _] j0 j15 j7,
        by simp [Code.Preserves, Op.dest, j9.symm], readField_preserves _ _ _ 3 j8 j7⟩⟩⟩⟩⟩

private theorem mSetPhase23_preserves (cap rOrd : ℕ)
    {j : Fin (42 + rOrd)} (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) :
    (mSetPhase2Code cap rOrd).Preserves j ∧ (mSetPhase3Body rOrd).Preserves j := by
  have hneq : j ≠ mSetHpReg rOrd ∧ j ≠ mSetResReg rOrd ∧ j ≠ mSetCur rOrd ∧
      j ≠ mSetStack rOrd ∧ j ≠ mSetDir rOrd ∧ j ≠ mSetTmpL rOrd ∧ j ≠ mSetTmpR rOrd ∧
      j ≠ mSetTmpH rOrd ∧ j ≠ mSetTmpSz rOrd := by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set), (by fin_set),
        (by fin_set), (by fin_set), (by fin_set), (by fin_set)⟩
  rcases hneq with ⟨j0, j1, j7, j9, j13, j14, j15, j16, j17⟩
  have hbal : ∀ a : Fin 24, mSetBalMap rOrd a ≠ j := fun a => by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> fin_set
  constructor
  · refine ⟨⟨readField_preserves _ _ _ 2 j14 j7, readField_preserves _ _ _ 3 j15 j7,
      readField_preserves _ _ _ 4 j16 j7, readField_preserves _ _ _ 5 j17 j7,
      allocWords_preserves _ _ _ _ ![_, _, _, _, _, _] j0 j1 j7⟩,
     ⟨readNullableField_preserves _ _ _ _ 5 j17 j7,
      by simp [Code.Preserves, Op.dest, j16.symm],
      ⟨⟨by simp [Code.Preserves, Op.dest, j16.symm],
        by simp [Code.Preserves, Op.dest, j17.symm],
        allocWords_preserves _ _ _ _ ![_, _, _, _, _, _] j0 j1 j7⟩,
       ⟨by simp [Code.Preserves, Op.dest, j9.symm],
        by simp [Code.Preserves, Op.dest, j1.symm]⟩⟩⟩⟩
  · refine ⟨by simp [Code.Preserves, Op.dest, j14.symm],
      readField_preserves _ _ _ 1 j13 j7, readField_preserves _ _ _ 2 j9 j7,
      loadNode4_preserves _ _ _ _ _ _ (hbal 4).symm (hbal 5).symm (hbal 6).symm (hbal 7).symm j7,
      ⟨by simp [Code.Preserves, Op.dest, hbal 6], by simp [Code.Preserves, Op.dest, hbal 7]⟩,
      by simp [Code.Preserves, Op.dest, hbal 0], by simp [Code.Preserves, Op.dest, hbal 2],
      by simp [Code.Preserves, Op.dest, hbal 3],
      Code.preserves_rename_of_forall_ne balanceCode _ j hbal,
      by simp [Code.Preserves, Op.dest, j0.symm], by simp [Code.Preserves, Op.dest, j1.symm]⟩

/-- `mSetCode cap C` preserves the caller input registers `(root, key, val, zero, one)`. -/
theorem mSet_preserves {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd) :
    (mSetCode cap C).Preserves (mSetRootReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetKeyReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetValReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetZeroReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetOneReg rOrd) := by
  have step : ∀ {j : Fin (42 + rOrd)}, (j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) →
      (mSetCode cap C).Preserves j := by
    intro j hj
    have ⟨hp2, hp3⟩ := mSetPhase23_preserves cap rOrd hj
    have hinit : j ≠ mSetCurPtr rOrd ∧ j ≠ mSetStack rOrd ∧
        j ≠ mSetFound rOrd ∧ j ≠ mSetFoundNode rOrd := by
      rcases hj with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set)⟩
    exact ⟨by simp [Code.Preserves, Op.dest, hinit.1.symm],
      by simp [Code.Preserves, Op.dest, hinit.2.1.symm],
      by simp [Code.Preserves, Op.dest, hinit.2.2.1.symm],
      by simp [Code.Preserves, Op.dest, hinit.2.2.2.symm],
      mSetPhase1Body_preserves C hj, hp2, hp3⟩
  exact ⟨step (Or.inl (by fin_set)), step (Or.inr (Or.inl (by fin_set))),
    step (Or.inr (Or.inr (Or.inl (by fin_set)))),
    step (Or.inr (Or.inr (Or.inr (Or.inl (by fin_set))))),
    step (Or.inr (Or.inr (Or.inr (Or.inr (by fin_set)))))⟩

/-- `mSetCode cap C` does not inspect the physical word width `w` when `C.eqCode` and `C.ltCode`
do not. -/
theorem mSet_not_readsWidth {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd)
    (heq : ¬C.eqCode.ReadsWidth) (hlt : ¬C.ltCode.ReadsWidth) :
    ¬(mSetCode cap C).ReadsWidth := by
  have heq' : ¬(C.eqCode.rename (Fin.natAdd 42)).ReadsWidth :=
    mt (Code.readsWidth_rename _ _).mp heq
  have hlt' : ¬(C.ltCode.rename (Fin.natAdd 42)).ReadsWidth :=
    mt (Code.readsWidth_rename _ _).mp hlt
  have hbal : ¬(balanceCode.rename (mSetBalMap rOrd)).ReadsWidth :=
    mt (Code.readsWidth_rename _ _).mp balanceCode_not_readsWidth
  simp [mSetCode, mSetPhase1Body, mSetPhase2Code, mSetPhase3Body, mapTreeSize, Code.ReadsWidth,
    Op.ReadsWidth, heq', hlt', hbal, allocWords_not_readsWidth, readField_not_readsWidth,
    readNullableField_not_readsWidth, loadNode4_not_readsWidth]

/-- `mSetCode cap C` is deterministic (`rand`-free) when `C.eqCode` and `C.ltCode` are. -/
theorem mSet_isRandFree {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd)
    (heq : C.eqCode.IsRandFree) (hlt : C.ltCode.IsRandFree) :
    (mSetCode cap C).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial,
   ⟨trivial, trivial, trivial, trivial, trivial, Code.isRandFree_rename _ heq, trivial,
    trivial,
    ⟨⟨trivial, trivial, trivial⟩,
     ⟨trivial, trivial, trivial, trivial, Code.isRandFree_rename _ hlt, trivial,
      trivial,
      ⟨⟨trivial, allocWords_isRandFree .., trivial, readField_isRandFree ..⟩,
       ⟨trivial, allocWords_isRandFree .., trivial, readField_isRandFree ..⟩⟩⟩⟩⟩,
   ⟨⟨readField_isRandFree .., readField_isRandFree .., readField_isRandFree ..,
     readField_isRandFree .., allocWords_isRandFree ..⟩,
    ⟨readNullableField_isRandFree .., trivial,
     ⟨⟨trivial, trivial, allocWords_isRandFree ..⟩, ⟨trivial, trivial⟩⟩⟩⟩,
   ⟨trivial, readField_isRandFree .., readField_isRandFree .., loadNode4_isRandFree ..,
    ⟨trivial, trivial⟩, trivial, trivial, trivial, Code.isRandFree_rename _ balanceCode_isRandFree,
    trivial, trivial⟩⟩

/-! ## 2. Phase 1: Binary-Search Descent and Path Stack Construction -/

private theorem mSetPhase1_push_alloc {B : Type} {S : SortInterp B} {w rOrd : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    (dirBit : Bool) (x₃ : Data (42 + rOrd))
    (hpos : 1 ≤ x₃.regs 0) (hone : x₃.regs 6 = 1) (hzero : x₃.regs 5 = 0)
    (hSpace : Fits w (x₃.regs 0 + 3))
    (hhd : (.node (k₀, v₀) h l r : MapAVL (k.denote S) (v.denote S)).HeightConsistent)
    (hcurRep : MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) (.node (k₀, v₀) h l r) (x₃.regs 8))
    (hstk : MapAVL.PathStackRep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) stack (.node (k₀, v₀) h l r) (x₃.regs 9)) :
    let hp := mSetHpReg rOrd; let one := mSetOneReg rOrd; let cur := mSetCur rOrd
    let curPtr := mSetCurPtr rOrd; let stackR := mSetStack rOrd; let dir := mSetDir rOrd
    let tmpR := mSetTmpR rOrd; let dSrc := if dirBit then one else mSetZeroReg rOrd
    let seg : Code .standard (42 + rOrd) := ram[
      dir ← dSrc; ⟪allocWords hp tmpR cur one ![curPtr, dir, stackR]⟫; stackR ← tmpR ]
    let sib := if dirBit then l else r
    let next := if dirBit then r else l
    ∃ x₆, Exec w seg x₃ x₆ 11 ∧ x₆.regs 0 = x₃.regs 0 + 3 ∧ x₆.regs 8 = x₃.regs 8 ∧
      PrefixFrame (x₃.regs 0) (x₃.regs 0) (x₆.regs 0) x₃.mem x₆.mem ∧
      MapAVL.PathStackRep w (x₆.regs 0) x₆.mem (ValRep BRep (x₆.regs 0) x₆.mem k)
        (ValRep BRep (x₆.regs 0) x₆.mem v) ((k₀, v₀, dirBit, sib) :: stack) next (x₆.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j ≠ 0 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 15 →
        x₆.regs j = x₃.regs j := by
  have hm0 : mSetHpReg rOrd = 0 := by fin_set
  have hm5 : mSetZeroReg rOrd = 5 := by fin_set
  have hm6 : mSetOneReg rOrd = 6 := by fin_set
  have hm8 : mSetCurPtr rOrd = 8 := by fin_set
  have hm9 : mSetStack rOrd = 9 := by fin_set
  have hm13 : mSetDir rOrd = 13 := by fin_set
  have hm15 : mSetTmpR rOrd = 15 := by fin_set
  set x₄ := x₃.set (mSetDir rOrd) (x₃.regs (if dirBit then mSetOneReg rOrd else mSetZeroReg rOrd))
  have hx₄r : ∀ j : Fin (42 + rOrd), j ≠ 13 → x₄.regs j = x₃.regs j := fun j hj => by
    simp [x₄, hm13, Function.update_of_ne hj]
  have hx₄dir : x₄.regs 13 = if dirBit then 1 else 0 := by
    rw [← hm13]; cases dirBit <;> simp [x₄, hm5, hm6, hone, hzero]
  obtain ⟨x₅, hx₅, hx₅tr, hx₅hp, -, hext₅, hcell₅, hx₅r⟩ :=
    allocWords_exec (mSetHpReg rOrd) (mSetTmpR rOrd) (mSetCur rOrd) (mSetOneReg rOrd)
      ![mSetCurPtr rOrd, mSetDir rOrd, mSetStack rOrd] x₄ (by fin_set)
      (fun i => by fin_cases i <;> (dsimp; fin_set)) (by fin_set) (by fin_set) (by fin_set)
      (by fin_set) (by rw [hm6, hx₄r 6 (by fin_set)]; exact hone)
      (by rw [hm0, hx₄r 0 (by fin_set)]; exact hSpace)
  rw [hm15] at hx₅tr; rw [hm0] at hx₅tr hx₅hp hext₅
  set x₆ := x₅.set (mSetStack rOrd) (x₅.regs (mSetTmpR rOrd))
  have hx₆r : ∀ j : Fin (42 + rOrd), j ≠ 9 → x₆.regs j = x₅.regs j := fun j hj => by
    simp [x₆, hm9, Function.update_of_ne hj]
  have hx₆0 : x₆.regs 0 = x₃.regs 0 + 3 := by
    rw [hx₆r 0 (by fin_set), hx₅hp, hx₄r 0 (by fin_set)]
  have hx₆9 : x₆.regs 9 = x₃.regs 0 := by simp [x₆, hm9, hm15, hx₅tr, hx₄r 0 (by fin_set)]
  have hx₆8 : x₆.regs 8 = x₃.regs 8 := by
    rw [hx₆r 8 (by fin_set), hx₅r 8 (by fin_set) (by fin_set) (by fin_set), hx₄r 8 (by fin_set)]
  have hext' : PrefixFrame (x₃.regs 0) (x₃.regs 0) (x₆.regs 0) x₃.mem x₆.mem := by
    simpa only [hx₆0, hx₅hp, show x₆.mem = x₅.mem from rfl,
      show x₄.mem = x₃.mem from rfl, hx₄r 0 (by fin_set)] using hext₅
  have hcell₅' : (Block.mk (x₆.regs 9) 3).Realizes x₆.mem
      ![x₃.regs 8, if dirBit then 1 else 0, x₃.regs 9] := by
    intro i; have hi := hcell₅ i; rw [hm15] at hi; rw [hx₅tr, hx₄r 0 (by fin_set)] at hi
    fin_cases i
    · simpa [Block.read, show x₆.mem = x₅.mem from rfl, hx₆9, hm8, hx₄r 8 (by fin_set)] using hi
    · simpa [Block.read, show x₆.mem = x₅.mem from rfl, hx₆9, hm13, hx₄dir] using hi
    · simpa [Block.read, show x₆.mem = x₅.mem from rfl, hx₆9, hm9, hx₄r 9 (by fin_set)] using hi
  have hpar : MapAVL.parentTree k₀ v₀ dirBit (if dirBit then r else l) (if dirBit then l else r) =
      .node (k₀, v₀) h l r := by
    cases dirBit <;> simp [MapAVL.parentTree, hhd.1, Nat.add_comm 1]
  refine ⟨x₆, Exec.copy.seq (hx₅.seq Exec.copy), hx₆0, hx₆8, hext',
    .cons (by rw [hx₆9]; exact hpos) (by rw [hx₆9, hx₆0])
      (by rw [hx₆9]; exact hSpace.of_le (by omega)) hcell₅'
      (hpar ▸ MapAVL.Rep.frame_eq hext' rfl hcurRep)
      (hpar ▸ hstk.frame hext' (fun _ _ => ValRep.frame hext') (fun _ _ => ValRep.frame hext')),
    fun j j0 j7 j9 j13 j15 => ?_⟩
  rw [hx₆r j j9, hx₅r j (by rwa [hm0]) (by rwa [hm15]) (by rwa [(by fin_set : mSetCur rOrd = 7)]),
    hx₄r j j13]

private theorem mSetPhase1_push_child {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {ltE : Expr O [k, k] .bool} {key : k.denote S}
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)}
    (dirBit : Bool) (off : ℕ) (x₃ : Data (42 + rOrd))
    (hpos : 1 ≤ x₃.regs 0) (hone : x₃.regs 6 = 1) (hzero : x₃.regs 5 = 0)
    (hSpace : Fits w (x₃.regs 0 + 3))
    (hdir : if dirBit then ltE.eval OI (.cons k₀ (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons k₀ .nil)) = true)
    (hoff : off = if dirBit then 3 else 2)
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hcurRep : MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) (.node (k₀, v₀) h l r) (x₃.regs 8))
    (hstk : MapAVL.PathStackRep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) stack (.node (k₀, v₀) h l r) (x₃.regs 9)) :
    let hp := mSetHpReg rOrd; let one := mSetOneReg rOrd; let cur := mSetCur rOrd
    let curPtr := mSetCurPtr rOrd; let stackR := mSetStack rOrd; let dir := mSetDir rOrd
    let tmpR := mSetTmpR rOrd; let dSrc := if dirBit then one else mSetZeroReg rOrd
    let seg : Code .standard (42 + rOrd) := ram[
      dir ← dSrc;
      ⟪allocWords hp tmpR cur one ![curPtr, dir, stackR]⟫;
      stackR ← tmpR;
      ⟪readField curPtr curPtr cur off⟫ ]
    let sib := if dirBit then l else r
    let next := if dirBit then r else l
    ∃ y, ExecWithin w seg x₃ y 14 ∧ y.regs 0 = x₃.regs 0 + 3 ∧
      PrefixFrame (x₃.regs 0) (x₃.regs 0) (y.regs 0) x₃.mem y.mem ∧
      MapAVL.ZipperValid OI ltE key ((k₀, v₀, dirBit, sib) :: stack) next origRoot ∧
      MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) ((k₀, v₀, dirBit, sib) :: stack) next (y.regs 9) ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) next (y.regs 8) ∧
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 10 →
        y.regs j = x₃.regs j := by
  have hm8 : mSetCurPtr rOrd = 8 := by fin_set
  have hcur' := hcurRep
  cases hcur' with
  | node _ hbound _ _ _ _ hcell _ _ hlRep hrRep =>
    obtain ⟨x₆, hx₆, hx₆0, hx₆8, hext₆, hstk₆, hx₆keep⟩ :=
      mSetPhase1_push_alloc dirBit x₃ hpos hone hzero hSpace hcurV.2.1 hcurRep hstk
    have hoffLe : off ≤ 3 := by cases dirBit <;> simp [hoff]
    obtain ⟨y, hy, hy8, hym, hyr⟩ := readField_exec (mSetCurPtr rOrd) (mSetCurPtr rOrd)
      (mSetCur rOrd) off x₆ (by fin_set) (by rw [hm8, hx₆8]; exact hSpace.of_le (by omega))
    rw [hm8] at hy8
    have hy0 : y.regs 0 = x₃.regs 0 + 3 := (hyr 0 (by fin_set) (by fin_set)).trans hx₆0
    have hext' : PrefixFrame (x₃.regs 0) (x₃.regs 0) (y.regs 0) x₃.mem y.mem := by
      simpa only [hy0, hym, ← hx₆0] using hext₆
    have hy9 : y.regs 9 = x₆.regs 9 := hyr 9 (by fin_set) (by fin_set)
    have hpar : MapAVL.parentTree k₀ v₀ dirBit (if dirBit then r else l) (if dirBit then l else r) =
        .node (k₀, v₀) h l r := by
      cases dirBit <;> simp [MapAVL.parentTree, hcurV.2.1.1, Nat.add_comm 1]
    have hread : x₆.mem (x₆.regs 8 + off) = x₃.mem (x₃.regs 8 + off) := by
      rw [hx₆8]; exact hext₆.read_eq (by omega)
    refine ⟨y, ExecWithin.seq_shift3 ((hx₆.within.seq hy.within).mono (by omega)),
      hy0, hext', ⟨hpar ▸ hcurV, hdir, hpar ▸ hz⟩, ?_, ?_, fun j hj => ?_⟩
    · simpa only [hy0, hym, hy9, ← hx₆0] using hstk₆
    · cases dirBit <;> simp only [↓reduceIte, Bool.false_eq_true] at hoff
      · have h2 := hcell 2; simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h2
        rw [hoff] at hy8 hread; rw [hy8, hread, h2]; exact MapAVL.Rep.frame_eq hext' rfl hlRep
      · have h3 := hcell 3; simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h3
        rw [hoff] at hy8 hread; rw [hy8, hread, h3]; exact MapAVL.Rep.frame_eq hext' rfl hrRep
    · have jne : j ≠ 0 ∧ j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 13 ∧ j ≠ 15 := by
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(by fin_set), (by fin_set), (by fin_set), (by fin_set), (by fin_set), (by fin_set)⟩
      exact (hyr j (by rw [hm8]; exact jne.2.2.1)
          (by rw [(by fin_set : mSetCur rOrd = 7)]; exact jne.2.1)).trans
        (hx₆keep j jne.1 jne.2.1 jne.2.2.2.1 jne.2.2.2.2.1 jne.2.2.2.2.2)

private theorem mSetPhase1_step_ne_branch {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd space : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {ltE : Expr O [k, k] .bool} (key : k.denote S)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (hltBool : Bool) (x₂ x₃ : Data (42 + rOrd))
    (hpos : 1 ≤ x₂.regs 0) (hzero : x₂.regs 5 = 0) (hone : x₂.regs 6 = 1)
    (hSpace : Fits w (x₂.regs 0 + space + 3))
    (hext₃ : PrefixFrame (x₂.regs 0) (x₂.regs 0) (x₃.regs 0) x₂.mem x₃.mem)
    (hsp₃ : x₃.regs 0 ≤ x₂.regs 0 + space)
    (hcmp₃ : x₃.regs 12 = if hltBool then 1 else 0)
    (hx₃keep : ∀ j : Fin (42 + rOrd), j.val < 42 → j ≠ 0 → j ≠ 12 → x₃.regs j = x₂.regs j)
    (hdir : if !hltBool then ltE.eval OI (.cons k₀ (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons k₀ .nil)) = true)
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hcurRep : MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs 8))
    (hstk : MapAVL.PathStackRep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) stack (.node (k₀, v₀) h l r) (x₂.regs 9)) :
    let hp := mSetHpReg rOrd; let zero := mSetZeroReg rOrd; let one := mSetOneReg rOrd
    let cur := mSetCur rOrd; let curPtr := mSetCurPtr rOrd; let stackR := mSetStack rOrd
    let cmp := mSetCmp rOrd; let dir := mSetDir rOrd; let tmpR := mSetTmpR rOrd
    let tail : Code .standard (42 + rOrd) := ram[
      if cmp = one then [
        dir ← zero; ⟪allocWords hp tmpR cur one ![curPtr, dir, stackR]⟫;
        stackR ← tmpR; ⟪readField curPtr curPtr cur 2⟫
      ] else [
        dir ← one; ⟪allocWords hp tmpR cur one ![curPtr, dir, stackR]⟫;
        stackR ← tmpR; ⟪readField curPtr curPtr cur 3⟫
      ] ]
    let dirBit := !hltBool
    let sib := if dirBit then l else r
    let next := if dirBit then r else l
    ∃ y, ExecWithin w tail x₃ y 16 ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      y.regs 0 ≤ x₂.regs 0 + space + 3 ∧
      MapAVL.ZipperValid OI ltE key ((k₀, v₀, dirBit, sib) :: stack) next origRoot ∧
      MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) ((k₀, v₀, dirBit, sib) :: stack) next (y.regs 9) ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) next (y.regs 8) ∧
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 10 →
        y.regs j = x₂.regs j := by
  have hm6 : mSetOneReg rOrd = 6 := by fin_set
  have hm12 : mSetCmp rOrd = 12 := by fin_set
  have hx₃0 : 1 ≤ x₃.regs 0 := hext₃.le.trans' hpos
  have hx₃5 : x₃.regs 5 = 0 := (hx₃keep 5 (by fin_set) (by fin_set) (by fin_set)).trans hzero
  have hx₃6 : x₃.regs 6 = 1 := (hx₃keep 6 (by fin_set) (by fin_set) (by fin_set)).trans hone
  have hcur₃ := MapAVL.Rep.frame_eq hext₃ (hx₃keep 8 (by fin_set) (by fin_set) (by fin_set)) hcurRep
  have hstk₃ : MapAVL.PathStackRep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) stack (.node (k₀, v₀) h l r) (x₃.regs 9) := by
    rw [hx₃keep 9 (by fin_set) (by fin_set) (by fin_set)]
    exact hstk.frame hext₃ (fun _ _ => ValRep.frame hext₃) (fun _ _ => ValRep.frame hext₃)
  obtain ⟨y, hy, hy0, hext₄, hz', hstk', hnext, hykeep⟩ := mSetPhase1_push_child (!hltBool)
    (if !hltBool then 3 else 2) x₃ hx₃0 hx₃6 hx₃5 (hSpace.of_le (by omega)) hdir rfl hz
    hcurV hcur₃ hstk₃
  refine ⟨y, ?_, hext₃.trans_frontier hext₄, by rw [hy0]; omega, hz', hstk', hnext,
    fun j hj => ?_⟩
  · cases hltBool
    · have hcmp : ¬Cond.Holds (.eq (mSetCmp rOrd) (mSetOneReg rOrd)) x₃ := by
        simp [Cond.Holds, hm12, hm6, hcmp₃, hx₃6]
      exact (ExecWithin.branch_neg hcmp hy).mono (by omega)
    · have hcmp : Cond.Holds (.eq (mSetCmp rOrd) (mSetOneReg rOrd)) x₃ := by
        simp [Cond.Holds, hm12, hm6, hcmp₃, hx₃6]
      exact (ExecWithin.branch_pos hcmp hy).mono (by omega)
  · exact (hykeep j hj).trans (hx₃keep j
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (by fin_set))
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (by fin_set))
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (by fin_set)))

private theorem mSetPhase1_step_ne {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x₂ : Data (42 + rOrd))
    (hpos : 1 ≤ x₂.regs 0) (hzero : x₂.regs 5 = 0) (hone : x₂.regs 6 = 1)
    (hW : W + max eqE.cost ltE.cost ≤ w) (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x₂.regs 0 + R.ltSpace + 3))
    (heqf : eqE.eval OI (.cons k₀ (.cons key .nil)) = false)
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hk0Rep : ValRep BRep (x₂.regs 0) x₂.mem k k₀ (x₂.regs 14))
    (hcurRep : MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs 8))
    (hstk : MapAVL.PathStackRep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) stack (.node (k₀, v₀) h l r) (x₂.regs 9)) :
    let hp := mSetHpReg rOrd; let keyR := mSetKeyReg rOrd; let zero := mSetZeroReg rOrd
    let one := mSetOneReg rOrd; let cur := mSetCur rOrd; let curPtr := mSetCurPtr rOrd
    let stackR := mSetStack rOrd; let cmp := mSetCmp rOrd; let dir := mSetDir rOrd
    let tmpL := mSetTmpL rOrd; let tmpR := mSetTmpR rOrd
    let fOrd : Fin rOrd → Fin (42 + rOrd) := Fin.natAdd 42
    let rHp := fOrd R.hpReg; let rOne := fOrd R.oneReg; let rLhs := fOrd R.lhsReg
    let rRhs := fOrd R.rhsReg; let rRes := fOrd R.resReg
    let body : Code .standard (42 + rOrd) := ram[
      rHp ← hp; rOne ← one; rLhs ← keyR; rRhs ← tmpL;
      ⟪R.ltCode.rename fOrd⟫; hp ← rHp; cmp ← rRes;
      if cmp = one then [
        dir ← zero; ⟪allocWords hp tmpR cur one ![curPtr, dir, stackR]⟫;
        stackR ← tmpR; ⟪readField curPtr curPtr cur 2⟫
      ] else [
        dir ← one; ⟪allocWords hp tmpR cur one ![curPtr, dir, stackR]⟫;
        stackR ← tmpR; ⟪readField curPtr curPtr cur 3⟫
      ] ]
    let dirBit := !ltE.eval OI (.cons key (.cons k₀ .nil))
    let sib := if dirBit then l else r
    let next := if dirBit then r else l
    ∃ y, ExecWithin w body x₂ y (R.ltTime + 23) ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      y.regs 0 ≤ x₂.regs 0 + R.ltSpace + 3 ∧
      MapAVL.ZipperValid OI ltE key ((k₀, v₀, dirBit, sib) :: stack) next origRoot ∧
      MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) ((k₀, v₀, dirBit, sib) :: stack) next (y.regs 9) ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) next (y.regs 8) ∧
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 10 →
        y.regs j = x₂.regs j := by
  have hm0 : mSetHpReg rOrd = 0 := by fin_set
  have hm6 : mSetOneReg rOrd = 6 := by fin_set
  have hm12 : mSetCmp rOrd = 12 := by fin_set
  obtain ⟨x₃, hx₃, hext₃, hsp₃, hcmp₃, hx₃keep⟩ := R.callBank_execWithin false
    (mSetHpReg rOrd) (mSetOneReg rOrd) (mSetKeyReg rOrd) (mSetTmpL rOrd) (mSetCmp rOrd)
    key k₀ x₂ (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by rw [hm0]; exact hpos) (by rw [hm6]; exact hone) hkFits hk0Fits
    (by simp only [Bool.cond_false]; omega)
    (by rw [hm0]; simpa only [Bool.cond_false] using hSpace.of_le (by omega))
    (by rw [hm0, (by fin_set : mSetKeyReg rOrd = 3)]; exact hkeyRep)
    (by rw [hm0, (by fin_set : mSetTmpL rOrd = 14)]; exact hk0Rep)
  simp only [Bool.cond_false] at hx₃ hext₃ hsp₃ hcmp₃
  rw [hm0] at hext₃ hsp₃; rw [hm12] at hcmp₃
  rw [hm0, hm12] at hx₃keep
  have hdir : if !ltE.eval OI (.cons key (.cons k₀ .nil)) then
      ltE.eval OI (.cons k₀ (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons k₀ .nil)) = true := by
    cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil))
    · rcases hord.trichotomy key k₀ with h1 | h1 | h1
      · exact absurd h1 (by rw [hlt]; exact Bool.false_ne_true)
      · exact absurd ((hord.eq_symm _ _).trans h1) (by rw [heqf]; exact Bool.false_ne_true)
      · exact h1
    · rfl
  obtain ⟨y, hy, hext, hsp, hz', hstk', hnext, hykeep⟩ := mSetPhase1_step_ne_branch key
    (ltE.eval OI (.cons key (.cons k₀ .nil))) x₂ x₃ hpos hzero hone hSpace hext₃ hsp₃ hcmp₃
    hx₃keep hdir hz hcurV hcurRep hstk
  have hx₃' := hx₃
  simp only [← ExecWithin.seq_assoc] at hx₃'
  exact ⟨y, by simpa only [← ExecWithin.seq_assoc] using (hx₃'.seq hy).mono (by omega),
    hext, hsp, hz', hstk', hnext, hykeep⟩

private theorem mSetPhase1_step_prep {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    (key : k.denote S) (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hone : x.regs 6 = 1)
    (hW : W + max eqE.cost ltE.cost ≤ w) (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x.regs 0 + R.eqSpace))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hcurRep : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (.node (k₀, v₀) h l r) (x.regs 8))
    (hstk : MapAVL.PathStackRep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) stack (.node (k₀, v₀) h l r) (x.regs 9)) :
    let hp := mSetHpReg rOrd; let keyR := mSetKeyReg rOrd; let one := mSetOneReg rOrd
    let cmp := mSetCmp rOrd; let tmpL := mSetTmpL rOrd; let curPtr := mSetCurPtr rOrd
    let fOrd : Fin rOrd → Fin (42 + rOrd) := Fin.natAdd 42
    let rHp := fOrd R.hpReg; let rOne := fOrd R.oneReg; let rLhs := fOrd R.lhsReg
    let rRhs := fOrd R.rhsReg; let rRes := fOrd R.resReg
    let pre : Code .standard (42 + rOrd) := ram[
      tmpL ← *curPtr; rHp ← hp; rOne ← one; rLhs ← tmpL; rRhs ← keyR;
      ⟪R.eqCode.rename fOrd⟫; hp ← rHp; cmp ← rRes ]
    ∃ x₂, ExecWithin w pre x x₂ (R.eqTime + 7) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (x₂.regs 0) x.mem x₂.mem ∧
      x₂.regs 0 ≤ x.regs 0 + R.eqSpace ∧
      x₂.regs 12 = (if eqE.eval OI (.cons k₀ (.cons key .nil)) then 1 else 0) ∧
      ValRep BRep (x₂.regs 0) x₂.mem k k₀ (x₂.regs 14) ∧
      MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
        (ValRep BRep (x₂.regs 0) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs 8) ∧
      MapAVL.PathStackRep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
        (ValRep BRep (x₂.regs 0) x₂.mem v) stack (.node (k₀, v₀) h l r) (x₂.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j.val < 42 → j ≠ 0 → j ≠ 12 → j ≠ 14 → x₂.regs j = x.regs j := by
  have hm0 : mSetHpReg rOrd = 0 := by fin_set
  have hm6 : mSetOneReg rOrd = 6 := by fin_set
  have hm8 : mSetCurPtr rOrd = 8 := by fin_set
  have hm12 : mSetCmp rOrd = 12 := by fin_set
  have hm14 : mSetTmpL rOrd = 14 := by fin_set
  have hcur' := hcurRep
  cases hcur' with
  | node _ _ _ _ _ _ hcell hk0Rep _ _ _ =>
    set x₁ := x.set (mSetTmpL rOrd) (x.mem (x.regs (mSetCurPtr rOrd)))
    have hx₁k0 : ValRep BRep (x₁.regs 0) x₁.mem k k₀ (x₁.regs 14) := by
      have h0 := hcell 0
      simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_zero,
        Matrix.cons_val_zero] at h0
      simpa only [x₁, Data.set_regs, Data.set_mem, hm14, Function.update_self,
        Function.update_of_ne (by fin_set : (0 : Fin (42 + rOrd)) ≠ 14), hm8, h0] using hk0Rep
    have hx₁r : ∀ j : Fin (42 + rOrd), j ≠ 14 → x₁.regs j = x.regs j := fun j hj => by
      simp [x₁, Function.update_of_ne (by fin_set : j ≠ mSetTmpL rOrd)]
    obtain ⟨x₂, hx₂, hext₂, hsp₂, hcmp₂, hx₂keep⟩ := R.callBank_execWithin true
      (mSetHpReg rOrd) (mSetOneReg rOrd) (mSetTmpL rOrd) (mSetKeyReg rOrd) (mSetCmp rOrd)
      k₀ key x₁ (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
      (by rw [hm0, hx₁r 0 (by fin_set)]; exact hpos)
      (by rw [hm6]; exact (hx₁r 6 (by fin_set)).trans hone) hk0Fits hkFits
      (by simp only [Bool.cond_true]; omega)
      (by rw [hm0, hx₁r 0 (by fin_set)]; simpa only [Bool.cond_true] using hSpace)
      (by rw [hm0, hm14]; exact hx₁k0)
      (by rw [hm0, (by fin_set : mSetKeyReg rOrd = 3), hx₁r 0 (by fin_set), hx₁r 3 (by fin_set)]
          exact hkeyRep)
    simp only [Bool.cond_true] at hx₂ hext₂ hsp₂ hcmp₂
    rw [hm0] at hext₂ hsp₂; rw [hm12] at hcmp₂
    have hext₂' : PrefixFrame (x.regs 0) (x.regs 0) (x₂.regs 0) x.mem x₂.mem := by
      simpa only [hx₁r 0 (by fin_set), show x₁.mem = x.mem from rfl] using hext₂
    have hkeep₂ : ∀ j : Fin (42 + rOrd), j.val < 42 → j ≠ 0 → j ≠ 12 → j ≠ 14 →
        x₂.regs j = x.regs j := fun j hj j0 j12 j14 =>
      (hx₂keep j hj (by fin_set) (by fin_set)).trans (hx₁r j j14)
    refine ⟨x₂, (Exec.load.within.seq hx₂).mono (by omega), hext₂',
      by simpa only [hx₁r 0 (by fin_set)] using hsp₂, hcmp₂,
      ValRep.frame_eq hext₂ (hx₂keep 14 (by fin_set) (by fin_set) (by fin_set)) hx₁k0,
      MapAVL.Rep.frame_eq hext₂'
        (hkeep₂ 8 (by fin_set) (by fin_set) (by fin_set) (by fin_set)) hcurRep,
      ?_, hkeep₂⟩
    rw [hkeep₂ 9 (by fin_set) (by fin_set) (by fin_set) (by fin_set)]
    exact hstk.frame hext₂' (fun _ _ => ValRep.frame hext₂') (fun _ _ => ValRep.frame hext₂')

private theorem mSetPhase1_step_eq_exec {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    (key : k.denote S) (x x₂ : Data (42 + rOrd))
    (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1)
    (hext₂ : PrefixFrame (x.regs 0) (x.regs 0) (x₂.regs 0) x.mem x₂.mem)
    (hsp₂ : x₂.regs 0 ≤ x.regs 0 + R.eqSpace)
    (hcmp₂ : x₂.regs 12 = (if eqE.eval OI (.cons k₀ (.cons key .nil)) then 1 else 0))
    (hcur₂ : MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs 8))
    (hstk₂ : MapAVL.PathStackRep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) stack (.node (k₀, v₀) h l r) (x₂.regs 9))
    (hkeep₂ : ∀ j : Fin (42 + rOrd), j.val < 42 → j ≠ 0 → j ≠ 12 → j ≠ 14 →
      x₂.regs j = x.regs j)
    (heq : eqE.eval OI (.cons k₀ (.cons key .nil)) = true) :
    let zero := mSetZeroReg rOrd; let one := mSetOneReg rOrd; let curPtr := mSetCurPtr rOrd
    let found := mSetFound rOrd; let foundNode := mSetFoundNode rOrd
    let seg : Code .standard (42 + rOrd) := ram[ found ← one; foundNode ← curPtr; curPtr ← zero ]
    Cond.Holds (.eq (mSetCmp rOrd) one) x₂ ∧
    ∃ y, Exec w seg x₂ y 3 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + R.eqSpace ∧ y.regs 10 = 1 ∧ y.regs 11 = x.regs 8 ∧
      y.regs 8 = 0 ∧ y.regs 9 = x.regs 9 ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (.node (k₀, v₀) h l r) (y.regs 11) ∧
      MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) stack (.node (k₀, v₀) h l r) (y.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j := by
  have hm5 : mSetZeroReg rOrd = 5 := by fin_set
  have hm6 : mSetOneReg rOrd = 6 := by fin_set
  have hm8 : mSetCurPtr rOrd = 8 := by fin_set
  have hm10 : mSetFound rOrd = 10 := by fin_set
  have hm11 : mSetFoundNode rOrd = 11 := by fin_set
  have hm12 : mSetCmp rOrd = 12 := by fin_set
  have h5_2 : x₂.regs 5 = 0 :=
    (hkeep₂ 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hzero
  have h6_2 : x₂.regs 6 = 1 :=
    (hkeep₂ 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hone
  have hcmpC : Cond.Holds (.eq (mSetCmp rOrd) (mSetOneReg rOrd)) x₂ := by
    simp [Cond.Holds, hm12, hm6, hcmp₂, heq, h6_2]
  set y := ((x₂.set (mSetFound rOrd) (x₂.regs (mSetOneReg rOrd))).set
    (mSetFoundNode rOrd) (x₂.regs (mSetCurPtr rOrd))).set
    (mSetCurPtr rOrd) (x₂.regs (mSetZeroReg rOrd))
  have hy_keep : ∀ j : Fin (42 + rOrd), j ≠ 8 → j ≠ 10 → j ≠ 11 → y.regs j = x₂.regs j :=
    fun j j8 j10 j11 => by
      simp [y, hm8, hm10, hm11, Function.update_of_ne j8, Function.update_of_ne j11,
        Function.update_of_ne j10]
  have hy0 : y.regs 0 = x₂.regs 0 := hy_keep 0 (by fin_set) (by fin_set) (by fin_set)
  have hy11' : y.regs 11 = x₂.regs 8 := by
    simp [y, hm11, hm8, Function.update_of_ne (by fin_set : (11 : Fin (42 + rOrd)) ≠ 8)]
  have hy9 : y.regs 9 = x₂.regs 9 := hy_keep 9 (by fin_set) (by fin_set) (by fin_set)
  refine ⟨hcmpC, y, Exec.copy.seq (Exec.copy.seq Exec.copy),
    by simpa only [hy0, show y.mem = x₂.mem from rfl] using hext₂, by rw [hy0]; exact hsp₂,
    by simp [y, hm10, hm6, Function.update_of_ne (by fin_set : (10 : Fin (42 + rOrd)) ≠ 8),
      Function.update_of_ne (by fin_set : (10 : Fin (42 + rOrd)) ≠ 11), hm8, hm11, h6_2],
    hy11'.trans (hkeep₂ 8 (by fin_set) (by fin_set) (by fin_set) (by fin_set)),
    by simp [y, hm8, hm5, h5_2],
    hy9.trans (hkeep₂ 9 (by fin_set) (by fin_set) (by fin_set) (by fin_set)),
    by simpa only [hy11', hy0, show y.mem = x₂.mem from rfl] using hcur₂,
    by simpa only [hy9, hy0, show y.mem = x₂.mem from rfl] using hstk₂, fun j hj => ?_⟩
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    exact (hy_keep _ (by fin_set) (by fin_set) (by fin_set)).trans
      (hkeep₂ _ (by fin_set) (by fin_set) (by fin_set) (by fin_set))

private theorem mSetPhase1_step {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1)
    (hW : W + max eqE.cost ltE.cost ≤ w) (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x.regs 0 + R.eqSpace + R.ltSpace + 3))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hcurRep : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (.node (k₀, v₀) h l r) (x.regs 8))
    (hstk : MapAVL.PathStackRep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) stack (.node (k₀, v₀) h l r) (x.regs 9)) :
    (eqE.eval OI (.cons k₀ (.cons key .nil)) = true →
      ∃ y, ExecWithin w (mSetPhase1Body R.toOrdCode) x y (R.eqTime + 11) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + R.eqSpace ∧ y.regs 10 = 1 ∧ y.regs 11 = x.regs 8 ∧
        y.regs 8 = 0 ∧ y.regs 9 = x.regs 9 ∧
        MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
          (ValRep BRep (y.regs 0) y.mem v) (.node (k₀, v₀) h l r) (y.regs 11) ∧
        MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
          (ValRep BRep (y.regs 0) y.mem v) stack (.node (k₀, v₀) h l r) (y.regs 9) ∧
        ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 →
          y.regs j = x.regs j) ∧
    (eqE.eval OI (.cons k₀ (.cons key .nil)) = false →
      let dirBit := !ltE.eval OI (.cons key (.cons k₀ .nil))
      let sib := if dirBit then l else r
      let next := if dirBit then r else l
      ∃ y, ExecWithin w (mSetPhase1Body R.toOrdCode) x y (R.eqTime + R.ltTime + 32) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + R.eqSpace + R.ltSpace + 3 ∧
        MapAVL.ZipperValid OI ltE key ((k₀, v₀, dirBit, sib) :: stack) next origRoot ∧
        MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
          (ValRep BRep (y.regs 0) y.mem v) ((k₀, v₀, dirBit, sib) :: stack) next (y.regs 9) ∧
        MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
          (ValRep BRep (y.regs 0) y.mem v) next (y.regs 8) ∧
        ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 10 →
          y.regs j = x.regs j) := by
  obtain ⟨x₂, hx₂, hext₂, hsp₂, hcmp₂, hk0₂, hcur₂, hstk₂, hkeep₂⟩ :=
    mSetPhase1_step_prep R key x hpos hone hW hkFits hk0Fits (hSpace.of_le (by omega))
      hkeyRep hcurRep hstk
  have hx₂' := hx₂
  simp only [← ExecWithin.seq_assoc] at hx₂'
  constructor
  · intro heq
    obtain ⟨hcmpC, y, hy, hext, hsp, h10, h11, h8, h9, hyRep, hyStk, hykeep⟩ :=
      mSetPhase1_step_eq_exec R key x x₂ hzero hone hext₂ hsp₂ hcmp₂ hcur₂ hstk₂ hkeep₂ heq
    exact ⟨y, by simpa only [mSetPhase1Body, ← ExecWithin.seq_assoc] using
      (hx₂'.seq (ExecWithin.branch_pos hcmpC hy.within)).mono (by omega),
      hext, hsp, h10, h11, h8, h9, hyRep, hyStk, hykeep⟩
  · intro heqf
    have hm6 : mSetOneReg rOrd = 6 := by fin_set
    have hm12 : mSetCmp rOrd = 12 := by fin_set
    have h0_2 : 1 ≤ x₂.regs 0 := hext₂.le.trans' hpos
    have h5_2 : x₂.regs 5 = 0 :=
      (hkeep₂ 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hzero
    have h6_2 : x₂.regs 6 = 1 :=
      (hkeep₂ 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hone
    have hcmpC : ¬Cond.Holds (.eq (mSetCmp rOrd) (mSetOneReg rOrd)) x₂ := by
      simp [Cond.Holds, hm12, hm6, hcmp₂, heqf, h6_2]
    obtain ⟨y, hy, hext₃, hsp₃, hz', hstk', hnext, hykeep⟩ := mSetPhase1_step_ne R hord key x₂
      h0_2 h5_2 h6_2 hW hkFits hk0Fits (hSpace.of_le (by omega)) heqf hz hcurV
      (ValRep.frame_eq hext₂ (hkeep₂ 3 (by fin_set) (by fin_set) (by fin_set) (by fin_set)) hkeyRep)
      hk0₂ hcur₂ hstk₂
    refine ⟨y, by simpa only [mSetPhase1Body, ← ExecWithin.seq_assoc] using
        (hx₂'.seq (ExecWithin.branch_neg hcmpC hy)).mono (by omega),
      hext₂.trans_frontier hext₃, by omega, hz', hstk', hnext, fun j hj => ?_⟩
    exact (hykeep j hj).trans (hkeep₂ j
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (by fin_set))
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (by fin_set))
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (by fin_set))
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (by fin_set)))

private def Phase1Post {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
    {w rOrd : ℕ} {BRep : BaseRepr S w} {k v : Ty B} {eqE ltE : Expr O [k, k] .bool}
    (key : k.denote S) (origRoot : MapAVL (k.denote S) (v.denote S)) (y : Data (42 + rOrd))
    (stackLen h : ℕ) : Prop :=
  (y.regs 10 = 1 ∧ ∃ k₀ v₀ h₀ l₀ r₀ stack',
    MapAVL.ZipperValid OI ltE key stack' (.node (k₀, v₀) h₀ l₀ r₀) origRoot ∧
    stack'.length + 1 ≤ stackLen + h ∧
    MapAVL.Valid OI ltE (.node (k₀, v₀) h₀ l₀ r₀) ∧
    eqE.eval OI (.cons k₀ (.cons key .nil)) = true ∧
    MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
      (ValRep BRep (y.regs 0) y.mem v) (.node (k₀, v₀) h₀ l₀ r₀) (y.regs 11) ∧
    MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
      (ValRep BRep (y.regs 0) y.mem v) stack' (.node (k₀, v₀) h₀ l₀ r₀) (y.regs 9)) ∨
  (y.regs 10 = 0 ∧ ∃ stack',
    MapAVL.ZipperValid OI ltE key stack' .nil origRoot ∧
    stack'.length ≤ stackLen + h ∧
    MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
      (ValRep BRep (y.regs 0) y.mem v) stack' .nil (y.regs 9))

private theorem Phase1Post.mono_h {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
    {w rOrd : ℕ} {BRep : BaseRepr S w} {k v : Ty B} {eqE ltE : Expr O [k, k] .bool}
    {key : k.denote S} {origRoot : MapAVL (k.denote S) (v.denote S)} {y : Data (42 + rOrd)}
    {s₁ s₂ h₁ h₂ : ℕ} (hs : s₁ + h₁ ≤ s₂ + h₂)
    (hp : Phase1Post (BRep := BRep) (eqE := eqE) (ltE := ltE) (OI := OI)
      key origRoot y s₁ h₁) :
    Phase1Post (BRep := BRep) (eqE := eqE) (ltE := ltE) (OI := OI)
      key origRoot y s₂ h₂ := by
  rcases hp with ⟨h10, k₀, v₀, h₀, l₀, r₀, st, hz, hl, hv, he, hr, hst⟩ | ⟨h10, st, hz, hl, hst⟩
  · exact Or.inl ⟨h10, k₀, v₀, h₀, l₀, r₀, st, hz, by omega, hv, he, hr, hst⟩
  · exact Or.inr ⟨h10, st, hz, by omega, hst⟩

private abbrev MSetPhase1Inv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (key : k.denote S) (origRoot cur : MapAVL (k.denote S) (v.denote S)) : Prop :=
  ∀ {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    (x : Data (42 + rOrd)),
    1 ≤ x.regs 0 → x.regs 5 = 0 → x.regs 6 = 1 → x.regs 10 = 0 →
    W + max eqE.cost ltE.cost ≤ w → k.Fits S W key →
    (∀ p ∈ cur.toList, k.Fits S W p.1) →
    MapAVL.ZipperValid OI ltE key stack cur origRoot →
    MapAVL.Valid OI ltE cur →
    Fits w (x.regs 0 + cur.cachedHeight * (R.eqSpace + R.ltSpace + 3)) →
    ValRep BRep (x.regs 0) x.mem k key (x.regs 3) →
    MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) cur (x.regs 8) →
    MapAVL.PathStackRep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) stack cur (x.regs 9) →
    ∃ y, ExecWithin w (.loop (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd))
        (mSetPhase1Body R.toOrdCode)) x y (cur.cachedHeight * (R.eqTime + R.ltTime + 35) + 2) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + cur.cachedHeight * (R.eqSpace + R.ltSpace + 3) ∧
      (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j) ∧
      Phase1Post (BRep := BRep) (eqE := eqE) (ltE := ltE) (OI := OI)
        key origRoot y stack.length cur.cachedHeight

private theorem mSetPhase1_loop {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S)
    {origRoot : MapAVL (k.denote S) (v.denote S)}
    (cur : MapAVL (k.denote S) (v.denote S)) :
    MSetPhase1Inv (W := W) R key origRoot cur := by
  have ⟨hm5, hm8⟩ : mSetZeroReg rOrd = 5 ∧ mSetCurPtr rOrd = 8 := ⟨by fin_set, by fin_set⟩
  induction cur with
  | nil =>
    intro stack x _ hzero _ hfound _ _ _ hz _ _ _ hcur hstk
    have hx8 : x.regs 8 = 0 := hcur.nil_ptr
    exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.Holds, hm5, hm8, hzero, hx8])).mono (by omega),
      PrefixFrame.refl le_rfl, by omega, fun _ _ => rfl,
      Or.inr ⟨hfound, stack, hz, by simp, hstk⟩⟩
  | node kv h l r ihl ihr =>
    rcases kv with ⟨k₀, v₀⟩
    intro stack x hpos hzero hone hfound hW hkFits hkeys hz hcurV hSpace hkeyRep hcur hstk
    have hcond : Cond.Holds (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd)) x := by
      cases hcur with
      | node h1 _ _ _ _ _ _ _ _ _ _ => simp only [Cond.Holds, hm5, hm8, hzero]; exact h1
    obtain ⟨hh, hcl, hcr⟩ := hcurV.2.1
    have hh1 : 1 ≤ (AVLTree.node (k₀, v₀) h l r).cachedHeight := by simp [hh]
    obtain ⟨hStepEq, hStepNe⟩ := mSetPhase1_step R hord key x hpos hzero hone hW hkFits
      (hkeys (k₀, v₀) (by simp)) (hSpace.of_le (by nlinarith)) hkeyRep hz hcurV hcur hstk
    by_cases heq : eqE.eval OI (.cons k₀ (.cons key .nil)) = true
    · obtain ⟨y, hy, hext, hsp, hy10, hy11, hy8, hy9, hyRep, hyStk, hykeep⟩ := hStepEq heq
      refine ⟨y, (ExecWithin.loop_once hcond hy (by simp [Cond.Holds, hm5, hm8, hy8])).mono
        (by nlinarith), hext, by nlinarith, hykeep,
        Or.inl ⟨hy10, k₀, v₀, h, l, r, stack, hz, by omega, hcurV, heq, hyRep, hyStk⟩⟩
    · have heqf : eqE.eval OI (.cons k₀ (.cons key .nil)) = false := Bool.eq_false_iff.2 heq
      obtain ⟨y₁, hy₁, hext₁, hsp₁, hz', hstk', hnext, hykeep⟩ := hStepNe heqf
      set dirBit := ltE.eval OI (.cons key (.cons k₀ .nil))
      let ch : MapAVL (k.denote S) (v.denote S) := if dirBit then l else r
      have hchEq : (if !ltE.eval OI (.cons key (.cons k₀ .nil)) then r else l) = ch := by
        dsimp only [ch]; rw [show ltE.eval OI (.cons key (.cons k₀ .nil)) = dirBit from rfl]
        cases dirBit <;> rfl
      rw [hchEq] at hz' hstk' hnext
      have hm : ch.cachedHeight ≤ max l.cachedHeight r.cachedHeight := by
        cases hdb : dirBit <;> simp only [ch, hdb, ↓reduceIte, Bool.false_eq_true] <;>
          [exact le_max_right _ _; exact le_max_left _ _]
      have hchV : MapAVL.Valid OI ltE ch := by
        cases hdb : dirBit <;> simp only [ch, hdb, ↓reduceIte, Bool.false_eq_true] <;>
          [exact ⟨hcurV.1.2.1, hcr, hcurV.2.2.2.2.2⟩; exact ⟨hcurV.1.1, hcl, hcurV.2.2.2.2.1⟩]
      have hchKeys : ∀ p ∈ ch.toList, k.Fits S W p.1 := fun p hp => hkeys p (by
        cases hdb : dirBit <;> simp only [ch, hdb, ↓reduceIte, Bool.false_eq_true] at hp <;>
          simp_all [MapAVL.toList_node])
      have hSpace' := hSpace
      simp only [AVLTree.cachedHeight_node, hh, Nat.add_mul, Nat.one_mul] at hSpace' ⊢
      have htm := Nat.mul_le_mul_right (R.eqTime + R.ltTime + 35) hm
      have hsm := Nat.mul_le_mul_right (R.eqSpace + R.ltSpace + 3) hm
      have ihCh : MSetPhase1Inv (W := W) R key origRoot ch := by
        cases hdb : dirBit <;> simp only [ch, hdb, ↓reduceIte, Bool.false_eq_true] <;>
          [exact ihr; exact ihl]
      obtain ⟨y₂, hy₂, hext₂, hsp₂, hy₂k, hpost₂⟩ := ihCh y₁ (hext₁.le.trans' hpos)
        ((hykeep 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hzero)
        ((hykeep 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hone)
        ((hykeep 10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans hfound)
        hW hkFits hchKeys hz' hchV (hSpace'.of_le (by omega))
        (ValRep.frame_eq hext₁ (hykeep 3 (Or.inr (Or.inl rfl))) hkeyRep) hnext hstk'
      simp only [List.length_cons] at hpost₂
      refine ⟨y₂, (ExecWithin.loop_iter hcond hy₁ hy₂).mono (by omega),
        hext₁.trans_frontier hext₂, by omega, fun j hj => (hy₂k j hj).trans (hykeep j (by
          rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp)), hpost₂.mono_h (by omega)⟩

/-! ## 3. Phase 2: Existing-Node Replacement and Fresh Leaf Insertion -/

private theorem mSetPhase2_found_reads {w rOrd : ℕ} (x : Data (42 + rOrd))
    (hfitFn : Fits w (x.regs 11 + 5)) :
    let fn := mSetFoundNode rOrd; let cur := mSetCur rOrd
    let seg : Code .standard (42 + rOrd) := ram[
      ⟪readField (mSetTmpL rOrd) fn cur 2⟫; ⟪readField (mSetTmpR rOrd) fn cur 3⟫;
      ⟪readField (mSetTmpH rOrd) fn cur 4⟫; ⟪readField (mSetTmpSz rOrd) fn cur 5⟫ ]
    ∃ x₄, Exec w seg x x₄ 12 ∧ x₄.mem = x.mem ∧
      x₄.regs 14 = x.mem (x.regs 11 + 2) ∧ x₄.regs 15 = x.mem (x.regs 11 + 3) ∧
      x₄.regs 16 = x.mem (x.regs 11 + 4) ∧ x₄.regs 17 = x.mem (x.regs 11 + 5) ∧
      ∀ j : Fin (42 + rOrd), j ≠ 7 → j ≠ 14 → j ≠ 15 → j ≠ 16 → j ≠ 17 →
        x₄.regs j = x.regs j := by
  have hm7 : mSetCur rOrd = 7 := by fin_set
  have hm11 : mSetFoundNode rOrd = 11 := by fin_set
  have hm14 : mSetTmpL rOrd = 14 := by fin_set
  have hm15 : mSetTmpR rOrd = 15 := by fin_set
  have hm16 : mSetTmpH rOrd = 16 := by fin_set
  have hm17 : mSetTmpSz rOrd = 17 := by fin_set
  obtain ⟨x₁, hx₁, hx₁l, hx₁m, hx₁r⟩ := readField_exec (mSetTmpL rOrd) (mSetFoundNode rOrd)
    (mSetCur rOrd) 2 x (by fin_set) (by rw [hm11]; exact hfitFn.of_le (by omega))
  have hx₁11 : x₁.regs 11 = x.regs 11 := hx₁r 11 (by fin_set) (by fin_set)
  obtain ⟨x₂, hx₂, hx₂r, hx₂m, hx₂r2⟩ := readField_exec (mSetTmpR rOrd) (mSetFoundNode rOrd)
    (mSetCur rOrd) 3 x₁ (by fin_set) (by rw [hm11, hx₁11]; exact hfitFn.of_le (by omega))
  have hx₂11 : x₂.regs 11 = x.regs 11 := (hx₂r2 11 (by fin_set) (by fin_set)).trans hx₁11
  obtain ⟨x₃, hx₃, hx₃h, hx₃m, hx₃r3⟩ := readField_exec (mSetTmpH rOrd) (mSetFoundNode rOrd)
    (mSetCur rOrd) 4 x₂ (by fin_set) (by rw [hm11, hx₂11]; exact hfitFn.of_le (by omega))
  have hx₃11 : x₃.regs 11 = x.regs 11 := (hx₃r3 11 (by fin_set) (by fin_set)).trans hx₂11
  obtain ⟨x₄, hx₄, hx₄sz, hx₄m, hx₄r4⟩ := readField_exec (mSetTmpSz rOrd) (mSetFoundNode rOrd)
    (mSetCur rOrd) 5 x₃ (by fin_set) (by rw [hm11, hx₃11]; exact hfitFn)
  rw [hm11] at hx₁l hx₂r hx₃h hx₄sz; rw [hm14] at hx₁l; rw [hm15] at hx₂r
  rw [hm16] at hx₃h; rw [hm17] at hx₄sz
  refine ⟨x₄, hx₁.seq (hx₂.seq (hx₃.seq hx₄)), by rw [hx₄m, hx₃m, hx₂m, hx₁m],
    by rw [hx₄r4 14 (by fin_set) (by fin_set), hx₃r3 14 (by fin_set) (by fin_set),
      hx₂r2 14 (by fin_set) (by fin_set), hx₁l],
    by rw [hx₄r4 15 (by fin_set) (by fin_set), hx₃r3 15 (by fin_set) (by fin_set),
      hx₂r, hx₁11, hx₁m],
    by rw [hx₄r4 16 (by fin_set) (by fin_set), hx₃h, hx₂11, hx₂m, hx₁m],
    by rw [hx₄sz, hx₃11, hx₃m, hx₂m, hx₁m], fun j j7 j14 j15 j16 j17 => by
      rw [hx₄r4 j (by rwa [hm17]) (by rwa [hm7]), hx₃r3 j (by rwa [hm16]) (by rwa [hm7]),
        hx₂r2 j (by rwa [hm15]) (by rwa [hm7]), hx₁r j (by rwa [hm14]) (by rwa [hm7])]⟩

private theorem mSetPhase2_found {B : Type} {S : SortInterp B} {w rOrd : ℕ} {BRep : BaseRepr S w}
    {k v : Ty B} {key : k.denote S} (val : v.denote S)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    (cap : ℕ) (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hone : x.regs 6 = 1) (hfound : x.regs 10 = 1)
    (hSpace : Fits w (x.regs 0 + 6))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hvalRep : ValRep BRep (x.regs 0) x.mem v val (x.regs 4))
    (hnode : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (.node (k₀, v₀) h l r) (x.regs 11))
    (hstk : MapAVL.PathStackRep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) stack (.node (k₀, v₀) h l r) (x.regs 9)) :
    ∃ y, ExecWithin w (mSetPhase2Code cap rOrd) x y 28 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + 6 ∧
      (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j) ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (.node (key, val) h l r) (y.regs 1) ∧
      MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) stack (.node (k₀, v₀) h l r) (y.regs 9) := by
  cases hnode with
  | node _ _ _ hfitH hfitSz hh hcell _ _ hlRep hrRep =>
    have hm0 : mSetHpReg rOrd = 0 := by fin_set
    have hm1 : mSetResReg rOrd = 1 := by fin_set
    have hm6 : mSetOneReg rOrd = 6 := by fin_set
    have hm10 : mSetFound rOrd = 10 := by fin_set
    obtain ⟨x₄, hx₄, hm4, hx₄l, hx₄r, hx₄h, hx₄sz', hkeep4⟩ :=
      mSetPhase2_found_reads x (hSpace.of_le (by omega))
    have h0_4 := hkeep4 0 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    obtain ⟨y, hy, hydst, hyhp, -, hext, hcell', hyr⟩ :=
      allocWords_exec (mSetHpReg rOrd) (mSetResReg rOrd) (mSetCur rOrd) (mSetOneReg rOrd)
        ![mSetKeyReg rOrd, mSetValReg rOrd, mSetTmpL rOrd, mSetTmpR rOrd, mSetTmpH rOrd,
          mSetTmpSz rOrd] x₄ (by fin_set) (fun i => by fin_cases i <;> (dsimp; fin_set))
        (by fin_set) (by fin_set) (by fin_set) (by fin_set)
        (by rw [hm6, hkeep4 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)]
            exact hone) (by rw [hm0, h0_4]; exact hSpace)
    rw [hm0] at hydst hyhp hext; rw [hm1] at hydst hcell'
    have hext' : PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem := by
      simpa only [h0_4, hm4] using hext
    have hc4 : x.mem (x.regs 11 + 4) = h := by simpa [Block.Realizes, Block.read] using hcell 4
    have hc5 : x.mem (x.regs 11 + 5) = l.numNodes + 1 + r.numNodes := by
      simpa [Block.Realizes, Block.read] using hcell 5
    have hcb : (Block.mk (y.regs 1) 6).Realizes y.mem
        ![x.regs 3, x.regs 4, x.mem (x.regs 11 + 2), x.mem (x.regs 11 + 3), h,
          l.numNodes + 1 + r.numNodes] := by
      intro i; fin_cases i
      · simpa [Block.Realizes, Block.read, (by fin_set : mSetKeyReg rOrd = 3),
          hkeep4 3 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)]
          using hcell' 0
      · simpa [Block.Realizes, Block.read, (by fin_set : mSetValReg rOrd = 4),
          hkeep4 4 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)]
          using hcell' 1
      · simpa [Block.Realizes, Block.read, hx₄l, (by fin_set : mSetTmpL rOrd = 14)] using hcell' 2
      · simpa [Block.Realizes, Block.read, hx₄r, (by fin_set : mSetTmpR rOrd = 15)] using hcell' 3
      · simpa [Block.Realizes, Block.read, hx₄h, hc4,
          (by fin_set : mSetTmpH rOrd = 16)] using hcell' 4
      · simpa [Block.Realizes, Block.read, hx₄sz', hc5,
          (by fin_set : mSetTmpSz rOrd = 17)] using hcell' 5
    have hky : ∀ j : Fin (42 + rOrd), j.val < 14 → j ≠ 0 → j ≠ 1 → j ≠ 7 →
        y.regs j = x.regs j := fun j hj j0 j1 j7 =>
      (hyr j (by rwa [hm0]) (by rwa [hm1]) (by rwa [(by fin_set : mSetCur rOrd = 7)])).trans
        (hkeep4 j j7 (by fin_set) (by fin_set) (by fin_set) (by fin_set))
    have hcmpC : Cond.Holds (.eq (mSetFound rOrd) (mSetOneReg rOrd)) x := by
      simp [Cond.Holds, hm10, hm6, hfound, hone]
    refine ⟨y, (ExecWithin.branch_pos hcmpC
        (ExecWithin.seq_shift4 (hx₄.within.seq hy.within))).mono (by omega),
      hext', by rw [hyhp, h0_4], fun j hj => ?_,
      .node (by rw [hydst, h0_4]; omega) (by rw [hydst, hyhp, h0_4])
        (by rw [hydst, h0_4]; exact hSpace.of_le (by omega)) hfitH hfitSz hh hcb
        (ValRep.frame hext' hkeyRep) (ValRep.frame hext' hvalRep)
        (MapAVL.Rep.frame_eq hext' (by simpa [Block.Realizes, Block.read] using hcell 2) hlRep)
        (MapAVL.Rep.frame_eq hext' (by simpa [Block.Realizes, Block.read] using hcell 3) hrRep),
      ?_⟩
    · rcases hj with rfl | rfl | rfl
      · exact hky 2 (by fin_set) (by fin_set) (by fin_set) (by fin_set)
      · exact hky 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set)
      · exact hky 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    rw [hky 9 (by fin_set) (by fin_set) (by fin_set) (by fin_set)]
    exact hstk.frame hext' (fun _ _ => ValRep.frame hext') (fun _ _ => ValRep.frame hext')

private theorem mSetPhase2_insert_leaf {B : Type} {S : SortInterp B} {w rOrd : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B}
    (key : k.denote S) (val : v.denote S) (x₂ : Data (42 + rOrd))
    (hpos : 1 ≤ x₂.regs 0) (hzero : x₂.regs 5 = 0) (hone : x₂.regs 6 = 1)
    (hfit1 : Fits w 1) (hSpace : Fits w (x₂.regs 0 + 6))
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hvalRep : ValRep BRep (x₂.regs 0) x₂.mem v val (x₂.regs 4)) :
    let hp := mSetHpReg rOrd; let res := mSetResReg rOrd; let keyR := mSetKeyReg rOrd
    let valR := mSetValReg rOrd; let zero := mSetZeroReg rOrd; let one := mSetOneReg rOrd
    let cur := mSetCur rOrd; let tmpH := mSetTmpH rOrd; let tmpSz := mSetTmpSz rOrd
    let seg : Code .standard (42 + rOrd) := ram[
      tmpH ← one; tmpSz ← one;
      ⟪allocWords hp res cur one ![keyR, valR, zero, zero, tmpH, tmpSz]⟫ ]
    ∃ y, Exec w seg x₂ y 17 ∧ PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      y.regs 0 ≤ x₂.regs 0 + 6 ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (.node (key, val) 1 .nil .nil) (y.regs 1) ∧
      ∀ j : Fin (42 + rOrd), j ≠ 0 → j ≠ 1 → j ≠ 7 → j ≠ 16 → j ≠ 17 →
        y.regs j = x₂.regs j := by
  have hm0 : mSetHpReg rOrd = 0 := by fin_set
  have hm1 : mSetResReg rOrd = 1 := by fin_set
  have hm6 : mSetOneReg rOrd = 6 := by fin_set
  set x₃₀ := x₂.set (mSetTmpH rOrd) (x₂.regs (mSetOneReg rOrd))
  set x₃ := x₃₀.set (mSetTmpSz rOrd) (x₃₀.regs (mSetOneReg rOrd))
  have hkeep₃ : ∀ j : Fin (42 + rOrd), j ≠ 16 → j ≠ 17 → x₃.regs j = x₂.regs j :=
    fun j j16 j17 => by
      have hj17 : j ≠ mSetTmpSz rOrd := by rwa [(by fin_set : mSetTmpSz rOrd = 17)]
      have hj16 : j ≠ mSetTmpH rOrd := by rwa [(by fin_set : mSetTmpH rOrd = 16)]
      simp only [x₃, x₃₀, Data.set_regs, Function.update_of_ne hj17, Function.update_of_ne hj16]
  have h0_3 := hkeep₃ 0 (by fin_set) (by fin_set)
  have h5_3 := (hkeep₃ 5 (by fin_set) (by fin_set)).trans hzero
  have h6_3 := (hkeep₃ 6 (by fin_set) (by fin_set)).trans hone
  obtain ⟨y, hy, hydst, hyhp, -, hext, hcell, hyr⟩ :=
    allocWords_exec (mSetHpReg rOrd) (mSetResReg rOrd) (mSetCur rOrd) (mSetOneReg rOrd)
      ![mSetKeyReg rOrd, mSetValReg rOrd, mSetZeroReg rOrd, mSetZeroReg rOrd, mSetTmpH rOrd,
        mSetTmpSz rOrd] x₃ (by fin_set) (fun i => by fin_cases i <;> (dsimp; fin_set))
      (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by rw [hm6]; exact h6_3)
      (by rw [hm0, h0_3]; exact hSpace)
  rw [hm0] at hydst hyhp hext; rw [hm1] at hydst hcell
  have hext' : PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem := by
    simpa only [h0_3, show x₃.mem = x₂.mem from rfl] using hext
  have hx₃h : x₃.regs 16 = 1 := by
    simp [x₃, x₃₀, hm6, (by fin_set : mSetTmpH rOrd = 16),
      Function.update_of_ne (by fin_set : (16 : Fin (42 + rOrd)) ≠ mSetTmpSz rOrd), hone]
  have hx₃sz : x₃.regs 17 = 1 := by
    simp [x₃, x₃₀, hm6, (by fin_set : mSetTmpSz rOrd = 17),
      Function.update_of_ne (by fin_set : (6 : Fin (42 + rOrd)) ≠ mSetTmpH rOrd), hone]
  have hcb : (Block.mk (y.regs 1) 6).Realizes y.mem ![x₂.regs 3, x₂.regs 4, 0, 0, 1, 1] := by
    intro i; fin_cases i
    · simpa [Block.Realizes, Block.read, hkeep₃ 3 (by fin_set) (by fin_set),
        (by fin_set : mSetKeyReg rOrd = 3)] using hcell 0
    · simpa [Block.Realizes, Block.read, hkeep₃ 4 (by fin_set) (by fin_set),
        (by fin_set : mSetValReg rOrd = 4)] using hcell 1
    · simpa [Block.Realizes, Block.read, h5_3, (by fin_set : mSetZeroReg rOrd = 5)] using hcell 2
    · simpa [Block.Realizes, Block.read, h5_3, (by fin_set : mSetZeroReg rOrd = 5)] using hcell 3
    · simpa [Block.Realizes, Block.read, hx₃h, (by fin_set : mSetTmpH rOrd = 16)] using hcell 4
    · simpa [Block.Realizes, Block.read, hx₃sz, (by fin_set : mSetTmpSz rOrd = 17)] using hcell 5
  refine ⟨y, Exec.copy.seq (Exec.copy.seq hy), hext', by rw [hyhp, h0_3],
    .node (by rw [hydst, h0_3]; omega) (by rw [hydst, hyhp, h0_3])
      (by rw [hydst, h0_3]; exact hSpace.of_le (by omega)) hfit1 hfit1 rfl hcb
      (ValRep.frame hext' hkeyRep) (ValRep.frame hext' hvalRep) .nil .nil,
    fun j j0 j1 j7 j16 j17 =>
      (hyr j (by rwa [hm0]) (by rwa [hm1]) (by rwa [(by fin_set : mSetCur rOrd = 7)])).trans
        (hkeep₃ j j16 j17)⟩

private theorem mSetPhase2_notFound_full {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    {key : k.denote S}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (cap : ℕ) (x x₂ : Data (42 + rOrd))
    (hzero : x.regs 5 = 0) (hcap : origRoot.numNodes ≤ cap) (hroom : ¬origRoot.numNodes < cap)
    (hz : MapAVL.ZipperValid OI ltE key stack .nil origRoot)
    (hx₂m : x₂.mem = x.mem) (hx₂h : x₂.regs 16 = cap) (hx₂sz : x₂.regs 17 = origRoot.numNodes)
    (hkeep₂ : ∀ j : Fin (42 + rOrd), j ≠ 7 → j ≠ 16 → j ≠ 17 → x₂.regs j = x.regs j) :
    ∃ y, ¬Cond.Holds (.lt (mSetTmpSz rOrd) (mSetTmpH rOrd)) x₂ ∧
      Exec w (.seq (B := .standard) (.op (.copy (mSetStack rOrd) (mSetZeroReg rOrd)))
        (.op (.copy (mSetResReg rOrd) (mSetRootReg rOrd)))) x₂ y 2 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + 6 ∧
      (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j) ∧
      origRoot.numNodes = cap ∧ y.regs 9 = 0 ∧ y.regs 1 = y.regs 2 ∧
      origRoot.get OI eqE ltE key = none := by
  have hm1 : mSetResReg rOrd = 1 := by fin_set
  have hm2 : mSetRootReg rOrd = 2 := by fin_set
  have hm5 : mSetZeroReg rOrd = 5 := by fin_set
  have hm16 : mSetTmpH rOrd = 16 := by fin_set
  have hm17 : mSetTmpSz rOrd = 17 := by fin_set
  have hltC : ¬Cond.Holds (.lt (mSetTmpSz rOrd) (mSetTmpH rOrd)) x₂ := by
    simp only [Cond.Holds, hm17, hm16, hx₂sz, hx₂h]; exact hroom
  set y := (x₂.set (mSetStack rOrd) (x₂.regs (mSetZeroReg rOrd))).set
    (mSetResReg rOrd) (x₂.regs (mSetRootReg rOrd))
  have hkeepy : ∀ j : Fin (42 + rOrd), j ≠ 1 → j ≠ 7 → j ≠ 9 → j ≠ 16 → j ≠ 17 →
      y.regs j = x.regs j := fun j j1 j7 j9 j16 j17 => by
    have hj1 : j ≠ mSetResReg rOrd := by rwa [hm1]
    have hj9 : j ≠ mSetStack rOrd := by rwa [(by fin_set : mSetStack rOrd = 9)]
    simp only [y, Data.set_regs, Function.update_of_ne hj1, Function.update_of_ne hj9]
    exact hkeep₂ j j7 j16 j17
  have hy0 := hkeepy 0 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
  refine ⟨y, hltC, Exec.copy.seq Exec.copy,
    by simpa only [hy0, show y.mem = x.mem from hx₂m] using PrefixFrame.refl le_rfl,
    by omega, fun j hj => ?_,
    by omega, by simp [y, (by fin_set : mSetStack rOrd = 9), hm5,
        Function.update_of_ne (by fin_set : (9 : Fin (42 + rOrd)) ≠ mSetResReg rOrd),
        (hkeep₂ 5 (by fin_set) (by fin_set) (by fin_set)).trans hzero],
    by rw [hkeepy 2 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)]
       simp [y, hm1, hm2, hkeep₂ 2 (by fin_set) (by fin_set) (by fin_set)],
    hz.origRoot_get_eq_none_of_nil hord⟩
  · rcases hj with rfl | rfl | rfl
    · exact hkeepy 2 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    · exact hkeepy 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    · exact hkeepy 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)

private theorem mSetPhase2_notFound {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    (key : k.denote S) (val : v.denote S)
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (cap : ℕ) (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1) (hnfound : x.regs 10 = 0)
    (hSpace : Fits w (x.regs 0 + 6)) (hfitCap : Fits w cap) (hcap : origRoot.numNodes ≤ cap)
    (hz : MapAVL.ZipperValid OI ltE key stack .nil origRoot)
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hvalRep : ValRep BRep (x.regs 0) x.mem v val (x.regs 4))
    (hstk : MapAVL.PathStackRep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) stack .nil (x.regs 9))
    (htr : MapTreeRep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) origRoot.toList origRoot.cachedHeight (x.regs 2)) :
    ∃ y, ExecWithin w (mSetPhase2Code cap rOrd) x y 28 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + 6 ∧
      (∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j) ∧
      ((origRoot.numNodes < cap ∧
        MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
          (ValRep BRep (y.regs 0) y.mem v) (.node (key, val) 1 .nil .nil) (y.regs 1) ∧
        MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
          (ValRep BRep (y.regs 0) y.mem v) stack .nil (y.regs 9)) ∨
       (origRoot.numNodes = cap ∧ y.regs 9 = 0 ∧ y.regs 1 = y.regs 2 ∧
        origRoot.get OI eqE ltE key = none)) := by
  have hm2 : mSetRootReg rOrd = 2 := by fin_set
  have hm5 : mSetZeroReg rOrd = 5 := by fin_set
  have hm6 : mSetOneReg rOrd = 6 := by fin_set
  have hm10 : mSetFound rOrd = 10 := by fin_set
  have hm17 : mSetTmpSz rOrd = 17 := by fin_set
  have hcmpC : ¬Cond.Holds (.eq (mSetFound rOrd) (mSetOneReg rOrd)) x := by
    simp [Cond.Holds, hm10, hm6, hnfound, hone]
  obtain ⟨x₁, hx₁, hx₁sz, hx₁m, hx₁r⟩ := MapTreeRep.size_execWithin (mSetTmpSz rOrd)
    (mSetRootReg rOrd) (mSetCur rOrd) (mSetZeroReg rOrd) x (by fin_set) (by rw [hm5]; exact hzero)
    (hSpace.of_le (Nat.le_add_right _ 6)) (by rw [hm2]; exact htr)
  rw [hm17] at hx₁sz
  set x₂ := x₁.set (mSetTmpH rOrd) cap
  have hx₂h : x₂.regs 16 = cap := by
    simp [x₂, (by fin_set : mSetTmpH rOrd = 16)]
  have hkeep₂ : ∀ j : Fin (42 + rOrd), j ≠ 7 → j ≠ 16 → j ≠ 17 → x₂.regs j = x.regs j :=
    fun j j7 j16 j17 => by
      have hj16 : j ≠ mSetTmpH rOrd := by rwa [(by fin_set : mSetTmpH rOrd = 16)]
      have hj17 : j ≠ mSetTmpSz rOrd := by rwa [(by fin_set : mSetTmpSz rOrd = 17)]
      have hj7 : j ≠ mSetCur rOrd := by rwa [(by fin_set : mSetCur rOrd = 7)]
      simp only [x₂, Data.set_regs, Function.update_of_ne hj16]
      exact hx₁r j hj17 hj7
  have hx₂sz : x₂.regs 17 = origRoot.numNodes := by
    simp only [x₂, Data.set_regs,
      Function.update_of_ne (by fin_set : (17 : Fin (42 + rOrd)) ≠ mSetTmpH rOrd)]
    rw [hx₁sz, origRoot.numNodes_eq_length_toList]
  have hx₂0 := hkeep₂ 0 (by fin_set) (by fin_set) (by fin_set)
  by_cases hroom : origRoot.numNodes < cap
  · have hltC : Cond.Holds (.lt (mSetTmpSz rOrd) (mSetTmpH rOrd)) x₂ := by
      simp only [Cond.Holds, hm17, hx₂sz, x₂, Data.set_regs, Function.update_self]; exact hroom
    obtain ⟨y, hy, hext, _, hyrep, hkeepy⟩ := mSetPhase2_insert_leaf key val x₂ (hx₂0 ▸ hpos)
      ((hkeep₂ 5 (by fin_set) (by fin_set) (by fin_set)).trans hzero)
      ((hkeep₂ 6 (by fin_set) (by fin_set) (by fin_set)).trans hone)
      (hfitCap.of_le (by omega)) (hx₂0 ▸ hSpace)
      (by simpa [hx₂0, show x₂.mem = x₁.mem from rfl, hx₁m,
        hkeep₂ 3 (by fin_set) (by fin_set) (by fin_set)] using hkeyRep)
      (by simpa [hx₂0, show x₂.mem = x₁.mem from rfl, hx₁m,
        hkeep₂ 4 (by fin_set) (by fin_set) (by fin_set)] using hvalRep)
    have hext' : PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem := by
      simpa only [hx₂0, show x₂.mem = x₁.mem from rfl, hx₁m] using hext
    refine ⟨y, (ExecWithin.branch_neg hcmpC (hx₁.seq ((Exec.const hfitCap).within.seq
        (ExecWithin.branch_pos hltC hy.within)))).mono (by omega),
      hext', by omega, fun j hj => ?_, Or.inl ⟨hroom, hyrep, ?_⟩⟩
    · rcases hj with rfl | rfl | rfl
      · exact (hkeepy 2 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans
          (hkeep₂ 2 (by fin_set) (by fin_set) (by fin_set))
      · exact (hkeepy 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans
          (hkeep₂ 5 (by fin_set) (by fin_set) (by fin_set))
      · exact (hkeepy 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans
          (hkeep₂ 6 (by fin_set) (by fin_set) (by fin_set))
    · rw [(hkeepy 9 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans
        (hkeep₂ 9 (by fin_set) (by fin_set) (by fin_set))]
      exact hstk.frame hext' (fun _ _ => ValRep.frame hext') (fun _ _ => ValRep.frame hext')
  · obtain ⟨y, hltC, hy, hext, hsp, hj, hfull⟩ := mSetPhase2_notFound_full hord cap x x₂ hzero hcap
      hroom hz hx₁m hx₂h hx₂sz hkeep₂
    exact ⟨y, (ExecWithin.branch_neg hcmpC (hx₁.seq ((Exec.const hfitCap).within.seq
        (ExecWithin.branch_neg hltC hy.within)))).mono (by omega),
      hext, hsp, hj, Or.inr hfull⟩

/-! ## 4. Phase 3: Path-Copying Rebalancing Loop -/

private theorem mSetPhase3_pop {B : Type} {S : SortInterp B} {w rOrd : ℕ} {BRep : BaseRepr S w}
    {k v : Ty B}
    {pk : k.denote S} {pv : v.denote S} {dir : Bool} {sib hole : MapAVL (k.denote S) (v.denote S)}
    {rest : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    (x : Data (42 + rOrd)) (hfitHp : Fits w (x.regs 0))
    (hstk : MapAVL.PathStackRep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) ((pk, pv, dir, sib) :: rest) hole (x.regs 9)) :
    let cur := mSetCur rOrd; let stack := mSetStack rOrd
    let mdir := mSetDir rOrd; let tmpL := mSetTmpL rOrd
    let seg : Code .standard (42 + rOrd) := ram[
      tmpL ← *stack; ⟪readField mdir stack cur 1⟫; ⟪readField stack stack cur 2⟫ ]
    ∃ x₃, Exec w seg x x₃ 7 ∧ x₃.mem = x.mem ∧ x₃.regs 13 = (if dir then 1 else 0) ∧
      MapAVL.Rep w (x.regs 0) x₃.mem (ValRep BRep (x.regs 0) x₃.mem k)
        (ValRep BRep (x.regs 0) x₃.mem v) (MapAVL.parentTree pk pv dir hole sib) (x₃.regs 14) ∧
      MapAVL.PathStackRep w (x.regs 0) x₃.mem (ValRep BRep (x.regs 0) x₃.mem k)
        (ValRep BRep (x.regs 0) x₃.mem v) rest (MapAVL.parentTree pk pv dir hole sib) (x₃.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 → x₃.regs j = x.regs j := by
  cases hstk with
  | cons _ hboundF _ hcellF hnode hrest =>
    have hm9 : mSetStack rOrd = 9 := by fin_set
    have hm13 : mSetDir rOrd = 13 := by fin_set
    have hm14 : mSetTmpL rOrd = 14 := by fin_set
    set x₁ := x.set (mSetTmpL rOrd) (x.mem (x.regs (mSetStack rOrd)))
    have hx₁9 : x₁.regs 9 = x.regs 9 := by
      simp [x₁, Function.update_of_ne (by fin_set : (9 : Fin (42 + rOrd)) ≠ mSetTmpL rOrd)]
    have hfitF : Fits w (x.regs 9 + 2) := (hfitHp.of_le (by omega)).of_le (by omega)
    obtain ⟨x₂, hx₂, hx₂dir, hx₂m, hx₂r⟩ := readField_exec (mSetDir rOrd) (mSetStack rOrd)
      (mSetCur rOrd) 1 x₁ (by fin_set) (by rw [hm9, hx₁9]; exact hfitF.of_le (by omega))
    obtain ⟨x₃, hx₃, hx₃stk, hx₃m, hx₃r⟩ := readField_exec (mSetStack rOrd) (mSetStack rOrd)
      (mSetCur rOrd) 2 x₂ (by fin_set)
      (by rw [hm9, hx₂r 9 (by fin_set) (by fin_set), hx₁9]; exact hfitF)
    rw [hm13] at hx₂dir; rw [hm9] at hx₃stk
    have hc0 := hcellF 0
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_zero,
      Matrix.cons_val_zero] at hc0
    have hc1 : x.mem (x.regs 9 + 1) = if dir then 1 else 0 := by
      simpa [Block.Realizes, Block.read] using hcellF 1
    have hc2 := hcellF 2
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Matrix.cons_val] at hc2
    have hm3 : x₃.mem = x.mem := by rw [hx₃m, hx₂m]; rfl
    refine ⟨x₃, Exec.load.seq (hx₂.seq hx₃), hm3,
      by rw [hx₃r 13 (by fin_set) (by fin_set), hx₂dir, hm9, hx₁9,
          show x₁.mem = x.mem from rfl, hc1],
      by rw [hm3, hx₃r 14 (by fin_set) (by fin_set), hx₂r 14 (by fin_set) (by fin_set)]
         simp only [x₁, Data.set_regs, hm14, Function.update_self, hm9, hc0]; exact hnode,
      by rw [hm3, hx₃stk, hx₂m, hx₂r 9 (by fin_set) (by fin_set), hx₁9,
          show x₁.mem = x.mem from rfl, hc2]; exact hrest,
      fun j j7 j9 j13 j14 => by
        rw [hx₃r j (by rwa [hm9]) (by rwa [(by fin_set : mSetCur rOrd = 7)]),
          hx₂r j (by rwa [hm13]) (by rwa [(by fin_set : mSetCur rOrd = 7)])]
        simp [x₁, Function.update_of_ne (by fin_set : j ≠ mSetTmpL rOrd)]⟩

private theorem mSetPhase3_pop_load_tail {B : Type} {S : SortInterp B} {w rOrd : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {pk : k.denote S} {pv : v.denote S} (dir : Bool)
    {sib hole acc : MapAVL (k.denote S) (v.denote S)}
    {rest : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    (x x₃ x₄ : Data (42 + rOrd))
    (hx₃mem : x₃.mem = x.mem) (hx₄m : x₄.mem = x₃.mem)
    (hx₄13 : x₄.regs 13 = if dir then 1 else 0) (hx₄9 : x₄.regs 9 = x₃.regs 9)
    (hx₄5 : x₄.regs 5 = 0) (hx₄1 : x₄.regs 1 = x.regs 1)
    (hkeep4 : ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 →
      x₄.regs j = x.regs j)
    (hacc : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) acc (x.regs 1))
    (hx₄k : ValRep BRep (x.regs 0) x₄.mem k pk (x₄.regs (mSetBalMap rOrd 4)))
    (hx₄v : ValRep BRep (x.regs 0) x₄.mem v pv (x₄.regs (mSetBalMap rOrd 5)))
    (hx₄l : MapAVL.Rep w (x.regs 0) x₄.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (if dir then sib else hole) (x₄.regs (mSetBalMap rOrd 6)))
    (hx₄r : MapAVL.Rep w (x.regs 0) x₄.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (if dir then hole else sib) (x₄.regs (mSetBalMap rOrd 7)))
    (hrest3 : MapAVL.PathStackRep w (x.regs 0) x₃.mem (ValRep BRep (x.regs 0) x₃.mem k)
      (ValRep BRep (x.regs 0) x₃.mem v) rest (MapAVL.parentTree pk pv dir hole sib) (x₃.regs 9)) :
    let bK := mSetBalMap rOrd 4; let bV := mSetBalMap rOrd 5
    let bL := mSetBalMap rOrd 6; let bR := mSetBalMap rOrd 7
    let mdir := mSetDir rOrd; let zero := mSetZeroReg rOrd; let res := mSetResReg rOrd
    let seg : Code .standard (42 + rOrd) :=
      ram[ if mdir = zero then [ bL ← res ] else [ bR ← res ] ]
    ∃ x₅, ExecWithin w seg x₄ x₅ 3 ∧ x₅.mem = x.mem ∧
      ValRep BRep (x.regs 0) x₅.mem k pk (x₅.regs bK) ∧
      ValRep BRep (x.regs 0) x₅.mem v pv (x₅.regs bV) ∧
      MapAVL.Rep w (x.regs 0) x₅.mem (ValRep BRep (x.regs 0) x₅.mem k)
        (ValRep BRep (x.regs 0) x₅.mem v) (if dir then sib else acc) (x₅.regs bL) ∧
      MapAVL.Rep w (x.regs 0) x₅.mem (ValRep BRep (x.regs 0) x₅.mem k)
        (ValRep BRep (x.regs 0) x₅.mem v) (if dir then acc else sib) (x₅.regs bR) ∧
      MapAVL.PathStackRep w (x.regs 0) x₅.mem (ValRep BRep (x.regs 0) x₅.mem k)
        (ValRep BRep (x.regs 0) x₅.mem v) rest (MapAVL.parentTree pk pv dir hole sib) (x₅.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 →
        x₅.regs j = x.regs j := by
  have hm1 : mSetResReg rOrd = 1 := by fin_set
  have hm5 : mSetZeroReg rOrd = 5 := by fin_set
  have hm13 : mSetDir rOrd = 13 := by fin_set
  have hmem₄ : x₄.mem = x.mem := hx₄m.trans hx₃mem
  set tgt : Fin (42 + rOrd) := if dir then mSetBalMap rOrd 7 else mSetBalMap rOrd 6
  set x₅ := x₄.set tgt (x₄.regs (mSetResReg rOrd))
  have hx₅_keep : ∀ j : Fin (42 + rOrd), j ≠ tgt → x₅.regs j = x₄.regs j := fun j hj => by
    simp [x₅, Function.update_of_ne hj]
  have hne18 : ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ tgt := fun j hj => by
    cases dir <;> dsimp only [tgt] <;> fin_set
  have hex : ExecWithin w (Code.branch (B := .standard) (.eq (mSetDir rOrd) (mSetZeroReg rOrd))
      (.op (.copy (mSetBalMap rOrd 6) (mSetResReg rOrd)))
      (.op (.copy (mSetBalMap rOrd 7) (mSetResReg rOrd)))) x₄ x₅ 3 := by
    cases hdir : dir
    · exact (ExecWithin.branch_pos (by simp [Cond.Holds, hm13, hm5, hx₄13, hx₄5, hdir])
        (by simpa [x₅, tgt, hdir] using Exec.copy.within)).mono (by omega)
    · exact (ExecWithin.branch_neg (by simp [Cond.Holds, hm13, hm5, hx₄13, hx₄5, hdir])
        (by simpa [x₅, tgt, hdir] using Exec.copy.within)).mono (by omega)
  refine ⟨x₅, hex, hmem₄,
    by simpa only [show x₅.mem = x₄.mem from rfl,
      hx₅_keep (mSetBalMap rOrd 4) (by cases dir <;> dsimp only [tgt] <;> fin_set)] using hx₄k,
    by simpa only [show x₅.mem = x₄.mem from rfl,
      hx₅_keep (mSetBalMap rOrd 5) (by cases dir <;> dsimp only [tgt] <;> fin_set)] using hx₄v,
    ?_, ?_,
    by simpa only [show x₅.mem = x.mem from hmem₄, hx₃mem,
      hx₅_keep 9 (hne18 9 (by fin_set)), hx₄9] using hrest3,
    fun j hj j7 j9 j13 j14 =>
      (hx₅_keep j (hne18 j hj)).trans (hkeep4 j hj j7 j9 j13 j14)⟩
  · cases dir
    · simpa only [x₅, tgt, ↓reduceIte, Bool.false_eq_true, Data.set_regs, Data.set_mem,
        Function.update_self, hmem₄, hm1, hx₄1] using hacc
    · simpa only [show x₅.mem = x₄.mem from rfl, hmem₄, ↓reduceIte,
        hx₅_keep (mSetBalMap rOrd 6) (by dsimp only [tgt]; fin_set)] using hx₄l
  · cases dir
    · simpa only [show x₅.mem = x₄.mem from rfl, hmem₄, ↓reduceIte, Bool.false_eq_true,
        hx₅_keep (mSetBalMap rOrd 7) (by dsimp only [tgt]; fin_set)] using hx₄r
    · simpa only [x₅, tgt, ↓reduceIte, Data.set_regs, Data.set_mem, Function.update_self, hmem₄,
        hm1, hx₄1] using hacc

private theorem mSetPhase3_pop_load {B : Type} {S : SortInterp B} {w rOrd : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {pk : k.denote S} {pv : v.denote S} {dir : Bool}
    {sib hole acc : MapAVL (k.denote S) (v.denote S)}
    {rest : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    (x : Data (42 + rOrd)) (hzero : x.regs 5 = 0) (hfitHp : Fits w (x.regs 0))
    (hstk : MapAVL.PathStackRep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) ((pk, pv, dir, sib) :: rest) hole (x.regs 9))
    (hacc : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) acc (x.regs 1)) :
    let cur := mSetCur rOrd; let stack := mSetStack rOrd
    let bK := mSetBalMap rOrd 4; let bV := mSetBalMap rOrd 5
    let bL := mSetBalMap rOrd 6; let bR := mSetBalMap rOrd 7
    let mdir := mSetDir rOrd; let tmpL := mSetTmpL rOrd
    let zero := mSetZeroReg rOrd; let res := mSetResReg rOrd
    let seg : Code .standard (42 + rOrd) := ram[
      tmpL ← *stack; ⟪readField mdir stack cur 1⟫; ⟪readField stack stack cur 2⟫;
      ⟪loadNode4 bK bV bL bR tmpL cur⟫; if mdir = zero then [ bL ← res ] else [ bR ← res ] ]
    ∃ x₅, ExecWithin w seg x x₅ 20 ∧ x₅.mem = x.mem ∧
      ValRep BRep (x.regs 0) x₅.mem k pk (x₅.regs bK) ∧
      ValRep BRep (x.regs 0) x₅.mem v pv (x₅.regs bV) ∧
      MapAVL.Rep w (x.regs 0) x₅.mem (ValRep BRep (x.regs 0) x₅.mem k)
        (ValRep BRep (x.regs 0) x₅.mem v) (if dir then sib else acc) (x₅.regs bL) ∧
      MapAVL.Rep w (x.regs 0) x₅.mem (ValRep BRep (x.regs 0) x₅.mem k)
        (ValRep BRep (x.regs 0) x₅.mem v) (if dir then acc else sib) (x₅.regs bR) ∧
      MapAVL.PathStackRep w (x.regs 0) x₅.mem (ValRep BRep (x.regs 0) x₅.mem k)
        (ValRep BRep (x.regs 0) x₅.mem v) rest (MapAVL.parentTree pk pv dir hole sib) (x₅.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 →
        x₅.regs j = x.regs j := by
  obtain ⟨x₃, hx₃, hx₃mem, hdirV, hnode3, hrest3, hx₃keep⟩ := mSetPhase3_pop x hfitHp hstk
  have hpar_def : MapAVL.parentTree pk pv dir hole sib =
      .node (pk, pv) (if dir then max sib.cachedHeight hole.cachedHeight + 1
        else max hole.cachedHeight sib.cachedHeight + 1)
        (if dir then sib else hole) (if dir then hole else sib) := by
    cases dir <;> rfl
  rw [hpar_def] at hnode3
  obtain ⟨x₄, hx₄, hx₄m, hx₄k, hx₄v, hx₄l, hx₄r, hx₄keep⟩ := loadNode4_exec
    (mSetBalMap rOrd 4) (mSetBalMap rOrd 5) (mSetBalMap rOrd 6) (mSetBalMap rOrd 7)
    (mSetTmpL rOrd) (mSetCur rOrd) x₃
    (List.nodup_ofFn.2 (fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | rfl | (dsimp at hab; exfalso; fin_set)))
    hfitHp (by rw [(by fin_set : mSetTmpL rOrd = 14)]; exact hnode3)
  have hkeep4 : ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 →
      x₄.regs j = x.regs j := fun j hj j7 j9 j13 j14 => by
    rw [hx₄keep j (by fin_set) (by fin_set) (by fin_set) (by fin_set)
      (by rwa [(by fin_set : mSetCur rOrd = 7)]), hx₃keep j j7 j9 j13 j14]
  obtain ⟨x₅, hx₅, hx₅m, hk₅, hv₅, hl₅, hr₅, hrest₅, hkeep₅⟩ := mSetPhase3_pop_load_tail dir
    x x₃ x₄ hx₃mem hx₄m
    ((hx₄keep 13 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hdirV)
    (hx₄keep 9 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set))
    ((hkeep4 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hzero)
    (hkeep4 1 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set))
    hkeep4 hacc (by simpa only [hx₄m, hx₃mem] using hx₄k) (by simpa only [hx₄m, hx₃mem] using hx₄v)
    (by simpa only [hx₄m, hx₃mem] using hx₄l) (by simpa only [hx₄m, hx₃mem] using hx₄r) hrest3
  exact ⟨x₅, ExecWithin.seq_shift3 ((hx₃.within.seq (hx₄.within.seq hx₅)).mono (by omega)),
    hx₅m, hk₅, hv₅, hl₅, hr₅, hrest₅, hkeep₅⟩

private theorem mSetPhase3_balPrep {w rOrd : ℕ} (x x₅ : Data (42 + rOrd))
    (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1)
    (hkeep₅ : ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 →
      x₅.regs j = x.regs j) :
    let fBal := mSetBalMap rOrd
    let bHp := fBal 0; let bZero := fBal 2; let bOne := fBal 3
    let hp := mSetHpReg rOrd; let zero := mSetZeroReg rOrd; let one := mSetOneReg rOrd
    ∃ x₆, Exec (B := .standard) w (ram[ bHp ← hp; bZero ← zero; bOne ← one ]) x₅ x₆ 3 ∧
      x₆.mem = x₅.mem ∧ Function.Injective fBal ∧
      (∀ j : Fin (42 + rOrd), j.val < 18 → ∀ a : Fin 24, fBal a ≠ j) ∧
      (∀ j : Fin (42 + rOrd), j.val < 18 → x₆.regs j = x₅.regs j) ∧
      x₆.regs (fBal 0) = x.regs 0 ∧ x₆.regs (fBal 2) = 0 ∧ x₆.regs (fBal 3) = 1 ∧
      (∀ i : Fin 24, i ≠ 0 → i ≠ 2 → i ≠ 3 → x₆.regs (fBal i) = x₅.regs (fBal i)) := by
  intro fBal bHp bZero bOne hp zero one
  have hfBal : Function.Injective fBal := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; simp [fBal] at this; omega)
  have hkeepLow : ∀ j : Fin (42 + rOrd), j.val < 18 → ∀ a : Fin 24, fBal a ≠ j :=
    fun j hj a ha => by have := congrArg Fin.val ha; simp [fBal] at this; omega
  set s₁ := x₅.set bHp (x₅.regs hp)
  set s₂ := s₁.set bZero (s₁.regs zero)
  set x₆ := s₂.set bOne (s₂.regs one)
  have hx₆_eq : x₆ = ((x₅.set (fBal 0) (x₅.regs 0)).set (fBal 2) (x₅.regs 5)).set
      (fBal 3) (x₅.regs 6) := by
    refine Data.ext (funext fun j => ?_) rfl
    simp [x₆, s₂, s₁, bHp, bZero, bOne, hp, zero, one, (by fin_set : mSetHpReg rOrd = 0),
      (by fin_set : mSetZeroReg rOrd = 5), (by fin_set : mSetOneReg rOrd = 6),
      Function.update_of_ne (hkeepLow 5 (by fin_set) 0).symm,
      Function.update_of_ne (hkeepLow 6 (by fin_set) 2).symm,
      Function.update_of_ne (hkeepLow 6 (by fin_set) 0).symm]
  refine ⟨x₆, Exec.copy.seq (Exec.copy.seq Exec.copy), rfl, hfBal, hkeepLow, fun j hj => ?_,
    ?_, ?_, ?_, fun i i0 i2 i3 => ?_⟩
  · simp [hx₆_eq, Function.update_of_ne (hkeepLow j hj 3).symm,
      Function.update_of_ne (hkeepLow j hj 2).symm, Function.update_of_ne (hkeepLow j hj 0).symm]
  · simp [hx₆_eq, Function.update_of_ne (hfBal.ne (by decide) : fBal 0 ≠ fBal 3),
      Function.update_of_ne (hfBal.ne (by decide) : fBal 0 ≠ fBal 2),
      hkeep₅ 0 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)]
  · simp [hx₆_eq, Function.update_of_ne (hfBal.ne (by decide) : fBal 2 ≠ fBal 3),
      hkeep₅ 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set), hzero]
  · simp [hx₆_eq, hkeep₅ 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set), hone]
  · simp [hx₆_eq, Function.update_of_ne (hfBal.ne i3),
      Function.update_of_ne (hfBal.ne i2), Function.update_of_ne (hfBal.ne i0)]

private theorem mSetPhase3_balCont {B : Type} {S : SortInterp B} {w rOrd : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {pk : k.denote S} {pv : v.denote S} (dir : Bool)
    {sib hole acc : MapAVL (k.denote S) (v.denote S)}
    {rest : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    (x x₅ x₆ b : Data (42 + rOrd)) (hx₅m : x₅.mem = x.mem)
    (hrest₅ : MapAVL.PathStackRep w (x.regs 0) x₅.mem (ValRep BRep (x.regs 0) x₅.mem k)
      (ValRep BRep (x.regs 0) x₅.mem v) rest (MapAVL.parentTree pk pv dir hole sib)
      (x₅.regs 9))
    (hkeep₅ : ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 → j ≠ 9 → j ≠ 13 → j ≠ 14 →
      x₅.regs j = x.regs j)
    (hkeepLow : ∀ j : Fin (42 + rOrd), j.val < 18 → ∀ a, mSetBalMap rOrd a ≠ j)
    (hx₆low : ∀ j : Fin (42 + rOrd), j.val < 18 → x₆.regs j = x₅.regs j)
    (hbsp : (b.comap (mSetBalMap rOrd)).regs 0 ≤ x.regs 0 + 18)
    (hbext : PrefixFrame (x.regs 0) (x.regs 0)
      ((b.comap (mSetBalMap rOrd)).regs 0) x.mem (b.comap (mSetBalMap rOrd)).mem)
    (hbrep : MapAVL.Rep w ((b.comap (mSetBalMap rOrd)).regs 0) (b.comap (mSetBalMap rOrd)).mem
      (ValRep BRep ((b.comap (mSetBalMap rOrd)).regs 0) (b.comap (mSetBalMap rOrd)).mem k)
      (ValRep BRep ((b.comap (mSetBalMap rOrd)).regs 0) (b.comap (mSetBalMap rOrd)).mem v)
      (AVLTree.balance (pk, pv) (if dir then sib else acc) (if dir then acc else sib))
      ((b.comap (mSetBalMap rOrd)).regs 1))
    (hbkeep : ∀ j : Fin (42 + rOrd), (∀ a, mSetBalMap rOrd a ≠ j) → b.regs j = x₆.regs j) :
    let fBal := mSetBalMap rOrd; let bHp := fBal 0; let bDst := fBal 1
    let hp := mSetHpReg rOrd; let res := mSetResReg rOrd
    ∃ y, ExecWithin w (ram[ hp ← bHp; res ← bDst ] : Code .standard (42 + rOrd)) b y 2 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + 18 ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v)
        (if dir then AVLTree.balance (pk, pv) sib acc else AVLTree.balance (pk, pv) acc sib)
        (y.regs 1) ∧
      MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) rest (MapAVL.parentTree pk pv dir hole sib)
        (y.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j := by
  let fBal := mSetBalMap rOrd
  set y := (b.set (mSetHpReg rOrd) (b.regs (fBal 0))).set (mSetResReg rOrd) (b.regs (fBal 1))
  have hy0 : y.regs 0 = b.regs (fBal 0) := by
    simp [y, (by fin_set : mSetHpReg rOrd = 0),
      Function.update_of_ne (by fin_set : (0 : Fin (42 + rOrd)) ≠ mSetResReg rOrd)]
  have hy1 : y.regs 1 = b.regs (fBal 1) := by simp [y, (by fin_set : mSetResReg rOrd = 1)]
  have hext' : PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem := by
    simpa only [hy0, show y.mem = b.mem from rfl, Data.comap_regs, Data.comap_mem] using hbext
  have hky : ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 0 → j ≠ 1 → y.regs j = x₅.regs j :=
    fun j hj j0 j1 => by
      have hj1 : j ≠ mSetResReg rOrd := by rwa [(by fin_set : mSetResReg rOrd = 1)]
      have hj0 : j ≠ mSetHpReg rOrd := by rwa [(by fin_set : mSetHpReg rOrd = 0)]
      simp only [y, Data.set_regs, Function.update_of_ne hj1, Function.update_of_ne hj0]
      exact (hbkeep j fun a => hkeepLow j hj a).trans (hx₆low j hj)
  have hbal : (if dir then AVLTree.balance (pk, pv) sib acc
        else AVLTree.balance (pk, pv) acc sib) =
      AVLTree.balance (pk, pv) (if dir then sib else acc) (if dir then acc else sib) := by
    cases dir <;> rfl
  refine ⟨y, (Exec.copy.seq Exec.copy).within, hext',
    by simpa only [hy0, Data.comap_regs] using hbsp,
    by simpa only [hbal, hy0, hy1, show y.mem = b.mem from rfl,
      Data.comap_regs, Data.comap_mem] using hbrep, ?_, fun j hj => ?_⟩
  · rw [hky 9 (by fin_set) (by fin_set) (by fin_set)]
    exact (hx₅m ▸ hrest₅).frame hext' (fun _ _ => ValRep.frame hext')
      (fun _ _ => ValRep.frame hext')
  · rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact (hky 2 (by fin_set) (by fin_set) (by fin_set)).trans
        (hkeep₅ 2 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set))
    · exact (hky 3 (by fin_set) (by fin_set) (by fin_set)).trans
        (hkeep₅ 3 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set))
    · exact (hky 4 (by fin_set) (by fin_set) (by fin_set)).trans
        (hkeep₅ 4 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set))
    · exact (hky 5 (by fin_set) (by fin_set) (by fin_set)).trans
        (hkeep₅ 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set))
    · exact (hky 6 (by fin_set) (by fin_set) (by fin_set)).trans
        (hkeep₅ 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set))

private theorem mSetPhase3_step {B : Type} {S : SortInterp B} {w rOrd : ℕ} {BRep : BaseRepr S w}
    {k v : Ty B}
    {pk : k.denote S} {pv : v.denote S} {dir : Bool}
    {sib hole acc : MapAVL (k.denote S) (v.denote S)}
    {rest : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1)
    (hSpace : Fits w (x.regs 0 + 18))
    (haccHC : acc.HeightConsistent) (hsibHC : sib.HeightConsistent)
    (hfitSz : Fits w (if dir then sib.numNodes + 1 + acc.numNodes
      else acc.numNodes + 1 + sib.numNodes))
    (hstk : MapAVL.PathStackRep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) ((pk, pv, dir, sib) :: rest) hole (x.regs 9))
    (hacc : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) acc (x.regs 1)) :
    let acc' := if dir then AVLTree.balance (pk, pv) sib acc
      else AVLTree.balance (pk, pv) acc sib
    ∃ y, ExecWithin w (mSetPhase3Body rOrd) x y 193 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + 18 ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) acc' (y.regs 1) ∧
      MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) rest (MapAVL.parentTree pk pv dir hole sib) (y.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j := by
  obtain ⟨x₅, hx₅, hx₅m, hk₅, hv₅, hl₅, hr₅, hrest₅, hkeep₅⟩ :=
    mSetPhase3_pop_load x hzero (hSpace.of_le (by omega)) hstk hacc
  let fBal := mSetBalMap rOrd
  let bHp := fBal 0; let bDst := fBal 1; let bZero := fBal 2; let bOne := fBal 3
  let hp := mSetHpReg rOrd; let res := mSetResReg rOrd
  let zero := mSetZeroReg rOrd; let one := mSetOneReg rOrd
  obtain ⟨x₆, hpre₂, hx₆m, hfBal, hkeepLow, hx₆low, hx₆0, hx₆5, hx₆6, hx₆map⟩ :=
    mSetPhase3_balPrep x x₅ hzero hone hkeep₅
  have hsz' : Fits w ((if dir then sib else acc).numNodes + 1 +
      (if dir then acc else sib).numNodes) := by cases dir <;> exact hfitSz
  have hcb0 : (x₆.comap fBal).regs 0 = x.regs 0 := hx₆0
  have hcbm : (x₆.comap fBal).mem = x.mem := hx₆m.trans hx₅m
  have hcallee : ∃ b, ExecWithin w balanceCode (x₆.comap fBal) b 168 ∧ b.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (b.regs 0) x.mem b.mem ∧
      MapAVL.Rep w (b.regs 0) b.mem (ValRep BRep (b.regs 0) b.mem k)
        (ValRep BRep (b.regs 0) b.mem v)
        (AVLTree.balance (pk, pv) (if dir then sib else acc) (if dir then acc else sib))
        (b.regs 1) := by
    simpa only [hcb0, hcbm] using
      balanceCode_execWithin (x₆.comap fBal)
        (by rw [hcb0]; exact hpos) hx₆5 hx₆6
        (by rw [hcb0]; exact hSpace) hsz'
        (by cases dir <;> assumption) (by cases dir <;> assumption)
        (by rw [hcb0, hcbm, Data.comap_regs, hx₆map 4 (by decide) (by decide) (by decide), ← hx₅m]
            exact hk₅)
        (by rw [hcb0, hcbm, Data.comap_regs, hx₆map 5 (by decide) (by decide) (by decide), ← hx₅m]
            exact hv₅)
        (by rw [hcb0, hcbm, Data.comap_regs, hx₆map 6 (by decide) (by decide) (by decide), ← hx₅m]
            exact hl₅)
        (by rw [hcb0, hcbm, Data.comap_regs, hx₆map 7 (by decide) (by decide) (by decide), ← hx₅m]
            exact hr₅)
  obtain ⟨y, hy, hres⟩ := ExecWithin.call hfBal hpre₂.within hcallee
    (prep := ram[ bHp ← hp; bZero ← zero; bOne ← one ])
    (cont := ram[ hp ← bHp; res ← bDst ])
    (Q := fun b => b.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (b.regs 0) x.mem b.mem ∧
      MapAVL.Rep w (b.regs 0) b.mem (ValRep BRep (b.regs 0) b.mem k)
        (ValRep BRep (b.regs 0) b.mem v)
        (AVLTree.balance (pk, pv) (if dir then sib else acc) (if dir then acc else sib))
        (b.regs 1))
    (R := fun y => PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + 18 ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v)
        (if dir then AVLTree.balance (pk, pv) sib acc else AVLTree.balance (pk, pv) acc sib)
        (y.regs 1) ∧
      MapAVL.PathStackRep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) rest (MapAVL.parentTree pk pv dir hole sib) (y.regs 9) ∧
      ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j)
    (fun b ⟨hbsp, hbext, hbrep⟩ hbkeep =>
      mSetPhase3_balCont dir x x₅ x₆ b hx₅m hrest₅ hkeep₅ hkeepLow hx₆low hbsp hbext hbrep hbkeep)
  exact ⟨y, by
    obtain ⟨z₁, _, _, h1, h1', ht1⟩ :=
      ExecWithin.seq_iff.1 (ExecWithin.seq_assoc.1 (hx₅.seq (ExecWithin.seq_shift3 hy)))
    exact (h1.seq (ExecWithin.seq_shift4 h1')).mono (by omega), hres⟩

private theorem mSetPhase3_loop {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {ltE : Expr O [k, k] .bool} {key : k.denote S} {cap δ : ℕ}
    {origRoot : MapAVL (k.denote S) (v.denote S)}
    (stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))) :
    ∀ {hole acc : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd)),
      1 ≤ x.regs 0 → x.regs 5 = 0 → x.regs 6 = 1 →
      origRoot.numNodes + δ ≤ cap → Fits w cap →
      Fits w (x.regs 0 + stack.length * 18) →
      acc.HeightConsistent → acc.numNodes = hole.numNodes + δ →
      MapAVL.ZipperValid OI ltE key stack hole origRoot →
      MapAVL.PathStackRep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
        (ValRep BRep (x.regs 0) x.mem v) stack hole (x.regs 9) →
      MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
        (ValRep BRep (x.regs 0) x.mem v) acc (x.regs 1) →
      ∃ y, ExecWithin w (.loop (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) (mSetPhase3Body rOrd))
          x y (stack.length * 195 + 2) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + stack.length * 18 ∧
        MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
          (ValRep BRep (y.regs 0) y.mem v) (MapAVL.rebuildBalance stack acc) (y.regs 1) ∧
        ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → y.regs j = x.regs j := by
  have ⟨hm5, hm9⟩ : mSetZeroReg rOrd = 5 ∧ mSetStack rOrd = 9 := ⟨by fin_set, by fin_set⟩
  induction stack with
  | nil =>
    intro hole acc x _ hzero _ _ _ _ _ _ _ hstk hacc
    have hx9 : x.regs 9 = 0 := hstk.nil_ptr
    exact ⟨x, ExecWithin.loop_exit (by simp [Cond.Holds, hm5, hm9, hzero, hx9]),
      PrefixFrame.refl le_rfl, by omega, hacc, fun _ _ => rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨pk, pv, dir, sib⟩
    intro hole acc x hpos hzero hone hcapδ hfitCap hSpace haccHC hsz hz hstk hacc
    obtain ⟨hpValid, _, hz'⟩ := hz
    have h9pos : 1 ≤ x.regs 9 := by cases hstk with | cons h1 _ _ _ _ _ => exact h1
    have hcond : Cond.Holds (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) x := by
      simp only [Cond.Holds, hm5, hm9, hzero]; exact h9pos
    have hsibHC : sib.HeightConsistent := by
      cases dir <;> [exact hpValid.2.1.2.2; exact hpValid.2.1.2.1]
    have hpSize : (MapAVL.parentTree pk pv dir hole sib).numNodes ≤ origRoot.numNodes :=
      hz'.hole_numNodes_le
    have hfitSz : Fits w (if dir then sib.numNodes + 1 + acc.numNodes
        else acc.numNodes + 1 + sib.numNodes) :=
      hfitCap.of_le (by cases dir <;>
        simp [MapAVL.parentTree, AVLTree.numNodes_node] at hpSize ⊢ <;> omega)
    obtain ⟨x₁, hx₁, hext₁, hx₁sp, hx₁rep, hx₁stk, hx₁keep⟩ := mSetPhase3_step x
      hpos hzero hone (hSpace.of_le (by simp only [List.length_cons]; omega)) haccHC hsibHC hfitSz
      hstk hacc
    have hacc'HC : (if dir then AVLTree.balance (pk, pv) sib acc
        else AVLTree.balance (pk, pv) acc sib).HeightConsistent := by
      cases dir <;> exact AVLTree.heightConsistent_balance (by assumption) (by assumption)
    have hsz' : (if dir then AVLTree.balance (pk, pv) sib acc
        else AVLTree.balance (pk, pv) acc sib).numNodes =
        (MapAVL.parentTree pk pv dir hole sib).numNodes + δ := by
      cases dir <;> simp [MapAVL.numNodes_balance, MapAVL.parentTree, hsz] <;> omega
    obtain ⟨y, hy, hext₂, hsp₂, hyrep, hykeep⟩ := ih x₁ (hext₁.le.trans' hpos)
      ((hx₁keep 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hzero)
      ((hx₁keep 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hone)
      hcapδ hfitCap (hSpace.of_le (by simp; omega)) hacc'HC hsz' hz' hx₁stk hx₁rep
    refine ⟨y, (ExecWithin.loop_iter hcond hx₁ hy).mono (by simp; omega),
      hext₁.trans_frontier hext₂, by simp at hsp₂ ⊢; omega, ?_,
      fun j hj => (hykeep j hj).trans (hx₁keep j hj)⟩
    cases dir <;> exact hyrep

/-! ## 5. Top-Level `mSetCode` Execution Certificate (`mSet_execWithin`) -/

private theorem mSet_rebuild_and_loop {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd cap δ W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    (key : k.denote S) (val : v.denote S)
    {stack' : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {hole newHole t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t)
    (hcap : t.numNodes ≤ cap) (x₂ x₃ : Data (42 + rOrd))
    (hx₂0 : 1 ≤ x₂.regs 0) (hx₂5 : x₂.regs 5 = 0) (hx₂6 : x₂.regs 6 = 1)
    (hx₃ : ExecWithin w (mSetPhase2Code cap rOrd) x₂ x₃ 28)
    (hext₃ : PrefixFrame (x₂.regs 0) (x₂.regs 0) (x₃.regs 0) x₂.mem x₃.mem)
    (hx₃sp : x₃.regs 0 ≤ x₂.regs 0 + 6)
    (hx₃keep : ∀ j : Fin (42 + rOrd), j = 2 ∨ j = 5 ∨ j = 6 → x₃.regs j = x₂.regs j)
    (hfitCap : Fits w cap) (hkFits : k.Fits S W key) (hkeys : ∀ p ∈ t.toList, k.Fits S W p.1)
    (hSpace : Fits w (x₂.regs 0 + 6 + stack'.length * 18))
    (hz' : MapAVL.ZipperValid OI ltE key stack' hole t)
    (hnewV : MapAVL.Valid OI ltE newHole) (hsz : newHole.numNodes = hole.numNodes + δ)
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hkeyRel : ∀ p ∈ newHole.toList,
      eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
      ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true)
    (hkeyFitNew : ∀ p ∈ newHole.toList, p.1 = key ∨ ∃ q ∈ hole.toList, p.1 = q.1)
    (hget : ∀ z, newHole.get OI eqE ltE z =
      if eqE.eval OI (.cons z (.cons key .nil)) then some val else hole.get OI eqE ltE z)
    (hroom : (mapLookup OI eqE t.toList key).isSome ∨ t.numNodes < cap)
    (hδ : t.numNodes + δ ≤ cap)
    (hnewRep : MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) newHole (x₃.regs 1))
    (hstk₃ : MapAVL.PathStackRep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) stack' hole (x₃.regs 9)) :
    ∃ (y : Data (42 + rOrd)) (t' : MapAVL (k.denote S) (v.denote S)),
      ExecWithin w (Code.seq (mSetPhase2Code cap rOrd)
        (.loop (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) (mSetPhase3Body rOrd))) x₂ y
          (stack'.length * 195 + 30) ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      y.regs 0 ≤ x₂.regs 0 + 6 + stack'.length * 18 ∧
      MapAVL.Valid OI ltE t' ∧ t'.numNodes ≤ cap ∧
      (∀ p ∈ t'.toList, k.Fits S W p.1) ∧
      MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val) ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) t' (y.regs 1) := by
  set t' := MapAVL.rebuildBalance stack' newHole
  obtain ⟨ht'V, ht'Sz, ht'Eq⟩ := MapAVL.rebuildBalance_spec hord key val hz' ht hcap hnewV
    hsz hhLo hhHi hkeyRel hget hroom
  have ht'Keys : ∀ p ∈ t'.toList, k.Fits S W p.1 := fun p hp => by
    rcases hz'.rebuildBalance_keys_mem hkeyFitNew p hp with heq | ⟨q, hq, heq⟩
    · exact heq ▸ hkFits
    · exact heq ▸ hkeys q hq
  obtain ⟨y, hy, hext₄, hysp, hyrep, _⟩ := mSetPhase3_loop (key := key) (cap := cap) (δ := δ)
    stack' x₃ (hext₃.le.trans' hx₂0) ((hx₃keep 5 (Or.inr (Or.inl rfl))).trans hx₂5)
    ((hx₃keep 6 (Or.inr (Or.inr rfl))).trans hx₂6) hδ hfitCap (hSpace.of_le (by omega))
    hnewV.2.1 hsz hz' hstk₃ hnewRep
  exact ⟨y, t', (hx₃.seq hy).mono (by omega), hext₃.trans_frontier hext₄, by omega,
    ht'V, by change (MapAVL.rebuildBalance stack' newHole).numNodes ≤ cap; omega,
    ht'Keys, ht'Eq, hyrep⟩

private theorem mSet_notFound_finish {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd cap W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    (key : k.denote S) (val : v.denote S)
    {stack' : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t) (hcap : t.numNodes ≤ cap)
    (x₂ : Data (42 + rOrd))
    (hx₂0 : 1 ≤ x₂.regs 0) (hx₂5 : x₂.regs 5 = 0) (hx₂6 : x₂.regs 6 = 1) (h10 : x₂.regs 10 = 0)
    (hfitCap : Fits w cap) (hkFits : k.Fits S W key) (hkeys : ∀ p ∈ t.toList, k.Fits S W p.1)
    (hSpace : Fits w (x₂.regs 0 + 6 + stack'.length * 18))
    (hz' : MapAVL.ZipperValid OI ltE key stack' .nil t)
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hvalRep : ValRep BRep (x₂.regs 0) x₂.mem v val (x₂.regs 4))
    (htRep : MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) t (x₂.regs 2))
    (hstk₀ : MapAVL.PathStackRep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) stack' .nil (x₂.regs 9)) :
    ∃ (y : Data (42 + rOrd)) (t' : MapAVL (k.denote S) (v.denote S)),
      ExecWithin w (Code.seq (mSetPhase2Code cap rOrd)
        (.loop (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) (mSetPhase3Body rOrd))) x₂ y
          (stack'.length * 195 + 30) ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      y.regs 0 ≤ x₂.regs 0 + 6 + stack'.length * 18 ∧
      MapAVL.Valid OI ltE t' ∧ t'.numNodes ≤ cap ∧
      (∀ p ∈ t'.toList, k.Fits S W p.1) ∧
      MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val) ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) t' (y.regs 1) := by
  obtain ⟨x₃, hx₃, hext₃, hx₃sp, hx₃keep, hres2⟩ := mSetPhase2_notFound hord key val cap x₂ hx₂0
    hx₂5 hx₂6 h10 (hSpace.of_le (by omega)) hfitCap hcap hz' hkeyRep hvalRep hstk₀
    ⟨t, htRep, rfl, rfl⟩
  rcases hres2 with ⟨hroom, hnewRep, hstk₃⟩ | ⟨hfull, hy9, hy1, hnone⟩
  · have hnewV : MapAVL.Valid OI ltE (.node (key, val) 1 .nil .nil) :=
      ⟨⟨trivial, trivial, fun _ h => by simp at h, fun _ h => by simp at h⟩,
        ⟨rfl, trivial, trivial⟩, ⟨by simp, by simp, trivial, trivial⟩⟩
    exact mSet_rebuild_and_loop (δ := 1) hord key val ht hcap x₂ x₃ hx₂0 hx₂5 hx₂6 hx₃ hext₃
      hx₃sp hx₃keep hfitCap hkFits hkeys hSpace hz' hnewV rfl (by simp) (by simp)
      (fun _ h => by
        simp only [MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl; exact Or.inl (hord.eq_refl _))
      (fun q hq => by
        simp only [MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl; exact Or.inl rfl)
      (fun z => by simp only [MapAVL.get]; rw [hord.eq_symm z key]; split <;> simp)
      (Or.inr hroom) (by omega) hnewRep hstk₃
  · have hdone : ¬Cond.Holds (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) x₃ := by
      have hm5 : mSetZeroReg rOrd = 5 := by fin_set
      have hm9 : mSetStack rOrd = 9 := by fin_set
      simp [Cond.Holds, hm5, hm9, (hx₃keep 5 (Or.inr (Or.inl rfl))).trans hx₂5, hy9]
    have hresRep : MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
        (ValRep BRep (x₃.regs 0) x₃.mem v) t (x₃.regs 1) := by
      rw [hy1, hx₃keep 2 (Or.inl rfl)]; exact MapAVL.Rep.frame_eq hext₃ rfl htRep
    have heqv : MapEquiv OI eqE t.toList (mSetVal OI cap eqE t.toList key val) := fun z => by
      rw [mapLookup_mSetVal hord.toLawfulMapEq (t.numNodes_eq_length_toList ▸ hcap)]
      have hl0 : mapLookup OI eqE t.toList key = none := by
        rw [← MapAVL.Ordered.get_eq_mapLookup hord key ht.1]; exact hnone
      by_cases hzk : eqE.eval OI (.cons z (.cons key .nil)) = true
      · simp only [hzk, ↓reduceIte, hl0, Option.isSome_none, Bool.false_eq_true,
          ← t.numNodes_eq_length_toList, hfull, lt_self_iff_false, or_self]
        exact (mapLookup_congr hord.toLawfulMapEq hzk t.toList).trans hl0
      · simp [hzk]
    exact ⟨x₃, t, (hx₃.seq (ExecWithin.loop_exit hdone)).mono (by omega), hext₃, by omega,
      ht, hcap, hkeys, heqv, hresRep⟩

private theorem mSet_found_finish {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd cap W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    (key : k.denote S) (val : v.denote S) {k₀ : k.denote S} {v₀ : v.denote S} {h₀ : ℕ}
    {l₀ r₀ : MapAVL (k.denote S) (v.denote S)}
    {stack' : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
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
    (hrep₀ : MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) (.node (k₀, v₀) h₀ l₀ r₀) (x₂.regs 11))
    (hstk₀ : MapAVL.PathStackRep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) stack' (.node (k₀, v₀) h₀ l₀ r₀) (x₂.regs 9)) :
    ∃ (y : Data (42 + rOrd)) (t' : MapAVL (k.denote S) (v.denote S)),
      ExecWithin w (Code.seq (mSetPhase2Code cap rOrd)
        (.loop (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) (mSetPhase3Body rOrd))) x₂ y
          (stack'.length * 195 + 30) ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      y.regs 0 ≤ x₂.regs 0 + 6 + stack'.length * 18 ∧
      MapAVL.Valid OI ltE t' ∧ t'.numNodes ≤ cap ∧
      (∀ p ∈ t'.toList, k.Fits S W p.1) ∧
      MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val) ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) t' (y.regs 1) := by
  obtain ⟨x₃, hx₃, hext₃, hx₃sp, hx₃keep, hnewRep, hstk₃⟩ := mSetPhase2_found val cap x₂ hx₂0
    hx₂6 h10 (hSpace.of_le (by omega)) hkeyRep hvalRep hrep₀ hstk₀
  obtain ⟨hnewV, hkeys', hget'⟩ := hv₀.replace_root_key hord heq'
  have hroom : (mapLookup OI eqE t.toList key).isSome ∨ t.numNodes < cap :=
    Or.inl ((isSome_mapLookup OI eqE t.toList key).2
      ⟨(k₀, v₀), hz'.hole_subset_origRoot _ (by simp), heq'⟩)
  exact mSet_rebuild_and_loop (δ := 0) hord key val ht hcap x₂ x₃ hx₂0 hx₂5 hx₂6 hx₃ hext₃ hx₃sp
    hx₃keep hfitCap hkFits hkeys hSpace hz' hnewV (by simp [AVLTree.numNodes_node]) le_rfl
    (by simp [AVLTree.cachedHeight_node]) hkeys'
    (fun q hq => by
      simp only [MapAVL.toList_node, List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact Or.inr ⟨q, by simp only [MapAVL.toList_node, List.mem_append, List.mem_cons, hq,
          true_or], rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨q, by simp only [MapAVL.toList_node, List.mem_append, List.mem_cons, hq,
          or_true], rfl⟩)
    hget' hroom (by omega) hnewRep hstk₃

private theorem mSet_space_budget_le (cap eqSpace ltSpace h s : ℕ)
    (hh : h ≤ 2 * RAM.bitLength cap) (hs : s ≤ 2 * RAM.bitLength cap) :
    h * (eqSpace + ltSpace + 3) + 6 + s * 18 ≤ mSetSpaceBudget cap eqSpace ltSpace := by
  simp only [mSetSpaceBudget]
  have h1 := Nat.mul_le_mul_right (eqSpace + ltSpace + 3) hh
  have h2 := Nat.mul_le_mul_right 18 hs
  have h3 : (2 * RAM.bitLength cap) * (eqSpace + ltSpace + 3) + (2 * RAM.bitLength cap) * 18 ≤
      (2 * RAM.bitLength cap) * (eqSpace + ltSpace + 21) := by rw [← Nat.mul_add]
  omega

private theorem mSet_time_budget_le (cap eqTime ltTime h s : ℕ)
    (hh : h ≤ 2 * RAM.bitLength cap) (hs : s ≤ 2 * RAM.bitLength cap) :
    4 + (h * (eqTime + ltTime + 35) + 2 + (s * 195 + 30)) ≤
      mSetTimeBudget cap eqTime ltTime := by
  simp only [mSetTimeBudget]
  have h1 := Nat.mul_le_mul_right (eqTime + ltTime + 35) hh
  have h2 := Nat.mul_le_mul_right 195 hs
  have h3 : (2 * RAM.bitLength cap) * (eqTime + ltTime + 35) + (2 * RAM.bitLength cap) * 195 ≤
      (2 * RAM.bitLength cap) * (eqTime + ltTime + 230) := by
    rw [← Nat.mul_add]
  omega

private theorem mSet_execWithin_wrap {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd cap W h s : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S) (val : v.denote S)
    {t t' : MapAVL (k.denote S) (v.denote S)} {x x₁ x₂ y : Data (42 + rOrd)}
    (hpre : Exec w (Code.seq (B := .standard) (.op (.copy (mSetCurPtr rOrd) (mSetRootReg rOrd)))
        (Code.seq (.op (.copy (mSetStack rOrd) (mSetZeroReg rOrd)))
          (Code.seq (.op (.copy (mSetFound rOrd) (mSetZeroReg rOrd)))
            (.op (.copy (mSetFoundNode rOrd) (mSetZeroReg rOrd)))))) x x₁ 4)
    (hx₁m : x₁.mem = x.mem) (hx₁0 : x₁.regs 0 = x.regs 0)
    (hx₂ : ExecWithin w (.loop (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd))
        (mSetPhase1Body R.toOrdCode)) x₁ x₂ (h * (R.eqTime + R.ltTime + 35) + 2))
    (hext₂ : PrefixFrame (x₁.regs 0) (x₁.regs 0) (x₂.regs 0) x₁.mem x₂.mem)
    (hx₂sp : x₂.regs 0 ≤ x₁.regs 0 + h * (R.eqSpace + R.ltSpace + 3))
    (hy : ExecWithin w (Code.seq (mSetPhase2Code cap rOrd)
        (.loop (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) (mSetPhase3Body rOrd))) x₂ y
          (s * 195 + 30))
    (hext₃ : PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem)
    (hysp : y.regs 0 ≤ x₂.regs 0 + 6 + s * 18)
    (hh : h ≤ 2 * RAM.bitLength cap) (hs : s ≤ 2 * RAM.bitLength cap)
    (ht'V : MapAVL.Valid OI ltE t') (ht'Cap : t'.numNodes ≤ cap)
    (ht'Keys : ∀ p ∈ t'.toList, k.Fits S W p.1)
    (ht'Eq : MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val))
    (hyrep : MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
      (ValRep BRep (y.regs 0) y.mem v) t' (y.regs 1)) :
    ExecWithin w (mSetCode cap R.toOrdCode) x y (mSetTimeBudget cap R.eqTime R.ltTime) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + mSetSpaceBudget cap R.eqSpace R.ltSpace ∧
      MapAVL.Valid OI ltE t' ∧ t'.numNodes ≤ cap ∧ (∀ p ∈ t'.toList, k.Fits S W p.1) ∧
      MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val) ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) t' (y.regs 1) ∧
      ValRep BRep (y.regs 0) y.mem (.map cap k v) t'.toList (y.regs 1) := by
  have hspL := mSet_space_budget_le cap R.eqSpace R.ltSpace h s hh hs
  have htL := mSet_time_budget_le cap R.eqTime R.ltTime h s hh hs
  exact ⟨by
      simpa only [mSetCode] using ExecWithin.seq_shift4 ((hpre.within.seq (hx₂.seq hy)).mono htL),
    by simpa only [hx₁0, hx₁m] using hext₂.trans_frontier hext₃, by omega,
    ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep, hyrep.to_valRep hord ht'V.1 ht'Cap⟩

private theorem mSet_init_regs {w rOrd : ℕ} (x : Data (42 + rOrd))
    (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1) :
    ∃ x₁, Exec w (Code.seq (B := .standard) (.op (.copy (mSetCurPtr rOrd) (mSetRootReg rOrd)))
        (Code.seq (.op (.copy (mSetStack rOrd) (mSetZeroReg rOrd)))
          (Code.seq (.op (.copy (mSetFound rOrd) (mSetZeroReg rOrd)))
            (.op (.copy (mSetFoundNode rOrd) (mSetZeroReg rOrd)))))) x x₁ 4 ∧
      x₁.mem = x.mem ∧
      (∀ j : Fin (42 + rOrd), j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → x₁.regs j = x.regs j) ∧
      x₁.regs 0 = x.regs 0 ∧ x₁.regs 2 = x.regs 2 ∧ x₁.regs 3 = x.regs 3 ∧
      x₁.regs 4 = x.regs 4 ∧ x₁.regs 5 = 0 ∧ x₁.regs 6 = 1 ∧
      x₁.regs 8 = x.regs 2 ∧ x₁.regs 9 = 0 ∧ x₁.regs 10 = 0 := by
  have hm2 : mSetRootReg rOrd = 2 := by fin_set
  have hm5 : mSetZeroReg rOrd = 5 := by fin_set
  set x₁ := (((x.set (mSetCurPtr rOrd) (x.regs (mSetRootReg rOrd))).set
    (mSetStack rOrd) (x.regs (mSetZeroReg rOrd))).set
    (mSetFound rOrd) (x.regs (mSetZeroReg rOrd))).set
    (mSetFoundNode rOrd) (x.regs (mSetZeroReg rOrd))
  have hx₁keep : ∀ j : Fin (42 + rOrd), j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → x₁.regs j = x.regs j :=
    fun j j8 j9 j10 j11 => by
      simp [x₁, Function.update_of_ne (by fin_set : j ≠ mSetFoundNode rOrd),
        Function.update_of_ne (by fin_set : j ≠ mSetFound rOrd),
        Function.update_of_ne (by fin_set : j ≠ mSetStack rOrd),
        Function.update_of_ne (by fin_set : j ≠ mSetCurPtr rOrd)]
  refine ⟨x₁, Exec.copy.seq (Exec.copy.seq (Exec.copy.seq Exec.copy)), rfl, hx₁keep,
    hx₁keep 0 (by fin_set) (by fin_set) (by fin_set) (by fin_set),
    hx₁keep 2 (by fin_set) (by fin_set) (by fin_set) (by fin_set),
    hx₁keep 3 (by fin_set) (by fin_set) (by fin_set) (by fin_set),
    hx₁keep 4 (by fin_set) (by fin_set) (by fin_set) (by fin_set),
    (hx₁keep 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hzero,
    (hx₁keep 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hone, ?_, ?_, ?_⟩
  · simp [x₁, (by fin_set : mSetCurPtr rOrd = 8), hm2,
      Function.update_of_ne (by fin_set : (8 : Fin (42 + rOrd)) ≠ mSetFoundNode rOrd),
      Function.update_of_ne (by fin_set : (8 : Fin (42 + rOrd)) ≠ mSetFound rOrd),
      Function.update_of_ne (by fin_set : (8 : Fin (42 + rOrd)) ≠ mSetStack rOrd)]
  · simp [x₁, hm5, (by fin_set : mSetStack rOrd = 9),
      Function.update_of_ne (by fin_set : (9 : Fin (42 + rOrd)) ≠ mSetFoundNode rOrd),
      Function.update_of_ne (by fin_set : (9 : Fin (42 + rOrd)) ≠ mSetFound rOrd), hzero]
  · simp [x₁, hm5, (by fin_set : mSetFound rOrd = 10),
      Function.update_of_ne (by fin_set : (10 : Fin (42 + rOrd)) ≠ mSetFoundNode rOrd), hzero]

/-- Execute `mSetCode cap R.toOrdCode` within `mSetTimeBudget cap R.eqTime R.ltTime` instructions
and `mSetSpaceBudget cap R.eqSpace R.ltSpace` arena words, producing a `Valid` `MapAVL` `t'` within
capacity `cap` whose in-order list satisfies `MapEquiv` with `mSetVal`, represented both as
`MapAVL.Rep` and as `ValRep (.map cap k v)`. -/
theorem mSet_execWithin {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd cap W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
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
      MapAVL.Valid OI ltE t' ∧ t'.numNodes ≤ cap ∧
      (∀ p ∈ t'.toList, k.Fits S W p.1) ∧
      MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val) ∧
      MapAVL.Rep w (y.regs (mSetHpReg rOrd)) y.mem
        (ValRep BRep (y.regs (mSetHpReg rOrd)) y.mem k)
        (ValRep BRep (y.regs (mSetHpReg rOrd)) y.mem v) t' (y.regs (mSetResReg rOrd)) ∧
      ValRep BRep (y.regs (mSetHpReg rOrd)) y.mem (.map cap k v) t'.toList
        (y.regs (mSetResReg rOrd)) := by
  have hm0 : mSetHpReg rOrd = 0 := by fin_set
  have hm1 : mSetResReg rOrd = 1 := by fin_set
  rw [hm0] at hpos hSpace hkeyRep hvalRep htRep
  rw [(by fin_set : mSetZeroReg rOrd = 5)] at hzero
  rw [(by fin_set : mSetOneReg rOrd = 6)] at hone
  rw [(by fin_set : mSetKeyReg rOrd = 3)] at hkeyRep
  rw [(by fin_set : mSetValReg rOrd = 4)] at hvalRep
  rw [(by fin_set : mSetRootReg rOrd = 2)] at htRep
  have hhBd : t.cachedHeight ≤ 2 * RAM.bitLength cap :=
    MapAVL.height_le_two_mul_bitLength ht.2.1 ht.2.2 hcap
  obtain ⟨x₁, hpre, hx₁m, _, hx₁0, hx₁2, hx₁3, hx₁4, hx₁5, hx₁6, hx₁8, hx₁9, hx₁10⟩ :=
    mSet_init_regs x hzero hone
  have hSp1 : Fits w (x₁.regs 0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3)) :=
    hSpace.of_le (by
      have := mSet_space_budget_le cap R.eqSpace R.ltSpace t.cachedHeight 0 hhBd (Nat.zero_le _)
      rw [hx₁0]; omega)
  obtain ⟨x₂, hx₂, hext₂, hx₂sp, hx₂keep, hp1⟩ := mSetPhase1_loop R hord key t (stack := []) x₁
    (hx₁0 ▸ hpos) hx₁5 hx₁6 hx₁10 hW hkFits hkeys rfl ht hSp1
    (by simpa [hx₁m, hx₁0, hx₁3] using hkeyRep)
    (by simpa [hx₁0, hx₁8, hx₁m] using htRep) (by rw [hx₁9]; exact .nil t)
  have hx₂0 : 1 ≤ x₂.regs 0 := hext₂.le.trans' (hx₁0 ▸ hpos)
  have hx₂5 := (hx₂keep 5 (by simp)).trans hx₁5; have hx₂6 := (hx₂keep 6 (by simp)).trans hx₁6
  have hx₂3 := (hx₂keep 3 (by simp)).trans hx₁3
  have hx₂4 := (hx₂keep 4 (by simp)).trans hx₁4
  have hx₂2 := (hx₂keep 2 (by simp)).trans hx₁2
  have mkSt : ∀ {s : ℕ}, ([] : List (k.denote S × v.denote S × Bool ×
      MapAVL (k.denote S) (v.denote S))).length + s ≤ 2 * RAM.bitLength cap →
      s ≤ 2 * RAM.bitLength cap ∧ Fits w (x₂.regs 0 + 6 + s * 18) := fun {s} hs =>
    ⟨by simp only [List.length_nil, Nat.zero_add] at hs; exact hs, hSpace.of_le (by
      have := mSet_space_budget_le cap R.eqSpace R.ltSpace t.cachedHeight s hhBd
        (by simp only [List.length_nil, Nat.zero_add] at hs; exact hs)
      rw [hx₁0] at hx₂sp; omega)⟩
  rw [hm0, hm1]
  rcases hp1 with ⟨h10, k₀, v₀, h₀, l₀, r₀, stack', hz', hlen, hv₀, heq', hrep₀, hstk₀⟩ |
      ⟨h10, stack', hz', hlen, hstk₀⟩
  · obtain ⟨hsBd, hstSp⟩ := mkSt (s := stack'.length)
      (by simp only [List.length_nil, Nat.zero_add] at hlen ⊢; omega)
    obtain ⟨y, t', hy, hext₃, hysp, ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep⟩ :=
      mSet_found_finish hord key val ht hcap x₂ hx₂0 hx₂5 hx₂6 h10 hfitCap hkFits hkeys
        hstSp hz' hv₀ heq' (ValRep.frame_eq hext₂ hx₂3 (by simpa [hx₁0, hx₁m] using hkeyRep))
        (ValRep.frame_eq hext₂ hx₂4 (by simpa [hx₁0, hx₁m] using hvalRep)) hrep₀ hstk₀
    exact ⟨y, t', mSet_execWithin_wrap R hord key val hpre hx₁m hx₁0 hx₂ hext₂ hx₂sp hy hext₃
      hysp hhBd hsBd ht'V ht'Cap ht'Keys ht'Eq hyrep⟩
  · obtain ⟨hsBd, hstSp⟩ := mkSt (s := stack'.length)
      (by simp only [List.length_nil, Nat.zero_add] at hlen ⊢; omega)
    obtain ⟨y, t', hy, hext₃, hysp, ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep⟩ :=
      mSet_notFound_finish hord key val ht hcap x₂ hx₂0 hx₂5 hx₂6 h10 hfitCap hkFits hkeys
        hstSp hz' (ValRep.frame_eq hext₂ hx₂3 (by simpa [hx₁0, hx₁m] using hkeyRep))
        (ValRep.frame_eq hext₂ hx₂4 (by simpa [hx₁0, hx₁m] using hvalRep))
        (MapAVL.Rep.frame_eq hext₂ hx₂2 (by simpa [hx₁0, hx₁m] using htRep)) hstk₀
    exact ⟨y, t', mSet_execWithin_wrap R hord key val hpre hx₁m hx₁0 hx₂ hext₂ hx₂sp hy hext₃
      hysp hhBd hsBd ht'V ht'Cap ht'Keys ht'Eq hyrep⟩

end MapSet

end Cslib.Computability.CostedIR
