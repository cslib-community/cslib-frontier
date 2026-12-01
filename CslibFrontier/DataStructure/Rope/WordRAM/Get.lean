/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.DataStructure.Rope.Balance
public import CslibFrontier.DataStructure.Rope.WordRAM.Encoding
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Rope lookup on the word RAM

`getCode` computes `Rope.get?` on a rope stored in memory, as described in
`Rope.WordRAM.Encoding`. It walks one path from the root, choosing a child by comparing the index
with the left child's length word, and reads the element at the leaf. Memory is unchanged.

Each internal node on the path costs at most `14` instructions and the rest at most `14`, so a
lookup takes at most `14 * structuralHeight + 14` instructions on every raw rope. The program reads
only the length words, so its result agrees with `Rope.get?` without any well-formedness. The bound
is attained by a successful lookup that turns right at every node. On a well-formed rope the
structural height is the cached height, and `Rope.height_le_two_mul_log` gives
`28 * Nat.log 2 length + 14`. Writing the rope into memory and loading the root address and the
index into their registers are not charged. `Cslib.WordRAM.Exec.executes` turns the structured
execution into a halting run of `getCode.program GetReg.rVal`, with one more instruction.

## Main definitions

* `Rope.WordRAM.getCode`: lookup over `Basis.standard` with ten registers. The root address is in
  `rCur` and the index in `rIdx`. On exit `rFound` is `1` if `Rope.get?` returns `some` and `0`
  otherwise, and `rVal` holds the element or `0`. On a rope with stale caches this need not agree
  with a range check against the root's cached length.

## Main results

* `Rope.WordRAM.getCode_spec`: on any encoded rope, `getCode` agrees with `Rope.get?` in at most
  `14 * structuralHeight + 14` instructions and leaves memory unchanged.
* `Rope.WordRAM.getCode_log_spec`: on a well-formed rope, at most
  `28 * Nat.log 2 length + 14` instructions.
-/
public section

namespace Cslib.DataStructure.Rope.WordRAM

open Cslib.WordRAM

namespace GetReg
/-- Address of the current record; the root on entry. -/
@[expose] def rCur : Fin 10 := 0
/-- Index into the current record; the queried index on entry. -/
@[expose] def rIdx : Fin 10 := 1
/-- `1` when `Rope.get?` returns `some`, `0` otherwise. -/
@[expose] def rFound : Fin 10 := 2
/-- The element found, or `0`. -/
@[expose] def rVal : Fin 10 := 3
/-- Scratch: tag of the current record. -/
private def rTag : Fin 10 := 4
/-- Scratch: an address. -/
private def rTmp : Fin 10 := 5
/-- Scratch: a length. -/
private def rLen : Fin 10 := 6
/-- The constant `1`. -/
private def rOne : Fin 10 := 7
/-- Scratch: address of the left child. -/
private def rLeft : Fin 10 := 8
end GetReg

open GetReg

/-- One descent step at an internal node: move to the child holding the index and read its tag. -/
private def getStep : Code .standard 10 := ram[
  rTmp ← #3;
  rTmp ← rCur + rTmp;
  rLeft ← *rTmp;
  rTmp ← rLeft + rOne;
  rLen ← *rTmp;
  if rIdx < rLen then [ rCur ← rLeft ] else [
    rIdx ← rIdx - rLen;
    rTmp ← #4;
    rTmp ← rCur + rTmp;
    rCur ← *rTmp ];
  rTag ← *rCur ]

/-- Descent to the leaf or empty record holding the index. -/
private def getLoop : Code .standard 10 := ram[ while rOne < rTag do [ ⟪getStep⟫ ] ]

/-- The read at a leaf, or nothing at the empty rope. -/
private def getLeaf : Code .standard 10 := ram[
  if rTag = rOne then [
    rTmp ← rCur + rOne;
    rLen ← *rTmp;
    if rIdx < rLen then [
      rTmp ← rTmp + rOne;
      rTmp ← rTmp + rIdx;
      rVal ← *rTmp;
      rFound ← rOne ] else [ rFound ← #0 ] ] else [ rFound ← #0 ] ]

/-- `Rope.get?` on the rope at address `rCur` and the index in `rIdx`. -/
def getCode : Code .standard 10 := ram[
  rOne ← #1;
  rFound ← #0;
  rVal ← #0;
  rTag ← *rCur;
  ⟪getLoop⟫;
  ⟪getLeaf⟫ ]

private theorem getStep_spec {w L a i n h : ℕ} {l r : Rope ℕ} {x : Data 10} (hL : Fits w L)
    (hb : x.Bounded w) (he : Encodes L x.mem a (.node n h l r)) (hcur : x.regs rCur = a)
    (hidx : x.regs rIdx = i) (hone : x.regs rOne = 1) :
    ∃ y, ExecWithin w getStep x y 12 ∧ y.mem = x.mem ∧ y.regs rOne = 1 ∧
      y.regs rFound = x.regs rFound ∧ y.regs rVal = x.regs rVal ∧
      y.regs rTag = x.mem (y.regs rCur) ∧
      ∃ t', (t' = l ∨ t' = r) ∧ Encodes L x.mem (y.regs rCur) t' ∧
        (Rope.node n h l r).get? i = t'.get? (y.regs rIdx) := by
  obtain ⟨hle, h0, h1, h2, hl, hr⟩ := he
  have hll := hl.length
  have hl2 := hl.le
  have f3 : Fits w 3 := hL.of_le (by omega)
  have f4 : Fits w 4 := hL.of_le (by omega)
  have fa3 : Fits w (a + 3) := hL.of_le (by omega)
  have fa4 : Fits w (a + 4) := hL.of_le (by omega)
  have fl1 : Fits w (x.mem (a + 3) + 1) := hL.of_le (by omega)
  wram_exec [getStep, hcur, hidx, hone, hll]
  · wram_simp
    exact ⟨hone, l, .inl rfl, hl, by simp [get?, hc, hidx]⟩
  · wram_simp
    exact ⟨hone, r, .inr rfl, hr, by simp [get?, hc]⟩

private theorem getLoop_spec {w L : ℕ} (hL : Fits w L) :
    ∀ (t : Rope ℕ) {a i : ℕ} {x : Data 10}, x.Bounded w → Encodes L x.mem a t →
      x.regs rCur = a → x.regs rIdx = i → x.regs rOne = 1 → x.regs rTag = x.mem a →
      ∃ y, ExecWithin w getLoop x y (14 * t.structuralHeight + 2) ∧ y.Bounded w ∧
        y.mem = x.mem ∧ y.regs rOne = 1 ∧ y.regs rFound = x.regs rFound ∧
        y.regs rVal = x.regs rVal ∧ y.regs rTag = y.mem (y.regs rCur) ∧ y.regs rTag ≤ 1 ∧
        ∃ t', Encodes L y.mem (y.regs rCur) t' ∧ t.get? i = t'.get? (y.regs rIdx)
  | .node n h l r, a, i, x, hb, he, hcur, hidx, hone, htag => by
    obtain ⟨x₁, hstep, hmem₁, hone₁, hf₁, hv₁, htag₁, t', ht', he₁, hget₁⟩ :=
      getStep_spec hL hb he hcur hidx hone
    have hsub : t'.structuralHeight + 1 ≤ (Rope.node n h l r).structuralHeight := by
      rcases ht' with rfl | rfl <;> simp [structuralHeight]
    have hb₁ := hstep.bounded hb
    obtain ⟨y, hloop, hby, hmem, hone', hf, hv, htag', hle, t'', he', hget⟩ :=
      getLoop_spec hL t' hb₁ (hmem₁ ▸ he₁) rfl rfl hone₁ (htag₁.trans (by rw [hmem₁]))
    rw [hmem₁] at hmem
    have h0 : x.mem a = 2 := he.2.1
    have hcond : (Cond.lt rOne rTag).Holds x := by simp [Cond.holds_lt, hone, htag, h0]
    refine ⟨y, (hstep.loop_iter hcond hloop).mono (by omega), hby, hmem, hone',
      hf.trans hf₁, hv.trans hv₁, htag', hle, t'', he', hget₁.trans hget⟩
  | .leaf xs, a, i, x, hb, he, hcur, hidx, hone, htag => by
    have h0 : x.mem a = 1 := he.2.1
    exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hone, htag, h0])).mono (by omega),
      hb, rfl, hone, rfl, rfl, by rw [htag, hcur], by omega, _, hcur ▸ he, by rw [hidx]⟩
  | .empty, a, i, x, hb, he, hcur, hidx, hone, htag => by
    have h0 : x.mem a = 0 := he.2.1
    exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hone, htag, h0])).mono (by omega),
      hb, rfl, hone, rfl, rfl, by rw [htag, hcur], by omega, _, hcur ▸ he, by rw [hidx]⟩
termination_by t => t.structuralHeight

private theorem getLeaf_spec {w L a i : ℕ} {t : Rope ℕ} {x : Data 10} (hL : Fits w L)
    (he : Encodes L x.mem a t) (hcur : x.regs rCur = a) (hidx : x.regs rIdx = i)
    (hone : x.regs rOne = 1) (htag : x.regs rTag = x.mem a) (hle : x.regs rTag ≤ 1) :
    ∃ y, ExecWithin w getLeaf x y 8 ∧ y.mem = x.mem ∧
      y.regs rFound = (if (t.get? i).isSome then 1 else 0) ∧
      y.regs rVal = (if (t.get? i).isSome then (t.get? i).getD 0 else x.regs rVal) := by
  match t, he with
  | .node n h l r, he => have : x.mem a = 2 := he.2.1; omega
  | .empty, he =>
    have h0 : x.mem a = 0 := he.2.1
    wram_exec [getLeaf, htag, hone, h0]
    wram_simp
    simp
  | .leaf xs, he =>
    obtain ⟨hle, h0, h1, hxs⟩ := he
    have fa1 : Fits w (a + 1) := hL.of_le (by omega)
    have fa2 : Fits w (a + 1 + 1) := hL.of_le (by omega)
    wram_exec [getLeaf, htag, hone, h0, hcur, hidx, h1]
    · wram_simp
      simp [hc, show a + 1 + 1 + i = a + 2 + i by omega, hxs i hc]
    · wram_simp
      simp [hc]

/-- On any encoded rope, `getCode` agrees with `Rope.get?` in at most
`14 * structuralHeight + 14` instructions and leaves memory unchanged. -/
theorem getCode_spec {w L a i : ℕ} {t : Rope ℕ} {x : Data 10} (hL : Fits w L)
    (hb : x.Bounded w) (he : Encodes L x.mem a t) (hcur : x.regs rCur = a)
    (hidx : x.regs rIdx = i) :
    ∃ y, ExecWithin w getCode x y (14 * t.structuralHeight + 14) ∧ y.mem = x.mem ∧
      y.regs rFound = (if (t.get? i).isSome then 1 else 0) ∧ y.regs rVal = (t.get? i).getD 0 := by
  have f1 : Fits w 1 := hL.of_le (by have := he.le; omega)
  have f0 : Fits w 0 := hL.of_le (Nat.zero_le _)
  wram_exec [getCode, hcur, hidx]
  wram_call (getLoop_spec hL t (x := _) (by wram_bounded) (by wram_simp; exact he)
    (by wram_simp; exact hcur) (by wram_simp; exact hidx) (by wram_simp) (by wram_simp))
    with y ⟨hby, hmem, hone, hf, hv, htag, hle, t', he', hget⟩
  wram_call (getLeaf_spec hL (x := y) he' rfl rfl hone htag hle) with z ⟨hmz, hfz, hvz⟩
  have hv0 : y.regs rVal = 0 := by
    rw [hv]; simp only [Data.set, Function.update_of_ne (show rVal ≠ rTag by decide),
      Function.update_self]
  refine ⟨by omega, hmz.trans hmem, by rw [hfz, hget], ?_⟩
  rw [hvz, hv0, ← hget]
  cases t.get? i <;> rfl

/-- On a well-formed rope, lookup takes at most `28 * Nat.log 2 length + 14` instructions. -/
theorem getCode_log_spec {w L a i B : ℕ} {t : Rope ℕ} {x : Data 10} (hL : Fits w L)
    (hb : x.Bounded w) (he : Encodes L x.mem a t) (hw : IsWF B t) (hcur : x.regs rCur = a)
    (hidx : x.regs rIdx = i) :
    ∃ y, ExecWithin w getCode x y (28 * Nat.log 2 t.length + 14) ∧ y.mem = x.mem ∧
      y.regs rFound = (if (t.get? i).isSome then 1 else 0) ∧
      y.regs rVal = (t.get? i).getD 0 := by
  obtain ⟨y, he, hmem, hf, hv⟩ := getCode_spec hL hb he hcur hidx
  have := height_le_two_mul_log hw
  rw [height_eq_structuralHeight hw.cacheCorrect] at this
  exact ⟨y, he.mono (by omega), hmem, hf, hv⟩

end Cslib.DataStructure.Rope.WordRAM
