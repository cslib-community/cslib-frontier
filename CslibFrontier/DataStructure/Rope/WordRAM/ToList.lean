/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.DataStructure.Rope.WordRAM.Encoding
import CslibFrontier.DataStructure.Rope.Balance
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.WordStack
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Rope traversal on the word RAM

`toListCode` writes `Rope.toList` of a rope stored in memory, as described in
`Rope.WordRAM.Encoding`, to an output block. It keeps the pending subtrees on a
`Cslib.WordRAM.WordStack` of one-word entries. A node pushes its right child and then its left
child. A leaf copies its elements to the output with `Cslib.WordRAM.ArrayCopy`, so every element is
copied once, not once per level.

Each node costs `21` instructions, each leaf at most `21` plus `7` per element, and the setup and
exit `11`. Write `m` for `t.toList.length`, the number of elements actually written. On a raw
rope it can differ from the cached `t.length`, which the traversal never reads. On any encoded rope
the bound is `21 * records + 7 * m + 11`, where `records` counts the constructors. A subtree at
stack position `j` has structural height at most `H - j`, for `H` the structural height of the
root, so the stack never holds more than `H + 1` addresses. On a well-formed rope, `m` is the
cached length, there are fewer internal nodes than leaves and at most `m` leaves, which gives
`49 * length + 32`. Writing the rope into memory and loading the three address registers are not
charged.

The records lie below `L`, the stack occupies `[S, S + H + 1)` and the output `[O, O + m)`, with
`L ≤ S` and `S + H + 1 ≤ O`. Only the stack and the output are written.

## Main definitions

* `Rope.WordRAM.records`: the number of records of a rope, one per constructor.
* `Rope.WordRAM.toListCode`: traversal over `Basis.standard` with fifteen registers. The root
  address is in `rCur`, the stack base in `rStack` and the output address in `rOut`.

## Main results

* `Rope.WordRAM.toListCode_spec`: on any encoded rope, the output block holds `t.toList` after at
  most `21 * records t + 7 * t.toList.length + 11` instructions, and memory outside the stack and
  the output is unchanged.
* `Rope.WordRAM.toListCode_linear_spec`: on a well-formed rope, at most `49 * length + 32`
  instructions.
-/

public section

namespace Cslib.DataStructure.Rope.WordRAM

open Cslib.WordRAM

namespace ToListReg
/-- The record being processed; the root on entry. -/
@[expose] def rCur : Fin 15 := 0
/-- The next output address; the start of the output block on entry. -/
@[expose] def rOut : Fin 15 := 1
/-- The base of the scratch stack. -/
@[expose] def rStack : Fin 15 := 2
/-- The number of addresses on the stack. -/
private def rTop : Fin 15 := 3
/-- Scratch: a tag. -/
private def rTag : Fin 15 := 4
/-- Scratch: an address. -/
private def rTmp : Fin 15 := 5
/-- Scratch: a length. -/
private def rLen : Fin 15 := 6
/-- The constant `1`. -/
private def rOne : Fin 15 := 7
/-- Scratch: the first element of the leaf being copied. -/
private def rSrc : Fin 15 := 8
/-- Scratch: the copy index. -/
private def rIdx : Fin 15 := 9
/-- Scratch: a word in transit. -/
private def rVal : Fin 15 := 10
/-- Scratch: the stack cursor. -/
private def rCursor : Fin 15 := 11
/-- The constant `1`, the width of a stack entry. -/
private def rWidth : Fin 15 := 12
/-- The constant `0`. -/
private def rZero : Fin 15 := 13
/-- Scratch: `ArrayCopy`'s constant `1`. -/
private def rCopyOne : Fin 15 := 14
end ToListReg

open ToListReg

/-- `ArrayCopy`'s seven registers, in order: source, destination, length, index, address, value
and the constant `1`. -/
private def copyBank : Fin 7 → Fin 15 := ![rSrc, rOut, rLen, rIdx, rTmp, rVal, rCopyOne]

private theorem copyBank_injective : copyBank.Injective := by decide

private def copyLeaf : Code .standard 15 := ram[
  rTmp ← rCur + rOne;
  rLen ← *rTmp;
  rSrc ← rTmp + rOne;
  ⟪ArrayCopy.program.rename copyBank⟫;
  rOut ← rOut + rLen ]

private def pushChildren : Code .standard 15 := ram[
  rTmp ← #4;
  rTmp ← rCur + rTmp;
  rVal ← *rTmp;
  ⟪WordStack.push rStack rTop rCursor rWidth rOne ![rVal]⟫;
  rTmp ← rTmp - rOne;
  rVal ← *rTmp;
  ⟪WordStack.push rStack rTop rCursor rWidth rOne ![rVal]⟫ ]

private def dispatch : Code .standard 15 := ram[
  rTag ← *rCur;
  if rOne < rTag then [ ⟪pushChildren⟫ ] else [
    if rTag = rOne then [ ⟪copyLeaf⟫ ] else [ rTmp ← #0 ] ] ]

private def toListStep : Code .standard 15 :=
  .seq (WordStack.pop rStack rTop rCursor rWidth rOne ![rCur]) dispatch

private def toListLoop : Code .standard 15 := ram[ while rZero < rTop do [ ⟪toListStep⟫ ] ]

/-- Write `Rope.toList` of the rope at `rCur` to the block at `rOut`, using a stack at `rStack`. -/
def toListCode : Code .standard 15 := ram[
  rZero ← #0;
  rOne ← #1;
  rWidth ← #1;
  rTop ← #0;
  rVal ← rCur;
  ⟪WordStack.push rStack rTop rCursor rWidth rOne ![rVal]⟫;
  ⟪toListLoop⟫ ]

private theorem copyLeaf_spec {w L a p : ℕ} {xs : List ℕ} {x : Data 15} (hL : Fits w L)
    (hp : L ≤ p) (hfit : Fits w (p + xs.length)) (he : Encodes L x.mem a (.leaf xs))
    (hcur : x.regs rCur = a) (hout : x.regs rOut = p) (hone : x.regs rOne = 1) :
    ∃ y, ExecWithin w copyLeaf x y (7 * xs.length + 8) ∧ y.regs rOut = p + xs.length ∧
      (∀ q (hq : q < xs.length), y.mem (p + q) = xs[q]) ∧
      (∀ b, b < p ∨ p + xs.length ≤ b → y.mem b = x.mem b) ∧
      ∀ i, i ≠ rTmp → i ≠ rLen → i ≠ rSrc → i ≠ rIdx → i ≠ rVal → i ≠ rOut → i ≠ rCopyOne →
        y.regs i = x.regs i := by
  obtain ⟨hle, -, h1, hxs⟩ := he
  have f1 : Fits w 1 := hL.of_le (by omega)
  have fa1 : Fits w (a + 1) := hL.of_le (by omega)
  have fa2 : Fits w (a + 1 + 1) := hL.of_le (by omega)
  set x₁ := ((x.set rTmp (a + 1)).set rLen xs.length).set rSrc (a + 1 + 1) with hx₁
  have hsrc : (x₁.comap copyBank).regs ArrayCopy.src = a + 2 := by
    change x₁.regs rSrc = _; rw [hx₁]; wram_simp
  have hdst : (x₁.comap copyBank).regs ArrayCopy.dst = p := by
    change x₁.regs rOut = _; rw [hx₁]; wram_simp [hout]
  have hlen : (x₁.comap copyBank).regs ArrayCopy.len = xs.length := by
    change x₁.regs rLen = _; rw [hx₁]; wram_simp
  obtain ⟨y, hy, ⟨hmem, -, hdst', hlen'⟩, hfr⟩ := ExecWithin.rename_post copyBank_injective
    (ArrayCopy.exec (w := w) (x₁.comap copyBank) f1
      (by rw [hsrc, hlen]; exact hL.of_le (by omega))
      (by rw [hdst, hlen]; exact hfit) (by rw [hsrc, hlen, hdst]; omega))
  rw [hlen] at hy
  have hyl : y.regs rLen = xs.length := hlen'.trans hlen
  change y.mem = ArrayCopy.copyPrefix x₁.mem _ _ _ at hmem
  rw [hsrc, hdst, hlen] at hmem
  have hout' : y.regs rOut = p := hdst'.trans hdst
  have fo : Fits w (p + xs.length) := hfit
  unfold copyLeaf
  wram_exec [hcur, hone, h1]
  refine WP.of_execWithin hy ?_
  wram_exec [hout', hyl]
  refine ⟨by wram_simp, fun q hq => ?_, fun b hb => ?_, fun i h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  · change y.mem (p + q) = _
    rw [hmem, ArrayCopy.copyPrefix_read hq, hx₁]
    exact hxs q hq
  · change y.mem b = _
    rw [hmem, ArrayCopy.copyPrefix_outside (by omega), hx₁]
    rfl
  · have hbank : ∀ j, copyBank j ≠ i := by
      intro j hj; subst hj; fin_cases j <;> simp_all [copyBank]
    rw [Data.set_regs, Function.update_of_ne h₆, hfr i hbank, hx₁]
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃]

/-- Pushing `rVal` onto the one-word stack at `rStack` with `rTop` entries. -/
private theorem push_spec {w S n : ℕ} {x : Data 15} (hS : x.regs rStack = S)
    (htop : x.regs rTop = n) (hwidth : x.regs rWidth = 1) (hone : x.regs rOne = 1)
    (hfit : Fits w (S + n + 1)) :
    ∃ y, ExecWithin w (WordStack.push rStack rTop rCursor rWidth rOne ![rVal]) x y 4 ∧
      y.regs rTop = n + 1 ∧ y.mem = Function.update x.mem (S + n) (x.regs rVal) ∧
      ∀ i, i ≠ rTop → i ≠ rCursor → y.regs i = x.regs i := by
  obtain ⟨y, hy, htop', hmem, -, hregs⟩ := WordStack.pushWords_exec (k := 1) (w := w)
    rStack rTop rCursor rWidth rOne ![rVal] x (by decide) (by decide) (by decide)
    (by intro i; fin_cases i; decide) hS htop hwidth hone (by simpa [Nat.add_assoc] using hfit)
  refine ⟨y, hy.within, htop', by rw [hmem]; simp [writeWords_succ], fun i h₁ h₂ => hregs i ?_⟩
  simp only [WordStack.PushLocal]; tauto

/-- Popping the top of the one-word stack at `rStack` into `rCur`. -/
private theorem pop_spec {w S n : ℕ} {x : Data 15} (hS : x.regs rStack = S)
    (htop : x.regs rTop = n + 1) (hwidth : x.regs rWidth = 1) (hone : x.regs rOne = 1)
    (hfit : Fits w (S + n)) :
    ∃ y, ExecWithin w (WordStack.pop rStack rTop rCursor rWidth rOne ![rCur]) x y 4 ∧
      y.regs rTop = n ∧ y.mem = x.mem ∧ y.regs rCur = x.mem (S + n) ∧
      ∀ i, i ≠ rTop → i ≠ rCursor → i ≠ rCur → y.regs i = x.regs i := by
  obtain ⟨y, hy, htop', hmem, hf, hregs⟩ := WordStack.popWords_exec (k := 1) (w := w)
    rStack rTop rCursor rWidth rOne ![rCur] x (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by intro i; fin_cases i; decide) (by intro i; fin_cases i; decide)
    (by intro i; fin_cases i; decide) (by intro i j _; fin_cases i; fin_cases j; rfl) hS htop
    hwidth hone (by simpa using hfit)
  refine ⟨y, hy.within, htop', hmem, by simpa using hf 0, fun i h₁ h₂ h₃ => hregs i ?_⟩
  simp only [WordStack.PopLocal, LoadRecordLocal, not_or, not_exists]
  exact ⟨h₁, h₂, fun j => by fin_cases j; simpa using h₃⟩

/-- The number of records of a rope, one per constructor. -/
@[expose] def records : Rope ℕ → ℕ
  | .empty | .leaf _ => 1
  | .node _ _ l r => records l + records r + 1

/-- The state of the traversal: the stack holds the pending subtrees `st`, bottom first, and
`done` has been written to the output. The stack height `rTop` is tracked separately. -/
private structure Inv (L S O H n : ℕ) (x₀ x : Data 15) (st : List (ℕ × Rope ℕ))
    (done : List ℕ) : Prop where
  one : x.regs rOne = 1
  width : x.regs rWidth = 1
  zero : x.regs rZero = 0
  stack : x.regs rStack = S
  out : x.regs rOut = O + done.length
  enc : ∀ p ∈ st, Encodes L x₀.mem p.1 p.2
  slots : ∀ j (h : j < st.length), x.mem (S + j) = st[j].1
  written : ∀ q (h : q < done.length), x.mem (O + q) = done[q]
  depth : ∀ j (h : j < st.length), st[j].2.structuralHeight + j + 1 ≤ H + 1
  frame : ∀ b, b < S ∨ S + H + 1 ≤ b ∧ b < O ∨ O + n ≤ b → x.mem b = x₀.mem b
  total : done.length + (st.map fun p => p.2.toList.length).sum = n

private theorem pushChildren_spec {w L S O H n a m h₀ : ℕ} {l r : Rope ℕ} {x₀ x : Data 15}
    {st : List (ℕ × Rope ℕ)} {done : List ℕ} (hLS : L ≤ S) (hSO : S + H + 1 ≤ O)
    (hfit : Fits w (O + n)) (hI : Inv L S O H n x₀ x (st ++ [(a, .node m h₀ l r)]) done)
    (htop : x.regs rTop = st.length) (hcur : x.regs rCur = a) :
    ∃ y, ExecWithin w pushChildren x y 13 ∧ y.regs rTop = st.length + 2 ∧
      Inv L S O H n x₀ y (st ++ [(x₀.mem (a + 4), r), (x₀.mem (a + 3), l)]) done := by
  have he : Encodes L x₀.mem a (.node m h₀ l r) := hI.enc (a, .node m h₀ l r) (by simp)
  obtain ⟨hle, -, -, -, hl, hr⟩ := he
  have hdep := hI.depth st.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
    structuralHeight] at hdep
  have hfr := hI.frame
  have f4 : Fits w 4 := hfit.of_le (by omega)
  have fa4 : Fits w (a + 4) := hfit.of_le (by omega)
  have m3 : x.mem (a + 3) = x₀.mem (a + 3) := hfr _ (.inl (by omega))
  have m4 : x.mem (a + 4) = x₀.mem (a + 4) := hfr _ (.inl (by omega))
  wram_exec [pushChildren, hcur, hI.one, m4]
  wram_call (push_spec (w := w) (S := S) (n := st.length) (x := _) (by wram_simp [hI.stack])
    (by wram_simp [htop]) (by wram_simp [hI.width]) (by wram_simp [hI.one])
    (hfit.of_le (by omega))) with y₁ ⟨htop₁, hmem₁, hr₁⟩
  have t₁ : y₁.regs rTmp = a + 4 := by rw [hr₁ _ (by decide) (by decide)]; wram_simp
  have o₁ : y₁.regs rOne = 1 := by rw [hr₁ _ (by decide) (by decide)]; wram_simp [hI.one]
  have s₁ : y₁.regs rStack = S := by rw [hr₁ _ (by decide) (by decide)]; wram_simp [hI.stack]
  have w₁ : y₁.regs rWidth = 1 := by rw [hr₁ _ (by decide) (by decide)]; wram_simp [hI.width]
  have m₁ : y₁.mem (a + 3) = x₀.mem (a + 3) := by
    rw [hmem₁, Function.update_of_ne (by omega)]; exact m3
  wram_exec [t₁, o₁, show a + 4 - 1 = a + 3 by omega, m₁]
  wram_call (push_spec (w := w) (S := S) (n := st.length + 1) (x := _)
    (by wram_simp [s₁]) (by wram_simp [htop₁]) (by wram_simp [w₁]) (by wram_simp [o₁])
    (hfit.of_le (by omega))) with y₂ ⟨htop₂, hmem₂, hr₂⟩
  have hm : ∀ b, y₂.mem b = if b = S + (st.length + 1) then x₀.mem (a + 3) else
      if b = S + st.length then x₀.mem (a + 4) else x.mem b := by
    intro b
    rw [hmem₂]
    simp only [Data.set_mem, Function.update_apply]
    rw [hmem₁]
    simp only [Data.set_mem, Data.set_regs, Function.update_apply, ite_true]
  have reg : ∀ i, i ≠ rTop → i ≠ rCursor → i ≠ rTmp → i ≠ rVal → y₂.regs i = x.regs i := by
    intro i h₁ h₂ h₃ h₄
    rw [hr₂ i h₁ h₂]
    simp only [Data.set_regs, Function.update_of_ne h₃, Function.update_of_ne h₄]
    rw [hr₁ i h₁ h₂]
    simp only [Data.set_regs, Function.update_of_ne h₃, Function.update_of_ne h₄]
  refine ⟨by omega, htop₂,
    by rw [reg rOne (by decide) (by decide) (by decide) (by decide)]; exact hI.one,
    by rw [reg rWidth (by decide) (by decide) (by decide) (by decide)]; exact hI.width,
    by rw [reg rZero (by decide) (by decide) (by decide) (by decide)]; exact hI.zero,
    by rw [reg rStack (by decide) (by decide) (by decide) (by decide)]; exact hI.stack,
    by rw [reg rOut (by decide) (by decide) (by decide) (by decide)]; exact hI.out,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl
    · exact hI.enc p (List.mem_append_left _ hp)
    · exact hr
    · exact hl
  · intro j hj
    rw [hm]
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    by_cases h1 : j < st.length
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hI.slots j (by simp; omega),
        List.getElem_append_left h1, List.getElem_append_left h1]
    · by_cases h2 : j = st.length
      · subst h2; simp
      · rw [ite_eq_left (by omega)]
        simp [List.getElem_append_right (show st.length ≤ j by omega),
          show j - st.length = 1 by omega]
  · intro q hq
    rw [hm, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hI.written q hq
  · intro j hj
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    by_cases h1 : j < st.length
    · have := hI.depth j (by simp; omega)
      rw [List.getElem_append_left h1] at this ⊢; exact this
    · by_cases h2 : j = st.length
      · subst h2; simp; omega
      · simp [List.getElem_append_right (show st.length ≤ j by omega),
          show j - st.length = 1 by omega]
        omega
  · intro b hb
    rw [hm, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hI.frame b hb
  · have := hI.total
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, toList_node, List.length_append] at this ⊢
    omega

private theorem Inv.congr {L S O H n : ℕ} {x₀ x y : Data 15} {st : List (ℕ × Rope ℕ)}
    {done : List ℕ} (hI : Inv L S O H n x₀ x st done) (hm : y.mem = x.mem)
    (hr : ∀ i, i ≠ rTop → i ≠ rCursor → i ≠ rCur → i ≠ rTag → i ≠ rTmp → y.regs i = x.regs i) :
    Inv L S O H n x₀ y st done :=
  ⟨by rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI.one,
    by rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI.width,
    by rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI.zero,
    by rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI.stack,
    by rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI.out,
    hI.enc, by rw [hm]; exact hI.slots, by rw [hm]; exact hI.written, hI.depth,
    by rw [hm]; exact hI.frame, hI.total⟩

/-- The elements still to be written for the pending subtrees `st`, top first. -/
private def pending (st : List (ℕ × Rope ℕ)) : List ℕ :=
  (st.reverse.map fun p => p.2.toList).flatten

/-- The number of records of the pending subtrees. -/
private def pendingRecords (st : List (ℕ × Rope ℕ)) : ℕ := (st.map fun p => records p.2).sum

private theorem dispatch_spec {w L S O H n a : ℕ} {t : Rope ℕ} {x₀ x : Data 15}
    {st : List (ℕ × Rope ℕ)} {done : List ℕ} (hLS : L ≤ S) (hSO : S + H + 1 ≤ O)
    (hfit : Fits w (O + n)) (hI : Inv L S O H n x₀ x (st ++ [(a, t)]) done)
    (htop : x.regs rTop = st.length) (hcur : x.regs rCur = a) :
    ∃ y st' done', ExecWithin w dispatch x y (15 + 7 * (done'.length - done.length)) ∧
      y.regs rTop = st'.length ∧ Inv L S O H n x₀ y st' done' ∧
      pendingRecords st' + 1 = pendingRecords (st ++ [(a, t)]) ∧
      done' ++ pending st' = done ++ pending (st ++ [(a, t)]) ∧ done.length ≤ done'.length := by
  have he : Encodes L x₀.mem a t := hI.enc (a, t) (by simp)
  have m0 : x.mem a = x₀.mem a := hI.frame _ (.inl (by have := he.le; omega))
  have hsetI : ∀ v, Inv L S O H n x₀ (x.set rTag v) (st ++ [(a, t)]) done := fun v =>
    hI.congr rfl fun i _ _ _ h _ => by simp [Data.set_regs, Function.update_of_ne h]
  match t, he with
  | .node m h₀ l r, he =>
    have h0 : x₀.mem a = 2 := he.2.1
    obtain ⟨y, hy, htop', hI'⟩ : ∃ y, ExecWithin w dispatch x y 15 ∧
        y.regs rTop = st.length + 2 ∧
        Inv L S O H n x₀ y (st ++ [(x₀.mem (a + 4), r), (x₀.mem (a + 3), l)]) done := by
      wram_exec [dispatch, hcur, hI.one, m0, h0]
      obtain ⟨y, hy, htop', hI'⟩ := pushChildren_spec hLS hSO hfit (hsetI 2)
        (by wram_simp [htop]) (by wram_simp [hcur])
      exact WP.of_execWithin hy ⟨by omega, htop', hI'⟩
    refine ⟨y, _, done, by simpa using hy, by simp [htop'], hI', ?_, ?_, le_rfl⟩
    · simp [pendingRecords, records]; omega
    · simp [pending]
  | .leaf xs, he =>
    have h0 : x₀.mem a = 1 := he.2.1
    have htot := hI.total
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, toList_leaf] at htot
    have hfr := hI.frame
    have he' : Encodes L x.mem a (.leaf xs) :=
      he.congr fun b hb => (hfr b (.inl (by omega))).symm
    obtain ⟨y, hy, hout, hw, hcf, hregs⟩ : ∃ y, ExecWithin w dispatch x y
        (7 * xs.length + 12) ∧ y.regs rOut = O + done.length + xs.length ∧
        (∀ q (hq : q < xs.length), y.mem (O + done.length + q) = xs[q]) ∧
        (∀ b, b < O + done.length ∨ O + done.length + xs.length ≤ b → y.mem b = x.mem b) ∧
        ∀ i, i ≠ rTmp → i ≠ rLen → i ≠ rSrc → i ≠ rIdx → i ≠ rVal → i ≠ rOut →
          i ≠ rCopyOne → i ≠ rTag → y.regs i = x.regs i := by
      wram_exec [dispatch, hcur, hI.one, m0, h0]
      obtain ⟨y, hy, hout, hw, hcf, hregs⟩ := copyLeaf_spec (p := O + done.length)
        (x := x.set rTag 1) (hfit.of_le (by omega)) (by omega) (hfit.of_le (by omega)) he'
        (by wram_simp [hcur]) (by wram_simp [hI.out]) (by wram_simp [hI.one])
      exact WP.of_execWithin hy ⟨by omega, hout, hw, hcf, fun i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
        rw [hregs i h₁ h₂ h₃ h₄ h₅ h₆ h₇]; simp [Data.set_regs, Function.update_of_ne h₈]⟩
    have rr : ∀ i, i ≠ rTmp → i ≠ rLen → i ≠ rSrc → i ≠ rIdx → i ≠ rVal → i ≠ rOut →
        i ≠ rCopyOne → i ≠ rTag → y.regs i = x.regs i := hregs
    refine ⟨y, st, done ++ xs, hy.mono (by simp; omega),
      by rw [rr rTop (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), htop], ?_, ?_, ?_, by simp⟩
    · have hdep : st.length ≤ H := by have := hI.depth st.length (by simp); omega
      refine ⟨?_, ?_, ?_, ?_, by rw [hout]; simp; omega,
        fun p hp => hI.enc p (List.mem_append_left _ hp), ?_, ?_, ?_, ?_, by simp; omega⟩
      · rw [rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)]; exact hI.one
      · rw [rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)]; exact hI.width
      · rw [rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)]; exact hI.zero
      · rw [rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)]; exact hI.stack
      · intro j hj
        rw [hcf _ (.inl (by omega)), hI.slots j (by simp; omega), List.getElem_append_left hj]
      · intro q hq
        by_cases hq' : q < done.length
        · rw [hcf _ (.inl (by omega)), hI.written q hq', List.getElem_append_left hq']
        · have := hw (q - done.length) (by simp at hq; omega)
          rw [show O + done.length + (q - done.length) = O + q by omega] at this
          rw [this, List.getElem_append_right (by omega)]
      · intro j hj
        have := hI.depth j (by simp; omega)
        rwa [List.getElem_append_left hj] at this
      · intro b hb
        rw [hcf b (by omega)]
        exact hfr b hb
    · simp [pendingRecords, records]
    · simp [pending]
  | .empty, he =>
    have h0 : x₀.mem a = 0 := he.2.1
    refine ⟨(x.set rTag 0).set rTmp 0, st, done, ?_, by wram_simp [htop], ?_,
      by simp [pendingRecords, records], by simp [pending], le_rfl⟩
    · wram_exec [dispatch, hcur, hI.one, m0, h0]
    · have hI' : Inv L S O H n x₀ ((x.set rTag 0).set rTmp 0) (st ++ [(a, .empty)]) done :=
        hI.congr rfl fun i _ _ _ h₁ h₂ => by
          simp [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
      exact ⟨hI'.one, hI'.width, hI'.zero, hI'.stack, hI'.out,
        fun p hp => hI.enc p (List.mem_append_left _ hp),
        fun j hj => by rw [hI'.slots j (by simp; omega), List.getElem_append_left hj],
        hI'.written, fun j hj => by
          have := hI.depth j (by simp; omega)
          rwa [List.getElem_append_left hj] at this,
        hI'.frame, by have := hI.total; simp at this ⊢; omega⟩

private theorem toListStep_spec {w L S O H n a : ℕ} {t : Rope ℕ} {x₀ x : Data 15}
    {st : List (ℕ × Rope ℕ)} {done : List ℕ} (hLS : L ≤ S) (hSO : S + H + 1 ≤ O)
    (hfit : Fits w (O + n)) (hI : Inv L S O H n x₀ x (st ++ [(a, t)]) done)
    (htop : x.regs rTop = st.length + 1) :
    ∃ y st' done', ExecWithin w toListStep x y (19 + 7 * (done'.length - done.length)) ∧
      y.regs rTop = st'.length ∧ Inv L S O H n x₀ y st' done' ∧
      pendingRecords st' + 1 = pendingRecords (st ++ [(a, t)]) ∧
      done' ++ pending st' = done ++ pending (st ++ [(a, t)]) ∧ done.length ≤ done'.length := by
  have hdep := hI.depth st.length (by simp)
  obtain ⟨y₀, hpop, htop₀, hmem₀, hcur₀, hr₀⟩ := pop_spec (w := w) (S := S) (n := st.length)
    hI.stack htop hI.width hI.one (hfit.of_le (by omega))
  have hslot : x.mem (S + st.length) = a := by rw [hI.slots st.length (by simp)]; simp
  obtain ⟨y, st', done', hy, rest⟩ := dispatch_spec hLS hSO hfit
    (hI.congr hmem₀ fun i h₁ h₂ h₃ _ _ => hr₀ i h₁ h₂ h₃) htop₀ (hcur₀.trans hslot)
  exact ⟨y, st', done', (hpop.seq hy).mono (by omega), rest⟩

private theorem toListLoop_spec {w L S O H n : ℕ} {x₀ : Data 15} (hLS : L ≤ S)
    (hSO : S + H + 1 ≤ O) (hfit : Fits w (O + n)) (st : List (ℕ × Rope ℕ)) (done : List ℕ)
    (x : Data 15) (hI : Inv L S O H n x₀ x st done) (htop : x.regs rTop = st.length) :
    ∃ y, ExecWithin w toListLoop x y (21 * pendingRecords st + 7 * (n - done.length) + 2) ∧
      Inv L S O H n x₀ y [] (done ++ pending st) := by
  induction h : pendingRecords st using Nat.strong_induction_on generalizing st done x with
  | _ R ih =>
    obtain rfl | ⟨init, ⟨a, t⟩, rfl⟩ := st.eq_nil_or_concat'
    · refine ⟨x, (ExecWithin.loop_exit ?_).mono (by omega), by simpa [pending] using hI⟩
      simp [Cond.holds_lt, hI.zero, htop]
    · obtain ⟨y, st', done', hy, htop', hI', hrec, hpend, hle⟩ :=
        toListStep_spec hLS hSO hfit hI (by simp at htop; omega)
      obtain ⟨z, hz, hIz⟩ := ih _ (by omega) st' done' y hI' htop' rfl
      have htot := hI'.total
      have hcond : (Cond.lt rZero rTop).Holds x := by
        simp [Cond.holds_lt, hI.zero, htop]
      refine ⟨z, (hy.loop_iter hcond hz).mono (by omega), ?_⟩
      rwa [hpend] at hIz

/-- On any encoded rope, `toListCode` writes `t.toList` to the output block within
`21 * records t + 7 * t.toList.length + 11` instructions. It changes memory only in the output
block and in a stack of `structuralHeight + 1` words. -/
theorem toListCode_spec {w L S O a : ℕ} {t : Rope ℕ} {x : Data 15} (hLS : L ≤ S)
    (hSO : S + t.structuralHeight + 1 ≤ O) (hfit : Fits w (O + t.toList.length))
    (he : Encodes L x.mem a t) (hcur : x.regs rCur = a) (hstack : x.regs rStack = S)
    (hout : x.regs rOut = O) :
    ∃ y, ExecWithin w toListCode x y (21 * records t + 7 * t.toList.length + 11) ∧
      y.regs rOut = O + t.toList.length ∧
      (∀ q (hq : q < t.toList.length), y.mem (O + q) = t.toList[q]) ∧
      ∀ b, b < S ∨ S + t.structuralHeight + 1 ≤ b ∧ b < O ∨ O + t.toList.length ≤ b →
        y.mem b = x.mem b := by
  have f0 : Fits w 0 := hfit.of_le (by omega)
  have f1 : Fits w 1 := hfit.of_le (by omega)
  unfold toListCode
  wram_exec [hcur, f0, f1]
  wram_call (push_spec (w := w) (S := S) (n := 0) (x := _) (by wram_simp [hstack])
    (by wram_simp) (by wram_simp) (by wram_simp) (hfit.of_le (by omega)))
    with y₁ ⟨htop₁, hmem₁, hr₁⟩
  have reg : ∀ i, i ≠ rTop → i ≠ rCursor → i ≠ rZero → i ≠ rOne → i ≠ rWidth → i ≠ rVal →
      y₁.regs i = x.regs i := fun i h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [hr₁ i h₁ h₂]
    simp [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₃,
      Function.update_of_ne h₄, Function.update_of_ne h₅, Function.update_of_ne h₆]
  have hI : Inv L S O t.structuralHeight t.toList.length x y₁ [(a, t)] [] := by
    refine ⟨by rw [hr₁ _ (by decide) (by decide)]; wram_simp,
      by rw [hr₁ _ (by decide) (by decide)]; wram_simp,
      by rw [hr₁ _ (by decide) (by decide)]; wram_simp,
      by rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
         exact hstack,
      by rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
         simpa using hout,
      by simpa using he, ?_, by simp, by simp, ?_, by simp⟩
    · intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      obtain rfl : j = 0 := by omega
      rw [hmem₁]; wram_simp [hcur]; simp
    · intro b hb
      rw [hmem₁, Data.set_mem, Function.update_of_ne (by omega)]; rfl
  wram_call (toListLoop_spec hLS hSO hfit [(a, t)] [] y₁ hI (by simpa using htop₁))
    with y hIy
  have hp : pending [(a, t)] = t.toList := by simp [pending]
  simp only [List.nil_append, hp] at hIy
  refine ⟨by simp [pendingRecords], hIy.out, hIy.written, hIy.frame⟩

private theorem records_add_one_le {B : ℕ} :
    ∀ {t : Rope ℕ}, Chunked B t → t.isEmpty = false → records t + 1 ≤ 2 * t.leaves ∧ 1 ≤ t.leaves
  | .empty, _, h => by simp [isEmpty] at h
  | .leaf _, _, _ => by simp [records, leaves]
  | .node _ _ l r, ⟨hl, hr, hl0, hr0⟩, _ => by
    have := records_add_one_le hl hl0
    have := records_add_one_le hr hr0
    simp only [records, leaves]
    omega

/-- On a well-formed rope, `toListCode` takes at most `49 * length + 32` instructions. -/
theorem toListCode_linear_spec {w L S O a B : ℕ} {t : Rope ℕ} {x : Data 15} (hLS : L ≤ S)
    (hSO : S + t.height + 1 ≤ O) (hfit : Fits w (O + t.length)) (hw : IsWF B t)
    (he : Encodes L x.mem a t) (hcur : x.regs rCur = a) (hstack : x.regs rStack = S)
    (hout : x.regs rOut = O) :
    ∃ y, ExecWithin w toListCode x y (49 * t.length + 32) ∧
      y.regs rOut = O + t.length ∧
      (∀ q (hq : q < t.toList.length), y.mem (O + q) = t.toList[q]) ∧
      ∀ b, b < S ∨ S + t.height + 1 ≤ b ∧ b < O ∨ O + t.length ≤ b → y.mem b = x.mem b := by
  rw [height_eq_structuralHeight hw.cacheCorrect] at hSO ⊢
  rw [length_eq_length_toList hw.cacheCorrect] at hfit ⊢
  obtain ⟨y, hy, hout', hw', hfr⟩ := toListCode_spec hLS hSO hfit he hcur hstack hout
  have hrec : records t ≤ 2 * t.toList.length + 1 := by
    cases h : t.isEmpty
    · have := records_add_one_le hw.chunked h
      have := leaves_le_length hw.cacheCorrect hw.chunked
      rw [length_eq_length_toList hw.cacheCorrect] at this
      omega
    · simp [isEmpty_iff.1 h, records]
  exact ⟨y, hy.mono (by omega), hout', hw', hfr⟩

end Cslib.DataStructure.Rope.WordRAM
