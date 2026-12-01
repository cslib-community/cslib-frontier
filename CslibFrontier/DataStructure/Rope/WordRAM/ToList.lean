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
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Rope traversal on the word RAM

`toListCode` writes `Rope.toList` of a rope stored in memory, as described in
`Rope.WordRAM.Encoding`, to an output block. It keeps the pending subtrees on an explicit stack.
A node pushes its right child and then its left child. A leaf copies its elements to the output in
one pass, so every element is copied once, not once per level.

Each node costs `15` instructions, each leaf at most `15` plus `6` per element, and the setup and
exit `6`. On any encoded rope the bound is `15 * records + 6 * length + 6`, where `records` counts
the constructors. A subtree at stack position `j` has structural height at most `H - j`, for `H`
the structural height of the root, so the stack never holds more than `H + 1` addresses. On a
well-formed rope there are fewer internal nodes than leaves and at most `length` leaves, which
gives `36 * length + 21`. Writing the rope into memory and loading the three address registers
are not charged.

The records lie below `L`, the stack occupies `[S, S + H + 1)` and the output `[O, O + length)`,
with `L ≤ S` and `S + H + 1 ≤ O`. Only the stack and the output are written.

## Main definitions

* `Rope.WordRAM.records`: the number of records of a rope, one per constructor.
* `Rope.WordRAM.toListCode`: traversal over `Basis.standard` with twelve registers. The root
  address is in `rCur`, the stack base in `rStack` and the output address in `rOut`.

## Main results

* `Rope.WordRAM.toListCode_spec`: on any encoded rope, the output block holds `t.toList` after at
  most `15 * records t + 6 * length + 6` instructions, and memory outside the stack and the output
  is unchanged.
* `Rope.WordRAM.toListCode_linear_spec`: on a well-formed rope, at most `36 * length + 21`
  instructions.
-/

public section

namespace Cslib.DataStructure.Rope.WordRAM

open Cslib.WordRAM

namespace ToListReg
/-- The record being processed; the root on entry. -/
@[expose] def rCur : Fin 12 := 0
/-- The next output address; the start of the output block on entry. -/
@[expose] def rOut : Fin 12 := 1
/-- The base of the scratch stack. -/
@[expose] def rStack : Fin 12 := 2
/-- The next free stack slot. -/
@[expose] def rSp : Fin 12 := 3
/-- Scratch: a tag. -/
@[expose] def rTag : Fin 12 := 4
/-- Scratch: an address. -/
@[expose] def rTmp : Fin 12 := 5
/-- Scratch: a length. -/
@[expose] def rLen : Fin 12 := 6
/-- The constant `1`. -/
@[expose] def rOne : Fin 12 := 7
/-- Scratch: the next element to copy. -/
@[expose] def rSrc : Fin 12 := 8
/-- Scratch: the end of the leaf being copied. -/
@[expose] def rEnd : Fin 12 := 9
/-- Scratch: a word in transit. -/
@[expose] def rVal : Fin 12 := 10
end ToListReg

open ToListReg

private def copyLoop : Code .standard 12 := ram[
  while rSrc < rEnd do [
    rVal ← *rSrc;
    *rOut ← rVal;
    rSrc ← rSrc + rOne;
    rOut ← rOut + rOne ] ]

private def copyLeaf : Code .standard 12 := ram[
  rTmp ← rCur + rOne;
  rLen ← *rTmp;
  rSrc ← rTmp + rOne;
  rEnd ← rSrc + rLen;
  ⟪copyLoop⟫ ]

private def pushChildren : Code .standard 12 := ram[
  rTmp ← #4;
  rTmp ← rCur + rTmp;
  rVal ← *rTmp;
  *rSp ← rVal;
  rSp ← rSp + rOne;
  rTmp ← rTmp - rOne;
  rVal ← *rTmp;
  *rSp ← rVal;
  rSp ← rSp + rOne ]

private def toListStep : Code .standard 12 := ram[
  rSp ← rSp - rOne;
  rCur ← *rSp;
  rTag ← *rCur;
  if rOne < rTag then [ ⟪pushChildren⟫ ] else [
    if rTag = rOne then [ ⟪copyLeaf⟫ ] else [ rTmp ← #0 ] ] ]

private def toListLoop : Code .standard 12 := ram[ while rStack < rSp do [ ⟪toListStep⟫ ] ]

/-- Write `Rope.toList` of the rope at `rCur` to the block at `rOut`, using a stack at `rStack`. -/
def toListCode : Code .standard 12 := ram[
  rOne ← #1;
  rSp ← rStack;
  *rSp ← rCur;
  rSp ← rSp + rOne;
  ⟪toListLoop⟫ ]

private theorem copyLoop_spec {w L a p : ℕ} {xs : List ℕ} {x : Data 12} (hL : Fits w L)
    (hp : L ≤ p) (hfit : Fits w (p + xs.length)) (he : Encodes L x.mem a (.leaf xs))
    (hsrc : x.regs rSrc = a + 2) (hend : x.regs rEnd = a + 2 + xs.length)
    (hout : x.regs rOut = p) (hone : x.regs rOne = 1) :
    ∃ y, ExecWithin w copyLoop x y (6 * xs.length + 2) ∧ y.regs rOut = p + xs.length ∧
      (∀ q (hq : q < xs.length), y.mem (p + q) = xs[q]) ∧
      (∀ b, b < p ∨ p + xs.length ≤ b → y.mem b = x.mem b) ∧
      ∀ i, i ≠ rSrc → i ≠ rOut → i ≠ rVal → y.regs i = x.regs i := by
  obtain ⟨hle, -, -, hxs⟩ := he
  let P : ℕ → Data 12 → Prop := fun j y =>
    a + 2 ≤ j ∧ y.regs rEnd = a + 2 + xs.length ∧ y.regs rOut = p + (j - (a + 2)) ∧
      (∀ q (hq : q < xs.length), q < j - (a + 2) → y.mem (p + q) = xs[q]) ∧
      (∀ b, b < p ∨ p + (j - (a + 2)) ≤ b → y.mem b = x.mem b) ∧
      ∀ i, i ≠ rSrc → i ≠ rOut → i ≠ rVal → y.regs i = x.regs i
  obtain ⟨y, hy, ⟨-, -, hout', hw, hfr, hregs⟩, -⟩ :=
    ExecWithin.loop_count (index := rSrc) (limit := rEnd) (T := 4) (body := ram[
      rVal ← *rSrc; *rOut ← rVal; rSrc ← rSrc + rOne; rOut ← rOut + rOne ]) P
      (N := a + 2 + xs.length) (fun _ h => h.2.1) (by
        intro y ⟨h2, hE, hO, hw, hfr, hregs⟩ hlt
        have hone' : y.regs rOne = 1 := (hregs rOne (by decide) (by decide) (by decide)).trans hone
        set j := y.regs rSrc with hj
        have hsrcL : j < L := by omega
        have hread : y.mem j = xs[j - (a + 2)]'(by omega) := by
          have := hxs (j - (a + 2)) (by omega)
          rw [show a + 2 + (j - (a + 2)) = j by omega] at this
          rw [hfr j (.inl (by omega)), this]
        have f1 : Fits w (j + 1) := hL.of_le (by omega)
        have f2 : Fits w (p + (j - (a + 2)) + 1) := hfit.of_le (by omega)
        wram_exec [← hj, hO, hone', hread]
        refine ⟨⟨by omega, by wram_simp [hE], by wram_simp; omega, ?_, ?_, ?_⟩, by wram_simp⟩
        · intro q hq hq'
          simp only [Data.set_mem, Data.write_mem, Function.update_apply]
          split_ifs with h
          · congr 1; omega
          · exact hw q hq (by omega)
        · intro b hb
          simp only [Data.set_mem, Data.write_mem, Function.update_apply]
          rw [ite_eq_right (by omega)]
          exact hfr b (by omega)
        · intro i h₁ h₂ h₃
          simp only [Data.set_regs, Data.write_regs, Function.update_apply, h₁, h₂, h₃,
            ite_false]
          exact hregs i h₁ h₂ h₃)
      (by omega) ⟨by omega, hend, by simp [hout, hsrc], fun q _ h => by rw [hsrc] at h; omega,
        fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  refine ⟨y, ?_, ?_, ?_, ?_, hregs⟩
  · simpa [copyLoop, hsrc, Nat.mul_comm] using hy
  · simpa using hout'
  · intro q hq; exact hw q hq (by omega)
  · intro b hb; exact hfr b (by omega)

private theorem copyLeaf_spec {w L a p : ℕ} {xs : List ℕ} {x : Data 12} (hL : Fits w L)
    (hp : L ≤ p) (hfit : Fits w (p + xs.length)) (he : Encodes L x.mem a (.leaf xs))
    (hcur : x.regs rCur = a) (hout : x.regs rOut = p) (hone : x.regs rOne = 1) :
    ∃ y, ExecWithin w copyLeaf x y (6 * xs.length + 6) ∧ y.regs rOut = p + xs.length ∧
      (∀ q (hq : q < xs.length), y.mem (p + q) = xs[q]) ∧
      (∀ b, b < p ∨ p + xs.length ≤ b → y.mem b = x.mem b) ∧
      y.regs rOne = 1 ∧ y.regs rStack = x.regs rStack ∧ y.regs rSp = x.regs rSp := by
  have he' := he
  obtain ⟨hle, -, h1, -⟩ := he'
  have fa1 : Fits w (a + 1) := hL.of_le (by omega)
  have fa2 : Fits w (a + 1 + 1) := hL.of_le (by omega)
  have fa3 : Fits w (a + 1 + 1 + xs.length) := hL.of_le (by omega)
  wram_exec [copyLeaf, hcur, hone, h1]
  wram_call (copyLoop_spec hL hp hfit (x := _) (by wram_simp; exact he)
    (by wram_simp) (by wram_simp) (by wram_simp [hout]) (by wram_simp [hone]))
    with y ⟨hout', hw, hfr, hregs⟩
  refine ⟨by omega, hout', hw, fun b hb => by rw [hfr b hb]; rfl, ?_, ?_, ?_⟩ <;>
    rw [hregs _ (by decide) (by decide) (by decide)] <;> wram_simp [hone]

/-- The number of records of a rope, one per constructor. -/
@[expose] def records : Rope ℕ → ℕ
  | .empty | .leaf _ => 1
  | .node _ _ l r => records l + records r + 1

/-- The state of the traversal: the stack holds the pending subtrees `st`, bottom first, and
`done` has been written to the output. The stack pointer is tracked separately. -/
private structure Inv (L S O H n : ℕ) (x₀ x : Data 12) (st : List (ℕ × Rope ℕ))
    (done : List ℕ) : Prop where
  one : x.regs rOne = 1
  stack : x.regs rStack = S
  out : x.regs rOut = O + done.length
  enc : ∀ p ∈ st, Encodes L x₀.mem p.1 p.2
  slots : ∀ j (h : j < st.length), x.mem (S + j) = st[j].1
  written : ∀ q (h : q < done.length), x.mem (O + q) = done[q]
  depth : ∀ j (h : j < st.length), st[j].2.structuralHeight + j + 1 ≤ H + 1
  frame : ∀ b, b < S ∨ S + H + 1 ≤ b ∧ b < O ∨ O + n ≤ b → x.mem b = x₀.mem b
  total : done.length + (st.map fun p => p.2.toList.length).sum = n

private theorem pushChildren_spec {w L S O H n a m h₀ : ℕ} {l r : Rope ℕ} {x₀ x : Data 12}
    {st : List (ℕ × Rope ℕ)} {done : List ℕ} (hLS : L ≤ S) (hSO : S + H + 1 ≤ O)
    (hfit : Fits w (O + n)) (hI : Inv L S O H n x₀ x (st ++ [(a, .node m h₀ l r)]) done)
    (hsp : x.regs rSp = S + st.length) (hcur : x.regs rCur = a) :
    ∃ y, ExecWithin w pushChildren x y 9 ∧ y.regs rSp = S + st.length + 2 ∧
      Inv L S O H n x₀ y (st ++ [(x₀.mem (a + 4), r), (x₀.mem (a + 3), l)]) done := by
  have he : Encodes L x₀.mem a (.node m h₀ l r) := hI.enc (a, .node m h₀ l r) (by simp)
  obtain ⟨hle, -, -, -, hl, hr⟩ := he
  have hdep := hI.depth st.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
    structuralHeight] at hdep
  have hfr := hI.frame
  have f4 : Fits w 4 := hfit.of_le (by omega)
  have fa4 : Fits w (a + 4) := hfit.of_le (by omega)
  have fs1 : Fits w (S + st.length + 1) := hfit.of_le (by omega)
  have fs2 : Fits w (S + st.length + 1 + 1) := hfit.of_le (by omega)
  have m3 : x.mem (a + 3) = x₀.mem (a + 3) := hfr _ (.inl (by omega))
  have m4 : x.mem (a + 4) = x₀.mem (a + 4) := hfr _ (.inl (by omega))
  wram_exec [pushChildren, hcur, hsp, hI.one, m4, show a + 4 - 1 = a + 3 by omega, m3]
  have hlen := hI.slots
  refine ⟨by wram_simp, by wram_simp [hI.one], by wram_simp [hI.stack],
    by wram_simp [hI.out], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl
    · exact hI.enc p (List.mem_append_left _ hp)
    · exact hr
    · exact hl
  · intro j hj
    simp only [Data.set_mem, Data.write_mem, Function.update_apply]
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
    simp only [Data.set_mem, Data.write_mem, Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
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
    simp only [Data.set_mem, Data.write_mem, Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hI.frame b hb
  · have := hI.total
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, toList_node, List.length_append] at this ⊢
    omega

private theorem Inv.set {L S O H n : ℕ} {x₀ x : Data 12} {st : List (ℕ × Rope ℕ)}
    {done : List ℕ} (hI : Inv L S O H n x₀ x st done) (r : Fin 12) (v : ℕ)
    (h₁ : r ≠ rOne := by decide) (h₂ : r ≠ rStack := by decide) (h₃ : r ≠ rOut := by decide) :
    Inv L S O H n x₀ (x.set r v) st done :=
  ⟨by simp [Data.set_regs, Function.update_of_ne h₁.symm, hI.one],
    by simp [Data.set_regs, Function.update_of_ne h₂.symm, hI.stack],
    by simp [Data.set_regs, Function.update_of_ne h₃.symm, hI.out],
    hI.enc, hI.slots, hI.written, hI.depth, hI.frame, hI.total⟩

/-- The elements still to be written for the pending subtrees `st`, top first. -/
private def pending (st : List (ℕ × Rope ℕ)) : List ℕ :=
  (st.reverse.map fun p => p.2.toList).flatten

/-- The number of records of the pending subtrees. -/
private def pendingRecords (st : List (ℕ × Rope ℕ)) : ℕ := (st.map fun p => records p.2).sum

private theorem toListStep_spec {w L S O H n a : ℕ} {t : Rope ℕ} {x₀ x : Data 12}
    {st : List (ℕ × Rope ℕ)} {done : List ℕ} (hLS : L ≤ S) (hSO : S + H + 1 ≤ O)
    (hfit : Fits w (O + n)) (hI : Inv L S O H n x₀ x (st ++ [(a, t)]) done)
    (hsp : x.regs rSp = S + st.length + 1) :
    ∃ y st' done', ExecWithin w toListStep x y (13 + 6 * (done'.length - done.length)) ∧
      y.regs rSp = S + st'.length ∧ Inv L S O H n x₀ y st' done' ∧
      pendingRecords st' + 1 = pendingRecords (st ++ [(a, t)]) ∧
      done' ++ pending st' = done ++ pending (st ++ [(a, t)]) ∧ done.length ≤ done'.length := by
  have he : Encodes L x₀.mem a t := hI.enc (a, t) (by simp)
  have hslot : x.mem (S + st.length) = a := by
    rw [hI.slots st.length (by simp)]; simp
  have m0 : x.mem a = x₀.mem a := hI.frame _ (.inl (by have := he.le; omega))
  have f1 : Fits w (S + st.length) := hfit.of_le (by
    have := hI.depth st.length (by simp); omega)
  have hpop : S + st.length + 1 - 1 = S + st.length := by omega
  match t, he with
  | .node m h₀ l r, he =>
    have h0 : x₀.mem a = 2 := he.2.1
    obtain ⟨y, hy, hsp', hI'⟩ : ∃ y, ExecWithin w toListStep x y 13 ∧
        y.regs rSp = S + st.length + 2 ∧
        Inv L S O H n x₀ y (st ++ [(x₀.mem (a + 4), r), (x₀.mem (a + 3), l)]) done := by
      wram_exec [toListStep, hsp, hI.one, hpop, hslot, m0, h0]
      obtain ⟨y, hy, hsp', hI'⟩ := pushChildren_spec hLS hSO hfit
        (((hI.set rSp (S + st.length)).set rCur a).set rTag 2) (by wram_simp) (by wram_simp)
      exact WP.of_execWithin hy ⟨by omega, hsp', hI'⟩
    refine ⟨y, _, done, by simpa using hy, by simp [hsp']; omega, hI', ?_, ?_, le_rfl⟩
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
    obtain ⟨y, hy, hout, hw, hcf, hone, hst, hsp'⟩ : ∃ y, ExecWithin w toListStep x y
        (6 * xs.length + 12) ∧ y.regs rOut = O + done.length + xs.length ∧
        (∀ q (hq : q < xs.length), y.mem (O + done.length + q) = xs[q]) ∧
        (∀ b, b < O + done.length ∨ O + done.length + xs.length ≤ b → y.mem b = x.mem b) ∧
        y.regs rOne = 1 ∧ y.regs rStack = S ∧ y.regs rSp = S + st.length := by
      wram_exec [toListStep, hsp, hI.one, hpop, hslot, m0, h0]
      obtain ⟨y, hy, hout, hw, hcf, hone, hst, hsp'⟩ := copyLeaf_spec (p := O + done.length)
        (x := ((x.set rSp (S + st.length)).set rCur a).set rTag 1)
        (hfit.of_le (by omega)) (by omega) (hfit.of_le (by omega)) he' (by wram_simp)
        (by wram_simp [hI.out]) (by wram_simp [hI.one])
      exact WP.of_execWithin hy ⟨by omega, hout, hw, hcf, hone,
        by rw [hst]; wram_simp [hI.stack], by rw [hsp']; wram_simp⟩
    refine ⟨y, st, done ++ xs, hy.mono (by simp; omega), hsp', ?_, ?_, ?_, by simp⟩
    · have hdep : st.length ≤ H := by have := hI.depth st.length (by simp); omega
      refine ⟨hone, hst, by rw [hout]; simp; omega,
        fun p hp => hI.enc p (List.mem_append_left _ hp), ?_, ?_, ?_, ?_, by simp; omega⟩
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
    refine ⟨((((x.set rSp (S + st.length)).set rCur a).set rTag 0).set rTmp 0), st, done, ?_,
      by wram_simp, ?_, by simp [pendingRecords, records], by simp [pending], le_rfl⟩
    · wram_exec [toListStep, hsp, hI.one, hpop, hslot, m0, h0]
    · have hI' := (((hI.set rSp (S + st.length)).set rCur a).set rTag 0).set rTmp 0
      exact ⟨hI'.one, hI'.stack, hI'.out, fun p hp => hI.enc p (List.mem_append_left _ hp),
        fun j hj => by rw [hI'.slots j (by simp; omega), List.getElem_append_left hj],
        hI'.written, fun j hj => by
          have := hI.depth j (by simp; omega)
          rwa [List.getElem_append_left hj] at this,
        hI'.frame, by have := hI.total; simp at this ⊢; omega⟩

private theorem toListLoop_spec {w L S O H n : ℕ} {x₀ : Data 12} (hLS : L ≤ S)
    (hSO : S + H + 1 ≤ O) (hfit : Fits w (O + n)) (st : List (ℕ × Rope ℕ)) (done : List ℕ)
    (x : Data 12) (hI : Inv L S O H n x₀ x st done) (hsp : x.regs rSp = S + st.length) :
    ∃ y, ExecWithin w toListLoop x y (15 * pendingRecords st + 6 * (n - done.length) + 2) ∧
      Inv L S O H n x₀ y [] (done ++ pending st) := by
  induction h : pendingRecords st using Nat.strong_induction_on generalizing st done x with
  | _ R ih =>
    obtain rfl | ⟨init, ⟨a, t⟩, rfl⟩ := st.eq_nil_or_concat'
    · refine ⟨x, (ExecWithin.loop_exit ?_).mono (by omega), by simpa [pending] using hI⟩
      simp [Cond.holds_lt, hI.stack, hsp]
    · obtain ⟨y, st', done', hy, hsp', hI', hrec, hpend, hle⟩ :=
        toListStep_spec hLS hSO hfit hI (by simp at hsp; omega)
      obtain ⟨z, hz, hIz⟩ := ih _ (by omega) st' done' y hI' hsp' rfl
      have htot := hI'.total
      have hcond : (Cond.lt rStack rSp).Holds x := by
        simp [Cond.holds_lt, hI.stack, hsp]
      refine ⟨z, (hy.loop_iter hcond hz).mono (by omega), ?_⟩
      rwa [hpend] at hIz

/-- On any encoded rope, `toListCode` writes `t.toList` to the output block within
`15 * records t + 6 * length + 6` instructions. It changes memory only in the output block and in
a stack of `structuralHeight + 1` words. -/
theorem toListCode_spec {w L S O a : ℕ} {t : Rope ℕ} {x : Data 12} (hLS : L ≤ S)
    (hSO : S + t.structuralHeight + 1 ≤ O) (hfit : Fits w (O + t.toList.length))
    (he : Encodes L x.mem a t) (hcur : x.regs rCur = a) (hstack : x.regs rStack = S)
    (hout : x.regs rOut = O) :
    ∃ y, ExecWithin w toListCode x y (15 * records t + 6 * t.toList.length + 6) ∧
      y.regs rOut = O + t.toList.length ∧
      (∀ q (hq : q < t.toList.length), y.mem (O + q) = t.toList[q]) ∧
      ∀ b, b < S ∨ S + t.structuralHeight + 1 ≤ b ∧ b < O ∨ O + t.toList.length ≤ b →
        y.mem b = x.mem b := by
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fS : Fits w (S + 1) := hfit.of_le (by omega)
  have hI : Inv L S O t.structuralHeight t.toList.length x
      ((((x.set rOne 1).set rSp S).write S a).set rSp (S + 1)) [(a, t)] [] := by
    refine ⟨by wram_simp, by wram_simp [hstack], by wram_simp [hout]; simp, by simpa using he, ?_,
      by simp, by simp, ?_, by simp⟩
    · intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      obtain rfl : j = 0 := by omega
      simp [Data.set_mem, Data.write_mem]
    · intro b hb
      simp only [Data.set_mem, Data.write_mem, Function.update_apply]
      rw [ite_eq_right (by omega)]
  obtain ⟨y, hy, hIy⟩ := toListLoop_spec hLS hSO hfit [(a, t)] [] _ hI (by wram_simp; simp)
  have hp : pending [(a, t)] = t.toList := by simp [pending]
  simp only [List.nil_append, hp] at hIy
  refine ⟨y, ?_, hIy.out, hIy.written, hIy.frame⟩
  have hexec : ExecWithin w toListCode x y
      (4 + (15 * pendingRecords [(a, t)] + 6 * (t.toList.length - 0) + 2)) := by
    unfold toListCode
    apply WP.execWithin
    wram_exec [hstack, hcur, f1, fS]
    exact WP.of_execWithin hy ⟨by omega, rfl⟩
  exact hexec.mono (by simp [pendingRecords]; omega)

private theorem records_add_one_le {B : ℕ} :
    ∀ {t : Rope ℕ}, Chunked B t → t.isEmpty = false → records t + 1 ≤ 2 * t.leaves ∧ 1 ≤ t.leaves
  | .empty, _, h => by simp [isEmpty] at h
  | .leaf _, _, _ => by simp [records, leaves]
  | .node _ _ l r, ⟨hl, hr, hl0, hr0⟩, _ => by
    have := records_add_one_le hl hl0
    have := records_add_one_le hr hr0
    simp only [records, leaves]
    omega

/-- On a well-formed rope, `toListCode` takes at most `36 * length + 21` instructions. -/
theorem toListCode_linear_spec {w L S O a B : ℕ} {t : Rope ℕ} {x : Data 12} (hLS : L ≤ S)
    (hSO : S + t.height + 1 ≤ O) (hfit : Fits w (O + t.length)) (hw : IsWF B t)
    (he : Encodes L x.mem a t) (hcur : x.regs rCur = a) (hstack : x.regs rStack = S)
    (hout : x.regs rOut = O) :
    ∃ y, ExecWithin w toListCode x y (36 * t.length + 21) ∧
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
