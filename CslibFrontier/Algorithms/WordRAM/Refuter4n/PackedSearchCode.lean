/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedScanCode
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# Word-RAM code for the searches of the packed step of the `4n - 9d` refuter

Standard-basis Word-RAM routines for the literal of a gate row and the pair search of the packed
step `pApplyStep` on the memory image `Stored` of a packed state, each with an execution theorem
in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every instruction is charged).
This file continues `PackedScanCode` (issue `#4322`, Milestone 4); it claims no running time for
a step or for the refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.rowLitCode`: the literal codes `rowLit` of a gate row of
  the image, a fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.pairCand`: candidate `q` of the pair search, a pair of the
  searched name and the parameter `q / 8`.
* `Cslib.Algorithms.WordRAM.Refuter4n.pairSearchCode`: the pair search `pFindPair` on the image, a
  fixed `Code .standard 32`.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_rowLitCode_row`, `exec_rowLitCode`: `rowLitCode`
  leaves the two codes of `rowLit` of the gate row `J` (given by its three words, or by the image)
  in `Reg.argB` and `Reg.argC` within `25` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.pFindPair_eq_getD`: `pFindPair` from the first candidate
  `q < 8 N` on a parameter with a set parameter bit whose record is present.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_pairSearchCode`: `pairSearchCode` leaves that first
  candidate (or `8 N`) and, when there is one, its record within `8 N (12 k + 32) + 39`
  instructions, `k` the number of pair records.

## Supporting lemmas

* `Cslib.Algorithms.WordRAM.Refuter4n.fits_gateRowLoad`: the word bounds of a load of the three
  words of a gate row, shared by `exec_rowLitCode_row` and the gate-row load of the pair steps.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Algorithms.WordRAM.XORSATDense

/-! ### The literal of a gate row -/

/-- Truth table of the row. -/
private abbrev lT : Fin 32 := 1
/-- Left argument code of the row. -/
private abbrev lL : Fin 32 := 2
/-- Right argument code of the row. -/
private abbrev lR : Fin 32 := 3
/-- Address, then bit index. -/
private abbrev lS : Fin 32 := 4
/-- First truth-table bit. -/
private abbrev l0 : Fin 32 := 5
/-- Second truth-table bit. -/
private abbrev l1 : Fin 32 := 6
/-- Constant one. -/
private abbrev lOne : Fin 32 := 7
/-- Constant two. -/
private abbrev lTwo : Fin 32 := 8

open Reg in
/-- Load the gate row `Reg.passVar` of the table at `Reg.base + 5`. -/
private def rlLoad : Code .standard 32 := ram[
  lS ← #5; lS ← base + lS; lT ← passVar + passVar; lT ← lT + passVar; lS ← lS + lT;
  lOne ← #1; lT ← *lS; lS ← lS + lOne; lL ← *lS; lS ← lS + lOne; lR ← *lS ]

open Reg in
/-- `rowLit` of the row in `lT`, `lL`, `lR`, into `Reg.argB` and `Reg.argC`. -/
private def rlCore : Code .standard 32 := ram[
  lTwo ← #2;
  if lL < lTwo then [
    lS ← lL + lL; l0 ← lT >>> lS; l0 ← l0 &&& lOne; lS ← lS + lOne; l1 ← lT >>> lS;
    l1 ← l1 &&& lOne;
    if l0 = l1 then [ argB ← l0; argC ← #0 ] else [ argB ← lR; argC ← l0 ] ]
  else [
    if lR < lTwo then [
      l0 ← lT >>> lR; l0 ← l0 &&& lOne; lS ← lR + lTwo; l1 ← lT >>> lS; l1 ← l1 &&& lOne;
      if l0 = l1 then [ argB ← l0; argC ← #0 ] else [ argB ← lL; argC ← l0 ] ]
    else [
      l0 ← lT &&& lOne; lS ← #3; l1 ← lT >>> lS; l1 ← l1 &&& lOne;
      if l0 = l1 then [ argB ← l0; argC ← #0 ] else [ argB ← lL; argC ← l0 ] ] ] ]

/-- `rowLit` of the gate row `Reg.passVar` of the image at `Reg.base`, into `Reg.argB` (argument
code) and `Reg.argC` (negation bit) (`exec_rowLitCode`). -/
def rowLitCode : Code .standard 32 := .seq rlLoad rlCore

private theorem exec_rlCore {w : ℕ} (y : Data 32) (r : GateRow) (hT : y.regs lT = r.tt)
    (hL : y.regs lL = r.left) (hR : y.regs lR = r.right) (hone : y.regs lOne = 1)
    (h4 : 4 ≤ w) (htt : Fits w r.tt) :
    ∃ z, ExecWithin w rlCore y z 14 ∧ z.mem = y.mem ∧ z.regs Reg.argB = (rowLit r).1 ∧
      z.regs Reg.argC = (rowLit r).2 ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argB → i ≠ Reg.argC → z.regs i = y.regs i := by
  have key := Nat.shiftRight_and_one r.tt
  have k0 : r.tt &&& 1 = (r.tt.testBit 0).toNat := by
    have := key 0; rwa [Nat.shiftRight_zero] at this
  have h3 : Fits w 3 := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)
  have hb : ∀ c : Bool, Fits w c.toNat := fun c => h3.of_le (by have := Bool.toNat_le c; omega)
  obtain ⟨z, he, hB, hC⟩ : ∃ z, ExecWithin w rlCore y z 14 ∧ z.regs Reg.argB = (rowLit r).1 ∧
      z.regs Reg.argC = (rowLit r).2 := by
    refine WP.exists_execWithin ?_
    unfold rlCore
    by_cases hl : r.left < 2
    · have hi0 : idx (decide (r.left = 1)) false = r.left + r.left := by
        rcases (by omega : r.left = 0 ∨ r.left = 1) with h | h <;> simp [idx, h]
      have hi1 : idx (decide (r.left = 1)) true = r.left + r.left + 1 := by
        rcases (by omega : r.left = 0 ∨ r.left = 1) with h | h <;> simp [idx, h]
      cases e0 : r.tt.testBit (r.left + r.left) <;>
        cases e1 : r.tt.testBit (r.left + r.left + 1) <;>
        wram_exec [hT, hL, hR, hone, hl, h3, htt, hb, key, e0, e1, Bool.toNat_false,
          Bool.toNat_true] <;>
        (constructor <;> (wram_simp; simp [rowLit, hl, hi0, hi1, e0, e1]))
    · by_cases hr : r.right < 2
      · have hi0 : idx false (decide (r.right = 1)) = r.right := by
          rcases (by omega : r.right = 0 ∨ r.right = 1) with h | h <;> simp [idx, h]
        have hi1 : idx true (decide (r.right = 1)) = r.right + 2 := by
          rcases (by omega : r.right = 0 ∨ r.right = 1) with h | h <;> simp [idx, h]
        cases e0 : r.tt.testBit r.right <;> cases e1 : r.tt.testBit (r.right + 2) <;>
          wram_exec [hT, hL, hR, hone, hl, hr, h3, htt, hb, key, e0, e1, Bool.toNat_false,
            Bool.toNat_true] <;>
          (constructor <;> (wram_simp; simp [rowLit, hl, hr, hi0, hi1, e0, e1]))
      · have hi3 : idx true true = 3 := rfl
        have hi0 : idx false false = 0 := rfl
        cases e0 : r.tt.testBit 0 <;> cases e1 : r.tt.testBit 3 <;>
          wram_exec [hT, hL, hR, hone, hl, hr, h3, htt, hb, key, k0, e0, e1,
            Bool.toNat_false, Bool.toNat_true] <;>
          (constructor <;> (wram_simp; simp [rowLit, hl, hr, hi0, hi3, e0, e1]))
  exact ⟨z, he, he.mem_eq (by decide), hB, hC, fun i hi h₁ h₂ =>
    he.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun i : Fin 32 => 14 ≤ i.val ∧ i ≠ Reg.argB ∧ i ≠ Reg.argC) (by decide) i
      ⟨hi, h₁, h₂⟩)⟩

/-- **The word bounds of a gate-row load.** At a width `w ≥ max 4 (N + 2)` at which
`b + 5 + 3 N` fits, for a gate name `J < N` and a row `r` within range (`RowLt N r`): the three
words of `r`, the addresses `b + 5 + 3 J`, `+ 1`, `+ 2` of the three cells of row `J` with the
partial sums of `b + 5 + 3 J`, and the constants `5`, `1`, `2` all fit. Shared by the loads of
`exec_rowLitCode_row` and of the pair steps, which write different registers. -/
theorem fits_gateRowLoad {w b N J : ℕ} {r : GateRow} (hrow : RowLt N r) (hJN : J < N)
    (h4 : 4 ≤ w) (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N)) :
    Fits w r.tt ∧ Fits w r.left ∧ Fits w r.right ∧ Fits w (b + 5 + (J + J + J) + 1 + 1) ∧
      Fits w (b + 5 + (J + J + J) + 1) ∧ Fits w (b + 5 + (J + J + J)) ∧ Fits w (J + J + J) ∧
      Fits w (J + J) ∧ Fits w (b + 5) ∧ Fits w 5 ∧ Fits w 1 ∧ Fits w 2 := by
  obtain ⟨rt, rl, rr⟩ := hrow
  have hN2 : Fits w (N + 2) := (fits_self w).of_le hw
  exact ⟨(Fits.mono (by decide : 15 < 2 ^ 4) h4).of_le (by omega), hN2.of_le (by omega),
    hN2.of_le (by omega), haddr.of_le (by omega), haddr.of_le (by omega),
    haddr.of_le (by omega), haddr.of_le (by omega), haddr.of_le (by omega),
    haddr.of_le (by omega), haddr.of_le (by omega), haddr.of_le (by omega),
    haddr.of_le (by omega)⟩

/-- **The literal of a gate row from its three words.** With the base address `b` and a gate
name `J < N` in `Reg.base` and `Reg.passVar`, and the three words of a row `r` within range
(`RowLt N r`) at `b + 5 + 3 J` (`GateRowAt`), `rowLitCode` leaves `(rowLit r).1` in `Reg.argB`
and `(rowLit r).2` in `Reg.argC` within `25` instructions, at every width `w ≥ max 4 (N + 2)` at
which `b + 5 + 3 N` fits. It keeps the memory and every register from `14` on except `Reg.argB`
and `Reg.argC`. -/
theorem exec_rowLitCode_row {w b N J : ℕ} {r : GateRow} (x : Data 32)
    (hb : x.regs Reg.base = b) (hJ : x.regs Reg.passVar = J) (hJN : J < N) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N)) (hrowAt : GateRowAt (b + 5) J r x.mem)
    (hrow : RowLt N r) :
    ∃ y, ExecWithin w rowLitCode x y 25 ∧ y.mem = x.mem ∧
      y.regs Reg.argB = (rowLit r).1 ∧ y.regs Reg.argC = (rowLit r).2 ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argB → i ≠ Reg.argC → y.regs i = x.regs i := by
  obtain ⟨ht, hl, hrr⟩ := hrowAt.words
  obtain ⟨htt, hfl, hfr, hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hf₇, hf₈, -⟩ :=
    fits_gateRowLoad hrow hJN h4 hw haddr
  obtain ⟨y₁, e₁, t₁, l₁, r₁, o₁⟩ : ∃ y, ExecWithin w rlLoad x y 11 ∧ y.regs lT = r.tt ∧
      y.regs lL = r.left ∧ y.regs lR = r.right ∧ y.regs lOne = 1 := by
    refine WP.exists_execWithin ?_
    wram_exec [rlLoad, hb, hJ, ht, hl, hrr, htt, hfl, hfr, hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hf₇, hf₈]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨y₂, e₂, m₂, a₂, c₂, k₂⟩ := exec_rlCore y₁ r t₁ l₁ r₁ o₁ h4 htt
  exact ⟨y₂, (e₁.seq e₂).mono (by omega), m₂.trans (e₁.mem_eq (by decide)), a₂, c₂,
    fun i hi h₁ h₂ => (k₂ i hi h₁ h₂).trans
      (e₁.regs_eq (Code.preserves_of_writeEnd (by decide) hi))⟩

/-- **The literal of a gate row on the memory image.** With the base address `b` and a gate name
`J < N` in `Reg.base` and `Reg.passVar`, for the image of `P` at `b` with `N` gate rows whose gate
row `J` is within range (`RowLt N`), `rowLitCode` leaves `(rowLit r).1` in `Reg.argB` and
`(rowLit r).2` in `Reg.argC`, `r` the gate row `J`, within `25` instructions, at every width
`w ≥ max 4 (N + 2)` at which `b + 5 + 3 N` fits. It keeps the memory and every register from `14`
on except `Reg.argB` and `Reg.argC`. -/
theorem exec_rowLitCode {w b N E n J : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hJ : x.regs Reg.passVar = J) (hJN : J < N) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hgl : P.gateRows.length = N) (hrow : RowLt N (P.gateRows.getD J ⟨0, 0, 0⟩)) :
    ∃ y, ExecWithin w rowLitCode x y 25 ∧ y.mem = x.mem ∧
      y.regs Reg.argB = (rowLit (P.gateRows.getD J ⟨0, 0, 0⟩)).1 ∧
      y.regs Reg.argC = (rowLit (P.gateRows.getD J ⟨0, 0, 0⟩)).2 ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argB → i ≠ Reg.argC → y.regs i = x.regs i := by
  exact exec_rowLitCode_row x hb hJ hJN h4 hw haddr (hI.gateRow (J := J) (by omega)) hrow

/-! ### The pair search

`pFindPair N p P` scans the parameters `r < N` and, for each, eight candidate pairs of `p` and `r`
in a fixed order (`pairCandidate p r t` for `t < 8`). As one scan over `q < 8 N`, the candidate
`q` is `pairCand p q = pairCandidate p (q / 8) q`: the parameter `q / 8`, with the low bits of `q`
as the local index. The test of `q` computes the record of the candidate and looks it up in the
pair records with an inner loop. -/

/-- Candidate `q` of the pair search of `p`: the candidate `pairCandidate` of `p` with the
parameter `q / 8`, at the local index given by the low bits of `q`. -/
@[expose] def pairCand (p q : ℕ) : ZeroPair := pairCandidate p (q / 8) q

/-- The record of a candidate. -/
private theorem pairCode_pairCand (p q : ℕ) : pairCode (pairCand p q) =
    if q / 4 % 2 = 0 then (p + p + q / 2 % 2, q / 8 + q / 8 + q % 2)
    else (q / 8 + q / 8 + q / 2 % 2, p + p + q % 2) := by
  have hb : ∀ x : ℕ, (decide (x % 2 = 1)).toNat = x % 2 := fun x => by
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  unfold pairCand pairCandidate pairCode
  split_ifs <;> simp only [hb, Prod.mk.injEq] <;> omega

/-- A candidate depends only on the low bits of its index. -/
private theorem pairCandidate_add (p r N t : ℕ) :
    pairCandidate p r (8 * N + t) = pairCandidate p r t := by
  have h₂ : (8 * N + t) / 4 % 2 = t / 4 % 2 := by omega
  have h₃ : (8 * N + t) / 2 % 2 = t / 2 % 2 := by omega
  have h₄ : (8 * N + t) % 2 = t % 2 := by omega
  simp only [pairCandidate, h₂, h₃, h₄]

/-- **The pair search as one scan** over the candidates `q < 8 N`. -/
private theorem pFindPair_eq_find (N p : ℕ) (P : PackedState) :
    pFindPair N p P = ((List.range (8 * N)).find? fun q =>
      P.params.testBit (q / 8) && decide (pairCode (pairCand p q) ∈ P.pairs)).map
        (pairCand p) := by
  induction N with
  | zero => simp [pFindPair]
  | succ N ih =>
    rw [show 8 * (N + 1) = 8 * N + 8 by ring, List.range_add (n := 8 * N) (m := 8),
      List.find?_append, Option.map_or, ← ih, List.find?_map, Option.map_map]
    unfold pFindPair
    rw [List.range_succ (n := N), List.findSome?_append, List.findSome?_singleton]
    congr 1
    have hd : ∀ t ∈ List.range 8, (8 * N + t) / 8 = N := fun t ht => by
      have := List.mem_range.1 ht; omega
    by_cases hpar : P.params.testBit N
    · have hl : pairCandidates p N = (List.range 8).map (pairCand p ∘ (8 * N + ·)) :=
        List.map_congr_left fun t ht => by
          simp only [Function.comp_apply, pairCand, hd t ht, pairCandidate_add]
      rw [ite_eq_left hpar, hl, List.find?_map]
      congr 1
      exact List.find?_congr rfl fun t ht => by simp [hd t ht, hpar]
    · rw [ite_eq_right hpar]
      symm
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro t ht
      simp [hd t ht, hpar]

/-- **`pFindPair` from the first candidate**: the first candidate `Q < 8 N` on a parameter with a
set parameter bit whose record is present (`8 N` if there is none) gives `pFindPair` exactly when
`Q < 8 N`. -/
theorem pFindPair_eq_getD (N p : ℕ) (P : PackedState) :
    pFindPair N p P =
      if ((List.range (8 * N)).find? fun q => P.params.testBit (q / 8) &&
          decide (pairCode (pairCand p q) ∈ P.pairs)).getD (8 * N) < 8 * N then
        some (pairCand p (((List.range (8 * N)).find? fun q => P.params.testBit (q / 8) &&
          decide (pairCode (pairCand p q) ∈ P.pairs)).getD (8 * N)))
      else none := by
  rw [pFindPair_eq_find]
  cases h : (List.range (8 * N)).find? (fun q => P.params.testBit (q / 8) &&
      decide (pairCode (pairCand p q) ∈ P.pairs)) with
  | none => simp
  | some q => simp [List.mem_range.1 (List.mem_of_find?_eq_some h)]

/-- Parameter of the candidate. -/
private abbrev pR : Fin 32 := 1
/-- Parameter bit of the candidate. -/
private abbrev pX : Fin 32 := 2
/-- First bias bit. -/
private abbrev pF : Fin 32 := 3
/-- Second bias bit. -/
private abbrev pSb : Fin 32 := 4
/-- Order bit. -/
private abbrev pW : Fin 32 := 5
/-- First word of the candidate record. -/
private abbrev pA1 : Fin 32 := 6
/-- Second word of the candidate record. -/
private abbrev pA2 : Fin 32 := 7
/-- Twice the searched name. -/
private abbrev pP2 : Fin 32 := 8
/-- Twice the parameter. -/
private abbrev pR2 : Fin 32 := 9
/-- Record index. -/
private abbrev mJ : Fin 32 := 3
/-- Record address. -/
private abbrev mAd : Fin 32 := 4
/-- First word of the record read. -/
private abbrev mC1 : Fin 32 := 5
/-- Second word of the record read. -/
private abbrev mC2 : Fin 32 := 8
/-- Membership flag. -/
private abbrev mF : Fin 32 := 9

open Reg in
/-- The record of the candidate `Reg.scanIdx` of the name `Reg.argB`, into `pA1`, `pA2`, and its
parameter into `pR`. -/
private def candCode : Code .standard 32 := ram[
  pR ← #3; pR ← scanIdx >>> pR; pF ← scanIdx >>> wS; pF ← pF &&& wS;
  pSb ← scanIdx &&& wS; pW ← #2; pW ← scanIdx >>> pW; pW ← pW &&& wS;
  pP2 ← argB + argB; pR2 ← pR + pR;
  if pW < wS then [ pA1 ← pP2 + pF; pA2 ← pR2 + pSb ]
  else [ pA1 ← pR2 + pF; pA2 ← pP2 + pSb ] ]

open Reg in
/-- One pair record: set the flag if it is the record `pA1`, `pA2`. -/
private def memBody : Code .standard 32 := ram[
  mC1 ← *mAd; mAd ← mAd + wS; mC2 ← *mAd; mAd ← mAd + wS;
  if mC1 = pA1 then [ if mC2 = pA2 then [ mF ← wS ] else [ mF ← mF ] ] else [ mF ← mF ];
  mJ ← mJ + wS ]

open Reg in
/-- Whether the record `pA1`, `pA2` is one of the `Reg.argD` records at `Reg.passBase`, into
`mF`. -/
private def memLoop : Code .standard 32 :=
  .seq (ram[ mJ ← #0; mF ← #0; mAd ← passBase ]) (.loop (.lt mJ argD) memBody)

open Reg in
/-- The test of the candidate `Reg.scanIdx`: its parameter bit in the mask `Reg.argA`, and its
record among the pair records. -/
private def pairTest : Code .standard 32 :=
  .seq candCode (.seq (ram[ pX ← argA >>> pR; pX ← pX &&& wS ])
    (.seq memLoop (ram[ result ← pX &&& mF ])))

open Reg in
/-- The pair search `pFindPair` on the image, for the name `Reg.argB`: the parameter mask, the
number and base of the pair records and the bound `8 N`, the scan of the candidates, then the
record of the first hit into `Reg.pairFst`, `Reg.pairSnd` (`exec_pairSearchCode`). -/
def pairSearchCode : Code .standard 32 :=
  .seq (ram[ pX ← #3; passLen ← argN <<< pX; pX ← #4; pX ← base + pX; argD ← *pX;
    argA ← *base; pX ← argN + argN; pX ← pX + argN; pX ← base + pX; pR ← #5; pX ← pX + pR;
    pX ← pX + numE; passBase ← pX + numIn ])
    (.seq (scanCode pairTest) (.seq (ram[ scanIdx ← wT; wS ← #1 ])
      (.seq candCode (ram[ pairFst ← pA1; pairSnd ← pA2 ]))))

private theorem exec_candCode {w p q : ℕ} (z : Data 32) (hq : z.regs Reg.scanIdx = q)
    (hone : z.regs Reg.wS = 1) (hp : z.regs Reg.argB = p) (h4 : 4 ≤ w) (hfq : Fits w q)
    (hfp : Fits w (p + p + 1)) (hfr : Fits w (q / 8 + q / 8 + 1)) :
    ∃ z', ExecWithin w candCode z z' 16 ∧ z'.mem = z.mem ∧ z'.regs pR = q / 8 ∧
      z'.regs pA1 = (pairCode (pairCand p q)).1 ∧ z'.regs pA2 = (pairCode (pairCand p q)).2 ∧
      ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨ i = Reg.wT ∨
        i = Reg.result ∨ 14 ≤ i.val) → z'.regs i = z.regs i := by
  have h3 : Fits w 3 := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)
  have s₃ : q >>> 3 = q / 8 := by rw [Nat.shiftRight_eq_div_pow]
  have s₁ : (q >>> 1) &&& 1 = q / 2 % 2 := by
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have s₂ : (q >>> 2) &&& 1 = q / 4 % 2 := by
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have s₀ : q &&& 1 = q % 2 := Nat.and_one_is_mod q
  have hpc := pairCode_pairCand p q
  obtain ⟨z', he, hR, hA1, hA2⟩ : ∃ z', ExecWithin w candCode z z' 16 ∧ z'.regs pR = q / 8 ∧
      z'.regs pA1 = (pairCode (pairCand p q)).1 ∧ z'.regs pA2 = (pairCode (pairCand p q)).2 := by
    refine WP.exists_execWithin ?_
    unfold candCode
    by_cases hsw : q / 4 % 2 = 0
    all_goals
      first
        | (have hc : q / 4 % 2 < 1 := (by omega); rw [ite_eq_left hsw] at hpc)
        | (have hc : ¬ q / 4 % 2 < 1 := (by omega); rw [ite_eq_right hsw] at hpc)
      wram_exec [hq, hone, hp, h3, s₃, s₁, s₂, s₀, hc]
      exact ⟨by wram_simp, by wram_simp; rw [hpc], by wram_simp; rw [hpc]⟩
  exact ⟨z', he, he.mem_eq (by decide), hR, hA1, hA2, fun i hi =>
    he.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun i : Fin 32 => i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨ i = Reg.wT ∨
        i = Reg.result ∨ 14 ≤ i.val) (by decide) i hi)⟩

private theorem exec_memBody {w a f c₁ c₂ a₁ a₂ j : ℕ} (z : Data 32) (ha : z.regs mAd = a)
    (hf : z.regs mF = f) (hj : z.regs mJ = j) (hone : z.regs Reg.wS = 1)
    (h₁ : z.regs pA1 = a₁) (h₂ : z.regs pA2 = a₂) (hc₁ : z.mem a = c₁) (hc₂ : z.mem (a + 1) = c₂)
    (hfa : Fits w (a + 1 + 1)) (hfj : Fits w (j + 1)) :
    ∃ z', ExecWithin w memBody z z' 10 ∧ z'.mem = z.mem ∧ z'.regs mAd = a + 1 + 1 ∧
      z'.regs mJ = j + 1 ∧ z'.regs mF = (if c₁ = a₁ ∧ c₂ = a₂ then 1 else f) ∧
      ∀ i : Fin 32, (i ≠ mAd ∧ i ≠ mJ ∧ i ≠ mF ∧ i ≠ mC1 ∧ i ≠ mC2) → z'.regs i = z.regs i := by
  obtain ⟨z', he, hA, hJ, hF⟩ : ∃ z', ExecWithin w memBody z z' 10 ∧ z'.regs mAd = a + 1 + 1 ∧
      z'.regs mJ = j + 1 ∧ z'.regs mF = (if c₁ = a₁ ∧ c₂ = a₂ then 1 else f) := by
    refine WP.exists_execWithin ?_
    unfold memBody
    by_cases e₁ : c₁ = a₁ <;> by_cases e₂ : c₂ = a₂ <;>
      wram_exec [ha, hf, hj, hone, h₁, h₂, hc₁, hc₂, hfa, hfj, e₁, e₂] <;>
      exact ⟨by wram_simp, by wram_simp, by wram_simp; simp [e₁, e₂]⟩
  exact ⟨z', he, he.mem_eq (by decide), hA, hJ, hF, fun i hi =>
    he.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun i : Fin 32 => i ≠ mAd ∧ i ≠ mJ ∧ i ≠ mF ∧ i ≠ mC1 ∧ i ≠ mC2) (by decide) i hi)⟩

private theorem mem_take_succ {l : List (ℕ × ℕ)} {c : ℕ × ℕ} {j : ℕ} (hj : j < l.length) :
    (decide (c ∈ l.take (j + 1))).toNat =
      if (l.getD j (0, 0)).1 = c.1 ∧ (l.getD j (0, 0)).2 = c.2 then 1
      else (decide (c ∈ l.take j)).toNat := by
  rw [List.take_succ_eq_append_getElem hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  by_cases h : l[j].1 = c.1 ∧ l[j].2 = c.2
  · rw [ite_eq_left h]
    have hc : c = l[j] := Prod.ext h.1.symm h.2.symm
    subst hc
    rw [decide_eq_true (List.mem_append_right _ (List.mem_singleton_self _))]
    rfl
  · rw [ite_eq_right h]
    have hc : c ≠ l[j] := fun hc => h (by rw [hc]; exact ⟨rfl, rfl⟩)
    simp only [List.mem_append, List.mem_singleton, hc, or_false]

private theorem exec_memLoop {w R k a₁ a₂ : ℕ} {l : List (ℕ × ℕ)} (z : Data 32)
    (hR : z.regs Reg.passBase = R) (hk : z.regs Reg.argD = k) (hkl : l.length = k)
    (hone : z.regs Reg.wS = 1) (h₁ : z.regs pA1 = a₁) (h₂ : z.regs pA2 = a₂)
    (hrec : ∀ j < k, z.mem (R + 2 * j) = (l.getD j (0, 0)).1 ∧
      z.mem (R + 2 * j + 1) = (l.getD j (0, 0)).2)
    (hfit : Fits w (R + 2 * k + 1)) :
    ∃ z', ExecWithin w memLoop z z' (12 * k + 5) ∧ z'.mem = z.mem ∧
      z'.regs mF = (decide ((a₁, a₂) ∈ l)).toNat ∧
      ∀ i : Fin 32, (i ≠ mAd ∧ i ≠ mJ ∧ i ≠ mF ∧ i ≠ mC1 ∧ i ≠ mC2) → z'.regs i = z.regs i := by
  obtain ⟨z₀, e₀, j₀, f₀, a₀⟩ : ∃ y, ExecWithin w
      (ram[ mJ ← #0; mF ← #0; mAd ← Reg.passBase ] : Code .standard 32) z y 3 ∧
      y.regs mJ = 0 ∧ y.regs mF = 0 ∧ y.regs mAd = R := by
    refine WP.exists_execWithin ?_
    wram_exec [hR]
    exact ⟨by wram_simp, by wram_simp, by wram_simp⟩
  have m₀ : z₀.mem = z.mem := e₀.mem_eq (by decide)
  have r₀ : ∀ i : Fin 32, (i ≠ mAd ∧ i ≠ mJ ∧ i ≠ mF ∧ i ≠ mC1 ∧ i ≠ mC2) →
      z₀.regs i = z.regs i := fun i hi => e₀.regs_eq (Code.preserves_of_preservesAllPred
    (P := fun i : Fin 32 => i ≠ mAd ∧ i ≠ mJ ∧ i ≠ mF ∧ i ≠ mC1 ∧ i ≠ mC2) (by decide) i hi)
  let Inv (j : ℕ) (y : Data 32) : Prop :=
    y.mem = z.mem ∧ y.regs mAd = R + 2 * j ∧ y.regs mF = (decide ((a₁, a₂) ∈ l.take j)).toNat ∧
      ∀ i : Fin 32, (i ≠ mAd ∧ i ≠ mJ ∧ i ≠ mF ∧ i ≠ mC1 ∧ i ≠ mC2) → y.regs i = z.regs i
  have hbody (y : Data 32) (hy : Inv (y.regs mJ) y) (hlt : y.regs mJ < k) :
      ∃ y', ExecWithin w memBody y y' 10 ∧ Inv (y.regs mJ + 1) y' ∧
        y'.regs mJ = y.regs mJ + 1 := by
    obtain ⟨hm, ha, hf, hr⟩ := hy
    set j := y.regs mJ with hj
    obtain ⟨o₁, o₂⟩ := hrec j hlt
    have hjl : j < l.length := by omega
    obtain ⟨y', e, m', a', j', f', r'⟩ := exec_memBody (c₁ := (l.getD j (0, 0)).1)
      (c₂ := (l.getD j (0, 0)).2) (a₁ := a₁) (a₂ := a₂) y ha hf rfl
      ((hr _ ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hone)
      ((hr _ ⟨by decide, by decide, by decide, by decide, by decide⟩).trans h₁)
      ((hr _ ⟨by decide, by decide, by decide, by decide, by decide⟩).trans h₂)
      (by rw [hm]; exact o₁) (by rw [hm]; exact o₂) (hfit.of_le (by omega))
      (hfit.of_le (by omega))
    refine ⟨y', e, ⟨by rw [m', hm], by rw [a']; ring, ?_, fun i hi => (r' i hi).trans (hr i hi)⟩,
      j'⟩
    rw [f', mem_take_succ hjl]
  obtain ⟨z₁, e₁, ⟨m₁, -, f₁, r₁⟩, -⟩ := ExecWithin.loop_count (body := memBody) (index := mJ)
    (limit := Reg.argD) Inv
    (fun y ⟨_, _, _, hr⟩ => (hr _ ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hk)
    hbody (by rw [j₀]; omega)
    ⟨m₀, by rw [a₀, j₀]; rfl, by rw [f₀, j₀]; rfl, r₀⟩
  refine ⟨z₁, (e₀.seq e₁).mono (by rw [j₀]; omega), m₁, ?_, r₁⟩
  rw [f₁, ← hkl, List.take_length]

/-- One candidate test `pairTest` of `pairSearchCode`: compute the candidate record (`candCode`),
read the parameter bit `P.params.testBit (q / 8)`, and check membership in `P.pairs` (`memLoop`). -/
private theorem exec_pairTest {w R p q k : ℕ} {P : PackedState} (z : Data 32)
    (hA : z.regs Reg.argA = P.params) (hp : z.regs Reg.argB = p) (hR : z.regs Reg.passBase = R)
    (hk_reg : z.regs Reg.argD = k) (hq : z.regs Reg.scanIdx = q) (ho : z.regs Reg.wS = 1)
    (hk : P.pairs.length = k) (h4 : 4 ≤ w) (hfq : Fits w q) (hfp : Fits w (p + p + 1))
    (hfr : Fits w (q / 8 + q / 8 + 1)) (hpar : Fits w P.params) (hfit : Fits w (R + 2 * k + 1))
    (hrec : ∀ j < k, z.mem (R + 2 * j) = (P.pairs.getD j (0, 0)).1 ∧
      z.mem (R + 2 * j + 1) = (P.pairs.getD j (0, 0)).2) :
    ∃ y, ExecWithin w pairTest z y (12 * k + 24) ∧ y.mem = z.mem ∧
      y.regs Reg.result = (P.params.testBit (q / 8) &&
        decide (pairCode (pairCand p q) ∈ P.pairs)).toNat ∧
      ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨ i = Reg.wT ∨ 14 ≤ i.val) →
        y.regs i = z.regs i := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hb₁ : ∀ c : Bool, Fits w c.toNat := fun c => h1.of_le (Bool.toNat_le c)
  obtain ⟨y, he, hres⟩ : ∃ y, ExecWithin w pairTest z y (12 * k + 24) ∧
      y.regs Reg.result = (P.params.testBit (q / 8) &&
        decide (pairCode (pairCand p q) ∈ P.pairs)).toNat := by
    refine WP.exists_execWithin ?_
    unfold pairTest
    wram_call (exec_candCode z hq ho hp h4 hfq hfp hfr) with z₁ ⟨cm₁, cr₁, ca₁, ca₂, ck₁⟩
    wram_exec * [Nat.shiftRight_and_one, hpar, hb₁]
    wram_call (exec_memLoop (l := P.pairs) (R := R) (k := k)
        (a₁ := (pairCode (pairCand p q)).1) (a₂ := (pairCode (pairCand p q)).2))
        [hk, hfit, fun j hj => by simpa only [Data.set_mem, cm₁] using hrec j hj]
      with z₃ ⟨cm₃, cf₃, cr₃⟩
    wram_exec * [Bool.toNat_and_toNat, hb₁]
    wram_simp
  exact ⟨y, he, he.mem_eq (by decide), hres, fun i hi =>
    he.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun i : Fin 32 => i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨ i = Reg.wT ∨
        14 ≤ i.val) (by decide) i hi)⟩

/-- **The pair search on the memory image.** With the base address `b`, the name bound `N`, the
numbers `E` and `n` of equation words and parameter rows and a name `p` in `Reg.base`, `Reg.argN`,
`Reg.numE`, `Reg.numIn` and `Reg.argB`, for the image of `P` at `b` with `k` pair records and a
word-sized parameter mask, `pairSearchCode` leaves in `Reg.wT` the first candidate
`Q = ((List.range (8 N)).find? _).getD (8 N)` of the scan of `pFindPair_eq_getD`, and, when
`Q < 8 N`, the record `pairCode (pairCand p Q)` in `Reg.pairFst` and `Reg.pairSnd`, within
`8 N (12 k + 32) + 39` instructions, at every width `w ≥ 4` at which `8 N + 1` and the address
`b + 5 + 3 N + E + n + 2 k + 1` fit, for `p < N`. It keeps the memory and every register from `14`
on except `Reg.argA`, `Reg.argD`, `Reg.passBase`, `Reg.passLen`, `Reg.pairFst` and
`Reg.pairSnd`. -/
theorem exec_pairSearchCode {w b N E n p k : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hp : x.regs Reg.argB = p) (hpN : p < N) (hk : P.pairs.length = k)
    (h4 : 4 ≤ w) (h8 : Fits w (8 * N + 1)) (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * k + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hpar : Fits w P.params) :
    ∃ y, ExecWithin w pairSearchCode x y (8 * N * (12 * k + 32) + 39) ∧ y.mem = x.mem ∧
      y.regs Reg.wT = ((List.range (8 * N)).find? fun q =>
        P.params.testBit (q / 8) && decide (pairCode (pairCand p q) ∈ P.pairs)).getD (8 * N) ∧
      (y.regs Reg.wT < 8 * N →
        y.regs Reg.pairFst = (pairCode (pairCand p (y.regs Reg.wT))).1 ∧
        y.regs Reg.pairSnd = (pairCode (pairCand p (y.regs Reg.wT))).2) ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.argD → i ≠ Reg.passBase →
        i ≠ Reg.passLen → i ≠ Reg.pairFst → i ≠ Reg.pairSnd → y.regs i = x.regs i := by
  set R := b + 5 + 3 * N + E + n with hRdef
  have hsl : N <<< 3 = 8 * N := by rw [Nat.shiftLeft_eq]; ring
  have hfp : Fits w (p + p + 1) := haddr.of_le (by omega)
  set Q := ((List.range (8 * N)).find? fun q =>
    P.params.testBit (q / 8) && decide (pairCode (pairCand p q) ∈ P.pairs)).getD (8 * N) with hQ
  have hQle : Q ≤ 8 * N := by
    rw [hQ]
    cases h : (List.range (8 * N)).find? (fun q =>
      P.params.testBit (q / 8) && decide (pairCode (pairCand p q) ∈ P.pairs)) with
    | none => rfl
    | some j => exact (List.mem_range.1 (List.mem_of_find?_eq_some h)).le
  have hfQ : Fits w Q := h8.of_le (by omega)
  have hfQr : Fits w (Q / 8 + Q / 8 + 1) := haddr.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold pairSearchCode
  wram_exec * [hI.pairCount, hk, hI.params, hsl, hpar]
  wram_call (exec_scanCode (T := 12 * k + 24) pairTest
      (fun q => P.params.testBit (q / 8) && decide (pairCode (pairCand p q) ∈ P.pairs))) [h8]
    with y₁ ⟨m₁, r₁, F₁, -⟩
  · wram_exec * [F₁]
    wram_call (exec_candCode (p := p) (q := Q)) [h4, hfQ, hfp, hfQr] with y₃ ⟨m₃, -, a₃, b₃, k₃⟩
    wram_exec * [a₃, b₃]
    have hF : ((y₃.set Reg.pairFst (pairCode (pairCand p Q)).1).set Reg.pairSnd
        (pairCode (pairCand p Q)).2).regs Reg.wT = Q := by regs_frame
    refine ⟨by rw [show 12 * k + 24 + 8 = 12 * k + 32 by omega]; omega, by mem_frame, hF,
      fun _ => by rw [hF]; exact ⟨by wram_simp, by wram_simp⟩,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
    have h0 : i ≠ Reg.scanIdx := fun h => by subst h; exact absurd hi (by decide)
    have hS : i ≠ Reg.wS := fun h => by subst h; exact absurd hi (by decide)
    have hX : i ≠ pX := fun h => by subst h; exact absurd hi (by decide)
    have hR' : i ≠ pR := fun h => by subst h; exact absurd hi (by decide)
    wram_simp [h0, hS, hX, hR', h₁, h₂, h₃, h₄, h₅, h₆,
      k₃ i (.inr (.inr (.inr (.inr (.inr hi))))), r₁ i hi]
  · intro z hm hr hlt ho
    exact exec_pairTest (R := R) (p := p) (q := z.regs Reg.scanIdx) (k := k) (P := P) z
      ((hr _ (by decide)).trans (by wram_simp))
      ((hr _ (by decide)).trans (by wram_simp [hp]))
      ((hr _ (by decide)).trans (by wram_simp; omega))
      ((hr _ (by decide)).trans (by wram_simp))
      rfl ho hk h4 (h8.of_le (by omega)) hfp (haddr.of_le (by omega)) hpar
      (haddr.of_le (by omega)) (fun j hj => by rw [hm]; exact hI.pair (by omega))

end Cslib.Algorithms.WordRAM.Refuter4n
