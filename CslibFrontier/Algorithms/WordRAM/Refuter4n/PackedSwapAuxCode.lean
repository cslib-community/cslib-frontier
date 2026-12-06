/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCase3Code
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame

/-!
# Word-RAM code for the step `swapAuxIn` of the packed `4n - 9d` refuter

Standard-basis Word-RAM programs for the step `.swapAuxIn G` of the packed refuter (`pApplyStep`) on
the memory image `Stored` of a packed state with the bounds `CodeOK`, each with an execution theorem
in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every instruction is charged). The
execution theorems are stated for the image `Stored L P` at a layout `L`, with the addresses of
`Layout`. This file continues `PackedCase3Code` (issue `#4322`, Milestone 4); it claims no running
time for the refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.swapAuxInCode`, `swapAuxInTime`: the step `.swapAuxIn G`
  (`pSwapAuxIn`) on the image, a fixed `Code .standard 32`, and its instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_swapAuxInCode`: `swapAuxInCode` turns the image of `P` at
  `L` into the image of `pApplyStep L.N L.E P (.swapAuxIn G)` within `swapAuxInTime L.N L.E L.n`
  instructions, writing the scratch window of the oracle.

The code keeps the mask of the names in the pair records (`pairedMask`, private: a bit of it is
`pPaired`) in a register, so the test of a candidate reads one bit.

The dispatch on the step choice is not in this file.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n
open Reg (dA dB dC d4 d5 d6 d7 d8)

variable {n : ℕ}

/-! ### Swapping an auxiliary argument of the minimal gate -/

/-- The mask of the names in the pair records: bits `c.1 / 2` and `c.2 / 2` of every record. -/
private def pairedMask (l : List (ℕ × ℕ)) : ℕ :=
  l.foldl (fun m c => m ||| 2 ^ (c.1 / 2) ||| 2 ^ (c.2 / 2)) 0

private theorem testBit_foldl_pairs (l : List (ℕ × ℕ)) (acc y : ℕ) :
    (l.foldl (fun m c => m ||| 2 ^ (c.1 / 2) ||| 2 ^ (c.2 / 2)) acc).testBit y =
      (acc.testBit y || l.any fun c => c.1 / 2 == y || c.2 / 2 == y) := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]
    grind

/-- A bit of the paired mask says whether the name is in a pair record (`pPaired`). -/
private theorem testBit_pairedMask (P : PackedState) (y : ℕ) :
    (pairedMask P.pairs).testBit y = pPaired P y := by
  rw [pairedMask, testBit_foldl_pairs, Nat.zero_testBit, Bool.false_or, pPaired]
  congr 1
  funext c
  simp only [pairAvoids, bne, Bool.not_and, Bool.not_not]

/-- The index of the record loop. -/
private abbrev qI : Fin 32 := 0

open Reg in
/-- One record: its two names into the mask `d5`. -/
private def pmBody : Code .standard 32 := ram[
  d7 ← *d4; d4 ← d4 + d6; d8 ← *d4; d4 ← d4 + d6; d7 ← d7 >>> d6; d7 ← d6 <<< d7;
  d5 ← d5 ||| d7; d8 ← d8 >>> d6; d8 ← d6 <<< d8; d5 ← d5 ||| d8; qI ← qI + d6 ]

open Reg in
/-- The paired mask of the `Reg.argD` records at `Reg.passBase`, into `d5`. -/
private def pmLoop : Code .standard 32 :=
  .seq (ram[ qI ← #0; d6 ← #1; d5 ← #0; d4 ← passBase ]) (.loop (.lt qI argD) pmBody)

private theorem exec_pmLoop {w N R : ℕ} (l : List (ℕ × ℕ)) (z : Data 32)
    (hR : z.regs Reg.passBase = R) (hk : z.regs Reg.argD = l.length)
    (hrec : ∀ j < l.length, z.mem (R + 2 * j) = (l.getD j (0, 0)).1 ∧
      z.mem (R + 2 * j + 1) = (l.getD j (0, 0)).2)
    (hl : ∀ c ∈ l, c.1 < 2 * N ∧ c.2 < 2 * N) (hw : N + 2 ≤ w)
    (hfit : Fits w (R + 2 * l.length + 1)) :
    ∃ z', ExecWithin w pmLoop z z' (13 * l.length + 6) ∧ z'.mem = z.mem ∧
      z'.regs d5 = pairedMask l ∧ ∀ i : Fin 32, 14 ≤ i.val → z'.regs i = z.regs i := by
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h2N : 2 * N < 2 ^ w := Nat.lt_of_lt_of_le
    ((by omega : 2 * N < 2 * N + 4).trans_le (two_mul_add_four_le N))
    (Nat.pow_le_pow_right (by decide) hw)
  refine WP.exists_execWithin ?_
  unfold pmLoop
  wram_exec * [hR]
  wram_fold (fun rest y => y.mem = z.mem ∧ y.regs qI + rest.length = l.length ∧
      y.regs d4 = R + 2 * y.regs qI ∧ rest = l.drop (y.regs qI) ∧ y.regs d5 < 2 ^ N ∧
      rest.foldl (fun m c => m ||| 2 ^ (c.1 / 2) ||| 2 ^ (c.2 / 2)) (y.regs d5) = pairedMask l)
    over l cost (fun _ => 11)
  case init =>
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp [List.drop_zero],
      by wram_simp; exact Nat.two_pow_pos N, by wram_simp; rfl⟩
  case exit =>
    rintro v m ⟨-, hlen, -, -, -, -⟩
    omega
  case step =>
    rintro c cs v m ⟨hm, hlen, hA, hdrop, hlt, hfold⟩
    have hj : v qI < l.length := by omega
    have hdrop' := List.drop_eq_getElem_cons hj
    rw [← hdrop, List.cons.injEq] at hdrop'
    obtain ⟨c₁, c₂⟩ := hrec (v qI) hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      ← hdrop'.1, ← hm] at c₁ c₂
    obtain ⟨b₁, b₂⟩ := hl c (hdrop'.1 ▸ List.getElem_mem hj)
    have hp₁ : 2 ^ (c.1 / 2) < 2 ^ N := Nat.pow_lt_pow_right (by decide) (by omega)
    have hp₂ : 2 ^ (c.2 / 2) < 2 ^ N := Nat.pow_lt_pow_right (by decide) (by omega)
    have ho₁ := Nat.or_lt_two_pow hlt hp₁
    have ho₂ := Nat.or_lt_two_pow ho₁ hp₂
    have hfc₁ : Fits w c.1 := b₁.trans h2N
    have hfc₂ : Fits w c.2 := b₂.trans h2N
    have hf₁ : Fits w (2 ^ (c.1 / 2)) := hp₁.trans_le hNw
    have hf₂ : Fits w (2 ^ (c.2 / 2)) := hp₂.trans_le hNw
    have hfd5 : Fits w (v d5) := hlt.trans_le hNw
    refine ⟨by omega, ?_⟩
    wram_exec * [pmBody, hA, c₁, c₂, Nat.shiftRight_one, Nat.one_shiftLeft]
    exact ⟨by wram_simp [hm], by wram_simp; omega, by wram_simp; omega,
      by wram_simp [hdrop'.2], by wram_simp [ho₂], by wram_simp; rwa [← List.foldl_cons]⟩
  case post =>
    rintro v m ⟨hm, -, -, -, -, hfold⟩
    simp only [List.foldl_nil] at hfold
    exact ⟨by simp only [List.map_const', List.sum_replicate, smul_eq_mul]; omega, hm, hfold,
      fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

open Reg in
/-- The auxiliary bits of the arguments `Reg.tmp₁ - 2`, `Reg.tmp₂ - 2` of the row into `d7`, `d8`,
the names into `d5`, `d6`, and `1` into `dC` (with `2` in `dB`). -/
private def saBits : Code .standard 32 := ram[
  dC ← #1; d4 ← base + dC; d4 ← *d4; d5 ← tmp₁ - dB; d6 ← tmp₂ - dB; d7 ← d4 >>> d5;
  d7 ← d7 &&& dC; d8 ← d4 >>> d6; d8 ← d8 &&& dC ]

open Reg in
/-- Delete the gate `G = Reg.eqnIdx` as its literal after substituting the representation of
`a = Reg.argQ`: the literal (`Reg.argB`, `Reg.argC`), the substituted row in place
(`gatePass`), its literal (`rowLitCode`), the row words `Reg.argD`, `Reg.pairFst`, `Reg.argA`
written back, and `deleteGateCode`. -/
private def saDel : Code .standard 32 :=
  .seq (.branch (.eq tmp₂ d5) (ram[ argB ← tmp₁; argC ← #0 ])
      (ram[ dC ← #2; argB ← pairSnd + dC; argC ← tmp₁ ]))
    (.seq (ram[ dA ← #5; dA ← base + dA; dC ← eqnIdx + eqnIdx; dC ← dC + eqnIdx;
        passBase ← dA + dC; passLen ← #1; passVar ← argQ ])
      (.seq gatePass (.seq (ram[ passVar ← eqnIdx ]) (.seq rowLitCode
        (.seq (ram[ dA ← #5; dA ← base + dA; dC ← eqnIdx + eqnIdx; dC ← dC + eqnIdx;
          dA ← dA + dC; *dA ← argD; dC ← #1; dA ← dA + dC; *dA ← pairFst; dA ← dA + dC;
          *dA ← argA ]) deleteGateCode)))))

open Reg in
/-- Swap `a = Reg.argQ` with the least unpaired parameter of its representation other than
`b = Reg.pairSnd`: the paired mask (`pmLoop`), the candidates, the search (`otherBitCode`),
then `swapWordCode` and `swapCode`. -/
private def saSwap : Code .standard 32 :=
  .seq (ram[ dA ← #4; dA ← base + dA; argD ← *dA; dA ← argN + argN; dA ← dA + argN;
      dA ← base + dA; dC ← #5; dA ← dA + dC; dA ← dA + numE; passBase ← dA + numIn ])
    (.seq pmLoop (.seq (ram[ dA ← *base; dA ← tmp₂ &&& dA; dC ← dA &&& d5; argA ← dA ^^^ dC;
      argB ← pairSnd; passLen ← argN ]) (.seq otherBitCode (.branch (.eq wT argN) keepCode
        (.seq (ram[ passVar ← wT ]) (.seq swapWordCode swapCode))))))

open Reg in
/-- From the auxiliary argument `a = Reg.argQ` and the other argument `b = Reg.pairSnd` of the
gate `Reg.passVar`: save the gate and the row words, the representation of `a`
(`findAffineRepCode`), and the case on `clearBit mask b = 0`. -/
private def saMain : Code .standard 32 :=
  .seq (ram[ eqnIdx ← passVar; pairFst ← tmp₁; argA ← tmp₂ ]) (.seq findAffineRepCode
    (.seq (ram[ dC ← #1; d4 ← dC <<< pairSnd; d4 ← tmp₂ &&& d4; d4 ← tmp₂ ^^^ d4; d5 ← #0 ])
      (.branch (.eq d4 d5) saDel saSwap)))

open Reg in
/-- The step `.swapAuxIn G` for the gate `Reg.passVar` (`exec_swapAuxInCode`): the row of `G`
(`gateRowLoadCode`), its auxiliary argument by the auxiliary mask, then `saMain`. -/
def swapAuxInCode : Code .standard 32 :=
  .seq gateRowLoadCode (.branch (.lt tmp₁ dB) keepCode (.branch (.lt tmp₂ dB) keepCode (.seq saBits
    (.branch (.eq d7 dC) (.seq (ram[ argQ ← d5; pairSnd ← d6 ]) saMain)
      (.branch (.eq d8 dC) (.seq (ram[ argQ ← d6; pairSnd ← d5 ]) saMain) keepCode)))))

/-- The time bound of `swapAuxInCode` in the library's Word-RAM cost model: one affine
representation (`findAffineRepTime`) and `65 N + 14 E + 14 n + 210` further instructions. -/
@[expose] def swapAuxInTime (N E n : ℕ) : ℕ :=
  findAffineRepTime N E + 65 * N + 14 * E + 14 * n + 210

private theorem exec_saMain {w b N E n G a bb : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hv : x.regs Reg.passVar = G) (hq : x.regs Reg.argQ = a)
    (hs : x.regs Reg.pairSnd = bb) (htt : x.regs Reg.argD = (P.gateRows.getD G ⟨0, 0, 0⟩).tt)
    (hl : x.regs Reg.tmp₁ = (P.gateRows.getD G ⟨0, 0, 0⟩).left)
    (hr : x.regs Reg.tmp₂ = (P.gateRows.getD G ⟨0, 0, 0⟩).right) (hGN : G < N) (haN : a < N)
    (hbN : bb < N) (hsome : pAuxArgs P (P.gateRows.getD G ⟨0, 0, 0⟩) = some (a, bb))
    (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * N + E + N + 1)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w saMain x y (findAffineRepTime N E + 65 * N + 14 * E + 14 * n + 170) ∧
      Stored ⟨b, N, E, n⟩ (pSwapAuxIn N E G P) y.mem ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n ∧
      ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨row, hrow⟩ : ∃ r, P.gateRows.getD G ⟨0, 0, 0⟩ = r := ⟨_, rfl⟩
  rw [hrow] at htt hl hr hsome
  have hrl : RowLt N row := hrow ▸ hP.rowLt_getD G
  have hpar : Fits w P.params := Fits.mono hP.params_lt (by omega)
  have hfaux : Fits w P.aux := Fits.mono hP.aux_lt (by omega)
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hN2 : Fits w (N + 2) := (fits_self w).of_le hw
  refine WP.exists_execWithin ?_
  unfold saMain
  wram_exec *
  wram_call (exec_findAffineRepCode (b := b) (N := N) (E := E) (n := n) (a := a) (P := P))
      [show Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1) from
          haddr.of_le (by dsimp only [Layout.top]; omega),
        hI, hP.gateRows_length.le, hP.eqnRows_length, hP.phiRows_length.le, hk, hpar,
        hP.fits_eqn hw]
    with x₂ ⟨t₂, u₂, -, r₂, I₂, m₂⟩
  dsimp only [Layout.top] at m₂
  obtain ⟨rep, hrep⟩ : ∃ r, pFindAffineRep N E a P = r := ⟨_, rfl⟩
  rw [hrep] at t₂ u₂
  have hm2 : rep.2 < 2 ^ N := hrep ▸ pFindAffineRep_snd_lt N E a P
  have hfm : Fits w rep.2 := hm2.trans_le hNw
  have hb2 : Fits w (2 ^ bb) := (Nat.pow_lt_pow_right (by decide) hbN).trans_le hNw
  have hcl : Fits w (rep.2 ^^^ (rep.2 &&& 2 ^ bb)) := clearBit_lt hfm
  wram_exec * -split [Nat.one_shiftLeft]
  by_cases hcb : clearBit rep.2 bb = 0
  · -- the deletion of the gate as its literal
    set la := if rep.2 = 0 then rep.1.toNat else bb + 2
    set ln := if rep.2 = 0 then 0 else rep.1.toNat
    have hlaN : la < N + 2 := by have := Bool.toNat_le rep.1; dsimp only [la]; split_ifs <;> omega
    have hln1 : ln ≤ 1 := by have := Bool.toNat_le rep.1; dsimp only [ln]; split_ifs <;> omega
    have hcb' : rep.2 ^^^ (rep.2 &&& 2 ^ bb) = 0 := hcb
    wram_exec * -split [saDel, hcb']
    have hlit : ∀ z : Data 32, z.regs Reg.tmp₁ = rep.1.toNat → z.regs Reg.tmp₂ = rep.2 →
        z.regs Reg.pairSnd = bb → z.regs d5 = 0 →
        WP w (.branch (.eq Reg.tmp₂ d5) (ram[ Reg.argB ← Reg.tmp₁; Reg.argC ← #0 ])
          (ram[ dC ← #2; Reg.argB ← Reg.pairSnd + dC; Reg.argC ← Reg.tmp₁ ])) z fun y t =>
          t ≤ 5 ∧ y.regs Reg.argB = la ∧ y.regs Reg.argC = ln := by
      intro z ht₂ hu₂ hs₂ hz₅
      by_cases hm0 : rep.2 = 0 <;> wram_exec * [hm0] <;>
        exact ⟨by wram_simp; simp [la, hm0], by wram_simp; simp [ln, hm0]⟩
    wram_call hlit with x₄ t₄ ⟨ht₄, b₄, c₄⟩
    obtain ⟨g₁, g₂, g₃⟩ : GateRowAt (b + 5) G row x₂.mem :=
      hrow ▸ I₂.gateRow (by rw [hP.gateRows_length]; exact hGN)
    wram_exec *
    wram_call (exec_gatePass [row] (G := b + 5 + 3 * G) (v := a) (la := la) (ln := ln))
        [hln1, show b + 5 + (G + G + G) = b + 5 + 3 * G by omega,
          show Fits w (b + 5 + 3 * G + 3 * [row].length) from
            haddr.of_le (by simp only [List.length_singleton]; omega),
          show ∀ r ∈ [row], Fits w r.tt from fun _ hr' => by
            rw [List.mem_singleton.1 hr']; exact Fits.mono (w := 4) hrl.1 h4,
          show ∀ J < 1, GateRowAt (b + 5 + 3 * G) J ([row].getD J ⟨0, 0, 0⟩) x₄.mem from
            fun J hJ => by
              obtain rfl : J = 0 := by omega
              simpa only [GateRowAt, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero] using
                (⟨by mem_frame, by mem_frame, by mem_frame⟩ : GateRowAt (b + 5) G row x₄.mem)]
      with x₆ ⟨r₆, R₆, f₆⟩
    simp only [List.length_singleton] at R₆ f₆ ⊢
    obtain ⟨s₁, s₂, s₃⟩ := R₆ 0 (by omega)
    simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero] at s₁ s₂ s₃
    have hrl' : RowLt N (substRow a la ln row) := rowLt_substRow hrl hlaN
    obtain ⟨hl₁, hl₂⟩ := rowLit_lt hrl'
    wram_exec *
    wram_call (exec_rowLitCode_row (b := b) (N := N) (J := G) (r := substRow a la ln row))
        [show GateRowAt (b + 5) G (substRow a la ln row) x₆.mem from ⟨s₁, s₂, s₃⟩, hrl']
      with x₈ ⟨m₈, b₈, c₈, r₈⟩
    wram_exec * [show b + 5 + (G + G + G) = b + 5 + 3 * G by omega,
      show b + 5 + 3 * G + 1 + 1 = b + 5 + 3 * G + 2 by omega]
    wram_call (exec_deleteGateCode_of_codeOK (L := ⟨b, N, E, n⟩) (J := G)
        (la := (rowLit (substRow a la ln row)).1) (ln := (rowLit (substRow a la ln row)).2)
        (hP := hP))
        [hl₁, hl₂, show Fits w (Layout.phiAddr ⟨b, N, E, n⟩ 0) from
          haddr.of_le (by dsimp only [Layout.phiAddr]; omega)]
      with y ⟨Iy, ry, my⟩
    · dsimp only [Layout.phiAddr, Nat.add_zero] at my
      exact ⟨by omega,
        by simp only [pSwapAuxIn, hrow, hsome, hrep, hcb, ↓reduceIte]; exact Iy,
        by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩
    · convert I₂ using 1
      funext c
      simp only [Data.write_mem, Data.set_mem, m₈, Function.update_apply]
      split_ifs with c₃ c₂ c₁
      · exact c₃ ▸ g₃.symm
      · exact c₂ ▸ g₂.symm
      · exact c₁ ▸ g₁.symm
      · rw [f₆ c (by omega)]
        mem_frame
  · -- the exchange with an unpaired parameter
    have hcb' : rep.2 ^^^ (rep.2 &&& 2 ^ bb) ≠ 0 := hcb
    wram_exec * [saSwap, hcb', I₂.pairCount]
    wram_call (exec_pmLoop (N := N) P.pairs (R := b + 5 + 3 * N + E + n))
        [show b + (N + N + N) + 5 + E + n = b + 5 + 3 * N + E + n by omega,
          fun j hj => I₂.pair (k := j) hj, hP.pair_lt]
      with x₅ ⟨m₅, M₅, r₅⟩
    have hmp : rep.2 &&& P.params < 2 ^ N := Nat.lt_of_le_of_lt Nat.and_le_left hm2
    set W := (rep.2 &&& P.params) ^^^ ((rep.2 &&& P.params) &&& pairedMask P.pairs)
    have hfW : Fits w W :=
      (Nat.xor_lt_two_pow hmp (Nat.lt_of_le_of_lt Nat.and_le_left hmp)).trans_le hNw
    wram_exec * [I₂.params]
    wram_call (exec_otherBitCode (N := N) (W := W) (v := bb)) [hfW]
      with x₇ ⟨m₇, r₇, s₇⟩
    have hpred : (fun i => W.testBit i && i != bb) = (fun y => rep.2.testBit y && (y != bb) &&
        P.params.testBit y && !pPaired P y) := by
      funext y
      simp only [W, ← testBit_pairedMask, Nat.testBit_xor, Nat.testBit_and]
      grind
    rw [hpred] at s₇
    rcases hfind : (List.range N).find? (fun y => rep.2.testBit y && (y != bb) &&
        P.params.testBit y && !pPaired P y) with _ | yy
    · wram_exec * [hfind, Option.getD_none]
      wram_call (exec_keepCode (w := w) _)
      exact ⟨by omega,
        by
          simp only [pSwapAuxIn, hrow, hsome, hrep, hcb, ↓reduceIte, hfind]
          convert I₂ using 1
          mem_frame,
        by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩
    · have hyN : yy < N := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
      wram_exec * [hfind, Option.getD_some, show yy ≠ N by omega]
      wram_call (exec_swapWordCode (N := N) (x := yy) (Q := a) (rep := rep)) [hm2, hyN]
        with x₉ ⟨m₉, w₉, r₉⟩
      wram_call (exec_swapCode (L := ⟨b, N, E, n⟩) (x := yy) (Q := a))
          [hyN, swapWord_lt (x := yy) hm2 haN,
            show Fits w (Layout.phiAddr ⟨b, N, E, n⟩ n) from
              haddr.of_le (by dsimp only [Layout.phiAddr]; omega),
            I₂, hP.gateRows_length, hP.eqnRows_length, hP.phiRows_length, hpar, hfaux,
            hP.phiRow_lt]
        with y ⟨Iy, ry, my⟩
      dsimp only [Layout.phiAddr, Nat.add_zero] at my
      exact ⟨by omega,
        by
          simp only [pSwapAuxIn, hrow, hsome, hrep, hcb, ↓reduceIte, hfind]
          exact Iy,
        by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩

/-- **The step `.swapAuxIn G` on the memory image.** With the base address `L.base`, the name bound
`L.N`, the numbers `L.E` and `L.n` of equation words and parameter rows and a gate name `G < L.N` in
`Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and `Reg.passVar`, for the image of `P` at the
layout `L` with `CodeOK L.N L.E L.n P` and at most `L.N` pair records, `swapAuxInCode` turns the
image of `P` into the image of `pApplyStep L.N L.E P (.swapAuxIn G)` within
`swapAuxInTime L.N L.E L.n` instructions, at every width `w ≥ max 4 (L.N + 2)` at which the end
`Z + L.E + L.N + 1` of the scratch window of the oracle at `Z = L.pairAddr L.N 0` fits. It keeps
`Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`, and every cell below `L.base` or from
`Z + L.E + L.N + 1` on. -/
theorem exec_swapAuxInCode {w G : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (hv : x.regs Reg.passVar = G) (hGN : G < L.N) (h4 : 4 ≤ w)
    (hw : L.N + 2 ≤ w) (haddr : Fits w (L.pairAddr L.N 0 + L.E + L.N + 1))
    (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) (hk : P.pairs.length ≤ L.N) :
    ∃ y, ExecWithin w swapAuxInCode x y (swapAuxInTime L.N L.E L.n) ∧
      Stored L (pApplyStep L.N L.E P (.swapAuxIn G)) y.mem ∧
      y.regs Reg.base = L.base ∧ y.regs Reg.argN = L.N ∧ y.regs Reg.numE = L.E ∧
        y.regs Reg.numIn = L.n ∧
      ∀ c, (c < L.base ∨ L.pairAddr L.N 0 + L.E + L.N + 1 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  obtain ⟨row, hrow⟩ : ∃ r, P.gateRows.getD G ⟨0, 0, 0⟩ = r := ⟨_, rfl⟩
  have hrl : RowLt N row := hrow ▸ hP.rowLt_getD G
  refine WP.exists_execWithin ?_
  unfold swapAuxInCode
  wram_call (exec_gateRowLoadCode (L := ⟨b, N, E, n⟩) (r := row))
      [show Fits w (Layout.eqnAddr ⟨b, N, E, n⟩ 0) from
        haddr.of_le (by dsimp only [Layout.eqnAddr]; omega),
        hI, hP.gateRows_length, hrow, hrl]
    with x₁ ⟨m₁, t₁, l₁, r₁, d₁, k₁⟩
  by_cases hl2 : 2 ≤ row.left
  swap
  · wram_exec * [show row.left < 2 by omega]
    wram_call (exec_keepCode (w := w) _)
    exact ⟨by unfold swapAuxInTime; omega,
      by simp only [pApplyStep, pSwapAuxIn, hrow, pAuxArgs, hl2, false_and, ↓reduceIte]
         rwa [m₁],
      by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩
  by_cases hr2 : 2 ≤ row.right
  swap
  · wram_exec * [show ¬ row.left < 2 by omega, show row.right < 2 by omega]
    wram_call (exec_keepCode (w := w) _)
    exact ⟨by unfold swapAuxInTime; omega,
      by simp only [pApplyStep, pSwapAuxIn, hrow, pAuxArgs, hr2, and_false, ↓reduceIte]
         rwa [m₁],
      by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩
  have hfaux : Fits w P.aux := Fits.mono hP.aux_lt (by omega)
  have hN2 : Fits w (N + 2) := (fits_self w).of_le hw
  obtain ⟨-, hrl2, hrr2⟩ := hrl
  have hbt₁ := Bool.toNat_le (P.aux.testBit (row.left - 2))
  have hbt₂ := Bool.toNat_le (P.aux.testBit (row.right - 2))
  wram_exec * -split [saBits, show ¬ row.left < 2 by omega, show ¬ row.right < 2 by omega,
    hI.aux, Nat.shiftRight_and_one]
  by_cases ha₁ : P.aux.testBit (row.left - 2) = true
  · wram_exec * [ha₁]
    wram_call (exec_saMain (b := b) (N := N) (E := E) (n := n) (G := G)
        (a := row.left - 2) (bb := row.right - 2) (P := P))
        [hrow, show pAuxArgs P row = some (row.left - 2, row.right - 2) by
          simp only [pAuxArgs, hl2, hr2, and_self, ↓reduceIte, ha₁], hI, hP, hk]
      with y ⟨Iy, ry₁, ry₂, ry₃, ry₄, my⟩
    exact ⟨by unfold swapAuxInTime; omega, by simp only [pApplyStep]; exact Iy,
      ry₁, ry₂, ry₃, ry₄, by mem_frame⟩
  have ha₁' := Bool.eq_false_iff.mpr ha₁
  by_cases ha₂ : P.aux.testBit (row.right - 2) = true
  · wram_exec * [ha₁', ha₂]
    wram_call (exec_saMain (b := b) (N := N) (E := E) (n := n) (G := G)
        (a := row.right - 2) (bb := row.left - 2) (P := P))
        [hrow, show pAuxArgs P row = some (row.right - 2, row.left - 2) by
          simp only [pAuxArgs, hl2, hr2, and_self, ↓reduceIte, ha₁', ha₂, Bool.false_eq_true],
          hI, hP, hk]
      with y ⟨Iy, ry₁, ry₂, ry₃, ry₄, my⟩
    exact ⟨by unfold swapAuxInTime; omega, by simp only [pApplyStep]; exact Iy,
      ry₁, ry₂, ry₃, ry₄, by mem_frame⟩
  · have ha₂' := Bool.eq_false_iff.mpr ha₂
    wram_exec * [ha₁', ha₂']
    wram_call (exec_keepCode (w := w) _)
    exact ⟨by unfold swapAuxInTime; omega,
      by simp only [pApplyStep, pSwapAuxIn, hrow, pAuxArgs, hl2, hr2, and_self, ↓reduceIte,
           ha₁', ha₂', Bool.false_eq_true]
         convert hI using 1
         mem_frame,
      by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩

end Cslib.Algorithms.WordRAM.Refuter4n
