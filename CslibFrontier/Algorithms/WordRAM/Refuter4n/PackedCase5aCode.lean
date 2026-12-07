/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedSwapAuxCode
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Word-RAM code for Case 5a of the packed `4n - 9d` refuter

Standard-basis Word-RAM programs for the step `.andOnPair G p` (Case 5a) of the packed refuter
(`pApplyStep`) on the memory image `Stored` of a packed state with the bounds `CodeOK`, each with an
execution theorem in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every
instruction is charged). The execution theorems are stated for the image `Stored L P` at a layout
`L`, with the addresses of `Layout`. This file continues `PackedSwapAuxCode` (issue `#4322`,
Milestone 4); it claims no running time for the refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.andOnPairCode`, `andOnPairTime`: the step `.andOnPair G p`
  (Case 5a, `pAndOnPair`) on the image, a fixed `Code .standard 32`, and its instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_andOnPairCode`: `andOnPairCode` turns the image of `P` at
  `L` into the image of `pApplyStep L.N L.E P (.andOnPair G p)` within `andOnPairTime L.N L.E L.n k`
  instructions, using the cells `Z` to `Z + 10` past the room for `L.N` pair records as spill cells,
  `Z = L.top` (`Layout.top`, the first address past the image).

The dispatch on the step choice is not in this file.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n
open Reg (dA dB dC d4 d5 d6 d7 d8 d9)

/-! ### Case 5a -/

open Reg in
/-- The address `Z = top` (`Layout.top`) of the spill cells, into `Reg.eqnIdx`. -/
private def aoZ : Code .standard 32 := ram[ dA ← argN + argN; dA ← dA + argN; dA ← dA + argN;
  dA ← dA + argN; dA ← base + dA; dC ← #5; dA ← dA + dC; dA ← dA + numE; dA ← dA + numIn;
  eqnIdx ← dA ]

open Reg in
/-- Store the register `s` into the spill cell `Z + i`. -/
private def aoSt (i : ℕ) (s : Fin 32) : Code .standard 32 := ram[ dA ← #i; dA ← eqnIdx + dA;
  *dA ← s ]

open Reg in
/-- Load the spill cell `Z + i` into the register `d`. -/
private def aoLd (i : ℕ) (d : Fin 32) : Code .standard 32 := ram[ dA ← #i; dA ← eqnIdx + dA;
  d ← *dA ]

private theorem exec_aoSt {w Z i v : ℕ} (s : Fin 32) (z : Data 32) (hZ : z.regs Reg.eqnIdx = Z)
    (hs : z.regs s = v) (hsA : s ≠ dA) (hf : Fits w (Z + i)) :
    ∃ z', ExecWithin w (aoSt i s) z z' 3 ∧ z'.mem = Function.update z.mem (Z + i) v ∧
      ∀ j : Fin 32, j ≠ dA → z'.regs j = z.regs j := by
  have hi : Fits w i := hf.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [aoSt, hZ, hs, hi, hf, hsA]
  exact ⟨by wram_simp, fun j h₁ => by wram_simp⟩

private theorem exec_aoLd {w Z i v : ℕ} (d : Fin 32) (z : Data 32) (hZ : z.regs Reg.eqnIdx = Z)
    (hm : z.mem (Z + i) = v) (hf : Fits w (Z + i)) :
    ∃ z', ExecWithin w (aoLd i d) z z' 3 ∧ z'.mem = z.mem ∧ z'.regs d = v ∧
      ∀ j : Fin 32, j ≠ dA → j ≠ d → z'.regs j = z.regs j := by
  have hi : Fits w i := hf.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [aoLd, hZ, hm, hi, hf]
  exact ⟨by wram_simp, by wram_simp, fun j h₁ h₂ => by wram_simp⟩

/-- `Reg.argC ← #0`, in one instruction. -/
private theorem exec_argC0 {w : ℕ} (z : Data 32) :
    ∃ y, ExecWithin w (ram[ Reg.argC ← #0 ] : Code .standard 32) z y 1 ∧ y.mem = z.mem ∧
      y.regs Reg.argC = 0 ∧ ∀ r : Fin 32, r ≠ Reg.argC → y.regs r = z.regs r := by
  have h0 : Fits w 0 := fits_zero w
  refine WP.exists_execWithin ?_
  wram_exec [h0]
  exact ⟨rfl, by wram_simp, fun r h₁ => by
    fin_cases r <;> first | exact absurd rfl h₁ | wram_simp⟩

/-- The decoding of the candidate `q = Reg.tmp₂` of the pair search for `p = Reg.passVar`
(`pairCandArgsCode`, then `pairCandSelCode`): the partner `q / 8` in `Reg.pairFst`, the selected
bias bits in `Reg.argD` and `Reg.argA`, and the frame of `pairCandArgsCode` on the caller's bank. -/
private theorem exec_aoCand {w N E q p : ℕ} (z : Data 32) (hq : z.regs Reg.tmp₂ = q)
    (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E) (hv : z.regs Reg.passVar = p)
    (hfq : Fits w q) (hfNE : Fits w (N + E)) (h4 : 4 ≤ w) :
    ∃ z₁ z₂, ExecWithin w pairCandArgsCode z z₁ 14 ∧ ExecWithin w pairCandSelCode z₁ z₂ 7 ∧
      z₂.mem = z.mem ∧ z₂.regs Reg.pairFst = q / 8 ∧
      z₂.regs Reg.argD = (if q.testBit 2 && q / 8 != p then q.testBit 1 else q.testBit 0).toNat ∧
      z₂.regs Reg.argA = (if q.testBit 2 && q / 8 != p then q.testBit 0 else q.testBit 1).toNat ∧
      Set.EqOn z₂.regs z.regs (keptRegs pairCandArgsChanged) := by
  obtain ⟨z₁, e₁, m₁, d₄₁, f₁, D₁, A₁, d₇₁, d₈₁, -, -, -, -, r₁⟩ :=
    exec_pairCandArgsCode z hq rfl rfl hN hE hfq hfNE h4
  obtain ⟨z₂, e₂, m₂, D₂, A₂, r₂⟩ := exec_pairCandSelCode (w := w) z₁ d₄₁ d₇₁ d₈₁
    ((r₁ (x := Reg.passVar) (by decide)).trans hv) D₁ A₁
  have hs := r₂.mono (show keptRegs pairCandArgsChanged ⊆ keptRegs pairCandSelChanged 0 from by
    change ∀ i : Fin 32, i ∈ keptRegs pairCandArgsChanged → i ∈ keptRegs pairCandSelChanged 0
    decide)
  exact ⟨z₁, z₂, e₁, e₂, m₂.trans m₁, (r₂ (by decide)).trans f₁, D₂, A₂, hs.trans r₁⟩

open Reg in
/-- The literal of the spill cell `Z + j`: its code into `Reg.argB` and `0` into `Reg.argC`. -/
private def aoArgB (j : ℕ) : Code .standard 32 := .seq (aoLd j Reg.argB) (ram[ argC ← #0 ])

private theorem exec_aoArgB {w Z j v : ℕ} (z : Data 32) (hZ : z.regs Reg.eqnIdx = Z)
    (hv : z.mem (Z + j) = v) (hf : Fits w (Z + j)) :
    ∃ y, ExecWithin w (aoArgB j) z y 4 ∧ y.mem = z.mem ∧ y.regs Reg.argB = v ∧
      y.regs Reg.argC = 0 ∧
      ∀ r : Fin 32, 14 ≤ r.val → r ≠ Reg.argB → r ≠ Reg.argC → y.regs r = z.regs r := by
  obtain ⟨z₁, e₁, m₁, v₁, r₁⟩ := exec_aoLd Reg.argB z hZ hv hf
  obtain ⟨y, ey, my, cy, ry⟩ := exec_argC0 (w := w) z₁
  exact ⟨y, e₁.seq ey, my.trans m₁, (ry _ (by decide)).trans v₁, cy, fun r hr h₁ h₂ =>
    (ry r h₂).trans (r₁ r (by rintro rfl; exact absurd hr (by decide)) h₁)⟩

/-- Restrict the name in the spill cell `Z + i` to the argument code in the spill cell `Z + j`. -/
private def aoRestrict (i j : ℕ) : Code .standard 32 :=
  .seq (aoLd i Reg.passVar) (.seq (aoArgB j) restrictCode)

private theorem exec_aoRestrict {w b N E n Z G i j xv la : ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hZ : z.regs Reg.eqnIdx = Z) (hG : z.regs Reg.argQ = G)
    (hxi : z.mem (Z + i) = xv) (hlj : z.mem (Z + j) = la) (hxN : xv < N) (haN : la < N + 2)
    (h4 : 4 ≤ w) (hw : N + 2 ≤ w) (hfi : Fits w (Z + i)) (hfj : Fits w (Z + j))
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (aoRestrict i j) z y
        (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 100) ∧
      Stored ⟨b, N, E, n⟩ (P.restrictAvoid N xv la 0) y.mem ∧
      CodeOK N E n (P.restrictAvoid N xv la 0) ∧
      (∀ r : Fin 32, 14 ≤ r.val → r ∉ pairInSystemChanged → y.regs r = z.regs r) ∧
      y.regs Reg.eqnIdx = Z ∧ y.regs Reg.argQ = G ∧
      ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * P.pairs.length ≤ c) → y.mem c = z.mem c := by
  obtain ⟨z₁, e₁, m₁, v₁, r₁⟩ := exec_aoLd Reg.passVar z hZ hxi hfi
  obtain ⟨z₃, e₃, m₃, v₃, c₃, r₃⟩ := exec_aoArgB (v := la) z₁ (by regs_frame)
    (by rw [m₁]; exact hlj) hfj
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩) z₃
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) v₃ c₃ hxN
    haN (by omega) h4 hw haddr (by rw [m₃, m₁]; exact hI) hP
  dsimp only [Layout.pairAddr, Nat.add_zero] at ey Iy my
  refine ⟨y, (e₁.seq (e₃.seq ey)).mono (by omega), Iy,
    hP.restrictAvoid hxN haN (by omega : 0 ≤ 1), fun r hr hL => ?_,
    (ry (by decide)).trans (by regs_frame), (ry (by decide)).trans (by regs_frame),
    fun c hc => by rw [my c hc, m₃, m₁]⟩
  rw [(ry.mono (keptRegs_subset (B := pairInSystemChanged) (by decide)))
    ⟨hr, hL⟩, r₃ r hr, r₁ r] <;> rintro rfl <;>
    first | exact absurd hr (by decide) | exact hL (by decide)

open Reg in
/-- Delete the gate `Reg.argQ` as the constant in the spill cell `Z + j`. -/
private def aoDelGate (j : ℕ) : Code .standard 32 :=
  .seq (ram[ passVar ← argQ ]) (.seq (aoArgB j) deleteGateCode)

private theorem exec_aoDelGate {w b N E n Z j G c : ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hZ : z.regs Reg.eqnIdx = Z) (hG : z.regs Reg.argQ = G) (hcj : z.mem (Z + j) = c)
    (hGN : G < N) (hc : c ≤ 1) (h4 : 4 ≤ w) (hw : N + 2 ≤ w) (hfj : Fits w (Z + j))
    (haddr : Fits w (b + 5 + 3 * N + E)) (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (aoDelGate j) z y (37 * N + 14 * E + 65) ∧
      Stored ⟨b, N, E, n⟩ (P.deleteGate N G c 0) y.mem ∧
      (∀ r : Fin 32, 14 ≤ r.val → r ≠ Reg.passBase → r ≠ Reg.passLen → r ≠ Reg.passVar →
        r ≠ Reg.passWord → r ≠ Reg.argA → r ≠ Reg.argB → r ≠ Reg.argC → r ≠ Reg.argD →
        y.regs r = z.regs r) ∧
      ∀ c', (c' < b ∨ b + 5 + 3 * N + E ≤ c') → y.mem c' = z.mem c' := by
  obtain ⟨z₁, e₁, m₁, v₁, r₁⟩ := exec_copyReg (w := w) Reg.passVar Reg.argQ z hG
  obtain ⟨z₃, e₃, m₃, v₃, c₃, r₃⟩ := exec_aoArgB (v := c) z₁ (by regs_frame)
    (by rw [m₁]; exact hcj) hfj
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteGateCode_of_codeOK (L := ⟨b, N, E, n⟩) z₃
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) v₃ c₃ hGN (by omega)
    (by omega) h4 hw haddr (by rw [m₃, m₁]; exact hI) hP
  dsimp only [Layout.phiAddr, Nat.add_zero] at ey Iy my
  refine ⟨y, (e₁.seq (e₃.seq ey)).mono (by omega), Iy,
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, fun c' hc' => ?_⟩
  · rw [ry r hr h₁ h₂ h₄ h₅ h₆ h₈, r₃ r hr h₆ h₇, r₁ r h₃]
  · rw [my c' hc', m₃, m₁]

/-- Delete the constraint of the child code in the spill cell `Z + i`. -/
private def aoDelCon (i : ℕ) : Code .standard 32 := .seq (aoLd i Reg.tmp₁) deleteConstraintCode

private theorem exec_aoDelCon {w b N E n Z i K : ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hZ : z.regs Reg.eqnIdx = Z) (hKi : z.mem (Z + i) = K) (hKlt : K < N + E) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (hfi : Fits w (Z + i)) (haddr : Fits w (b + 5 + 3 * N + E))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (aoDelCon i) z y (deleteConstraintTime N E + 3) ∧
      Stored ⟨b, N, E, n⟩ (pDeleteConstraint N P (childOfCode N K)) y.mem ∧
      Set.EqOn y.regs z.regs (keptRegs (Reg.tmp₁ :: deleteConstraintChanged)) ∧
      ∀ c, (c < b ∨ b + 5 + 3 * N + E ≤ c) → y.mem c = z.mem c := by
  obtain ⟨z₁, e₁, m₁, v₁, r₁⟩ := exec_aoLd Reg.tmp₁ z hZ hKi hfi
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) z₁
    (by regs_frame) (by regs_frame) (by regs_frame) v₁ hKlt h4 hw haddr (by rw [m₁]; exact hI) hP
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
  refine ⟨y, (e₁.seq ey).mono (by omega), Iy, fun r hr => ?_, fun c hc => ?_⟩
  · rw [(ry.mono (keptRegs_subset (List.subset_cons_self Reg.tmp₁ deleteConstraintChanged))) hr,
      r₁ r (fun h => by subst h; exact absurd hr.1 (by decide))
        (fun h => by subst h; exact hr.2 List.mem_cons_self)]
  · rw [my c hc, m₁]

private theorem not_decide_toNat (a b : Bool) : (!decide (a = b)).toNat = a.toNat ^^^ b.toNat := by
  cases a <;> cases b <;> decide

open Reg in
/-- `rowOtherArg` of the row (`Reg.tmp₁`, `Reg.tmp₂`, with `2` in `dB`) and `p = d4`, into
`d5`. -/
private def aoOther : Code .standard 32 :=
  .branch (.lt tmp₁ dB) (ram[ d5 ← d4 ]) (.branch (.lt tmp₂ dB) (ram[ d5 ← d4 ])
    (ram[ d6 ← d4 + dB; if tmp₁ = d6 then [ d5 ← tmp₂ - dB ] else [ d5 ← tmp₁ - dB ] ]))

private theorem exec_aoOther {w N p : ℕ} {r : GateRow} (z : Data 32)
    (hl : z.regs Reg.tmp₁ = r.left) (hr : z.regs Reg.tmp₂ = r.right) (hB : z.regs dB = 2)
    (hp : z.regs d4 = p) (hrow : RowLt N r) (hpN : p < N) (hw : N + 2 ≤ w) :
    ∃ z', ExecWithin w aoOther z z' 8 ∧ z'.mem = z.mem ∧ z'.regs d5 = rowOtherArg r p ∧
      ∀ i : Fin 32, 14 ≤ i.val → z'.regs i = z.regs i := by
  obtain ⟨-, rl, rr⟩ := hrow
  have hN2 : Fits w (N + 2) := (fits_self w).of_le hw
  have f₁ : Fits w (p + 2) := hN2.of_le (by omega)
  have f₂ : Fits w p := hN2.of_le (by omega)
  -- the copy `d5 ← d4` of the two first branches
  obtain ⟨z', e', m', d', r₀⟩ := exec_copyReg (w := w) d5 d4 z hp
  have r' : ∀ i : Fin 32, 14 ≤ i.val → z'.regs i = z.regs i := fun i hi =>
    r₀ i (by rintro rfl; exact absurd hi (by decide))
  by_cases h₁ : r.left < 2
  · have hc : (Cond.lt Reg.tmp₁ dB).Holds z := by rw [Cond.holds_lt, hl, hB]; exact h₁
    refine ⟨z', (ExecWithin.branch_pos hc e').mono (by omega), m', ?_, r'⟩
    rw [d']; unfold rowOtherArg; split_ifs <;> omega
  have hc₁ : ¬ (Cond.lt Reg.tmp₁ dB).Holds z := by rw [Cond.holds_lt, hl, hB]; exact h₁
  by_cases h₂ : r.right < 2
  · have hc : (Cond.lt Reg.tmp₂ dB).Holds z := by rw [Cond.holds_lt, hr, hB]; exact h₂
    refine ⟨z', (ExecWithin.branch_neg hc₁ (ExecWithin.branch_pos hc e')).mono (by omega), m', ?_,
      r'⟩
    rw [d']; unfold rowOtherArg; split_ifs <;> omega
  have hc₂ : ¬ (Cond.lt Reg.tmp₂ dB).Holds z := by rw [Cond.holds_lt, hr, hB]; exact h₂
  have f₃ : Fits w (r.left - 2) := hN2.of_le (by omega)
  have f₄ : Fits w (r.right - 2) := hN2.of_le (by omega)
  have hl2 : 2 ≤ r.left := by omega
  have hr2 : 2 ≤ r.right := by omega
  obtain ⟨z', e', m', d', r'⟩ : ∃ y, ExecWithin w (ram[ d6 ← d4 + dB;
      if Reg.tmp₁ = d6 then [ d5 ← Reg.tmp₂ - dB ] else [ d5 ← Reg.tmp₁ - dB ] ] :
      Code .standard 32) z y 4 ∧ y.mem = z.mem ∧
      y.regs d5 = (if r.left = p + 2 then r.right - 2 else r.left - 2) ∧
      ∀ i : Fin 32, 14 ≤ i.val → y.regs i = z.regs i := by
    refine WP.exists_execWithin ?_
    by_cases hlp : r.left = p + 2 <;>
    · wram_exec [hp, hB, hl, hr, f₁, f₃, f₄, hlp, hl2, hr2]
      exact ⟨rfl, by wram_simp; simp [hlp], fun i hi => by
        repeat rw [Data.set_regs_of_ne (by rintro rfl; exact absurd hi (by decide))]⟩
  refine ⟨z', (ExecWithin.branch_neg hc₁ (ExecWithin.branch_neg hc₂ e')).mono (by omega), m', ?_,
    r'⟩
  rw [d']; unfold rowOtherArg; split_ifs <;> omega

open Reg in
/-- `rowFixArg` of the row (`Reg.argD`, `Reg.tmp₂`) at `w = d5`: the value into `d9`, the
constant into `d6`. -/
private def aoFix : Code .standard 32 := ram[
  d6 ← #2; d6 ← d5 + d6; d7 ← #1; d8 ← argD &&& d7; d9 ← #2; d9 ← argD >>> d9; d9 ← d9 &&& d7;
  if tmp₂ = d6 then [ d9 ← d8 ^^^ d9; d6 ← argD >>> d9; d6 ← d6 &&& d7 ]
  else [ d9 ← argD >>> d7; d9 ← d9 &&& d7; d9 ← d8 ^^^ d9; d6 ← d9 + d9; d6 ← argD >>> d6;
    d6 ← d6 &&& d7 ] ]

private theorem exec_aoFix {w N wv : ℕ} {r : GateRow} (z : Data 32)
    (htt : z.regs Reg.argD = r.tt) (hr : z.regs Reg.tmp₂ = r.right) (hw' : z.regs d5 = wv)
    (hwN : wv < N) (hrow : RowLt N r) (h4 : 4 ≤ w) (hw : N + 2 ≤ w) :
    ∃ z', ExecWithin w aoFix z z' 15 ∧ z'.mem = z.mem ∧
      z'.regs d9 = (rowFixArg r wv).1.toNat ∧ z'.regs d6 = (rowFixArg r wv).2.toNat ∧
      z'.regs d5 = wv ∧ ∀ i : Fin 32, 14 ≤ i.val → z'.regs i = z.regs i := by
  have hN2 : Fits w (N + 2) := (fits_self w).of_le hw
  have h15 : Fits w 15 := Fits.mono (by decide : 15 < 2 ^ 4) h4
  have h1 : Fits w 1 := h15.of_le (by omega)
  have h2 : Fits w 2 := h15.of_le (by omega)
  have hft : Fits w r.tt := h15.of_le (by have := hrow.1; omega)
  have hw2 : Fits w (wv + 2) := hN2.of_le (by omega)
  have hsr : ∀ k, Fits w (r.tt >>> k) := fun k =>
    hft.of_le (Nat.shiftRight_le _ _)
  have hbt : ∀ k, Fits w (r.tt.testBit k).toNat := fun k => h1.of_le (Bool.toNat_le _)
  have hq0 : r.tt &&& 1 = (r.tt.testBit 0).toNat := by simpa using Nat.shiftRight_and_one r.tt 0
  have hfa : Fits w (rowFixArg r wv).1.toNat := h1.of_le (Bool.toNat_le _)
  have hfc : Fits w (rowFixArg r wv).2.toNat := h1.of_le (Bool.toNat_le _)
  have hf2a : Fits w ((rowFixArg r wv).1.toNat + (rowFixArg r wv).1.toNat) :=
    h2.of_le (by have := Bool.toNat_le (rowFixArg r wv).1; omega)
  have hs₁ := hsr 1
  have hs₂ := hsr 2
  have hsa := hsr (rowFixArg r wv).1.toNat
  have hsa2 := hsr ((rowFixArg r wv).1.toNat + (rowFixArg r wv).1.toNat)
  have hb0 := hbt 0
  have hb1 := hbt 1
  have hb2 := hbt 2
  have hxor (k : ℕ) : Fits w ((r.tt.testBit 0).toNat ^^^ (r.tt.testBit k).toNat) :=
    Nat.xor_lt_two_pow (hbt 0) (hbt k)
  refine WP.exists_execWithin ?_
  unfold aoFix
  by_cases hrw : r.right = wv + 2
  case' pos =>
    have hbf : (r.tt.testBit 0).toNat ^^^ (r.tt.testBit 2).toNat = (rowFixArg r wv).1.toNat := by
      rw [rowFixArg, ite_eq_left hrw]; exact (not_decide_toNat _ _).symm
    have hcv : (r.tt.testBit (rowFixArg r wv).1.toNat).toNat = (rowFixArg r wv).2.toNat := by
      rw [rowFixArg, ite_eq_left hrw]; simp [idx]
    wram_exec [htt, hr, hw', hw2, h1, h2, hq0, hb0, hb2, hs₂, hxor 2, hbf, hsa,
      hbt (rowFixArg r wv).1.toNat, hcv, hfa, hfc, hrw, Nat.shiftRight_and_one]
  case' neg =>
    have hbf : (r.tt.testBit 0).toNat ^^^ (r.tt.testBit 1).toNat = (rowFixArg r wv).1.toNat := by
      rw [rowFixArg, ite_eq_right hrw]; exact (not_decide_toNat _ _).symm
    have hcv : (r.tt.testBit ((rowFixArg r wv).1.toNat + (rowFixArg r wv).1.toNat)).toNat =
        (rowFixArg r wv).2.toNat := by
      rw [rowFixArg, ite_eq_right hrw]; simp only [idx, Bool.toNat_false, Nat.add_zero, two_mul]
    wram_exec [htt, hr, hw', hw2, h1, h2, hq0, hb0, hb1, hb2, hs₁, hs₂, hxor 1, hbf, hsa2,
      hbt ((rowFixArg r wv).1.toNat + (rowFixArg r wv).1.toNat), hcv, hfa, hfc, hf2a, hrw,
      Nat.shiftRight_and_one]
  all_goals exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp; exact hw', fun i hi => by
    repeat rw [Data.set_regs_of_ne (by rintro rfl; exact absurd hi (by decide))]⟩

open Reg in
/-- The reader `K = (pFindReader N G P).getD 0` from `Reg.wT`, into `d4`. -/
private def aoK : Code .standard 32 := ram[ d4 ← #0;
  if wT = argN then [ d4 ← d4 ] else [ d4 ← wT ] ]

open Reg in
/-- The selected second child: `Hw'` (the first child `Reg.argC` of the partner of `w`, or `Hr`
if there is none) if `Hr` is the reader `K`, and `Hr` otherwise, into `d5`. -/
private def aoSel : Code .standard 32 :=
  .seq (aoLd 2 d6) (.seq (aoLd 9 d7) (ram[ dC ← argN + numE;
    if argC = dC then [ d8 ← d6 ] else [ d8 ← argC ];
    if d6 = d7 then [ d5 ← d8 ] else [ d5 ← d6 ] ]))

/-- The first write sequence of `pAndOnPairStep`: the partner of `p`, then `w`, fixed to their
biases, `G` deleted as its constant, and the first child `Hr` of the partner deleted. -/
private def aoA : Code .standard 32 :=
  .seq (aoRestrict 0 1) (.seq (aoRestrict 4 5) (.seq (aoDelGate 6) (aoDelCon 2)))

open Reg in
/-- The second write sequence of `pAndOnPairStep`: also the partner of `w` fixed, and the reader
`K` and the selected second child deleted. -/
private def aoC : Code .standard 32 :=
  .seq (aoRestrict 0 1) (.seq (aoRestrict 7 8) (.seq (aoRestrict 4 5) (.seq (aoDelGate 6)
    (.seq (aoLd 10 Reg.argQ) (.seq (aoDelCon 9) (.seq (ram[ tmp₁ ← argQ ])
      deleteConstraintCode))))))

open Reg in
/-- The case `bf ≠ q.bias w`: the partner of `w` and its bias, the reader, the first child of the
partner of `w`, the selected second child, then `aoC`. -/
private def aoC0 : Code .standard 32 :=
  .seq (aoSt 7 pairFst) (.seq (aoSt 8 argD) (.seq (ram[ argB ← argQ ]) (.seq readerCode
    (.seq aoK (.seq (aoSt 9 d4) (.seq (aoLd 7 Reg.argB) (.seq childrenCode (.seq aoSel
      (.seq (aoSt 10 d5) aoC)))))))))

open Reg in
/-- The pair of `w`: if there is one, its partner and the bias `q.bias w`, compared with the value
`bf` of `rowFixArg`. -/
private def ao4 : Code .standard 32 :=
  .seq pairCandArgsCode (.seq pairCandSelCode (.seq (aoLd 5 d4) (.branch (.eq argA d4) aoA aoC0)))

open Reg in
/-- The pair search of `w = d5`. -/
private def ao3 : Code .standard 32 :=
  .seq (ram[ passVar ← d5; argB ← d5 ]) (.seq pairSearchCode (.seq pairCandSaveCode
    (.branch (.lt tmp₂ dA) ao4 aoA)))

open Reg in
/-- The row of `G = Reg.argQ`, `w = rowOtherArg`, `rowFixArg`, spilled. -/
private def ao2 : Code .standard 32 :=
  .seq (aoSt 2 argC) (.seq (aoSt 3 passVar) (.seq (ram[ passVar ← argQ ]) (.seq gateRowLoadCode
    (.seq (aoLd 3 d4) (.seq aoOther (.seq aoFix (.seq (aoSt 4 d5) (.seq (aoSt 5 d9)
      (.seq (aoSt 6 d6) ao3)))))))))

open Reg in
/-- The partner of `p` and its bias, spilled, and the first child `Hr` of the partner. -/
private def ao1 : Code .standard 32 :=
  .seq pairCandArgsCode (.seq pairCandSelCode (.seq (aoSt 0 pairFst) (.seq (aoSt 1 argD)
    (.seq (ram[ argB ← pairFst ]) (.seq childrenCode (.seq (ram[ dC ← argN + numE ])
      (.branch (.eq argC dC) keepCode ao2)))))))

open Reg in
/-- Case 5a, the step `.andOnPair G p` for the parameter `Reg.passVar` and the gate `Reg.argQ`
(`exec_andOnPairCode`): the values of `pAndOnPair` (the pair of `p`, the first child of its
partner, `w = rowOtherArg`, `rowFixArg`, the pair of `w`, the reader, the first child of the
partner of `w`) read first and spilled to the cells from `Z = top` (`Layout.top`) on
(address in `Reg.eqnIdx`), then one of the two write sequences of `pAndOnPairStep`. -/
def andOnPairCode : Code .standard 32 := .seq aoZ (pairLookupCode ao1)

/-- The time bound of `andOnPairCode` in the library's Word-RAM cost model, for `k` pair
records. -/
@[expose] def andOnPairTime (N E n k : ℕ) : ℕ :=
  2 * (8 * N * (12 * k + 32)) + 122 * (N + E) + 310 * N + 98 * E + 42 * n + 60 * k + 1000

private theorem pairs_length_restrictAvoid (N x la ln : ℕ) (P : PackedState) :
    (P.restrictAvoid N x la ln).pairs.length ≤ P.pairs.length :=
  List.length_filter_le _ _

/-- The chain shared by the two write sequences, before any continuation `C`: the name in the
spill cell `Z + i` fixed to the code in the cell `Z + j`, then `w` (cells `Z + 4`, `Z + 5`) fixed
to its value, then `G` deleted as the constant in the cell `Z + 6`. -/
private theorem exec_aoFixDel {w b N E n Z G i j xv la wv bf c : ℕ} {P : PackedState}
    (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hZ : z.regs Reg.eqnIdx = Z)
    (hZv : Z = b + 5 + 3 * N + E + n + 2 * N) (hG : z.regs Reg.argQ = G)
    (si : z.mem (Z + i) = xv) (sj : z.mem (Z + j) = la) (s₄ : z.mem (Z + 4) = wv)
    (s₅ : z.mem (Z + 5) = bf) (s₆ : z.mem (Z + 6) = c) (hi : i ≤ 10) (hj : j ≤ 10)
    (hxv : xv < N) (hla : la ≤ 1) (hwv : wv < N) (hbf : bf ≤ 1) (hGN : G < N) (hc : c ≤ 1)
    (h4 : 4 ≤ w) (hw : N + 2 ≤ w) (haddr : Fits w (Z + 11))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, (∀ {C : Code .standard 32} {y' : Data 32} {T : ℕ}, ExecWithin w C y y' T →
        ExecWithin w (.seq (aoRestrict i j) (.seq (aoRestrict 4 5) (.seq (aoDelGate 6) C))) z y'
          (2 * (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 100) +
            (37 * N + 14 * E + 65) + T)) ∧
      Stored ⟨b, N, E, n⟩ (((P.restrictAvoid N xv la 0).restrictAvoid N wv bf 0).deleteGate N G c 0)
        y.mem ∧
      CodeOK N E n (((P.restrictAvoid N xv la 0).restrictAvoid N wv bf 0).deleteGate N G c 0) ∧
      (∀ r : Fin 32, 14 ≤ r.val → r ∉ pairInSystemChanged → y.regs r = z.regs r) ∧
      y.regs Reg.eqnIdx = Z ∧
      ∀ c', (c' < b ∨ Z ≤ c') → y.mem c' = z.mem c' := by
  have hk₁ := pairs_length_restrictAvoid N xv la 0 P
  obtain ⟨y₁, e₁, I₁, hP₁, K₁, hZ₁, hG₁, f₁⟩ := exec_aoRestrict (i := i) (j := j) (xv := xv)
    (la := la) z hb hN hE hn hZ hG si sj hxv (by omega) h4 hw (haddr.of_le (by omega))
    (haddr.of_le (by omega)) (haddr.of_le (by omega)) hI hP
  have hk₂ := pairs_length_restrictAvoid N wv bf 0 (P.restrictAvoid N xv la 0)
  obtain ⟨hb₁, hN₁, hE₁, hn₁⟩ := layoutRegs_of_frame K₁ hb hN hE hn
  obtain ⟨y₂, e₂, I₂, hP₂, k₂, hZ₂, hG₂, f₂⟩ := exec_aoRestrict (i := 4) (j := 5) (xv := wv)
    (la := bf) y₁ hb₁ hN₁ hE₁ hn₁ hZ₁ hG₁
    (by rw [f₁ (Z + 4) (.inr (by omega))]; exact s₄)
    (by rw [f₁ (Z + 5) (.inr (by omega))]; exact s₅) hwv
    (by omega) h4 hw (haddr.of_le (by omega)) (haddr.of_le (by omega)) (haddr.of_le (by omega))
    I₁ hP₁
  have K₂ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y₂.regs i = z.regs i :=
    fun i hi hL => (k₂ i hi hL).trans (K₁ i hi hL)
  have hf₂ : ∀ c', (c' < b ∨ Z ≤ c') → y₂.mem c' = z.mem c' := fun c' hc' => by
    rw [f₂ c' (by omega), f₁ c' (by omega)]
  obtain ⟨hb₂, hN₂, hE₂, -⟩ := layoutRegs_of_frame K₂ hb hN hE hn
  obtain ⟨y₃, e₃, I₃, r₃, f₃⟩ := exec_aoDelGate (j := 6) (c := c) y₂ hb₂ hN₂ hE₂ hZ₂ hG₂
    (by rw [hf₂ (Z + 6) (.inr (by omega))]; exact s₆) hGN hc h4 hw (haddr.of_le (by omega))
    (haddr.of_le (by omega)) I₂ hP₂
  have hP₃ := hP₂.deleteGate hGN (by omega : c < N + 2) (by omega : 0 ≤ 1)
  have K₃ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y₃.regs i = z.regs i := by
    intro i hi hL
    rw [r₃ i hi] <;> first | exact K₂ i hi hL | (rintro rfl; exact hL (by decide))
  have hZ₃ : y₃.regs Reg.eqnIdx = Z := by regs_frame
  have hf₃ : ∀ c', (c' < b ∨ Z ≤ c') → y₃.mem c' = z.mem c' := fun c' hc' => by
    rw [f₃ c' (by omega), hf₂ c' hc']
  exact ⟨y₃, fun h => (e₁.seq (e₂.seq (e₃.seq h))).mono (by omega), I₃, hP₃, K₃, hZ₃, hf₃⟩

/-- The first write sequence, from a state with the spill cells `Z`, `Z + 1` (the partner of `p`
and its bias), `Z + 2` (the code of a child `Hr` of some name `p₀`) and `Z + 4` to `Z + 6`
(`w`, its value, the constant of `G`) set: the image of the result, the registers kept, and the
cells kept (those below `b` or from `Z` on). -/
private theorem exec_aoA {w b N E n Z G p₀ p₂ pb wv bf c : ℕ} {Hr : ℕ ⊕ ℕ} {P : PackedState}
    (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hZ : z.regs Reg.eqnIdx = Z)
    (hZv : Z = b + 5 + 3 * N + E + n + 2 * N) (hG : z.regs Reg.argQ = G)
    (s₀ : z.mem (Z + 0) = p₂) (s₁ : z.mem (Z + 1) = pb) (s₂ : z.mem (Z + 2) = childCode N Hr)
    (s₄ : z.mem (Z + 4) = wv) (s₅ : z.mem (Z + 5) = bf) (s₆ : z.mem (Z + 6) = c)
    (hp₂ : p₂ < N) (hpb : pb ≤ 1) (hwv : wv < N) (hbf : bf ≤ 1) (hGN : G < N) (hc : c ≤ 1)
    (hmr : Hr ∈ pGetChildren N E p₀ P) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (Z + 11))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w aoA z y (2 * (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 100) +
        (37 * N + 14 * E + 65) + (deleteConstraintTime N E + 3)) ∧
      Stored ⟨b, N, E, n⟩ (pDeleteConstraint N (((P.restrictAvoid N p₂ pb 0).restrictAvoid N wv bf
        0).deleteGate N G c 0) Hr) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = z.regs i) ∧
      ∀ c', (c' < b ∨ Z ≤ c') → y.mem c' = z.mem c' := by
  obtain ⟨y₃, hex, I₃, hP₃, K₃, hZ₃, hf₃⟩ := exec_aoFixDel (i := 0) (j := 1) z hb hN hE hn hZ hZv
    hG s₀ s₁ s₄ s₅ s₆ (by decide) (by decide) hp₂ hpb hwv hbf hGN hc h4 hw haddr hI hP hk
  obtain ⟨hb₃, hN₃, hE₃, -⟩ := layoutRegs_of_frame K₃ hb hN hE hn
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_aoDelCon (i := 2) (K := childCode N Hr) y₃ hb₃ hN₃ hE₃ hZ₃
    (by rw [hf₃ (Z + 2) (.inr (by omega))]; exact s₂) (childCode_lt hmr) h4 hw
    (haddr.of_le (by omega)) (haddr.of_le (by omega)) I₃ hP₃
  rw [childOfCode_childCode hmr] at Iy
  refine ⟨y, (hex ey).mono (by omega), Iy, fun i hi hL => ?_, fun c' hc' => ?_⟩
  · exact ((ry.mono (keptRegs_subset (B := pairInSystemChanged) (by decide))) ⟨hi, hL⟩).trans
      (K₃ i hi hL)
  · rw [my c' (by omega), hf₃ c' hc']

/-- The second write sequence, from a state with the spill cells `Z`, `Z + 1`, `Z + 4` to `Z + 6`
as for `exec_aoA`, and `Z + 7`, `Z + 8` (the partner of `w` and its bias), `Z + 9` (the reader
`K`, a gate name) and `Z + 10` (the code of the selected second child) set. -/
private theorem exec_aoC {w b N E n Z G p₂ pb wv bf c qp qpb K sel : ℕ} {P : PackedState}
    (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hZ : z.regs Reg.eqnIdx = Z)
    (hZv : Z = b + 5 + 3 * N + E + n + 2 * N) (hG : z.regs Reg.argQ = G)
    (s₀ : z.mem (Z + 0) = p₂) (s₁ : z.mem (Z + 1) = pb) (s₄ : z.mem (Z + 4) = wv)
    (s₅ : z.mem (Z + 5) = bf) (s₆ : z.mem (Z + 6) = c) (s₇ : z.mem (Z + 7) = qp)
    (s₈ : z.mem (Z + 8) = qpb) (s₉ : z.mem (Z + 9) = K) (s₁₀ : z.mem (Z + 10) = sel)
    (hp₂ : p₂ < N) (hpb : pb ≤ 1) (hwv : wv < N) (hbf : bf ≤ 1) (hqp : qp < N) (hqpb : qpb ≤ 1)
    (hGN : G < N) (hc : c ≤ 1) (hK : K < N) (hsel : sel < N + E) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w)
    (haddr : Fits w (Z + 11)) (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P)
    (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w aoC z y (3 * (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 100) +
        (37 * N + 14 * E + 65) + 3 + (deleteConstraintTime N E + 3) + 1 +
        deleteConstraintTime N E) ∧
      Stored ⟨b, N, E, n⟩ (pDeleteConstraint N (pDeleteConstraint N ((((P.restrictAvoid N p₂ pb 0)
        |>.restrictAvoid N qp qpb 0) |>.restrictAvoid N wv bf 0).deleteGate N G c 0)
        (.inl K)) (childOfCode N sel)) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = z.regs i) ∧
      ∀ c', (c' < b ∨ Z ≤ c') → y.mem c' = z.mem c' := by
  have hk₁ := pairs_length_restrictAvoid N p₂ pb 0 P
  obtain ⟨y₁, e₁, I₁, hP₁, K₁, hZ₁, hG₁, f₁⟩ := exec_aoRestrict (i := 0) (j := 1) (xv := p₂)
    (la := pb) z hb hN hE hn hZ hG s₀ s₁ hp₂ (by omega) h4 hw (haddr.of_le (by omega))
    (haddr.of_le (by omega)) (haddr.of_le (by omega)) hI hP
  have hf₁ : ∀ c', (c' < b ∨ Z ≤ c') → y₁.mem c' = z.mem c' := fun c' hc' =>
    f₁ c' (by omega)
  -- the partner of `w`, then `w` and the gate
  obtain ⟨hb₁, hN₁, hE₁, hn₁⟩ := layoutRegs_of_frame K₁ hb hN hE hn
  obtain ⟨y₄, hex, I₄, hP₄, k₄, hZ₄, f₄⟩ := exec_aoFixDel (i := 7) (j := 8) (xv := qp)
    (la := qpb) y₁ hb₁ hN₁ hE₁ hn₁ hZ₁ hZv hG₁
    (by rw [hf₁ (Z + 7) (.inr (by omega))]; exact s₇)
    (by rw [hf₁ (Z + 8) (.inr (by omega))]; exact s₈)
    (by rw [hf₁ (Z + 4) (.inr (by omega))]; exact s₄)
    (by rw [hf₁ (Z + 5) (.inr (by omega))]; exact s₅)
    (by rw [hf₁ (Z + 6) (.inr (by omega))]; exact s₆) (by decide) (by decide) hqp hqpb hwv hbf
    hGN hc h4 hw haddr I₁ hP₁ (by omega)
  have K₄ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y₄.regs i = z.regs i :=
    fun i hi hL => (k₄ i hi hL).trans (K₁ i hi hL)
  have hf₄ : ∀ c', (c' < b ∨ Z ≤ c') → y₄.mem c' = z.mem c' := fun c' hc' =>
    (f₄ c' hc').trans (hf₁ c' hc')
  -- the selected child into `Reg.argQ`, then the reader
  obtain ⟨y₅, e₅, m₅, q₅, r₅⟩ := exec_aoLd (v := sel) Reg.argQ y₄ hZ₄
    (by rw [hf₄ (Z + 10) (.inr (by omega))]; exact s₁₀) (haddr.of_le (by omega))
  have K₅ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y₅.regs i = z.regs i :=
    fun i hi hL => (r₅ i (fun h => by subst h; exact absurd hi (by decide))
      (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₄ i hi hL)
  obtain ⟨hb₅, hN₅, hE₅, -⟩ := layoutRegs_of_frame K₅ hb hN hE hn
  obtain ⟨y₆, e₆, I₆, r₆, f₆⟩ := exec_aoDelCon (i := 9) (K := K) y₅ hb₅ hN₅ hE₅ (by regs_frame)
    (by rw [m₅, hf₄ (Z + 9) (.inr (by omega))]; exact s₉) (by omega) h4 hw
    (haddr.of_le (by omega)) (haddr.of_le (by omega)) (by rw [m₅]; exact I₄) hP₄
  have hKd : childOfCode N K = .inl K := by simp [childOfCode, hK]
  rw [hKd] at I₆
  have hP₅ := hP₄.pDeleteConstraint (c := .inl K) (fun J hJ => by cases hJ; exact hK)
  have K₆ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y₆.regs i = z.regs i := by
    intro i hi hL
    exact ((r₆.mono (keptRegs_subset (B := pairInSystemChanged) (by decide))) ⟨hi, hL⟩).trans
      (K₅ i hi hL)
  obtain ⟨y₇, e₇, m₇, t₇, r₇⟩ := exec_copyReg (w := w) (v := sel) Reg.tmp₁ Reg.argQ y₆
    ((r₆ (by decide)).trans q₅)
  have K₇ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y₇.regs i = z.regs i :=
    fun i hi hL => (r₇ i (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₆ i hi hL)
  obtain ⟨hb₇, hN₇, hE₇, -⟩ := layoutRegs_of_frame K₇ hb hN hE hn
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) y₇
    hb₇ hN₇ hE₇ t₇ hsel h4 hw
    (haddr.of_le (by dsimp only [Layout.phiAddr]; omega))
    (by rw [m₇]; exact I₆) hP₅
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
  refine ⟨y, (e₁.seq (hex (e₅.seq (e₆.seq (e₇.seq ey))))).mono
    (by unfold deleteConstraintTime; omega), Iy, fun i hi hL => ?_, fun c' hc' => ?_⟩
  · exact ((ry.mono (keptRegs_subset (B := pairInSystemChanged) (by decide)))
    ⟨hi, hL⟩).trans (K₇ i hi hL)
  · have hc'E : c' < b ∨ b + 5 + 3 * N + E ≤ c' := hc'.imp_right fun h => by omega
    rw [my c' hc'E, m₇, f₆ c' hc'E, m₅, hf₄ c' hc']

private theorem exec_aoK {w N : ℕ} {R : Option ℕ} (z : Data 32)
    (hs : z.regs Reg.wT = R.getD N) (hN : z.regs Reg.argN = N)
    (hR : ∀ K, R = some K → K < N) (hfN : Fits w N) :
    ∃ z', ExecWithin w aoK z z' 4 ∧ z'.mem = z.mem ∧ z'.regs d4 = R.getD 0 ∧
      ∀ i : Fin 32, i ≠ d4 → z'.regs i = z.regs i := by
  have h0 : Fits w 0 := fits_zero w
  refine WP.exists_execWithin ?_
  unfold aoK
  cases R with
  | none =>
    have hs' : z.regs Reg.wT = N := hs
    wram_exec [hs', hN, h0]
    exact ⟨rfl, by wram_simp; rfl, fun i h₁ => by wram_simp [h₁]⟩
  | some K =>
    have hK := hR K rfl
    have hs' : z.regs Reg.wT = K := hs
    have hKN : K ≠ N := by omega
    have hfK : Fits w K := hfN.of_le (by omega)
    wram_exec [hs', hN, h0, hKN, hfK]
    exact ⟨rfl, by wram_simp; rfl, fun i h₁ => by wram_simp [h₁]⟩

private theorem exec_aoSel {w N E Z Hc K Hw : ℕ} (z : Data 32) (hZ : z.regs Reg.eqnIdx = Z)
    (s₂ : z.mem (Z + 2) = Hc) (s₉ : z.mem (Z + 9) = K) (hC : z.regs Reg.argC = Hw)
    (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E) (hfNE : Fits w (N + E))
    (hf₂ : Fits w (Z + 2)) (hf₉ : Fits w (Z + 9)) :
    ∃ z', ExecWithin w aoSel z z' 13 ∧ z'.mem = z.mem ∧
      z'.regs d5 = (if Hc = K then (if Hw = N + E then Hc else Hw) else Hc) ∧
      ∀ i : Fin 32, 14 ≤ i.val → z'.regs i = z.regs i := by
  obtain ⟨z₁, e₁, m₁, v₁, r₁⟩ := exec_aoLd (v := Hc) d6 z hZ s₂ hf₂
  obtain ⟨z₂, e₂, m₂, v₂, r₂⟩ := exec_aoLd (v := K) d7 z₁ (by regs_frame)
    (by rw [m₁]; exact s₉) hf₉
  have hC₂ : z₂.regs Reg.argC = Hw := by regs_frame
  have hN₂ : z₂.regs Reg.argN = N := by regs_frame
  have hE₂ : z₂.regs Reg.numE = E := by regs_frame
  have h6 : z₂.regs d6 = Hc := by regs_frame
  obtain ⟨z₃, e₃, m₃, v₃, r₃⟩ : ∃ y, ExecWithin w (ram[ dC ← Reg.argN + Reg.numE;
      if Reg.argC = dC then [ d8 ← d6 ] else [ d8 ← Reg.argC ];
      if d6 = d7 then [ d5 ← d8 ] else [ d5 ← d6 ] ] : Code .standard 32) z₂ y 7 ∧
      y.mem = z₂.mem ∧ y.regs d5 = (if Hc = K then (if Hw = N + E then Hc else Hw) else Hc) ∧
      ∀ i : Fin 32, 14 ≤ i.val → y.regs i = z₂.regs i := by
    refine WP.exists_execWithin ?_
    by_cases h₁ : Hw = N + E <;> by_cases h₂ : Hc = K
    all_goals
      wram_exec [hC₂, hN₂, hE₂, h6, v₂, hfNE, h₁, h₂]
      exact ⟨rfl, by first | (wram_simp; done) | (wram_simp; simp [h₁, h₂]), fun i hi => by
        repeat rw [Data.set_regs_of_ne (by rintro rfl; exact absurd hi (by decide))]⟩
  refine ⟨z₃, (e₁.seq (e₂.seq e₃)).mono (by omega), by rw [m₃, m₂, m₁], v₃, fun i hi => ?_⟩
  rw [r₃ i hi, r₂ i (fun h => by subst h; exact absurd hi (by decide))
      (fun h => by subst h; exact absurd hi (by decide)),
    r₁ i (fun h => by subst h; exact absurd hi (by decide))
      (fun h => by subst h; exact absurd hi (by decide))]

/-- The second child code selected in `aoC0` (`aoSel`): the code of the child `Hr`, unless it is
the reader `K`, in which case the code of the first child of `qp` if it has one. -/
private def aoSelCode (N E K qp : ℕ) (Hr : ℕ ⊕ ℕ) (P : PackedState) : ℕ :=
  if childCode N Hr = K then
    (if (((pGetChildren N E qp P).map (childCode N)).head?).getD (N + E) = N + E then
      childCode N Hr else (((pGetChildren N E qp P).map (childCode N)).head?).getD (N + E))
  else childCode N Hr

/-- `aoSelCode` is a child code, and it decodes to the second child of `pAndOnPairStep`. -/
private theorem aoSelCode_spec {N E p₀ K qp : ℕ} {Hr : ℕ ⊕ ℕ} {P : PackedState}
    (hmr : Hr ∈ pGetChildren N E p₀ P) (hK : K < N) :
    aoSelCode N E K qp Hr P < N + E ∧ childOfCode N (aoSelCode N E K qp Hr P) =
      if Hr = .inl K then (pGetChildren N E qp P).headD Hr else Hr := by
  have hlr := childCode_lt hmr
  have hcK : childCode N Hr = K ↔ Hr = .inl K := by
    cases Hr with
    | inl J => simp [childCode]
    | inr e => simp only [childCode, reduceCtorEq, iff_false]; omega
  unfold aoSelCode
  by_cases h : Hr = .inl K
  · rw [ite_eq_left (hcK.2 h), ite_eq_left h]
    rcases hL₂ : pGetChildren N E qp P with _ | ⟨H', L'⟩
    · simp only [List.map_nil, List.head?_nil, Option.getD_none, ↓reduceIte, List.headD_nil]
      exact ⟨hlr, childOfCode_childCode hmr⟩
    · have hm' : H' ∈ pGetChildren N E qp P := by rw [hL₂]; simp
      have := childCode_lt hm'
      simp only [List.map_cons, List.head?_cons, Option.getD_some, List.headD_cons]
      rw [ite_eq_right (by omega)]
      exact ⟨this, childOfCode_childCode hm'⟩
  · rw [ite_eq_right (fun h' => h (hcK.1 h')), ite_eq_right h]
    exact ⟨hlr, childOfCode_childCode hmr⟩

/-- Spill two registers into consecutive spill slots `Z + i`, `Z + (i + 1)` and copy `src` into
`dst`, preserving `Stored` and every cell outside `[Z, Z + 11)`. -/
private theorem exec_aoSt₂Copy {w b N E n Z i v₁ v₂ v₃ : ℕ} {P : PackedState}
    (r₁ r₂ dst src : Fin 32) (z : Data 32)
    (hZ : z.regs Reg.eqnIdx = Z) (hZv : b + 5 + 3 * N + E + n + 2 * N = Z)
    (h₁ : z.regs r₁ = v₁) (h₂ : z.regs r₂ = v₂) (h₃ : z.regs src = v₃)
    (hn₁ : r₁ ≠ dA) (hn₂ : r₂ ≠ dA) (hn₃ : src ≠ dA) (hi : i + 1 < 11) (haddr : Fits w (Z + 11))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, (∀ {C : Code .standard 32} {y' : Data 32} {T : ℕ}, ExecWithin w C y y' T →
        ExecWithin w (.seq (aoSt i r₁) (.seq (aoSt (i + 1) r₂) (.seq (ram[ dst ← src ]) C))) z y'
          (T + 7)) ∧
      y.mem = Function.update (Function.update z.mem (Z + i) v₁) (Z + (i + 1)) v₂ ∧
      y.regs dst = v₃ ∧
      (∀ r : Fin 32, r ≠ dA → r ≠ dst → y.regs r = z.regs r) ∧
      (∀ c, (c < Z ∨ Z + 11 ≤ c) → y.mem c = z.mem c) ∧
      Stored ⟨b, N, E, n⟩ P y.mem := by
  obtain ⟨x₁, e₁, m₁, rx₁⟩ := exec_aoSt (i := i) r₁ z hZ h₁ hn₁ (haddr.of_le (by omega))
  obtain ⟨x₂, e₂, m₂, rx₂⟩ := exec_aoSt (i := i + 1) (Z := Z) (v := v₂) r₂ x₁
    (rx₁ Reg.eqnIdx (by decide) ▸ hZ) ((rx₁ _ hn₂).trans h₂) hn₂ (haddr.of_le (by omega))
  obtain ⟨x₃, e₃, m₃, v₃', rx₃⟩ := exec_copyReg (w := w) (v := v₃) dst src x₂
    ((rx₂ _ hn₃).trans ((rx₁ _ hn₃).trans h₃))
  have hM : x₃.mem = Function.update (Function.update z.mem (Z + i) v₁) (Z + (i + 1)) v₂ := by
    rw [m₃, m₂, m₁]
  have hm : ∀ c, (c < Z ∨ Z + 11 ≤ c) → x₃.mem c = z.mem c := fun c hc => by
    rw [hM, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  exact ⟨x₃, fun eC => (e₁.seq (e₂.seq (e₃.seq eC))).mono (by omega), hM, v₃',
    fun r hr₁ hr₂ => (rx₃ r hr₂).trans ((rx₂ r hr₁).trans (rx₁ r hr₁)), hm,
    hI.of_eq_below_of_codeOK hP hk fun c hc =>
      hm c (.inl (by dsimp only [Layout.top] at hc; omega))⟩

/-- The case `bf ≠ q.bias w` (`aoC0`), from a state with the partner `qp` of `w` and its bias in
`Reg.pairFst` and `Reg.argD` and the spill cells `Z`, `Z + 1`, `Z + 2` (the code of a child `Hr`
of some name `p₀`), `Z + 4` to `Z + 6` set: the reader and the selected second child are
computed and spilled, then the second write sequence runs. The image of the result, the
registers kept, and the cells kept. -/
private theorem exec_aoC0 {w b N E n Z G p₀ p₂ pb wv bf cv qp qpb : ℕ} {Hr : ℕ ⊕ ℕ}
    {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hZ : z.regs Reg.eqnIdx = Z)
    (hZv : b + 5 + 3 * N + E + n + 2 * N = Z) (hG : z.regs Reg.argQ = G)
    (hpf : z.regs Reg.pairFst = qp) (hD : z.regs Reg.argD = qpb)
    (t₀ : z.mem (Z + 0) = p₂) (t₁ : z.mem (Z + 1) = pb) (t₂ : z.mem (Z + 2) = childCode N Hr)
    (t₄ : z.mem (Z + 4) = wv) (t₅ : z.mem (Z + 5) = bf) (t₆ : z.mem (Z + 6) = cv)
    (hp₂ : p₂ < N) (hpb : pb ≤ 1) (hwv : wv < N) (hbf : bf ≤ 1) (hcv : cv ≤ 1) (hqp : qp < N)
    (hqpb : qpb ≤ 1) (hGN : G < N) (hmr : Hr ∈ pGetChildren N E p₀ P)
    (h4 : 4 ≤ w) (hw : N + 2 ≤ w) (haddr : Fits w (Z + 11)) (hI : Stored ⟨b, N, E, n⟩ P z.mem)
    (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w aoC0 z y (3 * (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 100) +
        (37 * N + 14 * E + 65) + 2 * deleteConstraintTime N E + 28 * N + (N + E) * 61 + 80) ∧
      Stored ⟨b, N, E, n⟩ (pDeleteConstraint N (pDeleteConstraint N ((((P.restrictAvoid N p₂ pb 0)
        |>.restrictAvoid N qp qpb 0) |>.restrictAvoid N wv bf 0).deleteGate N G cv 0)
        (.inl ((pFindReader N G P).getD 0)))
        (if Hr = .inl ((pFindReader N G P).getD 0) then (pGetChildren N E qp P).headD Hr
          else Hr)) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = z.regs i) ∧
      ∀ c, (c < b ∨ Z + 11 ≤ c) → y.mem c = z.mem c := by
  have hgates : Fits w P.gates := Fits.mono hP.gates_lt (by omega)
  have heq := hP.fits_eqn hw
  have hfNE : Fits w (N + E) := haddr.of_le (by omega)
  obtain ⟨x₂₉, e₂₉, m₂₉, b₂₉, r₂₉, hm₂₉, hI₂₉⟩ := exec_aoSt₂Copy (i := 7) Reg.pairFst Reg.argD
    Reg.argB Reg.argQ z hZ hZv hpf hD hG (by decide) (by decide) (by decide) (by decide) haddr hI
    hP hk
  obtain ⟨x₃₀, e₃₀, m₃₀, s₃₀, r₃₀⟩ := exec_readerCode x₂₉ (by regs_frame) (by regs_frame) b₂₉
    hGN hw (haddr.of_le (by omega)) hI₂₉ hP.gateRows_length hgates
  obtain ⟨x₃₁, e₃₁, m₃₁, k₃₁, r₃₁⟩ := exec_aoK x₃₀ s₃₀ (by regs_frame)
    (fun _ hK => pFindReader_lt hK) (haddr.of_le (by omega))
  have hKN : (pFindReader N G P).getD 0 < N := by
    cases h : pFindReader N G P <;> simp only [Option.getD_none, Option.getD_some]
    exacts [Nat.zero_lt_of_lt hGN, pFindReader_lt h]
  have hZ₃₁ : x₃₁.regs Reg.eqnIdx = Z := by regs_frame
  obtain ⟨x₃₂, e₃₂, m₃₂, r₃₂⟩ := exec_aoSt (i := 9) d4 x₃₁ hZ₃₁ k₃₁ (by decide)
    (haddr.of_le (by omega))
  obtain ⟨x₃₃, e₃₃, m₃₃, b₃₃, r₃₃⟩ := exec_aoLd (i := 7) (v := qp) Reg.argB x₃₂ (by regs_frame)
    (by simp [m₃₂, m₃₁, m₃₀, m₂₉]) (haddr.of_le (by omega))
  have hm₃₃ : ∀ c, (c < Z ∨ Z + 11 ≤ c) → x₃₃.mem c = z.mem c := fun c hc => by
    rw [m₃₃, m₃₂, Function.update_of_ne (by omega), m₃₁, m₃₀, hm₂₉ c hc]
  have hI₃₃ : Stored ⟨b, N, E, n⟩ P x₃₃.mem := hI.of_eq_below_of_codeOK hP hk
    fun c hc => hm₃₃ c (.inl (by dsimp only [Layout.top] at hc; omega))
  obtain ⟨x₃₄, e₃₄, m₃₄, c₃₄, -, r₃₄⟩ := exec_childrenCode x₃₃ (by regs_frame) (by regs_frame)
    (by regs_frame) b₃₃ hqp hw (haddr.of_le (by omega)) hI₃₃ hP.gateRows_length
    hP.eqnRows_length hgates heq
  have r₃₄' : ∀ i : Fin 32, i ∈ keptRegs childrenChanged → x₃₄.regs i = x₃₃.regs i :=
    fun _ hi => r₃₄ hi
  have hZ₃₄ : x₃₄.regs Reg.eqnIdx = Z := (r₃₄ (by decide)).trans (by regs_frame)
  obtain ⟨x₃₅, e₃₅, m₃₅, s₃₅, r₃₅⟩ := exec_aoSel (N := N) (E := E) (Hc := childCode N Hr)
    (K := (pFindReader N G P).getD 0) x₃₄ hZ₃₄
    (by simp [m₃₄, m₃₃, m₃₂, m₃₁, m₃₀, m₂₉, t₂])
    (by rw [m₃₄, m₃₃, m₃₂, Function.update_self]) c₃₄ (by regs_frame) (by regs_frame)
    hfNE (haddr.of_le (by omega)) (haddr.of_le (by omega))
  obtain ⟨x₃₆, e₃₆, m₃₆, r₃₆⟩ := exec_aoSt (i := 10) d5 x₃₅ (by regs_frame) s₃₅ (by decide)
    (haddr.of_le (by omega))
  -- the selected child decodes to the child of `pAndOnPairStep`
  obtain ⟨hsel_lt, hsel_dec⟩ := aoSelCode_spec (qp := qp) hmr hKN
  -- the second write sequence
  have hreg₃₆ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₃₆.regs i = z.regs i := by
    intro i hi hL
    rw [r₃₆ i, r₃₅ i hi, (r₃₄.mono (keptRegs_subset (B := pairInSystemChanged) (by decide)))
      ⟨hi, hL⟩, r₃₃ i, r₃₂ i, r₃₁ i, r₃₀ i hi, r₂₉ i] <;>
      (rintro rfl; first | exact absurd hi (by decide) | exact hL (by decide))
  -- the spill cells at `x₃₆`
  have hM : x₃₆.mem = Function.update (Function.update (Function.update (Function.update z.mem
      (Z + 7) qp) (Z + 8) qpb) (Z + 9) ((pFindReader N G P).getD 0))
      (Z + 10) (aoSelCode N E ((pFindReader N G P).getD 0) qp Hr P) := by
    rw [m₃₆, m₃₅, m₃₄, m₃₃, m₃₂, m₃₁, m₃₀, m₂₉]; rfl
  have hm₃₆ : ∀ c, (c < Z ∨ Z + 11 ≤ c) → x₃₆.mem c = z.mem c := fun c hc => by
    rw [hM]; repeat rw [Function.update_of_ne (by omega)]
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_aoC (p₂ := p₂) (pb := pb) (wv := wv) (bf := bf) (c := cv)
    (qp := qp) (qpb := qpb) (K := (pFindReader N G P).getD 0) x₃₆ (by regs_frame)
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hZv.symm (by regs_frame)
    (by simpa [hM, Function.update_apply] using t₀) (by simpa [hM, Function.update_apply] using t₁)
    (by simpa [hM, Function.update_apply] using t₄) (by simpa [hM, Function.update_apply] using t₅)
    (by simpa [hM, Function.update_apply] using t₆) (by simp [hM])
    (by simp [hM]) (by simp [hM]) (by rw [hM]; simp)
    hp₂ hpb hwv hbf hqp hqpb hGN hcv hKN hsel_lt h4 hw haddr
    (hI.of_eq_below_of_codeOK hP hk fun c hc =>
      hm₃₆ c (.inl (by dsimp only [Layout.top] at hc; omega))) hP hk
  rw [hsel_dec] at Iy
  exact ⟨y, (e₂₉ (e₃₀.seq (e₃₁.seq (e₃₂.seq (e₃₃.seq (e₃₄.seq (e₃₅.seq (e₃₆.seq ey)))))))).mono
      (by omega), Iy,
    fun i hi hL => (ry i hi hL).trans (hreg₃₆ i hi hL),
    fun c hc => by rw [my c (by omega)]; exact hm₃₆ c (by omega)⟩

/-- The pair of `w` and the write sequence, from a state after the second pair search (the
candidate `Q₂` in `Reg.tmp₂`, `8 N` in `dA`, `w` in `Reg.passVar`) with the spill cells `Z`,
`Z + 1`, `Z + 2`, `Z + 4` to `Z + 6` set: the image of `pAndOnPairStep`, the registers kept, and
the cells kept. -/
private theorem exec_aoPairW {w b N E n Z G p wv Q₂ : ℕ} {pr : ZeroPair} {bf cf : Bool}
    {Hr : ℕ ⊕ ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hZ : z.regs Reg.eqnIdx = Z)
    (hZv : b + 5 + 3 * N + E + n + 2 * N = Z) (hG : z.regs Reg.argQ = G)
    (hq : z.regs Reg.tmp₂ = Q₂) (hA8 : z.regs dA = 8 * N) (hv : z.regs Reg.passVar = wv)
    (hQ₂ : ((List.range (8 * N)).find? fun q => P.params.testBit (q / 8) &&
      decide (pairCode (pairCand wv q) ∈ P.pairs)).getD (8 * N) = Q₂)
    (t₀ : z.mem (Z + 0) = pr.partner p) (t₁ : z.mem (Z + 1) = (pr.partnerBias p).toNat)
    (t₂ : z.mem (Z + 2) = childCode N Hr) (t₄ : z.mem (Z + 4) = wv)
    (t₅ : z.mem (Z + 5) = bf.toNat) (t₆ : z.mem (Z + 6) = cf.toNat)
    (hp₂ : pr.partner p < N) (hwv : wv < N) (hGN : G < N)
    (hmr : Hr ∈ pGetChildren N E (pr.partner p) P) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (h8 : Fits w (8 * N + 1)) (haddr : Fits w (Z + 11)) (hI : Stored ⟨b, N, E, n⟩ P z.mem)
    (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w (.branch (.lt Reg.tmp₂ dA) ao4 aoA) z y
        (3 * (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 100) +
          (37 * N + 14 * E + 65) + 2 * deleteConstraintTime N E + 28 * N + (N + E) * 61 + 110) ∧
      Stored ⟨b, N, E, n⟩ (pAndOnPairStep N G pr p wv (pFindPair N wv P) bf cf Hr
        ((pFindReader N G P).getD 0)
        (match pFindPair N wv P with
          | some q => (pGetChildren N E (q.partner wv) P).headD Hr
          | none => Hr) P) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = z.regs i) ∧
      ∀ c, (c < b ∨ Z + 11 ≤ c) → y.mem c = z.mem c := by
  have hfNE : Fits w (N + E) := haddr.of_le (by omega)
  have hbf1 := Bool.toNat_le bf
  have hc1 := Bool.toNat_le cf
  have hpb1 := Bool.toNat_le (pr.partnerBias p)
  -- the first write sequence, from any state with the memory of `z`
  have hA : ∀ (z' : Data 32), z'.mem = z.mem →
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → z'.regs i = z.regs i) →
      z'.regs Reg.eqnIdx = Z → z'.regs Reg.argQ = G →
      ∃ y, ExecWithin w aoA z' y (2 * (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 100) +
          (37 * N + 14 * E + 65) + (deleteConstraintTime N E + 3)) ∧
        Stored ⟨b, N, E, n⟩ (pDeleteConstraint N (((P.restrictAvoid N (pr.partner p)
          (pr.partnerBias p).toNat 0).restrictAvoid N wv bf.toNat 0).deleteGate N G cf.toNat 0)
          Hr) y.mem ∧
        (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = z.regs i) ∧
        ∀ c, (c < b ∨ Z + 11 ≤ c) → y.mem c = z.mem c := by
    intro z' mz kz hZz hGz
    obtain ⟨hbz, hNz, hEz, hnz⟩ := layoutRegs_of_frame kz hb hN hE hn
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_aoA z' hbz hNz hEz hnz hZz hZv.symm hGz
      (by rw [mz]; exact t₀) (by rw [mz]; exact t₁) (by rw [mz]; exact t₂) (by rw [mz]; exact t₄)
      (by rw [mz]; exact t₅) (by rw [mz]; exact t₆) hp₂ hpb1 hwv hbf1 hGN hc1 hmr h4 hw haddr
      (by rw [mz]; exact hI) hP hk
    exact ⟨y, ey, Iy, fun i hi hL => (ry i hi hL).trans (kz i hi hL),
      fun c hc => (my c (by omega)).trans (by rw [mz])⟩
  by_cases hQ₂8 : Q₂ < 8 * N
  swap
  · -- `w` is unpaired: the first write sequence
    have hc₂ : ¬ (Cond.lt Reg.tmp₂ dA).Holds z := by rw [Cond.holds_lt, hq, hA8]; exact hQ₂8
    have hpf₂ : pFindPair N wv P = none := by
      rw [pFindPair_eq_getD, hQ₂, ite_eq_right hQ₂8]
    obtain ⟨y, ey, Iy, ry, my⟩ := hA z rfl (fun _ _ _ => rfl) hZ hG
    refine ⟨y, (ExecWithin.branch_neg hc₂ ey).mono (by omega), ?_, ry, my⟩
    simp only [pAndOnPairStep, hpf₂]
    exact Iy
  have hc₂ : (Cond.lt Reg.tmp₂ dA).Holds z := by rw [Cond.holds_lt, hq, hA8]; exact hQ₂8
  have hpf₂ : pFindPair N wv P = some (pairCand wv Q₂) := by
    rw [pFindPair_eq_getD, hQ₂, ite_eq_left hQ₂8]
  obtain ⟨hpart₂, hpb₂, hbias₂⟩ := pairCand_partner wv Q₂
  have hQ₂N : Q₂ / 8 < N := by omega
  obtain ⟨_, x₂₅, e₂₄, e₂₅, m₂₅, f₂₅, D₂₅, A₂₅, kC⟩ :=
    exec_aoCand z hq hN hE hv (h8.of_le (by omega)) hfNE h4
  have k₂₅ : ∀ i : Fin 32, i ∈ keptRegs pairCandArgsChanged → x₂₅.regs i = z.regs i :=
    fun _ hi => kC hi
  rw [← hpb₂] at D₂₅
  rw [← hbias₂] at A₂₅
  obtain ⟨x₂₆, e₂₆, m₂₆, b₂₆, r₂₆⟩ := exec_aoLd (i := 5) (Z := Z) (v := bf.toNat) d4 x₂₅
    (by regs_frame) (by rw [m₂₅]; exact t₅) (haddr.of_le (by omega))
  have hZ₂₆ : x₂₆.regs Reg.eqnIdx = Z := by regs_frame
  have hG₂₆ : x₂₆.regs Reg.argQ = G := by regs_frame
  have k₂₆ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₂₆.regs i = z.regs i := by
    intro i hi hL
    rw [r₂₆ i, (kC.mono (keptRegs_subset (B := pairInSystemChanged) (by decide))) ⟨hi, hL⟩] <;>
      rintro rfl <;> exact absurd hi (by decide)
  have hmem₂₆ : x₂₆.mem = z.mem := by rw [m₂₆, m₂₅]
  by_cases hbq : bf = (pairCand wv Q₂).bias wv
  · -- the value of `rowFixArg` is the bias of `w`: the first write sequence
    have hc₃ : (Cond.eq Reg.argA d4).Holds x₂₆ := by
      rw [Cond.holds_eq, (r₂₆ _ (by decide) (by decide)).trans A₂₅, b₂₆, hbq]
    obtain ⟨y, ey, Iy, ry, my⟩ := hA x₂₆ hmem₂₆ k₂₆ hZ₂₆ hG₂₆
    refine ⟨y, (ExecWithin.branch_pos hc₂ (e₂₄.seq (e₂₅.seq (e₂₆.seq
      (ExecWithin.branch_pos hc₃ ey))))).mono (by omega), ?_, ry, my⟩
    simp only [pAndOnPairStep, hpf₂]
    rw [ite_eq_left hbq]
    exact Iy
  -- otherwise the reader, the first child of the partner of `w`, and the second sequence
  have hc₃ : ¬ (Cond.eq Reg.argA d4).Holds x₂₆ := by
    rw [Cond.holds_eq, (r₂₆ _ (by decide) (by decide)).trans A₂₅, b₂₆]
    exact fun h => hbq (Bool.toNat_inj.1 h).symm
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_aoC0 (p₂ := pr.partner p)
    (pb := (pr.partnerBias p).toNat) (wv := wv) (bf := bf.toNat) (cv := cf.toNat)
    (qp := Q₂ / 8) (qpb := ((pairCand wv Q₂).partnerBias wv).toNat) x₂₆ (by regs_frame)
    (by regs_frame) (by regs_frame) (by regs_frame) hZ₂₆ hZv hG₂₆ (by regs_frame) (by regs_frame)
    (by rw [hmem₂₆]; exact t₀) (by rw [hmem₂₆]; exact t₁) (by rw [hmem₂₆]; exact t₂)
    (by rw [hmem₂₆]; exact t₄) (by rw [hmem₂₆]; exact t₅) (by rw [hmem₂₆]; exact t₆)
    hp₂ hpb1 hwv hbf1 hc1 hQ₂N (Bool.toNat_le _) hGN hmr h4 hw haddr
    (by rw [hmem₂₆]; exact hI) hP hk
  refine ⟨y, (ExecWithin.branch_pos hc₂ (e₂₄.seq (e₂₅.seq (e₂₆.seq
    (ExecWithin.branch_neg hc₃ ey))))).mono (by omega), ?_,
    fun i hi hL => (ry i hi hL).trans (k₂₆ i hi hL),
    fun c hc => (my c hc).trans (by rw [hmem₂₆])⟩
  simp only [pAndOnPairStep, hpf₂]
  rw [ite_eq_right hbq]
  simp only [hpart₂]
  exact Iy

/-- The pair search of `w = d5` (`ao3`), from a state with the spill cells `Z`, `Z + 1`, `Z + 2`,
`Z + 4` to `Z + 6` set, then `exec_aoPairW`. -/
private theorem exec_ao3 {w b N E n Z G p wv : ℕ} {pr : ZeroPair} {bf cf : Bool}
    {Hr : ℕ ⊕ ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hZ : z.regs Reg.eqnIdx = Z)
    (hZv : b + 5 + 3 * N + E + n + 2 * N = Z) (hG : z.regs Reg.argQ = G)
    (h5 : z.regs d5 = wv)
    (t₀ : z.mem (Z + 0) = pr.partner p) (t₁ : z.mem (Z + 1) = (pr.partnerBias p).toNat)
    (t₂ : z.mem (Z + 2) = childCode N Hr) (t₄ : z.mem (Z + 4) = wv)
    (t₅ : z.mem (Z + 5) = bf.toNat) (t₆ : z.mem (Z + 6) = cf.toNat)
    (hp₂ : pr.partner p < N) (hwv : wv < N) (hGN : G < N)
    (hmr : Hr ∈ pGetChildren N E (pr.partner p) P) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (h8 : Fits w (8 * N + 1)) (haddr : Fits w (Z + 11)) (hI : Stored ⟨b, N, E, n⟩ P z.mem)
    (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w ao3 z y
        (3 * (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 100) +
          (37 * N + 14 * E + 65) + 2 * deleteConstraintTime N E + 28 * N + (N + E) * 61 +
          8 * N * (12 * P.pairs.length + 32) + 160) ∧
      Stored ⟨b, N, E, n⟩ (pAndOnPairStep N G pr p wv (pFindPair N wv P) bf cf Hr
        ((pFindReader N G P).getD 0)
        (match pFindPair N wv P with
          | some q => (pGetChildren N E (q.partner wv) P).headD Hr
          | none => Hr) P) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = z.regs i) ∧
      ∀ c, (c < b ∨ Z + 11 ≤ c) → y.mem c = z.mem c := by
  have hpar : Fits w P.params := Fits.mono hP.params_lt (by omega)
  obtain ⟨x₂₀, e₂₀, m₂₀, v₂₀, r₂₀⟩ := exec_copyReg (w := w) Reg.passVar d5 z h5
  obtain ⟨x₂₁, e₂₁', m₂₁', b₂₁, r₂₁⟩ := exec_copyReg (w := w) (v := wv) Reg.argB d5 x₂₀
    (by regs_frame)
  have e₂₁ := e₂₀.seq e₂₁'
  have m₂₁ : x₂₁.mem = z.mem := m₂₁'.trans m₂₀
  have v₂₁ : x₂₁.regs Reg.passVar = wv := (r₂₁ _ (by decide)).trans v₂₀
  have K₂₁ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₂₁.regs i = z.regs i := by
    intro i _ hL
    rw [r₂₁ i, r₂₀ i] <;> rintro rfl <;> exact hL (by decide)
  obtain ⟨x₂₂, e₂₂, m₂₂, s₂₂, -, r₂₂⟩ := exec_pairSearchCode x₂₁ (by regs_frame) (by regs_frame)
    (by regs_frame) (by regs_frame) b₂₁ hwv rfl h4 h8 (haddr.of_le (by omega))
    (by rw [m₂₁]; exact hI) hpar
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q, ((List.range (8 * N)).find? fun q => P.params.testBit (q / 8) &&
      decide (pairCode (pairCand wv q) ∈ P.pairs)).getD (8 * N) = Q := ⟨_, rfl⟩
  rw [hQ₂] at s₂₂
  obtain ⟨x₂₃, e₂₃, m₂₃, q₂₃, a₂₃, r₂₃⟩ := exec_pairCandSaveCode x₂₂ s₂₂ (by regs_frame) h4 h8
  have K₂₃ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₂₃.regs i = z.regs i := by
    intro i hi hL
    rw [r₂₃ i hi, r₂₂ i hi] <;> first | exact K₂₁ i hi hL | (rintro rfl; exact hL (by decide))
  have hmem₂₃ : x₂₃.mem = z.mem := by rw [m₂₃, m₂₂, m₂₁]
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_aoPairW (pr := pr) (p := p) (bf := bf) (cf := cf) x₂₃
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hZv
    (by regs_frame) q₂₃ a₂₃ (by regs_frame) hQ₂
    (by rw [hmem₂₃]; exact t₀) (by rw [hmem₂₃]; exact t₁) (by rw [hmem₂₃]; exact t₂)
    (by rw [hmem₂₃]; exact t₄) (by rw [hmem₂₃]; exact t₅) (by rw [hmem₂₃]; exact t₆)
    hp₂ hwv hGN hmr h4 hw h8 haddr (by rw [hmem₂₃]; exact hI) hP hk
  exact ⟨y, (e₂₁.seq (e₂₂.seq (e₂₃.seq ey))).mono (by omega), Iy,
    fun i hi hL => (ry i hi hL).trans (K₂₃ i hi hL),
    fun c hc => (my c hc).trans (by rw [hmem₂₃])⟩

/-- The row of `G`, `w = rowOtherArg` and `rowFixArg`, spilled (`ao2`), from a state with the
code of the first child `Hr` of the partner in `Reg.argC`, `p` in `Reg.passVar` and the spill
cells `Z`, `Z + 1` set, then `exec_ao3`. -/
private theorem exec_ao2 {w b N E n Z G p : ℕ} {pr : ZeroPair} {row : GateRow} {Hr : ℕ ⊕ ℕ}
    {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hZ : z.regs Reg.eqnIdx = Z)
    (hZv : b + 5 + 3 * N + E + n + 2 * N = Z) (hG : z.regs Reg.argQ = G)
    (hv : z.regs Reg.passVar = p) (hC : z.regs Reg.argC = childCode N Hr)
    (t₀ : z.mem (Z + 0) = pr.partner p) (t₁ : z.mem (Z + 1) = (pr.partnerBias p).toNat)
    (hrow : P.gateRows.getD G ⟨0, 0, 0⟩ = row) (hpN : p < N) (hp₂ : pr.partner p < N)
    (hGN : G < N) (hmr : Hr ∈ pGetChildren N E (pr.partner p) P) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (h8 : Fits w (8 * N + 1)) (haddr : Fits w (Z + 11))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w ao2 z y
        (3 * (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 100) +
          (37 * N + 14 * E + 65) + 2 * deleteConstraintTime N E + 28 * N + (N + E) * 61 +
          8 * N * (12 * P.pairs.length + 32) + 220) ∧
      Stored ⟨b, N, E, n⟩ (pAndOnPairStep N G pr p (rowOtherArg row p)
        (pFindPair N (rowOtherArg row p) P)
        (rowFixArg row (rowOtherArg row p)).1 (rowFixArg row (rowOtherArg row p)).2 Hr
        ((pFindReader N G P).getD 0)
        (match pFindPair N (rowOtherArg row p) P with
          | some q => (pGetChildren N E (q.partner (rowOtherArg row p)) P).headD Hr
          | none => Hr) P) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = z.regs i) ∧
      ∀ c, (c < b ∨ Z + 11 ≤ c) → y.mem c = z.mem c := by
  have hrl : RowLt N row := hrow ▸ hP.rowLt_getD G
  obtain ⟨x₁₃, e₁₃, m₁₃, v₁₃, r₁₃, _, hI₁₃⟩ := exec_aoSt₂Copy (i := 2) Reg.argC Reg.passVar
    Reg.passVar Reg.argQ z hZ hZv hC hv hG (by decide) (by decide) (by decide) (by decide) haddr hI
    hP hk
  -- the row of `G`, `w` and `rowFixArg`
  obtain ⟨x₁₄, e₁₄, m₁₄, t₁₄, l₁₄, rr₁₄, d₁₄, k₁₄⟩ := exec_gateRowLoadCode (L := ⟨b, N, E, n⟩) x₁₃
    (by regs_frame) v₁₃ hGN h4 hw (haddr.of_le (by dsimp only [Layout.eqnAddr]; omega)) hI₁₃
    hP.gateRows_length hrow hrl
  obtain ⟨x₁₅, e₁₅, m₁₅, p₁₅, r₁₅⟩ := exec_aoLd (i := 3) (Z := Z) (v := p) d4 x₁₄ (by regs_frame)
    (by simp [m₁₄, m₁₃]) (haddr.of_le (by omega))
  obtain ⟨x₁₆, e₁₆, m₁₆, w₁₆, r₁₆⟩ := exec_aoOther (N := N) x₁₅
    ((r₁₅ _ (by decide) (by decide)).trans l₁₄) ((r₁₅ _ (by decide) (by decide)).trans rr₁₄)
    ((r₁₅ _ (by decide) (by decide)).trans d₁₄) p₁₅ hrl hpN hw
  have hwN : rowOtherArg row p < N := by
    obtain ⟨-, rl, rr⟩ := hrl
    unfold rowOtherArg
    split_ifs <;> omega
  obtain ⟨x₁₇, e₁₇, m₁₇, bf₁₇, c₁₇, w₁₇, r₁₇⟩ := exec_aoFix x₁₆
    ((r₁₆ _ (by decide)).trans ((r₁₅ _ (by decide) (by decide)).trans t₁₄))
    ((r₁₆ _ (by decide)).trans ((r₁₅ _ (by decide) (by decide)).trans rr₁₄)) w₁₆ hwN hrl h4 hw
  obtain ⟨x₁₈, e₁₈, m₁₈, r₁₈⟩ := exec_aoSt (i := 4) (Z := Z) d5 x₁₇ (by regs_frame) w₁₇
    (by decide) (haddr.of_le (by omega))
  obtain ⟨x₁₉, e₁₉, m₁₉, r₁₉⟩ := exec_aoSt (i := 5) (Z := Z) d9 x₁₈ (by regs_frame)
    (by regs_frame) (by decide) (haddr.of_le (by omega))
  obtain ⟨x₂₀, e₂₀, m₂₀, r₂₀⟩ := exec_aoSt (i := 6) (Z := Z) d6 x₁₉ (by regs_frame)
    (by regs_frame) (by decide) (haddr.of_le (by omega))
  -- the spill cells at `x₂₀`
  have hM : x₂₀.mem = Function.update (Function.update (Function.update (Function.update
      (Function.update z.mem (Z + 2) (childCode N Hr)) (Z + 3) p) (Z + 4) (rowOtherArg row p))
      (Z + 5) (rowFixArg row (rowOtherArg row p)).1.toNat)
      (Z + 6) (rowFixArg row (rowOtherArg row p)).2.toNat := by
    rw [m₂₀, m₁₉, m₁₈, m₁₇, m₁₆, m₁₅, m₁₄, m₁₃]
  have hmem₂₀ : ∀ c, (c < Z ∨ Z + 11 ≤ c) → x₂₀.mem c = z.mem c := fun c hc => by
    rw [hM]; repeat rw [Function.update_of_ne (by omega)]
  -- the registers kept from `z` at `x₂₀`
  have K₂₀ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₂₀.regs i = z.regs i := by
    intro i hi hL
    rw [r₂₀ i, r₁₉ i, r₁₈ i, r₁₇ i hi, r₁₆ i hi, r₁₅ i, k₁₄ i hi, r₁₃ i] <;>
      (rintro rfl; first | exact absurd hi (by decide) | exact hL (by decide))
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_ao3 (pr := pr) (p := p)
    (bf := (rowFixArg row (rowOtherArg row p)).1) (cf := (rowFixArg row (rowOtherArg row p)).2)
    x₂₀ (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hZv
    (by regs_frame) (by regs_frame)
    (by simpa [hM, Function.update_apply] using t₀) (by simpa [hM, Function.update_apply] using t₁)
    (by simp [hM]) (by simp [hM]) (by simp [hM]) (by simp [hM]) hp₂ hwN hGN hmr h4 hw h8 haddr
    (hI.of_eq_below_of_codeOK hP hk fun c hc =>
      hmem₂₀ c (.inl (by dsimp only [Layout.top] at hc; omega))) hP hk
  exact ⟨y, (e₁₃ (e₁₄.seq (e₁₅.seq (e₁₆.seq (e₁₇.seq (e₁₈.seq (e₁₉.seq (e₂₀.seq ey)))))))).mono
      (by omega), Iy,
    fun i hi hL => (ry i hi hL).trans (K₂₀ i hi hL),
    fun c hc => (my c hc).trans (hmem₂₀ c (by omega))⟩

/-- The partner of `p` and its bias, spilled, and the first child of the partner (`ao1`), from a
state after the first pair search (the candidate `Q < 8 N` in `Reg.tmp₂`, `p` in `Reg.passVar`):
no change if the partner has no child, and `exec_ao2` otherwise. The image of the step, the
registers kept, and the cells kept. -/
private theorem exec_ao1 {w b N E n Z G p Q : ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hZ : z.regs Reg.eqnIdx = Z)
    (hZv : b + 5 + 3 * N + E + n + 2 * N = Z) (hG : z.regs Reg.argQ = G)
    (hv : z.regs Reg.passVar = p) (hq : z.regs Reg.tmp₂ = Q)
    (hQ : ((List.range (8 * N)).find? fun q =>
      P.params.testBit (q / 8) && decide (pairCode (pairCand p q) ∈ P.pairs)).getD (8 * N) = Q)
    (hQ8 : Q < 8 * N) (hpN : p < N) (hGN : G < N) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (h8 : Fits w (8 * N + 1)) (haddr : Fits w (Z + 11)) (hI : Stored ⟨b, N, E, n⟩ P z.mem)
    (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w ao1 z y
        (3 * (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 100) +
          (37 * N + 14 * E + 65) + 2 * deleteConstraintTime N E + 28 * N + (N + E) * 61 +
          8 * N * (12 * P.pairs.length + 32) + (N + E) * 61 + 280) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.andOnPair G p)) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = z.regs i) ∧
      ∀ c, (c < b ∨ Z + 11 ≤ c) → y.mem c = z.mem c := by
  have hgates : Fits w P.gates := Fits.mono hP.gates_lt (by omega)
  have heq := hP.fits_eqn hw
  have hfNE : Fits w (N + E) := haddr.of_le (by omega)
  have hpf : pFindPair N p P = some (pairCand p Q) := by
    rw [pFindPair_eq_getD, hQ, ite_eq_left hQ8]
  obtain ⟨hpart, hpb, -⟩ := pairCand_partner p Q
  have hQN : Q / 8 < N := by omega
  obtain ⟨_, x₅, e₄, e₅, m₅, hf₅, D₅, -, kC⟩ :=
    exec_aoCand z hq hN hE hv (h8.of_le (by omega)) hfNE h4
  have k₅ : ∀ i : Fin 32, i ∈ keptRegs pairCandArgsChanged → x₅.regs i = z.regs i :=
    fun _ hi => kC hi
  rw [← hpb] at D₅
  -- spill the partner and its bias, then the first child of the partner
  obtain ⟨x₆, e₆, m₆, r₆⟩ := exec_aoSt (i := 0) (Z := Z) Reg.pairFst x₅ (by regs_frame) hf₅
    (by decide) (haddr.of_le (by omega))
  obtain ⟨x₇, e₇, m₇, r₇⟩ := exec_aoSt (i := 1) (Z := Z) Reg.argD x₆ (by regs_frame)
    (by regs_frame) (by decide) (haddr.of_le (by omega))
  obtain ⟨x₈, e₈, m₈, b₈, r₈⟩ := exec_copyReg (w := w) (v := Q / 8) Reg.argB Reg.pairFst x₇
    (by regs_frame)
  have hM : x₈.mem = Function.update (Function.update z.mem (Z + 0) (Q / 8)) (Z + 1)
      ((pairCand p Q).partnerBias p).toNat := by rw [m₈, m₇, m₆, m₅]
  have hmem₈ : ∀ c, (c < Z ∨ Z + 11 ≤ c) → x₈.mem c = z.mem c := fun c hc => by
    rw [hM]; simp only [Function.update_apply]; split_ifs <;> omega
  have hI₈ : Stored ⟨b, N, E, n⟩ P x₈.mem := hI.of_eq_below_of_codeOK hP hk
    fun c hc => hmem₈ c (.inl (by dsimp only [Layout.top] at hc; omega))
  obtain ⟨x₉, e₉, m₉, c₉, -, r₉⟩ := exec_childrenCode x₈ (by regs_frame) (by regs_frame)
    (by regs_frame) b₈ hQN hw (haddr.of_le (by omega)) hI₈ hP.gateRows_length hP.eqnRows_length
    hgates heq
  have r₉' : ∀ i : Fin 32, i ∈ keptRegs childrenChanged → x₉.regs i = x₈.regs i :=
    fun _ hi => r₉ hi
  obtain ⟨x₁₀, e₁₀, m₁₀, d₁₀, r₁₀⟩ : ∃ y, ExecWithin w (ram[ dC ← Reg.argN + Reg.numE ] :
      Code .standard 32) x₉ y 1 ∧ y.mem = x₉.mem ∧ y.regs dC = N + E ∧
      ∀ i : Fin 32, i ≠ dC → y.regs i = x₉.regs i := by
    have hN' : x₉.regs Reg.argN = N := (r₉ (by decide)).trans (by regs_frame)
    have hE' : x₉.regs Reg.numE = E := (r₉ (by decide)).trans (by regs_frame)
    refine WP.exists_execWithin ?_
    wram_exec [hN', hE', hfNE]
    exact ⟨rfl, by wram_simp, fun i h₁ => by
      fin_cases i <;> first | exact absurd rfl h₁ | wram_simp⟩
  -- the registers kept from `z` up to `x₁₀`
  have K₁₀ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₁₀.regs i = z.regs i := by
    intro i hi hL
    rw [r₁₀ i, (r₉.mono (keptRegs_subset (B := pairInSystemChanged) (by decide)))
      ⟨hi, hL⟩, r₈ i, r₇ i, r₆ i,
      (kC.mono (keptRegs_subset (B := pairInSystemChanged) (by decide))) ⟨hi, hL⟩] <;>
      (rintro rfl; first | exact absurd hi (by decide) | exact hL (by decide))
  have hmem₁₀ : ∀ c, (c < Z ∨ Z + 11 ≤ c) → x₁₀.mem c = z.mem c := fun c hc => by
    rw [m₁₀, m₉, hmem₈ c hc]
  have hI₁₀ : Stored ⟨b, N, E, n⟩ P x₁₀.mem :=
    hI₈.of_eq_below_of_codeOK hP hk fun c _ => by rw [m₁₀, m₉]
  have hC₁₀ := (r₁₀ Reg.argC (by decide)).trans c₉
  rcases hLr : pGetChildren N E (Q / 8) P with _ | ⟨Hr, Lr⟩
  · -- the partner has no child: nothing changes (the spill cells are outside the image)
    rw [hLr] at hC₁₀
    simp only [List.map_nil, List.head?_nil, Option.getD_none] at hC₁₀
    have hc : (Cond.eq Reg.argC dC).Holds x₁₀ := by rw [Cond.holds_eq, hC₁₀, d₁₀]
    have ey := exec_keepCode (w := w) x₁₀
    have hpd : pApplyStep N E P (.andOnPair G p) = P := by
      simp only [pApplyStep, pAndOnPair, hpf, hpart, hLr]
    exact ⟨x₁₀, (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq (e₉.seq (e₁₀.seq
        (ExecWithin.branch_pos hc ey)))))))).mono (by omega),
      by rw [hpd]; exact hI₁₀, fun i hi hL => K₁₀ i hi hL,
      fun c hc' => hmem₁₀ c (by omega)⟩
  -- the partner has the first child `Hr`
  have hmr : Hr ∈ pGetChildren N E (Q / 8) P := by rw [hLr]; simp
  have hlr := childCode_lt hmr
  rw [hLr] at hC₁₀
  simp only [List.map_cons, List.head?_cons, Option.getD_some] at hC₁₀
  have hc₁ : ¬ (Cond.eq Reg.argC dC).Holds x₁₀ := by rw [Cond.holds_eq, hC₁₀, d₁₀]; omega
  obtain ⟨row, hrow⟩ : ∃ r, P.gateRows.getD G ⟨0, 0, 0⟩ = r := ⟨_, rfl⟩
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_ao2 (pr := pairCand p Q) (Hr := Hr) x₁₀ (by regs_frame)
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hZv (by regs_frame)
    (by regs_frame) hC₁₀ (by rw [hpart]; simp [m₁₀, m₉, hM]) (by simp [m₁₀, m₉, hM]) hrow hpN
    (by rw [hpart]; exact hQN) hGN (by rw [hpart]; exact hmr) h4 hw h8 haddr hI₁₀ hP hk
  have hpd₀ : pApplyStep N E P (.andOnPair G p) = pAndOnPairStep N G (pairCand p Q) p
      (rowOtherArg row p) (pFindPair N (rowOtherArg row p) P)
      (rowFixArg row (rowOtherArg row p)).1 (rowFixArg row (rowOtherArg row p)).2 Hr
      ((pFindReader N G P).getD 0)
      (match pFindPair N (rowOtherArg row p) P with
        | some q => (pGetChildren N E (q.partner (rowOtherArg row p)) P).headD Hr
        | none => Hr) P := by
    simp only [pApplyStep, pAndOnPair, hpf, hpart, hLr, hrow]
    rfl
  exact ⟨y, (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq (e₉.seq (e₁₀.seq
      (ExecWithin.branch_neg hc₁ ey)))))))).mono (by omega),
    by rw [hpd₀]; exact Iy, fun i hi hL => (ry i hi hL).trans (K₁₀ i hi hL),
    fun c hc => (my c hc).trans (hmem₁₀ c (by omega))⟩

/-- **Case 5a, the step `.andOnPair G p` on the memory image.** With the base address `L.base`, the
name bound `L.N`, the numbers `L.E` and `L.n` of equation words and parameter rows, a parameter
`p < L.N` and a gate name `G < L.N` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn`,
`Reg.passVar` and `Reg.argQ`, for the image of `P` at the layout `L` with `CodeOK L.N L.E L.n P` and
`k ≤ L.N` pair records, `andOnPairCode` turns the image of `P` into the image of
`pApplyStep L.N L.E P (.andOnPair G p)` within `andOnPairTime L.N L.E L.n k` instructions, at every
width `w ≥ max 4 (L.N + 2)` at which `8 L.N + 1` and `Z + 11` fit, `Z = L.top` (the cells
`Z` to `Z + 10` hold intermediate values). It keeps `Reg.base`, `Reg.argN`, `Reg.numE` and
`Reg.numIn`, and every cell below `L.base` or from `Z + 11` on. -/
theorem exec_andOnPairCode {w G p : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (hv : x.regs Reg.passVar = p) (hq : x.regs Reg.argQ = G)
    (hpN : p < L.N) (hGN : G < L.N) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w) (h8 : Fits w (8 * L.N + 1))
    (haddr : Fits w (L.top + 11)) (hI : Stored L P x.mem)
    (hP : CodeOK L.N L.E L.n P) (hk : P.pairs.length ≤ L.N) :
    ∃ y, ExecWithin w andOnPairCode x y (andOnPairTime L.N L.E L.n P.pairs.length) ∧
      Stored L (pApplyStep L.N L.E P (.andOnPair G p)) y.mem ∧
      y.regs Reg.base = L.base ∧ y.regs Reg.argN = L.N ∧ y.regs Reg.numE = L.E ∧
        y.regs Reg.numIn = L.n ∧
      ∀ c, (c < L.base ∨ L.top + 11 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  have htop : Layout.top ⟨b, N, E, n⟩ = b + 5 + 3 * N + E + n + 2 * N := by
    dsimp only [Layout.top]; omega
  rw [htop] at haddr ⊢
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  obtain ⟨Z, hZv⟩ : ∃ Z, b + 5 + 3 * N + E + n + 2 * N = Z := ⟨_, rfl⟩
  rw [hZv] at haddr ⊢
  have hpar : Fits w P.params := Fits.mono hP.params_lt (by omega)
  -- the spill address
  obtain ⟨x₀, e₀, m₀, z₀, r₀⟩ : ∃ y, ExecWithin w aoZ x y 10 ∧ y.mem = x.mem ∧
      y.regs Reg.eqnIdx = Z ∧ ∀ i : Fin 32, i ≠ Reg.eqnIdx → i ≠ dA → i ≠ dC →
        y.regs i = x.regs i := by
    have f₁ : Fits w (N + N) := haddr.of_le (by omega)
    have f₂ : Fits w (N + N + N) := haddr.of_le (by omega)
    have f₃ : Fits w (N + N + N + N) := haddr.of_le (by omega)
    have f₄ : Fits w (N + N + N + N + N) := haddr.of_le (by omega)
    have f₅ : Fits w (b + (N + N + N + N + N)) := haddr.of_le (by omega)
    have f₆ : Fits w (b + (N + N + N + N + N) + 5) := haddr.of_le (by omega)
    have f₇ : Fits w (b + (N + N + N + N + N) + 5 + E) := haddr.of_le (by omega)
    have f₈ : Fits w (b + (N + N + N + N + N) + 5 + E + n) := haddr.of_le (by omega)
    have f₉ : Fits w 5 := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [aoZ, hb, hN, hE, hn, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉]
    exact ⟨rfl, by wram_simp; omega, fun i h₁ h₂ h₃ => by wram_simp [h₁, h₂, h₃]⟩
  -- the pair of `p`
  obtain ⟨x₃, Q, hQ, hQle, hpfQ, m₃, -, q₃, -, r₃, hnone, hsome⟩ :=
    exec_pairLookupCode (b := b) (N := N) (E := E) (n := n) (k := P.pairs.length)
      ao1 x₀ (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hpN
      rfl h4 h8 (haddr.of_le (by omega)) (by rw [m₀]; exact hI) hpar
  have K₃ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₃.regs i = x.regs i := by
    intro i hi hL
    rw [(r₃.mono (keptRegs_subset (B := pairInSystemChanged) (by decide))) ⟨hi, hL⟩, r₀ i] <;>
      (rintro rfl; first | exact absurd hi (by decide) | exact hL (by decide))
  have r₃' : ∀ i : Fin 32, i ∈ keptRegs pairLookupChanged → x₃.regs i = x₀.regs i :=
    fun _ hi => r₃ hi
  have hmem₃ : x₃.mem = x.mem := by rw [m₃, m₀]
  obtain ⟨hb₃, hN₃, hE₃, hn₃⟩ := layoutRegs_of_frame K₃ hb hN hE hn
  -- the four registers and the cells kept, from the frame of the rest of the program at `x₃`
  have hfin : ∀ (y : Data 32), (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged →
      y.regs i = x₃.regs i) → (∀ c, (c < b ∨ Z + 11 ≤ c) → y.mem c = x₃.mem c) →
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n ∧
      ∀ c, (c < b ∨ Z + 11 ≤ c) → y.mem c = x.mem c := fun y ry my =>
    have ⟨h₁, h₂, h₃, h₄⟩ := layoutRegs_of_frame ry hb₃ hN₃ hE₃ hn₃
    ⟨h₁, h₂, h₃, h₄, fun c hc => by rw [my c hc, hmem₃]⟩
  by_cases hQ8 : Q < 8 * N
  swap
  · -- `p` is unpaired: nothing changes
    have hpf : pFindPair N p P = none := by rw [hpfQ, ite_eq_right hQ8]
    have hpd : pApplyStep N E P (.andOnPair G p) = P := by
      simp only [pApplyStep, pAndOnPair, hpf]
    exact ⟨x₃, (e₀.seq (hnone hQ8)).mono
      (by unfold andOnPairTime; omega), by rw [hpd, hmem₃]; exact hI,
      hfin x₃ (fun i _ _ => rfl) (fun c _ => rfl)⟩
  -- `p` is paired: the rest of the program from `x₃`
  obtain ⟨-, -, -, hfound⟩ := hsome hQ8
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_ao1 x₃ hb₃ hN₃ hE₃ hn₃ (by regs_frame) hZv (by regs_frame)
    (by regs_frame) q₃ hQ hQ8 hpN hGN h4 hw h8 haddr (by rw [hmem₃]; exact hI) hP hk
  exact ⟨y, (e₀.seq (hfound ey)).mono
    (by unfold andOnPairTime deleteConstraintTime pDeleteEqnTime; omega), Iy, hfin y ry my⟩

end Cslib.Algorithms.WordRAM.Refuter4n
