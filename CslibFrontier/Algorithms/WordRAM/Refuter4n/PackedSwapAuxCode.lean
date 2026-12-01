/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCase3Code
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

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
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases h₁ : c.1 / 2 = y <;> by_cases h₂ : c.2 / 2 = y
    · rw [decide_eq_true h₁, decide_eq_true h₂, beq_iff_eq.mpr h₁, beq_iff_eq.mpr h₂]; simp
    · rw [decide_eq_true h₁, decide_eq_false h₂, beq_iff_eq.mpr h₁,
        beq_eq_false_iff_ne.mpr h₂]; simp
    · rw [decide_eq_false h₁, decide_eq_true h₂, beq_eq_false_iff_ne.mpr h₁,
        beq_iff_eq.mpr h₂]; simp
    · rw [decide_eq_false h₁, decide_eq_false h₂, beq_eq_false_iff_ne.mpr h₁,
        beq_eq_false_iff_ne.mpr h₂]; simp

/-- A bit of the paired mask says whether the name is in a pair record (`pPaired`). -/
private theorem testBit_pairedMask (P : PackedState) (y : ℕ) :
    (pairedMask P.pairs).testBit y = pPaired P y := by
  rw [pairedMask, testBit_foldl_pairs, Nat.zero_testBit, Bool.false_or, pPaired]
  congr 1
  funext c
  simp only [pairAvoids, bne, Bool.not_and, Bool.not_not]

private theorem foldl_pairs_lt {N : ℕ} (l : List (ℕ × ℕ)) (acc : ℕ) (ha : acc < 2 ^ N)
    (hl : ∀ c ∈ l, c.1 < 2 * N ∧ c.2 < 2 * N) :
    l.foldl (fun m c => m ||| 2 ^ (c.1 / 2) ||| 2 ^ (c.2 / 2)) acc < 2 ^ N := by
  induction l generalizing acc with
  | nil => exact ha
  | cons c l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h₁, h₂⟩ := hl c (by simp)
    exact ih _ (Nat.or_lt_two_pow (Nat.or_lt_two_pow ha (Nat.pow_lt_pow_right (by decide)
      (by omega))) (Nat.pow_lt_pow_right (by decide) (by omega)))
      (fun c' hc' => hl c' (by simp [hc']))

/-- The paired mask of records below `2 N` is below `2 ^ N`. -/
private theorem pairedMask_lt {N : ℕ} {l : List (ℕ × ℕ)} (hl : ∀ c ∈ l, c.1 < 2 * N ∧ c.2 < 2 * N) :
    pairedMask l < 2 ^ N :=
  foldl_pairs_lt l 0 (Nat.two_pow_pos N) hl

private theorem pairedMask_take_succ {l : List (ℕ × ℕ)} {j : ℕ} (hj : j < l.length) :
    pairedMask (l.take (j + 1)) = pairedMask (l.take j) ||| 2 ^ ((l.getD j (0, 0)).1 / 2) |||
      2 ^ ((l.getD j (0, 0)).2 / 2) := by
  rw [pairedMask, pairedMask, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some]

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
  have h0 : Fits w 0 := fits_zero w
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfR : Fits w R := hfit.of_le (by omega)
  obtain ⟨z₀, e₀, m₀, i₀, o₀, M₀, a₀, r₀⟩ : ∃ y, ExecWithin w (ram[ qI ← #0; d6 ← #1; d5 ← #0;
      d4 ← Reg.passBase ] : Code .standard 32) z y 4 ∧ y.mem = z.mem ∧ y.regs qI = 0 ∧
      y.regs d6 = 1 ∧ y.regs d5 = 0 ∧ y.regs d4 = R ∧
      ∀ i : Fin 32, 14 ≤ i.val → y.regs i = z.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec [hR, h0, h1]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun i hi => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  let Inv (j : ℕ) (y : Data 32) : Prop :=
    y.mem = z.mem ∧ y.regs d4 = R + 2 * j ∧ y.regs d6 = 1 ∧
      y.regs d5 = pairedMask (l.take j) ∧ ∀ i : Fin 32, 14 ≤ i.val → y.regs i = z.regs i
  have hbody (y : Data 32) (hy : Inv (y.regs qI) y) (hlt : y.regs qI < l.length) :
      ∃ y', ExecWithin w pmBody y y' 11 ∧ Inv (y.regs qI + 1) y' ∧
        y'.regs qI = y.regs qI + 1 := by
    obtain ⟨hm, hA, hO, hM, hr⟩ := hy
    obtain ⟨j, hj⟩ : ∃ j, y.regs qI = j := ⟨_, rfl⟩
    rw [hj] at hA hM hlt ⊢
    obtain ⟨c₁, c₂⟩ := hrec j hlt
    obtain ⟨b₁, b₂⟩ := hl (l.getD j (0, 0)) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt)
    have hmt : pairedMask (l.take j) < 2 ^ N :=
      pairedMask_lt fun c hc => hl c (List.mem_of_mem_take hc)
    have hp₁ : (2 : ℕ) ^ ((l.getD j (0, 0)).1 / 2) < 2 ^ N :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hp₂ : (2 : ℕ) ^ ((l.getD j (0, 0)).2 / 2) < 2 ^ N :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have ho₁ := Nat.or_lt_two_pow hmt hp₁
    have ho₂ := Nat.or_lt_two_pow ho₁ hp₂
    have f₁ : Fits w (l.getD j (0, 0)).1 := b₁.trans h2N
    have f₂ : Fits w (l.getD j (0, 0)).2 := b₂.trans h2N
    have f₃ : Fits w ((l.getD j (0, 0)).1 / 2) := f₁.of_le (Nat.div_le_self _ _)
    have f₄ : Fits w ((l.getD j (0, 0)).2 / 2) := f₂.of_le (Nat.div_le_self _ _)
    have f₅ : Fits w (2 ^ ((l.getD j (0, 0)).1 / 2)) := hp₁.trans_le hNw
    have f₆ : Fits w (2 ^ ((l.getD j (0, 0)).2 / 2)) := hp₂.trans_le hNw
    have f₇ : Fits w (pairedMask (l.take j) ||| 2 ^ ((l.getD j (0, 0)).1 / 2)) :=
      ho₁.trans_le hNw
    have f₈ : Fits w (pairedMask (l.take j) ||| 2 ^ ((l.getD j (0, 0)).1 / 2) |||
      2 ^ ((l.getD j (0, 0)).2 / 2)) := ho₂.trans_le hNw
    have f₉ : Fits w (R + 2 * j + 1) := hfit.of_le (by omega)
    have f₁₀ : Fits w (R + 2 * j + 1 + 1) := hfit.of_le (by omega)
    have f₁₁ : Fits w (j + 1) := hfit.of_le (by omega)
    have s₁ := Nat.shiftRight_one (l.getD j (0, 0)).1
    have s₂ := Nat.shiftRight_one (l.getD j (0, 0)).2
    have t₁ : 1 <<< ((l.getD j (0, 0)).1 / 2) = 2 ^ ((l.getD j (0, 0)).1 / 2) :=
      Nat.one_shiftLeft _
    have t₂ : 1 <<< ((l.getD j (0, 0)).2 / 2) = 2 ^ ((l.getD j (0, 0)).2 / 2) :=
      Nat.one_shiftLeft _
    have c₁' : y.mem (R + 2 * j) = (l.getD j (0, 0)).1 := by rw [hm]; exact c₁
    have c₂' : y.mem (R + 2 * j + 1) = (l.getD j (0, 0)).2 := by rw [hm]; exact c₂
    refine WP.exists_execWithin ?_
    wram_exec [pmBody, hA, hO, hM, hj, c₁', c₂', s₁, s₂, t₁, t₂, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉,
      f₁₀, f₁₁]
    refine ⟨⟨by wram_simp; exact hm, by wram_simp; omega, by wram_simp; exact hO, ?_,
      fun i hi => ?_⟩, by wram_simp⟩
    · wram_simp
      rw [pairedMask_take_succ hlt]
    · fin_cases i <;> first | exact absurd hi (by decide) | (wram_simp; exact hr _ hi)
  obtain ⟨z₁, e₁, ⟨m₁, -, -, M₁, r₁⟩, -⟩ := ExecWithin.loop_count (index := qI)
    (limit := Reg.argD) (body := pmBody) Inv
    (fun y hy => (hy.2.2.2.2 _ (by decide)).trans hk) hbody (by rw [i₀]; omega)
    ⟨m₀, by simp [a₀, i₀], o₀, by simp [M₀, i₀, pairedMask], r₀⟩
  refine ⟨z₁, (e₀.seq e₁).mono (by rw [i₀]; omega), m₁, by rw [M₁, List.take_length],
    fun i hi => r₁ i hi⟩

/-- The four layout registers of a state whose registers from `14` on outside
`pairInSystemChanged` are those of `x`. -/
private theorem layoutRegs_of_frame {x y : Data 32} {b N E n : ℕ}
    (K : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = x.regs i)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) :
    y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n :=
  ⟨(K _ (by decide) (by decide)).trans hb, (K _ (by decide) (by decide)).trans hN,
    (K _ (by decide) (by decide)).trans hE, (K _ (by decide) (by decide)).trans hn⟩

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
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = x.regs i) ∧
      ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨row, hrow⟩ : ∃ r, P.gateRows.getD G ⟨0, 0, 0⟩ = r := ⟨_, rfl⟩
  rw [hrow] at htt hl hr hsome
  have hrl : RowLt N row := hrow ▸ hP.rowLt_getD G
  have hpar : Fits w P.params := Fits.mono hP.params_lt (by omega)
  have hfaux : Fits w P.aux := Fits.mono hP.aux_lt (by omega)
  have heq := hP.fits_eqn hw
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hN2 : Fits w (N + 2) := (fits_self w).of_le hw
  -- save the gate and the row words
  obtain ⟨x₁, e₁, m₁, q₁, f₁, a₁, r₁⟩ : ∃ y, ExecWithin w (ram[ Reg.eqnIdx ← Reg.passVar;
      Reg.pairFst ← Reg.tmp₁; Reg.argA ← Reg.tmp₂ ] : Code .standard 32) x y 3 ∧
      y.mem = x.mem ∧ y.regs Reg.eqnIdx = G ∧ y.regs Reg.pairFst = row.left ∧
      y.regs Reg.argA = row.right ∧
      ∀ i : Fin 32, i ≠ Reg.eqnIdx → i ≠ Reg.pairFst → i ≠ Reg.argA → y.regs i = x.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec [hv, hl, hr]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun i h₁ h₂ h₃ => by
      fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ |
        wram_simp⟩
  have K₁ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₁.regs i = x.regs i := by
    intro i _ hL
    apply r₁ i <;> rintro rfl <;> exact hL (by decide)
  -- the representation of `a`
  obtain ⟨hb₁, hN₁, hE₁, hn₁⟩ := layoutRegs_of_frame K₁ hb hN hE hn
  obtain ⟨x₂, e₂, t₂, u₂, -, r₂, I₂, m₂⟩ := exec_findAffineRepCode x₁ hb₁ hN₁ hE₁ hn₁
    ((r₁ Reg.argQ (by decide) (by decide) (by decide)).trans hq) haN hw
    (haddr.of_le (by dsimp only [Layout.top]; omega))
    (by rw [m₁]; exact hI) hP.gateRows_length.le hP.eqnRows_length hP.phiRows_length.le hk hpar
    heq
  dsimp only [Layout.top] at m₂
  have K₂ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₂.regs i = x.regs i := by
    intro i hi hL
    rw [r₂ i hi] <;> first | exact K₁ i hi hL | (rintro rfl; exact hL (by decide))
  have k₂ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
      x₂.regs i = x₁.regs i := r₂
  obtain ⟨rep, hrep⟩ : ∃ r, pFindAffineRep N E a P = r := ⟨_, rfl⟩
  rw [hrep] at t₂ u₂
  have hm2 : rep.2 < 2 ^ N := hrep ▸ pFindAffineRep_snd_lt N E a P
  have hfm : Fits w rep.2 := hm2.trans_le hNw
  have hs₂ : x₂.regs Reg.pairSnd = bb :=
    (k₂ Reg.pairSnd (by decide) (by decide) (by decide) (by decide)).trans
      ((r₁ Reg.pairSnd (by decide) (by decide) (by decide)).trans hs)
  have hmem₂ : ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) →
      x₂.mem c = x.mem c := fun c hc => by
    rw [m₂ c (by omega), m₁]
  -- the test `clearBit mask b = 0`
  obtain ⟨x₃, e₃, m₃, d₃, z₃, r₃⟩ : ∃ y, ExecWithin w (ram[ dC ← #1; d4 ← dC <<< Reg.pairSnd;
      d4 ← Reg.tmp₂ &&& d4; d4 ← Reg.tmp₂ ^^^ d4; d5 ← #0 ] : Code .standard 32) x₂ y 5 ∧
      y.mem = x₂.mem ∧ y.regs d4 = clearBit rep.2 bb ∧ y.regs d5 = 0 ∧
      ∀ i : Fin 32, 14 ≤ i.val → y.regs i = x₂.regs i := by
    have h1 : Fits w 1 := hN2.of_le (by omega)
    have h0 : Fits w 0 := hN2.of_le (by omega)
    have hb2 : Fits w (2 ^ bb) := (Nat.pow_lt_pow_right (by decide) hbN).trans_le hNw
    have hsh : 1 <<< bb = 2 ^ bb := Nat.one_shiftLeft _
    have hand : Fits w (rep.2 &&& 2 ^ bb) := hfm.of_le Nat.and_le_left
    have hcl : Fits w (rep.2 ^^^ (rep.2 &&& 2 ^ bb)) := clearBit_lt hfm
    refine WP.exists_execWithin ?_
    wram_exec [hs₂, u₂, h1, h0, hb2, hsh, hand, hcl]
    exact ⟨rfl, by wram_simp; rfl, by wram_simp, fun i hi => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  have K₃ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₃.regs i = x.regs i :=
    fun i hi hL => (r₃ i hi).trans (K₂ i hi hL)
  have hI₃ : Stored ⟨b, N, E, n⟩ P x₃.mem := by rw [m₃]; exact I₂
  have hpre : ∀ {y : Data 32} {T : ℕ}, ExecWithin w (.branch (.eq d4 d5) saDel saSwap) x₃ y T →
      ExecWithin w saMain x y (findAffineRepTime N E + T + 8) := fun h =>
    (e₁.seq (e₂.seq (e₃.seq h))).mono (by omega)
  have hgl := fits_gateRowLoad (b := b) hrl hGN h4 hw (haddr.of_le (by omega))
  -- the registers of `x₃` that the two branches read
  have hq₃ : x₃.regs Reg.argQ = a := by
    rw [r₃ Reg.argQ (by decide), k₂ Reg.argQ (by decide) (by decide) (by decide) (by decide),
      r₁ Reg.argQ (by decide) (by decide) (by decide), hq]
  have ht₃ : x₃.regs Reg.tmp₁ = rep.1.toNat := (r₃ Reg.tmp₁ (by decide)).trans t₂
  have hu₃ : x₃.regs Reg.tmp₂ = rep.2 := (r₃ Reg.tmp₂ (by decide)).trans u₂
  have hs₃ : x₃.regs Reg.pairSnd = bb := (r₃ Reg.pairSnd (by decide)).trans hs₂
  obtain ⟨hb₃, hN₃, hE₃, hn₃⟩ := layoutRegs_of_frame K₃ hb hN hE hn
  by_cases hcb : clearBit rep.2 bb = 0
  · -- the deletion of the gate as its literal
    have hc : (Cond.eq d4 d5).Holds x₃ := by rw [Cond.holds_eq, d₃, z₃, hcb]
    obtain ⟨la, hla⟩ : ∃ la, (if rep.2 = 0 then rep.1.toNat else bb + 2) = la := ⟨_, rfl⟩
    obtain ⟨ln, hln⟩ : ∃ ln, (if rep.2 = 0 then 0 else rep.1.toNat) = ln := ⟨_, rfl⟩
    have hlaN : la < N + 2 := by
      rw [← hla]; have := Bool.toNat_le rep.1; split_ifs <;> omega
    have hln1 : ln ≤ 1 := by rw [← hln]; have := Bool.toNat_le rep.1; split_ifs <;> omega
    obtain ⟨x₄, e₄, m₄, b₄, c₄, r₄⟩ : ∃ y, ExecWithin w (.branch (.eq Reg.tmp₂ d5)
        (ram[ Reg.argB ← Reg.tmp₁; Reg.argC ← #0 ])
        (ram[ dC ← #2; Reg.argB ← Reg.pairSnd + dC; Reg.argC ← Reg.tmp₁ ])) x₃ y 5 ∧
        y.mem = x₃.mem ∧ y.regs Reg.argB = la ∧ y.regs Reg.argC = ln ∧
        ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argB → i ≠ Reg.argC → y.regs i = x₃.regs i := by
      have h0 : Fits w 0 := hN2.of_le (by omega)
      have h2 : Fits w 2 := hN2.of_le (by omega)
      have hb2 : Fits w (bb + 2) := hN2.of_le (by omega)
      by_cases hm0 : rep.2 = 0
      · have hc' : (Cond.eq Reg.tmp₂ d5).Holds x₃ := by rw [Cond.holds_eq, hu₃, z₃, hm0]
        rw [ite_eq_left hm0] at hla hln
        obtain ⟨y, ey, my, by', cy, ry⟩ : ∃ y, ExecWithin w (ram[ Reg.argB ← Reg.tmp₁;
            Reg.argC ← #0 ] : Code .standard 32) x₃ y 2 ∧ y.mem = x₃.mem ∧
            y.regs Reg.argB = la ∧ y.regs Reg.argC = ln ∧
            ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argB → i ≠ Reg.argC → y.regs i = x₃.regs i := by
          refine WP.exists_execWithin ?_
          wram_exec [ht₃, h0]
          exact ⟨rfl, by wram_simp; exact hla, by wram_simp; exact hln, fun i _ h₁ h₂ => by
            fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
        exact ⟨y, (ExecWithin.branch_pos hc' ey).mono (by omega), my, by', cy, ry⟩
      · have hc' : ¬ (Cond.eq Reg.tmp₂ d5).Holds x₃ := by rw [Cond.holds_eq, hu₃, z₃]; exact hm0
        rw [ite_eq_right hm0] at hla hln
        obtain ⟨y, ey, my, by', cy, ry⟩ : ∃ y, ExecWithin w (ram[ dC ← #2;
            Reg.argB ← Reg.pairSnd + dC; Reg.argC ← Reg.tmp₁ ] : Code .standard 32) x₃ y 3 ∧
            y.mem = x₃.mem ∧ y.regs Reg.argB = la ∧ y.regs Reg.argC = ln ∧
            ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argB → i ≠ Reg.argC → y.regs i = x₃.regs i := by
          refine WP.exists_execWithin ?_
          wram_exec [hs₃, ht₃, h2, hb2]
          exact ⟨rfl, by wram_simp; exact hla, by wram_simp; exact hln, fun i hi h₁ h₂ => by
            fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
              exact absurd rfl h₂ | wram_simp⟩
        exact ⟨y, (ExecWithin.branch_neg hc' ey).mono (by omega), my, by', cy, ry⟩
    -- the substituted row in place
    have hq₄ : x₄.regs Reg.argQ = a := (r₄ Reg.argQ (by decide) (by decide) (by decide)).trans hq₃
    have hG₄ : x₄.regs Reg.eqnIdx = G := by
      rw [r₄ Reg.eqnIdx (by decide) (by decide) (by decide), r₃ Reg.eqnIdx (by decide),
        k₂ Reg.eqnIdx (by decide) (by decide) (by decide) (by decide), q₁]
    have hb₄ : x₄.regs Reg.base = b := (r₄ Reg.base (by decide) (by decide) (by decide)).trans hb₃
    obtain ⟨x₅, e₅, m₅, p₅, l₅, v₅, r₅⟩ : ∃ y, ExecWithin w (ram[ dA ← #5; dA ← Reg.base + dA;
        dC ← Reg.eqnIdx + Reg.eqnIdx; dC ← dC + Reg.eqnIdx; Reg.passBase ← dA + dC;
        Reg.passLen ← #1; Reg.passVar ← Reg.argQ ] : Code .standard 32) x₄ y 7 ∧
        y.mem = x₄.mem ∧ y.regs Reg.passBase = b + 5 + 3 * G ∧ y.regs Reg.passLen = 1 ∧
        y.regs Reg.passVar = a ∧
        ∀ i : Fin 32, i ≠ dA → i ≠ dC → i ≠ Reg.passBase → i ≠ Reg.passLen →
          i ≠ Reg.passVar → y.regs i = x₄.regs i := by
      obtain ⟨-, -, -, -, -, f₄, f₃, f₂, f₁, f₅, f₆, -⟩ := hgl
      refine WP.exists_execWithin ?_
      wram_exec [hb₄, hG₄, hq₄, f₁, f₂, f₃, f₄, f₅, f₆]
      exact ⟨rfl, by wram_simp; omega, by wram_simp, by wram_simp, fun i h₁ h₂ h₃ h₄ h₅ => by
        fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ |
          exact absurd rfl h₄ | exact absurd rfl h₅ | wram_simp⟩
    have hI₅ : Stored ⟨b, N, E, n⟩ P x₅.mem := by rw [m₅, m₄]; exact hI₃
    obtain ⟨g₁, g₂, g₃⟩ : GateRowAt (b + 5) G (P.gateRows.getD G ⟨0, 0, 0⟩) x₅.mem :=
      hI₅.gateRow (by rw [hP.gateRows_length]; exact hGN)
    rw [hrow] at g₁ g₂ g₃
    have hftt : Fits w row.tt := hgl.1
    obtain ⟨x₆, e₆, r₆, R₆, f₆⟩ := exec_gatePass [row] x₅ p₅ l₅ v₅
      ((r₅ Reg.argB (by decide) (by decide) (by decide) (by decide) (by decide)).trans b₄)
      ((r₅ Reg.argC (by decide) (by decide) (by decide) (by decide) (by decide)).trans c₄)
      hln1 h4 (haddr.of_le (by simp only [List.length_singleton]; omega))
      (hN2.of_le (by omega)) (fun r hr' => by rw [List.mem_singleton.1 hr']; exact hftt)
      (fun J hJ => by
        obtain rfl : J = 0 := (by simp only [List.length_singleton] at hJ; omega)
        exact ⟨by simpa using g₁, by simpa using g₂, by simpa using g₃⟩)
    simp only [List.length_singleton] at e₆
    obtain ⟨s₁, s₂, s₃⟩ := R₆ 0 (by simp)
    simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero] at s₁ s₂ s₃
    obtain ⟨x₇, e₇, m₇, v₇, r₇⟩ : ∃ y, ExecWithin w (ram[ Reg.passVar ← Reg.eqnIdx ] :
        Code .standard 32) x₆ y 1 ∧ y.mem = x₆.mem ∧ y.regs Reg.passVar = G ∧
        ∀ i : Fin 32, i ≠ Reg.passVar → y.regs i = x₆.regs i := by
      have hG₆ : x₆.regs Reg.eqnIdx = G :=
        (r₆ Reg.eqnIdx (by decide)).trans ((r₅ Reg.eqnIdx (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hG₄)
      exact ⟨_, ExecWithin.copy, Data.set_mem .., by simp [hG₆],
        fun i h₁ => by rw [Data.set_regs, Function.update_of_ne h₁]⟩
    have hb₇ : x₇.regs Reg.base = b :=
      (r₇ Reg.base (by decide)).trans ((r₆ Reg.base (by decide)).trans ((r₅ Reg.base
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb₄))
    have hrl' : RowLt N (substRow a la ln row) := rowLt_substRow hrl hlaN
    obtain ⟨x₈, e₈, m₈, b₈, c₈, r₈⟩ := exec_rowLitCode_row x₇ hb₇ v₇ hGN h4 hw
      (haddr.of_le (by omega)) (by rw [m₇]; exact ⟨s₁, s₂, s₃⟩) hrl'
    -- the row words written back
    have hreg₈ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.passBase →
        i ≠ Reg.passLen → i ≠ Reg.passVar → x₈.regs i = x₃.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ =>
      (r₈ i hi h₁ h₂).trans ((r₇ i h₅).trans ((r₆ i hi).trans ((r₅ i
        (fun h => by subst h; exact absurd hi (by decide))
        (fun h => by subst h; exact absurd hi (by decide)) h₃ h₄ h₅).trans (r₄ i hi h₁ h₂))))
    have k₈₁ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ [Reg.argB, Reg.argC, Reg.passBase, Reg.passLen,
        Reg.passVar, Reg.tmp₁, Reg.tmp₂] → x₈.regs i = x₁.regs i := by
      intro i hi hL
      rw [hreg₈ i hi, r₃ i hi, k₂ i hi] <;> rintro rfl <;> exact hL (by decide)
    obtain ⟨x₉, e₉, w₁, w₂, w₃, wf, r₉⟩ : ∃ y, ExecWithin w (ram[ dA ← #5; dA ← Reg.base + dA;
        dC ← Reg.eqnIdx + Reg.eqnIdx; dC ← dC + Reg.eqnIdx; dA ← dA + dC; *dA ← Reg.argD;
        dC ← #1; dA ← dA + dC; *dA ← Reg.pairFst; dA ← dA + dC; *dA ← Reg.argA ] :
        Code .standard 32) x₈ y 11 ∧ y.mem (b + 5 + 3 * G) = row.tt ∧
        y.mem (b + 5 + 3 * G + 1) = row.left ∧ y.mem (b + 5 + 3 * G + 2) = row.right ∧
        (∀ c, c ≠ b + 5 + 3 * G → c ≠ b + 5 + 3 * G + 1 → c ≠ b + 5 + 3 * G + 2 →
          y.mem c = x₈.mem c) ∧
        ∀ i : Fin 32, 14 ≤ i.val → y.regs i = x₈.regs i := by
      have hb₈ : x₈.regs Reg.base = b := (k₈₁ Reg.base (by decide) (by decide)).trans
        ((r₁ Reg.base (by decide) (by decide) (by decide)).trans hb)
      have hG₈ : x₈.regs Reg.eqnIdx = G := (k₈₁ Reg.eqnIdx (by decide) (by decide)).trans q₁
      have ht₈ : x₈.regs Reg.argD = row.tt := (k₈₁ Reg.argD (by decide) (by decide)).trans
        ((r₁ Reg.argD (by decide) (by decide) (by decide)).trans htt)
      have hl₈ : x₈.regs Reg.pairFst = row.left :=
        (k₈₁ Reg.pairFst (by decide) (by decide)).trans f₁
      have hr₈ : x₈.regs Reg.argA = row.right := (k₈₁ Reg.argA (by decide) (by decide)).trans a₁
      obtain ⟨-, -, -, f₆', f₅, f₄, f₃, f₂, f₁', f₇, f₈, -⟩ := hgl
      have e₁' : b + 5 + (G + G + G) = b + 5 + 3 * G := by omega
      have e₂' : b + 5 + (G + G + G) + 1 = b + 5 + 3 * G + 1 := by omega
      have e₃' : b + 5 + (G + G + G) + 1 + 1 = b + 5 + 3 * G + 2 := by omega
      refine WP.exists_execWithin ?_
      wram_exec [hb₈, hG₈, ht₈, hl₈, hr₈, f₁', f₂, f₃, f₄, f₅, f₆', f₇, f₈, e₁', e₂', e₃']
      refine ⟨by wram_simp, by wram_simp, by wram_simp, fun c h₁ h₂ h₃ => by wram_simp,
        fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
    have hmem₉ : x₉.mem = x₅.mem := funext fun c => by
      by_cases c₁ : c = b + 5 + 3 * G
      · rw [c₁, w₁, g₁]
      by_cases c₂ : c = b + 5 + 3 * G + 1
      · rw [c₂, w₂, g₂]
      by_cases c₃ : c = b + 5 + 3 * G + 2
      · rw [c₃, w₃, g₃]
      rw [wf c c₁ c₂ c₃, m₈, m₇, f₆ c (by simp only [List.length_singleton]; omega)]
    have K₉ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₉.regs i = x.regs i := by
      intro i hi hL
      rw [r₉ i hi, hreg₈ i hi] <;> first | exact K₃ i hi hL | (rintro rfl; exact hL (by decide))
    obtain ⟨hl₁, hl₂⟩ := rowLit_lt hrl'
    have haddrL : Fits w (b + 5 + 3 * N + E) := haddr.of_le (by omega)
    obtain ⟨hb₉, hN₉, hE₉, -⟩ := layoutRegs_of_frame K₉ hb hN hE hn
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteGateCode (L := ⟨b, N, E, n⟩) x₉ hb₉ hN₉ hE₉
      ((r₉ Reg.passVar (by decide)).trans ((r₈ Reg.passVar (by decide) (by decide)
        (by decide)).trans v₇))
      ((r₉ Reg.argB (by decide)).trans b₈) ((r₉ Reg.argC (by decide)).trans c₈) hGN hl₁ hl₂ h4
      hw haddrL (by rw [hmem₉]; exact hI₅) hP.gateRows_length
      hP.eqnRows_length (hP.fits_tt h4) hP.eqnRow_lt (hP.fits_out hw)
      (Fits.mono hP.gates_lt (by omega))
    dsimp only [Layout.phiAddr, Nat.add_zero] at ey Iy my
    refine ⟨y, (hpre (ExecWithin.branch_pos hc (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq
      (e₉.seq ey)))))))).mono (by omega), ?_, fun i hi hL => ?_, fun c hc' => ?_⟩
    · simp only [pSwapAuxIn, hrow, hsome, hrep, hcb, ↓reduceIte, hla, hln]; exact Iy
    · rw [ry i hi] <;> first | exact K₉ i hi hL | (rintro rfl; exact hL (by decide))
    · rw [my c (by omega), hmem₉, m₅, m₄, m₃]
      exact hmem₂ c hc'
  · -- the exchange with an unpaired parameter
    have hc : ¬ (Cond.eq d4 d5).Holds x₃ := by rw [Cond.holds_eq, d₃, z₃]; exact hcb
    have hNw' : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length + 1) := haddr.of_le (by omega)
    obtain ⟨x₄, e₄, m₄, k₄, R₄, r₄⟩ : ∃ y, ExecWithin w (ram[ dA ← #4; dA ← Reg.base + dA;
        Reg.argD ← *dA; dA ← Reg.argN + Reg.argN; dA ← dA + Reg.argN; dA ← Reg.base + dA;
        dC ← #5; dA ← dA + dC; dA ← dA + Reg.numE; Reg.passBase ← dA + Reg.numIn ] :
        Code .standard 32) x₃ y 10 ∧ y.mem = x₃.mem ∧ y.regs Reg.argD = P.pairs.length ∧
        y.regs Reg.passBase = b + 5 + 3 * N + E + n ∧
        ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argD → i ≠ Reg.passBase → y.regs i = x₃.regs i := by
      have hk₃ : x₃.mem (b + 4) = P.pairs.length := hI₃.pairCount
      have f₁ : Fits w (b + (N + N + N) + 5 + E + n) := haddr.of_le (by omega)
      have f₂ : Fits w (b + (N + N + N) + 5 + E) := haddr.of_le (by omega)
      have f₃ : Fits w (b + (N + N + N) + 5) := haddr.of_le (by omega)
      have f₄ : Fits w (b + (N + N + N)) := haddr.of_le (by omega)
      have f₅ : Fits w (N + N + N) := haddr.of_le (by omega)
      have f₆ : Fits w (N + N) := haddr.of_le (by omega)
      have f₇ : Fits w (b + 4) := haddr.of_le (by omega)
      have f₈ : Fits w 4 := haddr.of_le (by omega)
      have f₉ : Fits w 5 := haddr.of_le (by omega)
      have f₁₀ : Fits w P.pairs.length := haddr.of_le (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [hb₃, hN₃, hE₃, hn₃, hk₃, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀]
      exact ⟨rfl, by wram_simp, by wram_simp; omega, fun i hi h₁ h₂ => by
        fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
          exact absurd rfl h₂ | wram_simp⟩
    obtain ⟨x₅, e₅, m₅, M₅, r₅⟩ := exec_pmLoop (N := N) P.pairs x₄ R₄ k₄
      (fun j hj => by rw [m₄]; exact hI₃.pair (k := j) hj) hP.pair_lt hw
      (haddr.of_le (by omega))
    have hpm := pairedMask_lt (N := N) hP.pair_lt
    obtain ⟨W, hW⟩ : ∃ W, (rep.2 &&& P.params) ^^^ ((rep.2 &&& P.params) &&&
        pairedMask P.pairs) = W := ⟨_, rfl⟩
    have hmp : rep.2 &&& P.params < 2 ^ N := Nat.lt_of_le_of_lt Nat.and_le_left hm2
    have hWlt : W < 2 ^ N := hW ▸ Nat.xor_lt_two_pow hmp (Nat.lt_of_le_of_lt Nat.and_le_left hmp)
    obtain ⟨x₆, e₆, m₆, a₆, b₆, l₆, r₆⟩ : ∃ y, ExecWithin w (ram[ dA ← *Reg.base;
        dA ← Reg.tmp₂ &&& dA; dC ← dA &&& d5; Reg.argA ← dA ^^^ dC; Reg.argB ← Reg.pairSnd;
        Reg.passLen ← Reg.argN ] : Code .standard 32) x₅ y 6 ∧ y.mem = x₅.mem ∧
        y.regs Reg.argA = W ∧ y.regs Reg.argB = bb ∧ y.regs Reg.passLen = N ∧
        ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.passLen →
          y.regs i = x₅.regs i := by
      have k₅₃ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ [Reg.argD, Reg.passBase] →
          x₅.regs i = x₃.regs i := by
        intro i hi hL
        rw [r₅ i hi, r₄ i hi] <;> rintro rfl <;> exact hL (by decide)
      have hb₅ : x₅.regs Reg.base = b := (k₅₃ _ (by decide) (by decide)).trans hb₃
      have hu₅ : x₅.regs Reg.tmp₂ = rep.2 := (k₅₃ _ (by decide) (by decide)).trans hu₃
      have hs₅ : x₅.regs Reg.pairSnd = bb := (k₅₃ _ (by decide) (by decide)).trans hs₃
      have hN₅ : x₅.regs Reg.argN = N := (k₅₃ _ (by decide) (by decide)).trans hN₃
      have hpar₅ : x₅.mem b = P.params := by rw [m₅, m₄]; exact hI₃.params
      have f₁ : Fits w (rep.2 &&& P.params) := hmp.trans_le hNw
      have f₂ : Fits w ((rep.2 &&& P.params) &&& pairedMask P.pairs) :=
        f₁.of_le Nat.and_le_left
      have f₃ : Fits w W := hWlt.trans_le hNw
      have f₄ : Fits w ((rep.2 &&& P.params) ^^^ ((rep.2 &&& P.params) &&&
          pairedMask P.pairs)) := by rw [hW]; exact f₃
      have f₅ : Fits w N := haddr.of_le (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [hb₅, hu₅, hs₅, hN₅, hpar₅, M₅, hpar, f₁, f₂, f₃, f₄, f₅, hW]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun i hi h₁ h₂ h₃ => by
        fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
          exact absurd rfl h₂ | exact absurd rfl h₃ | wram_simp⟩
    obtain ⟨x₇, e₇, m₇, r₇, s₇⟩ := exec_otherBitCode x₆ a₆ b₆ l₆ (hWlt.trans_le hNw)
      (haddr.of_le (by omega))
    have hpred : (fun i => W.testBit i && i != bb) = (fun y => rep.2.testBit y && (y != bb) &&
        P.params.testBit y && !pPaired P y) := by
      funext y
      rw [← hW, ← testBit_pairedMask]
      simp only [Nat.testBit_xor, Nat.testBit_and]
      cases rep.2.testBit y <;> cases P.params.testBit y <;>
        cases (pairedMask P.pairs).testBit y <;> simp
    rw [hpred] at s₇
    have hreg₇ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₇.regs i = x.regs i := by
      intro i hi hL
      rw [r₇ i hi, r₆ i hi, r₅ i hi, r₄ i hi] <;>
        first | exact K₃ i hi hL | (rintro rfl; exact hL (by decide))
    have hN₇ : x₇.regs Reg.argN = N := (hreg₇ Reg.argN (by decide) (by decide)).trans hN
    have hmem₇ : ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) →
        x₇.mem c = x.mem c := fun c hc => by
      rw [m₇, m₆, m₅, m₄, m₃]; exact hmem₂ c hc
    have hI₇ : Stored ⟨b, N, E, n⟩ P x₇.mem := by rw [m₇, m₆, m₅, m₄]; exact hI₃
    have hpre₂ : ∀ {y : Data 32} {T : ℕ}, ExecWithin w (.branch (.eq Reg.wT Reg.argN)
        keepCode (.seq (ram[ Reg.passVar ← Reg.wT ]) (.seq swapWordCode swapCode))) x₇ y T →
        ExecWithin w saMain x y (findAffineRepTime N E + T + 15 * N + 13 * N + 40) := fun h =>
      (hpre (ExecWithin.branch_neg hc (e₄.seq (e₅.seq (e₆.seq (e₇.seq h)))))).mono (by omega)
    rcases hfind : (List.range N).find? (fun y => rep.2.testBit y && (y != bb) &&
        P.params.testBit y && !pPaired P y) with _ | yy
    · -- no candidate
      have hc₂ : (Cond.eq Reg.wT Reg.argN).Holds x₇ := by
        rw [Cond.holds_eq, s₇, hfind, Option.getD_none, hN₇]
      have ey := exec_keepCode (w := w) x₇
      refine ⟨x₇, (hpre₂ (ExecWithin.branch_pos hc₂ ey)).mono (by omega), ?_,
        fun i hi hL => hreg₇ i hi hL, fun c hc' => hmem₇ c hc'⟩
      simp only [pSwapAuxIn, hrow, hsome, hrep, hcb, ↓reduceIte, hfind]
      exact hI₇
    · have hyN : yy < N := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
      have hc₂ : ¬ (Cond.eq Reg.wT Reg.argN).Holds x₇ := by
        rw [Cond.holds_eq, s₇, hfind, Option.getD_some, hN₇]; omega
      obtain ⟨x₈, e₈, m₈, v₈, r₈⟩ : ∃ y, ExecWithin w (ram[ Reg.passVar ← Reg.wT ] :
          Code .standard 32) x₇ y 1 ∧ y.mem = x₇.mem ∧ y.regs Reg.passVar = yy ∧
          ∀ i : Fin 32, i ≠ Reg.passVar → y.regs i = x₇.regs i := by
        have hs' : x₇.regs Reg.wT = yy := by rw [s₇, hfind, Option.getD_some]
        exact ⟨_, ExecWithin.copy, Data.set_mem .., by simp [hs'],
          fun i h₁ => by rw [Data.set_regs, Function.update_of_ne h₁]⟩
      have k₈₃ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ [Reg.passVar, Reg.argA, Reg.argB, Reg.passLen,
          Reg.argD, Reg.passBase] → x₈.regs i = x₃.regs i := by
        intro i hi hL
        rw [r₈ i, r₇ i hi, r₆ i hi, r₅ i hi, r₄ i hi] <;> rintro rfl <;> exact hL (by decide)
      have hq₈ : x₈.regs Reg.argQ = a := (k₈₃ _ (by decide) (by decide)).trans hq₃
      have ht₈ : x₈.regs Reg.tmp₁ = rep.1.toNat := (k₈₃ _ (by decide) (by decide)).trans ht₃
      have hu₈ : x₈.regs Reg.tmp₂ = rep.2 := (k₈₃ _ (by decide) (by decide)).trans hu₃
      obtain ⟨x₉, e₉, m₉, w₉, r₉⟩ := exec_swapWordCode (rep := rep) x₈ v₈ hq₈
        ((r₈ Reg.argN (by decide)).trans hN₇) ht₈ hu₈ hm2 hyN haN hw
      have hu := swapWord_lt (x := yy) hm2 haN
      have hreg₉ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₉.regs i = x.regs i := by
        intro i hi hL
        rw [r₉ i hi, r₈ i] <;> first | exact hreg₇ i hi hL | (rintro rfl; exact hL (by decide))
      have haddrL : Fits w (b + 5 + 3 * N + E + n) := haddr.of_le (by omega)
      obtain ⟨hb₉, hN₉, hE₉, hn₉⟩ := layoutRegs_of_frame hreg₉ hb hN hE hn
      obtain ⟨y, ey, Iy, ry, my⟩ := exec_swapCode (L := ⟨b, N, E, n⟩) x₉ hb₉ hN₉ hE₉ hn₉
        ((r₉ Reg.passVar (by decide) (by decide)).trans v₈)
        ((r₉ Reg.argQ (by decide) (by decide)).trans hq₈) w₉ hyN haN hu hw
        haddrL (by rw [m₉, m₈]; exact hI₇) hP.gateRows_length
        hP.eqnRows_length hP.phiRows_length hpar hfaux hP.phiRow_lt
      dsimp only [Layout.phiAddr, Nat.add_zero] at ey my
      refine ⟨y, (hpre₂ (ExecWithin.branch_neg hc₂ (e₈.seq (e₉.seq ey)))).mono ?_, ?_,
        fun i hi hL => ?_, fun c hc' => ?_⟩
      · omega
      · simp only [pSwapAuxIn, hrow, hsome, hrep, hcb, ↓reduceIte, hfind]; exact Iy
      · rw [ry i hi] <;> first | exact hreg₉ i hi hL | (rintro rfl; exact hL (by decide))
      · rw [my c (by omega) (by omega) (by omega), m₉, m₈]
        exact hmem₇ c hc'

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
  have hrl := hP.rowLt_getD G
  obtain ⟨x₁, e₁, m₁, t₁, l₁, r₁, d₁, k₁⟩ :=
    exec_gateRowLoadCode (L := ⟨b, N, E, n⟩) x hb hv hGN h4 hw
      (haddr.of_le (by dsimp only [Layout.eqnAddr]; omega)) hI hP.gateRows_length rfl hrl
  have K₁ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₁.regs i = x.regs i := by
    intro i hi hL
    apply k₁ i hi <;> rintro rfl <;> exact hL (by decide)
  have hkeep : ∀ (y : Data 32), y.mem = x.mem →
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = x.regs i) →
      pAuxArgs P (P.gateRows.getD G ⟨0, 0, 0⟩) = none →
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.swapAuxIn G)) y.mem ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n ∧
      ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → y.mem c = x.mem c :=
    fun y my ky hnone =>
      have ⟨h₁, h₂, h₃, h₄⟩ := layoutRegs_of_frame ky hb hN hE hn
      ⟨by simp only [pApplyStep, pSwapAuxIn, hnone]; rw [my]; exact hI, h₁, h₂, h₃, h₄,
        fun c _ => by rw [my]⟩
  by_cases hl2 : 2 ≤ (P.gateRows.getD G ⟨0, 0, 0⟩).left
  swap
  · have hc : (Cond.lt Reg.tmp₁ dB).Holds x₁ := by rw [Cond.holds_lt, l₁, d₁]; omega
    have ey := exec_keepCode (w := w) x₁
    exact ⟨x₁, (e₁.seq (ExecWithin.branch_pos hc ey)).mono (by unfold swapAuxInTime; omega),
      hkeep x₁ (by rw [m₁]) (fun i hi hL => K₁ i hi hL)
        (by simp only [pAuxArgs, hl2, false_and, ↓reduceIte])⟩
  have hc₁ : ¬ (Cond.lt Reg.tmp₁ dB).Holds x₁ := by rw [Cond.holds_lt, l₁, d₁]; omega
  by_cases hr2 : 2 ≤ (P.gateRows.getD G ⟨0, 0, 0⟩).right
  swap
  · have hc : (Cond.lt Reg.tmp₂ dB).Holds x₁ := by rw [Cond.holds_lt, r₁, d₁]; omega
    have ey := exec_keepCode (w := w) x₁
    exact ⟨x₁, (e₁.seq (ExecWithin.branch_neg hc₁ (ExecWithin.branch_pos hc ey))).mono
      (by unfold swapAuxInTime; omega),
      hkeep x₁ (by rw [m₁]) (fun i hi hL => K₁ i hi hL)
        (by simp only [pAuxArgs, hr2, and_false, ↓reduceIte])⟩
  have hc₂ : ¬ (Cond.lt Reg.tmp₂ dB).Holds x₁ := by rw [Cond.holds_lt, r₁, d₁]; omega
  -- the auxiliary bits of the two arguments
  have hfaux : Fits w P.aux := Fits.mono hP.aux_lt (by omega)
  obtain ⟨x₂, e₂, m₂, d5₂, d6₂, d7₂, d8₂, dc₂, r₂⟩ : ∃ y, ExecWithin w saBits x₁ y 9 ∧
      y.mem = x₁.mem ∧ y.regs d5 = (P.gateRows.getD G ⟨0, 0, 0⟩).left - 2 ∧
      y.regs d6 = (P.gateRows.getD G ⟨0, 0, 0⟩).right - 2 ∧
      y.regs d7 = (P.aux.testBit ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2)).toNat ∧
      y.regs d8 = (P.aux.testBit ((P.gateRows.getD G ⟨0, 0, 0⟩).right - 2)).toNat ∧
      y.regs dC = 1 ∧ ∀ i : Fin 32, 14 ≤ i.val → y.regs i = x₁.regs i := by
    have hb₁ : x₁.regs Reg.base = b := (K₁ Reg.base (by decide) (by decide)).trans hb
    have haux₁ : x₁.mem (b + 1) = P.aux := by rw [m₁]; exact hI.aux
    have hN2 : Fits w (N + 2) := (fits_self w).of_le hw
    have f₁ : Fits w (b + 1) := haddr.of_le (by omega)
    have f₂ : Fits w 1 := haddr.of_le (by omega)
    have f₃ : Fits w ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2) :=
      hN2.of_le (by have := hrl.2.1; omega)
    have f₄ : Fits w ((P.gateRows.getD G ⟨0, 0, 0⟩).right - 2) :=
      hN2.of_le (by have := hrl.2.2; omega)
    have hsr : ∀ k, Fits w (P.aux >>> k) := fun k =>
      hfaux.of_le (Nat.shiftRight_le _ _)
    have f₅ := hsr ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2)
    have f₆ := hsr ((P.gateRows.getD G ⟨0, 0, 0⟩).right - 2)
    have hbt : ∀ k, Fits w (P.aux.testBit k).toNat := fun k => f₂.of_le (Bool.toNat_le _)
    have f₇ := hbt ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2)
    have f₈ := hbt ((P.gateRows.getD G ⟨0, 0, 0⟩).right - 2)
    refine WP.exists_execWithin ?_
    wram_exec [saBits, hb₁, haux₁, l₁, r₁, d₁, hl2, hr2, hfaux, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈,
      Nat.shiftRight_and_one]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  have K₂ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₂.regs i = x.regs i :=
    fun i hi hL => (r₂ i hi).trans (K₁ i hi hL)
  have hI₂ : Stored ⟨b, N, E, n⟩ P x₂.mem := by rw [m₂, m₁]; exact hI
  -- the auxiliary argument `a` from the register `ra` and the other argument `bb` from `rb`
  -- (`d5`, `d6` for the left argument, `d6`, `d5` for the right one), then `saMain`
  have hmain : ∀ (a bb : ℕ) (ra rb : Fin 32), (ra = d5 ∧ rb = d6 ∨ ra = d6 ∧ rb = d5) →
      x₂.regs ra = a → x₂.regs rb = bb → a < N → bb < N →
      pAuxArgs P (P.gateRows.getD G ⟨0, 0, 0⟩) = some (a, bb) →
      ∃ y, ExecWithin w (.seq (ram[ Reg.argQ ← ra; Reg.pairSnd ← rb ]) saMain) x₂ y
          (findAffineRepTime N E + 65 * N + 14 * E + 14 * n + 172) ∧
        Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.swapAuxIn G)) y.mem ∧
        y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧
        y.regs Reg.numIn = n ∧
        ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → y.mem c = x.mem c := by
    intro a bb ra rb hrr hra hrb haN hbN hsome
    obtain ⟨y₀, e₀, my₀, hq, hs, ky₀⟩ : ∃ y, ExecWithin w (ram[ Reg.argQ ← ra;
        Reg.pairSnd ← rb ] : Code .standard 32) x₂ y 2 ∧ y.mem = x₂.mem ∧
        y.regs Reg.argQ = a ∧ y.regs Reg.pairSnd = bb ∧
        ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argQ → i ≠ Reg.pairSnd → y.regs i = x₂.regs i := by
      rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine WP.exists_execWithin ?_ <;>
        wram_exec [hra, hrb] <;>
        exact ⟨rfl, by wram_simp, by wram_simp, fun i _ h₁ h₂ => by
          fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
    have K₀ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y₀.regs i = x.regs i := by
      intro i hi hL
      rw [ky₀ i hi] <;> first | exact K₂ i hi hL | (rintro rfl; exact hL (by decide))
    have hy₀ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argQ → i ≠ Reg.pairSnd → i ≠ Reg.argD →
        i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ → y₀.regs i = x.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ =>
      (ky₀ i hi h₁ h₂).trans ((r₂ i hi).trans (k₁ i hi h₃ h₄ h₅))
    obtain ⟨hb₀, hN₀, hE₀, hn₀⟩ := layoutRegs_of_frame K₀ hb hN hE hn
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_saMain y₀ hb₀ hN₀ hE₀ hn₀
      ((hy₀ Reg.passVar (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hv) hq hs
      ((ky₀ Reg.argD (by decide) (by decide) (by decide)).trans ((r₂ Reg.argD
        (by decide)).trans t₁))
      ((ky₀ Reg.tmp₁ (by decide) (by decide) (by decide)).trans ((r₂ Reg.tmp₁
        (by decide)).trans l₁))
      ((ky₀ Reg.tmp₂ (by decide) (by decide) (by decide)).trans ((r₂ Reg.tmp₂
        (by decide)).trans r₁)) hGN haN hbN hsome h4 hw haddr (by rw [my₀]; exact hI₂) hP hk
    obtain ⟨hby, hNy, hEy, hny⟩ := layoutRegs_of_frame ry hb₀ hN₀ hE₀ hn₀
    refine ⟨y, (e₀.seq ey).mono (by omega), by simp only [pApplyStep]; exact Iy, hby, hNy, hEy,
      hny, fun c hc => by rw [my c hc, my₀, m₂, m₁]⟩
  have hpre : ∀ {y : Data 32} {T : ℕ}, ExecWithin w (.branch (.eq d7 dC)
      (.seq (ram[ Reg.argQ ← d5; Reg.pairSnd ← d6 ]) saMain)
      (.branch (.eq d8 dC) (.seq (ram[ Reg.argQ ← d6; Reg.pairSnd ← d5 ]) saMain) keepCode))
      x₂ y T → ExecWithin w swapAuxInCode x y (T + 25) := fun h =>
    (e₁.seq (ExecWithin.branch_neg hc₁ (ExecWithin.branch_neg hc₂ (e₂.seq h)))).mono
      (by omega)
  have hlN : (P.gateRows.getD G ⟨0, 0, 0⟩).left - 2 < N := by have := hrl.2.1; omega
  have hrN : (P.gateRows.getD G ⟨0, 0, 0⟩).right - 2 < N := by have := hrl.2.2; omega
  by_cases ha₁ : P.aux.testBit ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2) = true
  · -- the left argument is auxiliary
    have hc : (Cond.eq d7 dC).Holds x₂ := by rw [Cond.holds_eq, d7₂, dc₂, ha₁, Bool.toNat_true]
    obtain ⟨y, ey, hy⟩ := hmain _ _ d5 d6 (.inl ⟨rfl, rfl⟩) d5₂ d6₂ hlN hrN
      (by simp only [pAuxArgs, hl2, hr2, and_self, ↓reduceIte, ha₁])
    exact ⟨y, (hpre (ExecWithin.branch_pos hc ey)).mono (by unfold swapAuxInTime; omega), hy⟩
  have hc : ¬ (Cond.eq d7 dC).Holds x₂ := by
    rw [Cond.holds_eq, d7₂, dc₂, Bool.eq_false_iff.mpr ha₁, Bool.toNat_false]; omega
  by_cases ha₂ : P.aux.testBit ((P.gateRows.getD G ⟨0, 0, 0⟩).right - 2) = true
  · -- the right argument is auxiliary
    have hc' : (Cond.eq d8 dC).Holds x₂ := by
      rw [Cond.holds_eq, d8₂, dc₂, ha₂, Bool.toNat_true]
    obtain ⟨y, ey, hy⟩ := hmain _ _ d6 d5 (.inr ⟨rfl, rfl⟩) d6₂ d5₂ hrN hlN
      (by simp only [pAuxArgs, hl2, hr2, and_self, ↓reduceIte, ha₁, ha₂,
        Bool.false_eq_true])
    exact ⟨y, (hpre (ExecWithin.branch_neg hc (ExecWithin.branch_pos hc' ey))).mono
      (by unfold swapAuxInTime; omega), hy⟩
  · -- no auxiliary argument
    have hc' : ¬ (Cond.eq d8 dC).Holds x₂ := by
      rw [Cond.holds_eq, d8₂, dc₂, Bool.eq_false_iff.mpr ha₂, Bool.toNat_false]; omega
    have ey := exec_keepCode (w := w) x₂
    exact ⟨x₂, (hpre (ExecWithin.branch_neg hc (ExecWithin.branch_neg hc' ey))).mono
      (by unfold swapAuxInTime; omega),
      hkeep x₂ (by rw [m₂, m₁]) (fun i hi hL => K₂ i hi hL)
        (by simp only [pAuxArgs, hl2, hr2, and_self, ↓reduceIte, ha₁, ha₂,
        Bool.false_eq_true])⟩

end Cslib.Algorithms.WordRAM.Refuter4n
