/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedMaskCode
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedDispatchCode
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Word-RAM code for the step choice of the packed `4n - 9d` refuter

`chooseCode` is one fixed standard-basis Word-RAM program that computes the step choice
`pChooseStep?` of the packed refuter on the memory image `Stored` of a packed state, and leaves it
in the registers read by the step program `stepCode`: the tag and the arguments of the step
(`StepRegs`), or the tag `11` when there is no step (`ChoiceRegs`). Its execution theorem
`exec_chooseCode` is stated in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`:
every instruction is charged). This file continues `PackedMaskCode` and `PackedDispatchCode`
(issue `#4322`, Milestone 4); it claims no running time for the refuter.

The program follows `PackedChoose`. The masks come from `maskCode`. Then every search is a scan
(`scanCode`): the least bit of a word (`bothBitsCode`) for `(D2)`, Cases 2 to 4 and the minimal
gate, a test of a gate row or an equation word for `(D1)`, `(D3)`, the movable gate and Case 5a,
and for `(D4)` the least bit of a word followed by a scan of the equation words for the equation
of the name found. The masks stay in registers, so the program writes no memory cell.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.ChoiceRegs`: the registers hold a step choice (`StepRegs`),
  or the tag `11` for none.
* `Cslib.Algorithms.WordRAM.Refuter4n.chooseLimit`: the register that holds `11` after the choice,
  for the test "the tag is below `11`" of a loop around the step program.
* `Cslib.Algorithms.WordRAM.Refuter4n.chooseCode`: the choice program, a fixed
  `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.chooseTime`: its instruction bound, for `N` names, `E`
  equation words and `k` pair records.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_chooseCode`: on the image of `P` with `CodeOK`, at the
  widths of the theorem, `chooseCode` leaves `pChooseStep? N E P` in the registers (`ChoiceRegs`)
  within `chooseTime N E k` instructions, `k` the number of pair records. It keeps the memory and
  the four registers that `stepCode` keeps.
* `Cslib.Algorithms.WordRAM.Refuter4n.chooseTime_mono`: `chooseTime` is monotone in the number of
  pair records.
* `Cslib.Algorithms.WordRAM.Refuter4n.ChoiceRegs.argA_lt_iff`: the tag is below `11` exactly when
  there is a step.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.exec_chooseCode`: on the image of a packed state that
  represents a valid state `S`, `chooseCode` leaves `chooseStep? S` in the registers.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Algorithms.WordRAM.XORSATDense
open Reg (mRead mOne mEq mPair mShare)

/-- The tags fit at every width `w ≥ 4`. -/
private theorem fits_11 {w : ℕ} (h4 : 4 ≤ w) : Fits w 11 :=
  Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)

/-- Scratch registers. -/
private abbrev c1 : Fin 32 := 1
private abbrev c2 : Fin 32 := 2
private abbrev c3 : Fin 32 := 3
private abbrev c4 : Fin 32 := 4
private abbrev c5 : Fin 32 := 5
private abbrev c6 : Fin 32 := 6
private abbrev c7 : Fin 32 := 7
private abbrev c8 : Fin 32 := 8
private abbrev c9 : Fin 32 := 9

/-! ### The masks in registers -/

/-- The register that holds `11` after `chooseCode`: the first value above the tags of the steps
(`StepRegs`). A loop around the step program tests `Reg.argA < chooseLimit`. -/
abbrev chooseLimit : Fin 32 := 31

/-- The registers hold the choice: the tag and the arguments of a step (`StepRegs`), or the tag
`11` when there is no step. -/
@[expose] def ChoiceRegs (regs : Fin 32 → ℕ) : Option StepChoice → Prop
  | some c => StepRegs regs c
  | none => regs Reg.argA = 11

/-- The tag in the registers is below `11` exactly when there is a step: the test of a loop
around the step program. -/
theorem ChoiceRegs.argA_lt_iff {regs : Fin 32 → ℕ} {o : Option StepChoice}
    (h : ChoiceRegs regs o) : regs Reg.argA < 11 ↔ o.isSome := by
  cases o with
  | none =>
    have h11 : regs Reg.argA = 11 := h
    simp [h11]
  | some c =>
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    cases c <;> (have h₁ := h.1; omega)


/-- The name read by the output. -/
private abbrev cU : Fin 32 := 25
/-- The bit of the name read by the output. -/
private abbrev mOut : Fin 32 := 30

/-- The registers that the searches keep: the four registers of the image and the masks. -/
private abbrev kept : List (Fin 32) :=
  [17, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31]

/-- The hypotheses of the choice program on the image of `P` at `b` in the memory `mem₀`. -/
private structure Env (w b N E n : ℕ) (P : PackedState) (mem₀ : ℕ → ℕ) : Prop where
  h4 : 4 ≤ w
  hw : N + 2 ≤ w
  haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length)
  img : Stored ⟨b, N, E, n⟩ P mem₀
  ok : CodeOK N E n P

/-- The state of the searches: the memory `mem₀`, the four registers of the image, and the masks
of `P` in their registers. -/
private structure Ctx (b N E n : ℕ) (P : PackedState) (mem₀ : ℕ → ℕ) (x : Data 32) : Prop where
  mem : x.mem = mem₀
  base : x.regs Reg.base = b
  argN : x.regs Reg.argN = N
  numE : x.regs Reg.numE = E
  numIn : x.regs Reg.numIn = n
  read : x.regs mRead = (pGateDeg N P).1
  one : x.regs mOne = pDegOne N E P
  eq : x.regs mEq = (pEqnDeg N E P).1
  pair : x.regs mPair = (pPairMasks N E P).1
  share : x.regs mShare = (pPairMasks N E P).2
  u : x.regs cU = P.out / 2 - 2
  out : x.regs mOut = codeBit (P.out / 2)
  lim : x.regs chooseLimit = 11

private theorem Ctx.of_kept {b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ} {x y : Data 32}
    (h : Ctx b N E n P mem₀ x) (hm : y.mem = x.mem) (hr : ∀ i ∈ kept, y.regs i = x.regs i) :
    Ctx b N E n P mem₀ y where
  mem := hm.trans h.mem
  base := (hr _ (by decide)).trans h.base
  argN := (hr _ (by decide)).trans h.argN
  numE := (hr _ (by decide)).trans h.numE
  numIn := (hr _ (by decide)).trans h.numIn
  read := (hr _ (by decide)).trans h.read
  one := (hr _ (by decide)).trans h.one
  eq := (hr _ (by decide)).trans h.eq
  pair := (hr _ (by decide)).trans h.pair
  share := (hr _ (by decide)).trans h.share
  u := (hr _ (by decide)).trans h.u
  out := (hr _ (by decide)).trans h.out
  lim := (hr _ (by decide)).trans h.lim

/-- The result of the choice program: the memory `mem₀`, the choice `o` in the registers, the
limit `11` and the four registers of the image. -/
private abbrev Post (b N E n : ℕ) (mem₀ : ℕ → ℕ) (o : Option StepChoice) (y : Data 32) : Prop :=
  y.mem = mem₀ ∧ ChoiceRegs y.regs o ∧ y.regs chooseLimit = 11 ∧ y.regs Reg.base = b ∧
    y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n

/-- The word-size bounds of the masks. -/
private structure MaskFits (w N E : ℕ) (P : PackedState) : Prop where
  params : Fits w P.params
  aux : Fits w P.aux
  gates : Fits w P.gates
  read : Fits w (pGateDeg N P).1
  eq : Fits w (pEqnDeg N E P).1
  one : Fits w (pDegOne N E P)
  pair : Fits w (pPairMasks N E P).1
  share : Fits w (pPairMasks N E P).2
  out : Fits w (codeBit (P.out / 2))

private theorem Env.maskFits {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}
    (h : Env w b N E n P mem₀) : MaskFits w N E P := by
  have hN2 : 2 ^ (N + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h.hw
  have hNw : 2 ^ N ≤ 2 ^ w := (Nat.pow_le_pow_right (by decide) (by omega)).trans hN2
  obtain ⟨hg₁, hg₂⟩ := h.ok.pGateDeg_lt
  obtain ⟨he₁, he₂⟩ := h.ok.pEqnDeg_lt
  obtain ⟨hp₁, hp₂⟩ := foldl_pairStep_lt N E P P.pairs (0, 0) (Nat.two_pow_pos N)
    (Nat.two_pow_pos N) h.ok.pair_lt
  have hout : P.out / 2 < N + 2 := by have := h.ok.out_lt; omega
  have g₁ : Fits w (pGateDeg N P).1 := hg₁.trans_le hNw
  have e₁ : Fits w (pEqnDeg N E P).1 := he₁.trans_le hN2
  refine ⟨h.ok.params_lt.trans_le hNw, h.ok.aux_lt.trans_le hNw, h.ok.gates_lt.trans_le hNw,
    g₁, e₁, ?_, hp₁.trans_le hNw, hp₂.trans_le hNw, (codeBit_lt hout).trans_le hNw⟩
  exact Nat.xor_lt_two_pow (Nat.or_lt_two_pow g₁ e₁) (Nat.and_lt_two_pow _
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (hg₂.trans_le hNw) (he₂.trans_le hN2))
      (Nat.and_lt_two_pow _ e₁)))

/-- The bound of a scan over the names fits. -/
private theorem Env.fits_succ {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}
    (hV : Env w b N E n P mem₀) : Fits w (N + 1) :=
  (fits_self w).of_le (Nat.le_of_succ_le hV.hw)

/-! ### The output -/

open Reg in
/-- The output after the masks: the argument code of the output into `c1`, with `2` in `c3`, its
name into `cU` and the bit of its code into `mOut`, the limit `11`, and the parameter bit of its
name into `c4`, with `1` in `c2`. -/
private def outCode : Code .standard 32 := ram[
  c1 ← #3; c1 ← base + c1; c1 ← *c1; c2 ← #1; c1 ← c1 >>> c2; c3 ← #2; cU ← c1 - c3;
  mOut ← c2 <<< c1; mOut ← mOut >>> c3; chooseLimit ← #11; c4 ← *base; c4 ← c4 >>> cU;
  c4 ← c4 &&& c2 ]

private theorem exec_outCode {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}
    (hV : Env w b N E n P mem₀) (z : Data 32) (hm : z.mem = mem₀) (hb : z.regs Reg.base = b)
    (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E) (hn : z.regs Reg.numIn = n)
    (hR : z.regs mRead = (pGateDeg N P).1) (hO : z.regs mOne = pDegOne N E P)
    (hQ : z.regs mEq = (pEqnDeg N E P).1) (hPr : z.regs mPair = (pPairMasks N E P).1)
    (hS : z.regs mShare = (pPairMasks N E P).2) :
    ∃ y, ExecWithin w outCode z y 13 ∧ Ctx b N E n P mem₀ y ∧
      y.regs c1 = P.out / 2 ∧ y.regs c2 = 1 ∧ y.regs c3 = 2 ∧
      y.regs c4 = (P.params.testBit (P.out / 2 - 2)).toNat := by
  have ho : z.mem (b + 3) = P.out := by rw [hm]; exact hV.img.out
  have hp : z.mem b = P.params := by rw [hm]; exact hV.img.params
  have f₁ : Fits w (b + 3) := hV.haddr.of_le (by omega)
  have f₂ : Fits w P.out := hV.ok.fits_out hV.hw
  have f₃ : Fits w 11 := fits_11 hV.h4
  have f₄ : Fits w (1 <<< (P.out / 2)) := by
    have := hV.ok.out_lt
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) (by have := hV.hw; omega)
  have f₅ := hV.maskFits.params
  have h1 : Fits w 1 := f₃.of_le (by decide)
  have hbit : ∀ d : Bool, Fits w d.toNat := fun d => h1.of_le (Bool.toNat_le d)
  have s₁ : P.out >>> 1 = P.out / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hcb : (1 <<< (P.out / 2)) >>> 2 = codeBit (P.out / 2) := rfl
  obtain ⟨y, e, m, ⟨U, Ob, Lm, C1, C2, C3, C4⟩, r⟩ : ∃ y, ExecWithin w outCode z y 13 ∧
      y.mem = z.mem ∧ (y.regs cU = P.out / 2 - 2 ∧ y.regs mOut = codeBit (P.out / 2) ∧
        y.regs chooseLimit = 11 ∧ y.regs c1 = P.out / 2 ∧ y.regs c2 = 1 ∧ y.regs c3 = 2 ∧
        y.regs c4 = (P.params.testBit (P.out / 2 - 2)).toNat) ∧
      ∀ i ∈ ([17, 18, 19, 21, 22, 24, 27, 28, 29] : List (Fin 32)), y.regs i = z.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec [outCode, hb, ho, hp, f₁, f₂, f₃, f₄, f₅, h1, hbit, s₁, hcb, Nat.shiftRight_and_one]
    exact ⟨rfl, ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp⟩, fun i hi => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  exact ⟨y, e, ⟨m.trans hm, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, U, Ob, Lm⟩,
    C1, C2, C3, C4⟩

/-! ### The tests of the row and word scans -/

private theorem toNat_or_toNat (a b : Bool) : a.toNat ||| b.toNat = (a || b).toNat := by
  cases a <;> cases b <;> rfl

private theorem toNat_xor_one (a : Bool) : a.toNat ^^^ 1 = (!a).toNat := by
  cases a <;> rfl

/-- The parity of the four bits of a truth table, as the affine test computes it. -/
private theorem parity_and_one (r : GateRow) :
    (r.tt ^^^ r.tt >>> 1 ^^^ r.tt >>> 2 ^^^ r.tt >>> 3) &&& 1 = (!rowAffine r).toNat := by
  unfold rowAffine
  generalize r.tt ^^^ r.tt >>> 1 ^^^ r.tt >>> 2 ^^^ r.tt >>> 3 = x
  rw [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

private theorem isDegenerateRow_eq (r : GateRow) :
    isDegenerateRow r = if r.left < 2 then true else if r.right < 2 then true
      else if r.left = r.right then true else false := by
  unfold isDegenerateRow
  split_ifs with h₁ h₂ h₃
  · rw [decide_eq_true h₁]; rfl
  · rw [decide_eq_false h₁, decide_eq_true h₂]; rfl
  · rw [decide_eq_false h₁, decide_eq_false h₂, h₃, beq_self_eq_true]; rfl
  · rw [decide_eq_false h₁, decide_eq_false h₂, beq_eq_false_iff_ne.mpr h₃]; rfl

open Reg in
/-- Whether the gate `Reg.scanIdx` is a gate with a degenerate row (`isDegenerateRow`), from the
gate table at `Reg.passBase` and the gate mask. -/
private def d1Test : Code .standard 32 := ram[
  c1 ← scanIdx + scanIdx; c1 ← c1 + scanIdx; c1 ← passBase + c1; c1 ← c1 + wS; c4 ← *c1;
  c1 ← c1 + wS; c5 ← *c1; c6 ← wS + wS; c7 ← base + c6; c7 ← *c7;
  c7 ← c7 >>> scanIdx; c7 ← c7 &&& wS; c8 ← wS;
  if c4 < c6 then [ c8 ← c8 ] else [
    if c5 < c6 then [ c8 ← c8 ] else [ if c4 = c5 then [ c8 ← c8 ] else [ c8 ← #0 ] ] ];
  result ← c7 &&& c8 ]

/-- **The `(D1)` scan.** With the gate table of the image of `P` in `Reg.passBase` and the bound
`N` in `Reg.passLen`, the scan of `d1Test` leaves `(pFindD1 P).getD N` in `Reg.wT` within
`29 N + 6` instructions. -/
private theorem exec_d1Scan {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hpb : x.regs Reg.passBase = b + 5)
    (hlen : x.regs Reg.passLen = N) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N)) (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (scanCode d1Test) x y (N * 29 + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = (pFindD1 P).getD N := by
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨y, ey, my, ry, Fy, -⟩ := exec_scanCode (T := 21) d1Test
    (fun J => P.gates.testBit J && isDegenerateRow (P.gateRows.getD J ⟨0, 0, 0⟩))
    x hlen ((fits_self w).of_le (by omega))
    (fun z hm hr hlt ho => by
      have hbz : z.regs Reg.base = b := (hr _ (by decide)).trans hb
      have hpz : z.regs Reg.passBase = b + 5 := (hr _ (by decide)).trans hpb
      generalize hK : z.regs Reg.scanIdx = K at hlt ⊢
      obtain ⟨-, g₂, g₃⟩ := (hm ▸ hI : Stored ⟨b, N, E, n⟩ P z.mem).rowWords hP hlt
      obtain ⟨-, hl, hr'⟩ := hP.rowLt_getD K
      have hg : z.mem (b + 2) = P.gates := by rw [hm]; exact hI.gates
      have f₁ : Fits w (b + 5 + (K + K + K) + 1 + 1) := haddr.of_le (by omega)
      have f₂ : Fits w P.gates := hP.gates_lt.trans_le hNw
      have h1 : Fits w 1 := haddr.of_le (by omega)
      have h2 : Fits w 2 := haddr.of_le (by omega)
      have h0 : Fits w 0 := Nat.two_pow_pos w
      have h11 : (1 : ℕ) + 1 = 2 := rfl
      have hbit : ∀ d : Bool, Fits w d.toNat := fun d => h1.of_le (Bool.toNat_le d)
      have hand1 : ∀ a : Bool, a.toNat &&& 1 = a.toNat := fun a => by
        simpa using Bool.toNat_and_toNat a true
      refine WP.exists_execWithin ?_
      unfold d1Test
      by_cases h₁ : (P.gateRows.getD K ⟨0, 0, 0⟩).left < 2 <;>
        by_cases h₂ : (P.gateRows.getD K ⟨0, 0, 0⟩).right < 2 <;>
        by_cases h₃ : (P.gateRows.getD K ⟨0, 0, 0⟩).left = (P.gateRows.getD K ⟨0, 0, 0⟩).right <;>
        wram_exec [hbz, hpz, hK, ho, g₂, g₃, hg, f₁, f₂, h0, h1, h2, h11, hbit, h₁, h₂, h₃,
          Nat.shiftRight_and_one, hand1, Nat.and_zero] <;>
        refine ⟨rfl, ?_, fun i hi => ?_⟩ <;>
        first
          | (rcases hi with rfl | rfl | rfl | rfl | hi
             all_goals first | wram_simp |
               (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp))
          | (wram_simp
             simp only [isDegenerateRow_eq, h₁, h₂, h₃, ↓reduceIte, Bool.and_true,
               Bool.and_false, Bool.toNat_false]))
  refine ⟨y, ey.mono (by omega), my, ry, ?_⟩
  rw [Fy, pFindD1, hP.gateRows_length]

open Reg in
/-- Whether the gate `Reg.scanIdx` is a gate with a movable row (`rowMovable`), from the gate
table at `Reg.passBase` and the gate mask. -/
private def movTest : Code .standard 32 := ram[
  c1 ← scanIdx + scanIdx; c1 ← c1 + scanIdx; c1 ← passBase + c1; c2 ← *c1; c1 ← c1 + wS;
  c4 ← *c1; c1 ← c1 + wS; c5 ← *c1; c6 ← wS + wS; c7 ← base + c6; c7 ← *c7;
  c8 ← c7 >>> scanIdx; c8 ← c8 &&& wS;
  c3 ← c2 >>> wS; c9 ← c2 ^^^ c3; c3 ← c2 >>> c6; c9 ← c9 ^^^ c3; c3 ← c6 + wS;
  c3 ← c2 >>> c3; c9 ← c9 ^^^ c3; c9 ← c9 &&& wS; c9 ← c9 ^^^ wS; c8 ← c8 &&& c9;
  c7 ← c7 <<< c6; c3 ← c7 >>> c4; c3 ← c3 &&& wS; c3 ← c3 ^^^ wS; c8 ← c8 &&& c3;
  c3 ← c7 >>> c5; c3 ← c3 &&& wS; c3 ← c3 ^^^ wS; result ← c8 &&& c3 ]

/-- The gate mask shifted by two bits fits in a word. -/
private theorem fits_shiftLeft_two {w N m : ℕ} (hm : m < 2 ^ N) (hw : N + 2 ≤ w) :
    Fits w (m <<< 2) := by
  have h : 2 ^ (N + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  rw [Fits, Nat.shiftLeft_eq]
  rw [pow_add] at h
  omega

/-- **The movable-gate scan.** With the gate table of the image of `P` in `Reg.passBase` and the
bound `N` in `Reg.passLen`, the scan of `movTest` leaves `(pFindMovable N P).getD N` in
`Reg.wT` within `40 N + 6` instructions. -/
private theorem exec_movScan {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hpb : x.regs Reg.passBase = b + 5)
    (hlen : x.regs Reg.passLen = N) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N)) (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (scanCode movTest) x y (N * 40 + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = (pFindMovable N P).getD N := by
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨y, ey, my, ry, Fy, -⟩ := exec_scanCode (T := 32) movTest
    (fun J => P.gates.testBit J && rowMovable P (P.gateRows.getD J ⟨0, 0, 0⟩))
    x hlen ((fits_self w).of_le (by omega))
    (fun z hm hr hlt ho => by
      have hbz : z.regs Reg.base = b := (hr _ (by decide)).trans hb
      have hpz : z.regs Reg.passBase = b + 5 := (hr _ (by decide)).trans hpb
      generalize hK : z.regs Reg.scanIdx = K at hlt ⊢
      obtain ⟨g₁, g₂, g₃⟩ := (hm ▸ hI : Stored ⟨b, N, E, n⟩ P z.mem).rowWords hP hlt
      obtain ⟨ht, hl, hr'⟩ := hP.rowLt_getD K
      have hg : z.mem (b + 2) = P.gates := by rw [hm]; exact hI.gates
      have f₁ : Fits w (b + 5 + (K + K + K) + 1 + 1) := haddr.of_le (by omega)
      have f₂ : Fits w P.gates := hP.gates_lt.trans_le hNw
      have f₃ : Fits w (P.gates <<< 2) := fits_shiftLeft_two hP.gates_lt hw
      have f₄ : Fits w (P.gateRows.getD K ⟨0, 0, 0⟩).tt := ht.trans_le
        ((by decide : (16 : ℕ) ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) h4))
      have h1 : Fits w 1 := haddr.of_le (by omega)
      have h2 : Fits w 2 := haddr.of_le (by omega)
      have h3 : Fits w 3 := haddr.of_le (by omega)
      have h11 : (1 : ℕ) + 1 = 2 := rfl
      have h21 : (2 : ℕ) + 1 = 3 := rfl
      have hbit : ∀ d : Bool, Fits w d.toNat := fun d => h1.of_le (Bool.toNat_le d)
      refine WP.exists_execWithin ?_
      wram_exec [movTest, hbz, hpz, hK, ho, g₁, g₂, g₃, hg, f₁, f₂, f₃, f₄, h1, h2, h3, h11, h21,
        hbit, Nat.shiftRight_and_one, parity_and_one, toNat_xor_one, Bool.toNat_and_toNat]
      exact ⟨rfl, by wram_simp; simp [rowMovable, codeIn, Bool.and_assoc], fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl | hi
        all_goals first | wram_simp |
          (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp)⟩)
  exact ⟨y, ey.mono (by omega), my, ry, Fy⟩

open Reg in
/-- Whether the gate `Reg.scanIdx` is a gate with a Case 5a row (`rowAndOnPair`), from the gate
table at `Reg.passBase`, the gate and parameter masks and the paired mask in `mPair`. -/
private def aopTest : Code .standard 32 := ram[
  c1 ← scanIdx + scanIdx; c1 ← c1 + scanIdx; c1 ← passBase + c1; c2 ← *c1; c1 ← c1 + wS;
  c4 ← *c1; c1 ← c1 + wS; c5 ← *c1; c6 ← wS + wS; c7 ← base + c6; c7 ← *c7;
  c8 ← c7 >>> scanIdx; c8 ← c8 &&& wS;
  c3 ← c2 >>> wS; c9 ← c2 ^^^ c3; c3 ← c2 >>> c6; c9 ← c9 ^^^ c3; c3 ← c6 + wS;
  c3 ← c2 >>> c3; c9 ← c9 ^^^ c3; c9 ← c9 &&& wS; c8 ← c8 &&& c9;
  c7 ← *base; c7 ← c7 <<< c6; c3 ← c7 >>> c4; c3 ← c3 &&& wS; c8 ← c8 &&& c3;
  c3 ← c7 >>> c5; c3 ← c3 &&& wS; c8 ← c8 &&& c3;
  c3 ← c4 - c6; c3 ← mPair >>> c3; c3 ← c3 &&& wS;
  c9 ← c5 - c6; c9 ← mPair >>> c9; c9 ← c9 &&& wS; c3 ← c3 ||| c9; c8 ← c8 &&& c3;
  if c4 = c5 then [ result ← #0 ] else [ result ← c8 ] ]

/-- **The Case 5a scan.** With the gate table of the image of `P` in `Reg.passBase`, the bound
`N` in `Reg.passLen` and a mask `M` in `mPair`, the scan of `aopTest` leaves the least gate with
`rowAndOnPair P M` (or `N`) in `Reg.wT` within `49 N + 6` instructions. -/
private theorem exec_aopScan {w b N E n M : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hpb : x.regs Reg.passBase = b + 5)
    (hlen : x.regs Reg.passLen = N) (hM : x.regs mPair = M) (hMw : Fits w M) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (scanCode aopTest) x y (N * 49 + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = ((List.range N).find? fun G => P.gates.testBit G &&
        rowAndOnPair P M (P.gateRows.getD G ⟨0, 0, 0⟩)).getD N := by
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨y, ey, my, ry, Fy, -⟩ := exec_scanCode (T := 41) aopTest
    (fun G => P.gates.testBit G && rowAndOnPair P M (P.gateRows.getD G ⟨0, 0, 0⟩))
    x hlen ((fits_self w).of_le (by omega))
    (fun z hm hr hlt ho => by
      have hbz : z.regs Reg.base = b := (hr _ (by decide)).trans hb
      have hpz : z.regs Reg.passBase = b + 5 := (hr _ (by decide)).trans hpb
      have hMz : z.regs mPair = M := (hr _ (by decide)).trans hM
      generalize hK : z.regs Reg.scanIdx = K at hlt ⊢
      obtain ⟨g₁, g₂, g₃⟩ := (hm ▸ hI : Stored ⟨b, N, E, n⟩ P z.mem).rowWords hP hlt
      obtain ⟨ht, hl, hr'⟩ := hP.rowLt_getD K
      have hg : z.mem (b + 2) = P.gates := by rw [hm]; exact hI.gates
      have hpm : z.mem b = P.params := by rw [hm]; exact hI.params
      have f₁ : Fits w (b + 5 + (K + K + K) + 1 + 1) := haddr.of_le (by omega)
      have f₂ : Fits w P.gates := hP.gates_lt.trans_le hNw
      have f₃ : Fits w (P.params <<< 2) := fits_shiftLeft_two hP.params_lt hw
      have f₄ : Fits w (P.gateRows.getD K ⟨0, 0, 0⟩).tt := ht.trans_le
        ((by decide : (16 : ℕ) ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) h4))
      have f₅ : Fits w P.params := hP.params_lt.trans_le hNw
      have h0 : Fits w 0 := Nat.two_pow_pos w
      have h1 : Fits w 1 := haddr.of_le (by omega)
      have h2 : Fits w 2 := haddr.of_le (by omega)
      have h3 : Fits w 3 := haddr.of_le (by omega)
      have h11 : (1 : ℕ) + 1 = 2 := rfl
      have h21 : (2 : ℕ) + 1 = 3 := rfl
      have hbit : ∀ d : Bool, Fits w d.toNat := fun d => h1.of_le (Bool.toNat_le d)
      refine WP.exists_execWithin ?_
      unfold aopTest
      by_cases h₁ : (P.gateRows.getD K ⟨0, 0, 0⟩).left = (P.gateRows.getD K ⟨0, 0, 0⟩).right <;>
        wram_exec [hbz, hpz, hMz, hK, ho, g₁, g₂, g₃, hg, hpm, f₁, f₂, f₃, f₄, f₅, hMw, h0, h1,
          h2, h3, h11, h21, hbit, h₁, Nat.shiftRight_and_one, parity_and_one, Bool.toNat_and_toNat,
          toNat_or_toNat] <;>
        refine ⟨rfl, ?_, fun i hi => ?_⟩ <;>
        first
          | (rcases hi with rfl | rfl | rfl | rfl | hi
             all_goals first | wram_simp |
               (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp))
          | (wram_simp
             first
               | (simp only [rowAndOnPair, h₁, bne_self_eq_false, Bool.and_false, Bool.false_and,
                   Bool.toNat_false]; done)
               | simp only [rowAndOnPair, codeIn, bne_iff_ne.mpr h₁, Bool.and_true,
                   Bool.and_assoc]))
  exact ⟨y, ey.mono (by omega), my, ry, Fy⟩

open Reg in
/-- Whether the equation `Reg.scanIdx` is alive with at most two terms (`atMostTwo`), from the
equation table at `Reg.passBase`. -/
private def d3Test : Code .standard 32 := ram[
  c1 ← passBase + scanIdx; c2 ← *c1; c3 ← argN + wS; c4 ← c2 >>> c3; c4 ← c4 &&& wS;
  c5 ← wS <<< argN; c6 ← c2 % c5; c7 ← c6 - wS; c6 ← c6 &&& c7; c7 ← c6 - wS;
  c6 ← c6 &&& c7; c8 ← #0;
  if c6 = c8 then [ result ← c4 ] else [ result ← #0 ] ]

/-- **The `(D3)` scan.** With the equation table of the image of `P` in `Reg.passBase` and the
bound `E` in `Reg.passLen`, the scan of `d3Test` leaves `(pFindD3 N E P).getD E` in
`Reg.wT` within `23 E + 6` instructions. -/
private theorem exec_d3Scan {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hN : x.regs Reg.argN = N) (hpb : x.regs Reg.passBase = b + 5 + 3 * N)
    (hlen : x.regs Reg.passLen = E) (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (scanCode d3Test) x y (E * 23 + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = (pFindD3 N E P).getD E := by
  obtain ⟨y, ey, my, ry, Fy, -⟩ := exec_scanCode (T := 15) d3Test
    (fun e => (P.eqnRows.getD e 0).testBit (N + 1) && atMostTwo (P.eqnRows.getD e 0 % 2 ^ N))
    x hlen (haddr.of_le (by omega))
    (fun z hm hr hlt ho => by
      have hNz : z.regs Reg.argN = N := (hr _ (by decide)).trans hN
      have hpz : z.regs Reg.passBase = b + 5 + 3 * N := (hr _ (by decide)).trans hpb
      generalize hK : z.regs Reg.scanIdx = K at hlt ⊢
      have hv : z.mem (b + 5 + 3 * N + K) = P.eqnRows.getD K 0 := by
        rw [hm]; exact hI.eqnRow (by rw [hP.eqnRows_length]; exact hlt)
      have f₂ := hP.fits_eqn hw K hlt
      generalize P.eqnRows.getD K 0 = v at hv f₂ ⊢
      have f₁ : Fits w (b + 5 + 3 * N + K) := haddr.of_le (by omega)
      have h0 : Fits w 0 := Nat.two_pow_pos w
      have h1 : Fits w 1 := haddr.of_le (by omega)
      have hbit : ∀ d : Bool, Fits w d.toNat := fun d => h1.of_le (Bool.toNat_le d)
      have f₃ : Fits w (N + 1) := (fits_self w).of_le (by omega)
      have f₄ : Fits w (2 ^ N) := Nat.pow_lt_pow_right (by decide) (by omega)
      have t₁ : 1 <<< N = 2 ^ N := Nat.one_shiftLeft _
      refine WP.exists_execWithin ?_
      unfold d3Test
      by_cases h₁ : v % 2 ^ N &&& (v % 2 ^ N - 1) &&& ((v % 2 ^ N &&& (v % 2 ^ N - 1)) - 1) = 0 <;>
        wram_exec [hNz, hpz, hK, ho, hv, f₁, f₂, f₃, f₄, h0, h1, hbit, t₁, h₁,
          Nat.shiftRight_and_one] <;>
        refine ⟨rfl, ?_, fun i hi => ?_⟩ <;>
        first
          | (rcases hi with rfl | rfl | rfl | rfl | hi
             all_goals first | wram_simp |
               (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp))
          | (wram_simp
             first
               | (rw [show atMostTwo (v % 2 ^ N) = true by
                     unfold atMostTwo; exact beq_iff_eq.mpr h₁, Bool.and_true])
               | rw [show atMostTwo (v % 2 ^ N) = false by
                     unfold atMostTwo; exact beq_eq_false_iff_ne.mpr h₁, Bool.and_false,
                   Bool.toNat_false]))
  exact ⟨y, ey.mono (by omega), my, ry, Fy⟩

open Reg in
/-- Whether the equation `Reg.scanIdx` is alive and its word has the bit `Reg.argQ`, from the
equation table at `Reg.passBase`. -/
private def eqnBitTest : Code .standard 32 := ram[
  c1 ← passBase + scanIdx; c4 ← *c1; c5 ← argN + wS; c5 ← c4 >>> c5; c5 ← c5 &&& wS;
  c4 ← c5 * c4; c4 ← c4 >>> argQ; result ← c4 &&& wS ]

/-- **The equation scan of `(D4)`.** With the equation table of the image of `P` in
`Reg.passBase`, the bound `E` in `Reg.passLen` and a name `a` in `Reg.argQ`, the scan of
`eqnBitTest` leaves the least alive equation with the bit `a` (or `E`) in `Reg.wT`
within `16 E + 6` instructions. -/
private theorem exec_eqnBitScan {w b N E n a : ℕ} {P : PackedState} (x : Data 32)
    (hN : x.regs Reg.argN = N) (hpb : x.regs Reg.passBase = b + 5 + 3 * N)
    (hlen : x.regs Reg.passLen = E) (ha : x.regs Reg.argQ = a) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (scanCode eqnBitTest) x y (E * 16 + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT =
        ((List.range E).find? fun e => (eqnMask N P e).testBit a).getD E := by
  obtain ⟨y, ey, my, ry, Fy, -⟩ := exec_scanCode (T := 8) eqnBitTest
    (fun e => (eqnMask N P e).testBit a) x hlen (haddr.of_le (by omega))
    (fun z hm hr hlt ho => by
      have hNz : z.regs Reg.argN = N := (hr _ (by decide)).trans hN
      have hpz : z.regs Reg.passBase = b + 5 + 3 * N := (hr _ (by decide)).trans hpb
      have haz : z.regs Reg.argQ = a := (hr _ (by decide)).trans ha
      generalize hK : z.regs Reg.scanIdx = K at hlt ⊢
      have hv : z.mem (b + 5 + 3 * N + K) = P.eqnRows.getD K 0 := by
        rw [hm]; exact hI.eqnRow (by rw [hP.eqnRows_length]; exact hlt)
      have f₁ : Fits w (b + 5 + 3 * N + K) := haddr.of_le (by omega)
      have f₂ : Fits w (P.eqnRows.getD K 0) := hP.fits_eqn hw K hlt
      have h1 : Fits w 1 := haddr.of_le (by omega)
      have hbit : ∀ d : Bool, Fits w d.toNat := fun d => h1.of_le (Bool.toNat_le d)
      have f₃ : Fits w (N + 1) := (fits_self w).of_le (by omega)
      have hmul := eqnMask_eq_mul N P K
      have f₆ : Fits w (eqnMask N P K) := (eqnMask_le N P K).trans_lt f₂
      refine WP.exists_execWithin ?_
      wram_exec [eqnBitTest, hNz, hpz, haz, hK, ho, hv, f₁, f₂, h1, hbit, f₃, ← hmul, f₆,
        Nat.shiftRight_and_one]
      exact ⟨rfl, by wram_simp, fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl | hi
        all_goals first | wram_simp |
          (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp)⟩)
  exact ⟨y, ey.mono (by omega), my, ry, Fy⟩

/-! ### One search after another -/

/-- One search: the scan `s`, then `hit` if it has a hit and `next` if not. A scan leaves its
bound in `Reg.passLen` and its first hit, or the bound, in `Reg.wT`. -/
private def stage (s hit next : Code .standard 32) : Code .standard 32 :=
  .seq s (.branch (.eq Reg.wT Reg.passLen) next hit)

/-- **One search.** If the scan `s` leaves `r.getD B` and the bound `B`, keeping the state of the
searches, then `stage s hit next` runs `hit` on a hit and `next` otherwise. -/
private theorem exec_stage {w b N E n B Ts T Th : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}
    (r : Option ℕ) (hrB : ∀ j, r = some j → j < B) (R : Data 32 → Prop)
    (s hit next : Code .standard 32) (o : Option StepChoice) (oh : ℕ → Option StepChoice)
    (z : Data 32) (hC : Ctx b N E n P mem₀ z)
    (hscan : ∃ z', ExecWithin w s z z' Ts ∧ z'.mem = z.mem ∧
      z'.regs Reg.wT = r.getD B ∧ z'.regs Reg.passLen = B ∧ R z' ∧
      ∀ i ∈ kept, z'.regs i = z.regs i)
    (hnext : ∀ z', Ctx b N E n P mem₀ z' →
      ∃ y, ExecWithin w next z' y T ∧ Post b N E n mem₀ o y)
    (hhit : ∀ j, r = some j → ∀ z', Ctx b N E n P mem₀ z' → R z' → z'.regs Reg.wT = j →
      ∃ y, ExecWithin w hit z' y Th ∧ Post b N E n mem₀ (oh j) y) :
    ∃ y, ExecWithin w (stage s hit next) z y (Ts + T + Th + 2) ∧
      Post b N E n mem₀ (r.elim o oh) y := by
  obtain ⟨z₁, e₁, m₁, F₁, L₁, R₁, k₁⟩ := hscan
  have hC₁ := hC.of_kept m₁ k₁
  cases hr : r with
  | none =>
    obtain ⟨y, ey, hy⟩ := hnext z₁ hC₁
    have hc : (Cond.eq Reg.wT Reg.passLen).Holds z₁ := by
      rw [Cond.holds_eq, F₁, L₁, hr]
      rfl
    exact ⟨y, (e₁.seq (ExecWithin.branch_pos hc ey)).mono (by omega), hy⟩
  | some j =>
    have hj := hrB j hr
    obtain ⟨y, ey, hy⟩ := hhit j hr z₁ hC₁ R₁ (by rw [F₁, hr]; rfl)
    have hc : ¬ (Cond.eq Reg.wT Reg.passLen).Holds z₁ := by
      rw [Cond.holds_eq, F₁, L₁, hr]
      exact Nat.ne_of_lt hj
    exact ⟨y, (e₁.seq (ExecWithin.branch_neg hc ey)).mono (by omega), hy⟩

open Reg in
/-- No step: the tag `11`. -/
private def noneCode : Code .standard 32 := ram[ argA ← #11 ]

open Reg in
/-- A step with one argument: the hit of the scan and the tag. -/
private def hitCode (tag : ℕ) : Code .standard 32 := ram[ passVar ← wT; argA ← #tag ]

private theorem exec_noneCode {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ} (h4 : 4 ≤ w)
    (z : Data 32) (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w noneCode z y 1 ∧ Post b N E n mem₀ none y := by
  have f := fits_11 h4
  obtain ⟨y, e, m, t, r⟩ : ∃ y, ExecWithin w noneCode z y 1 ∧ y.mem = z.mem ∧
      y.regs Reg.argA = 11 ∧ ∀ i ∈ kept, y.regs i = z.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec [noneCode, f]
    exact ⟨rfl, by wram_simp, fun i hi => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  have hC' := hC.of_kept m r
  exact ⟨y, e, hC'.mem, t, hC'.lim, hC'.base, hC'.argN, hC'.numE, hC'.numIn⟩

private theorem exec_hitCode {w b N E n tag j : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}
    (c : StepChoice)
    (hc : ∀ regs : Fin 32 → ℕ, regs Reg.argA = tag → regs Reg.passVar = j → StepRegs regs c)
    (htag : Fits w tag) (z : Data 32) (hC : Ctx b N E n P mem₀ z)
    (hF : z.regs Reg.wT = j) :
    ∃ y, ExecWithin w (hitCode tag) z y 2 ∧ Post b N E n mem₀ (some c) y := by
  obtain ⟨y, e, m, t, v, r⟩ : ∃ y, ExecWithin w (hitCode tag) z y 2 ∧ y.mem = z.mem ∧
      y.regs Reg.argA = tag ∧ y.regs Reg.passVar = j ∧ ∀ i ∈ kept, y.regs i = z.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec [hitCode, hF, htag]
    exact ⟨rfl, by wram_simp, by wram_simp, fun i hi => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  have hC' := hC.of_kept m r
  exact ⟨y, e, hC'.mem, hc y.regs t v, hC'.lim, hC'.base, hC'.argN, hC'.numE, hC'.numIn⟩

/-- A scan for the least bit of a word: the word into `Reg.argA` and `Reg.argD` and the bound
`N` into `Reg.passLen` by `g`, then `bothBitsCode`. -/
private theorem scan_lowBit {w N Tg W : ℕ} (g : Code .standard 32) (z : Data 32)
    (hW : Fits w W) (hfN : Fits w (N + 1))
    (hg : ∃ z', ExecWithin w g z z' Tg ∧ z'.mem = z.mem ∧ z'.regs Reg.argA = W ∧
      z'.regs Reg.argD = W ∧ z'.regs Reg.passLen = N ∧ ∀ i ∈ kept, z'.regs i = z.regs i) :
    ∃ z', ExecWithin w (.seq g bothBitsCode) z z' (Tg + 13 * N + 6) ∧ z'.mem = z.mem ∧
      z'.regs Reg.wT = (lowBit? N W).getD N ∧ z'.regs Reg.passLen = N ∧ True ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  obtain ⟨z₁, e₁, m₁, A₁, D₁, L₁, k₁⟩ := hg
  obtain ⟨z₂, e₂, m₂, r₂, F₂⟩ := exec_bothBitsCode z₁ A₁ D₁ L₁ hW hW hfN
  have hfun : (fun i => W.testBit i && W.testBit i) = fun i => W.testBit i :=
    funext fun i => Bool.and_self _
  refine ⟨z₂, (e₁.seq e₂).mono (by omega), by rw [m₂, m₁], ?_, (r₂ _ (by decide)).trans L₁,
    trivial, fun i hi => ?_⟩
  · rw [F₂, hfun, lowBit?]
  · rw [r₂ i (by revert i; decide), k₁ i hi]

/-! ### The words of the bit scans -/

open Reg in
/-- The word of `(D2)`. -/
private def gD2 : Code .standard 32 := ram[
  c1 ← #2; c1 ← base + c1; c1 ← *c1; c2 ← mRead ||| mOut; c2 ← c1 &&& c2; argA ← c1 ^^^ c2;
  argD ← argA; passLen ← argN ]

open Reg in
/-- The word of `(D4)`. -/
private def gD4 : Code .standard 32 := ram[
  c1 ← *base; c1 ← c1 &&& mOne; c1 ← c1 &&& mEq; c2 ← mPair ||| mOut; c2 ← c1 &&& c2;
  argA ← c1 ^^^ c2; argD ← argA; passLen ← argN ]

open Reg in
/-- The word of Case 2. -/
private def gDeg : Code .standard 32 := ram[
  c1 ← *base; c1 ← c1 &&& mPair; c2 ← c1 &&& mOne; argA ← c1 ^^^ c2; argD ← argA;
  passLen ← argN ]

open Reg in
/-- The word of Case 3. -/
private def gShare : Code .standard 32 := ram[
  c1 ← *base; argA ← c1 &&& mShare; argD ← argA; passLen ← argN ]

open Reg in
/-- The word of Case 4. -/
private def gSys : Code .standard 32 := ram[
  c1 ← *base; c1 ← c1 &&& mPair; argA ← c1 &&& mEq; argD ← argA; passLen ← argN ]

open Reg in
/-- The gate mask, for the minimal gate. -/
private def gMin : Code .standard 32 := ram[
  c1 ← #2; c1 ← base + c1; argA ← *c1; argD ← argA; passLen ← argN ]

open Reg in
/-- The gate table for a scan of the gate rows. -/
private def gGate : Code .standard 32 := ram[ c1 ← #5; passBase ← base + c1; passLen ← argN ]

open Reg in
/-- The equation table for a scan of the equation words. -/
private def gEqn : Code .standard 32 := ram[
  c1 ← argN + argN; c1 ← c1 + argN; c2 ← #5; c1 ← c1 + c2; passBase ← base + c1;
  passLen ← numE ]

section Glue

variable {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}

/-- The parameter mask in the memory of the searches. -/
private theorem Ctx.params (hV : Env w b N E n P mem₀) {z : Data 32}
    (hC : Ctx b N E n P mem₀ z) : z.mem b = P.params := by
  rw [hC.mem]; exact hV.img.params

/-- The gate mask in the memory of the searches. -/
private theorem Ctx.gates (hV : Env w b N E n P mem₀) {z : Data 32}
    (hC : Ctx b N E n P mem₀ z) : z.mem (b + 2) = P.gates := by
  rw [hC.mem]; exact hV.img.gates

private theorem exec_gD2 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ z', ExecWithin w gD2 z z' 8 ∧ z'.mem = z.mem ∧ z'.regs Reg.argA = pDeadMask N P ∧
      z'.regs Reg.argD = pDeadMask N P ∧ z'.regs Reg.passLen = N ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  have f₁ : Fits w (b + 2) := hV.haddr.of_le (by omega)
  obtain ⟨-, -, fg, fr, -, -, -, -, fo⟩ := hV.maskFits
  refine WP.exists_execWithin ?_
  wram_exec [gD2, hC.base, hC.argN, hC.read, hC.out, hC.gates hV, f₁, fg, fr, fo]
  exact ⟨rfl, by wram_simp; rfl, by wram_simp; rfl, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

private theorem exec_gD4 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ z', ExecWithin w gD4 z z' 8 ∧ z'.mem = z.mem ∧ z'.regs Reg.argA = pUnitMask N E P ∧
      z'.regs Reg.argD = pUnitMask N E P ∧ z'.regs Reg.passLen = N ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  obtain ⟨fp, -, -, -, fe, f1, fq, -, fo⟩ := hV.maskFits
  refine WP.exists_execWithin ?_
  wram_exec [gD4, hC.base, hC.argN, hC.one, hC.eq, hC.pair, hC.out, hC.params hV, fp, fe, f1,
    fq, fo]
  exact ⟨rfl, by wram_simp; rfl, by wram_simp; rfl, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

private theorem exec_gDeg (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ z', ExecWithin w gDeg z z' 6 ∧ z'.mem = z.mem ∧ z'.regs Reg.argA = pDegPairMask N E P ∧
      z'.regs Reg.argD = pDegPairMask N E P ∧ z'.regs Reg.passLen = N ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  obtain ⟨fp, -, -, -, -, f1, fq, -, -⟩ := hV.maskFits
  refine WP.exists_execWithin ?_
  wram_exec [gDeg, hC.base, hC.argN, hC.one, hC.pair, hC.params hV, fp, f1, fq]
  exact ⟨rfl, by wram_simp; rfl, by wram_simp; rfl, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

private theorem exec_gShare (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ z', ExecWithin w gShare z z' 4 ∧ z'.mem = z.mem ∧ z'.regs Reg.argA = pShareMask N E P ∧
      z'.regs Reg.argD = pShareMask N E P ∧ z'.regs Reg.passLen = N ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  obtain ⟨fp, -, -, -, -, -, -, fs, -⟩ := hV.maskFits
  refine WP.exists_execWithin ?_
  wram_exec [gShare, hC.base, hC.argN, hC.share, hC.params hV, fp, fs]
  exact ⟨rfl, by wram_simp; rfl, by wram_simp; rfl, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

private theorem exec_gSys (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ z', ExecWithin w gSys z z' 5 ∧ z'.mem = z.mem ∧ z'.regs Reg.argA = pInSystemMask N E P ∧
      z'.regs Reg.argD = pInSystemMask N E P ∧ z'.regs Reg.passLen = N ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  obtain ⟨fp, -, -, -, fe, -, fq, -, -⟩ := hV.maskFits
  refine WP.exists_execWithin ?_
  wram_exec [gSys, hC.base, hC.argN, hC.eq, hC.pair, hC.params hV, fp, fe, fq]
  exact ⟨rfl, by wram_simp; rfl, by wram_simp; rfl, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

private theorem exec_gMin (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ z', ExecWithin w gMin z z' 5 ∧ z'.mem = z.mem ∧ z'.regs Reg.argA = P.gates ∧
      z'.regs Reg.argD = P.gates ∧ z'.regs Reg.passLen = N ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  have f₁ : Fits w (b + 2) := hV.haddr.of_le (by omega)
  refine WP.exists_execWithin ?_
  have fg := hV.maskFits.gates
  wram_exec [gMin, hC.base, hC.argN, hC.gates hV, f₁, fg]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

private theorem exec_gGate (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ z', ExecWithin w gGate z z' 3 ∧ z'.mem = z.mem ∧ z'.regs Reg.passBase = b + 5 ∧
      z'.regs Reg.passLen = N ∧ ∀ i ∈ kept, z'.regs i = z.regs i := by
  have f₁ : Fits w (b + 5) := hV.haddr.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [gGate, hC.base, hC.argN, f₁]
  exact ⟨rfl, by wram_simp, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

private theorem exec_gEqn (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ z', ExecWithin w gEqn z z' 6 ∧ z'.mem = z.mem ∧ z'.regs Reg.passBase = b + 5 + 3 * N ∧
      z'.regs Reg.passLen = E ∧ ∀ i ∈ kept, z'.regs i = z.regs i := by
  have f₁ : Fits w (b + (N + N + N + 5)) := hV.haddr.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [gEqn, hC.base, hC.argN, hC.numE, f₁]
  exact ⟨rfl, by wram_simp; omega, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

end Glue

/-! ### The steps with a second argument -/

section Hits

variable {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}

/-- The two argument codes of the gate row `G` of the image, at the addresses that the hit
programs compute. -/
private theorem Stored.rowArgs {G : ℕ} {mem : ℕ → ℕ} (hI : Stored ⟨b, N, E, n⟩ P mem)
    (hP : CodeOK N E n P) (hG : G < N) :
    mem (b + (G + G + G + 5) + 1) = (P.gateRows.getD G ⟨0, 0, 0⟩).left ∧
      mem (b + (G + G + G + 5) + 1 + 1) = (P.gateRows.getD G ⟨0, 0, 0⟩).right := by
  obtain ⟨-, g₂, g₃⟩ := hI.rowWords hP hG
  rw [show b + (G + G + G + 5) = b + 5 + (G + G + G) by omega]
  exact ⟨g₂, g₃⟩

open Reg in
/-- Case 5b on the minimal gate `Reg.wT`: the tag `9` if it has an auxiliary argument,
else `11` if the output reads it, else `10`. -/
private def minHit : Code .standard 32 := ram[
  passVar ← wT; c1 ← passVar + passVar; c1 ← c1 + passVar; c2 ← #5; c1 ← c1 + c2;
  c1 ← base + c1; c3 ← #1; c1 ← c1 + c3; c4 ← *c1; c1 ← c1 + c3; c5 ← *c1;
  c6 ← base + c3; c6 ← *c6; c7 ← #2; c6 ← c6 <<< c7; c8 ← c6 >>> c4; c8 ← c8 &&& c3;
  c9 ← c6 >>> c5; c9 ← c9 &&& c3; c8 ← c8 ||| c9;
  if c8 = c3 then [ argA ← #9 ]
  else [ if cU = passVar then [ argA ← #11 ] else [ argA ← #10 ] ] ]

private theorem exec_minHit (hV : Env w b N E n P mem₀) {G : ℕ} (hG : G < N) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) (hF : z.regs Reg.wT = G) :
    ∃ y, ExecWithin w minHit z y 26 ∧ Post b N E n mem₀
      (if rowAuxIn P (P.gateRows.getD G ⟨0, 0, 0⟩) then some (.swapAuxIn G)
        else if P.out / 2 - 2 = G then none else some (.pairCreation G)) y := by
  obtain ⟨g₂, g₃⟩ := (hC.mem ▸ hV.img : Stored ⟨b, N, E, n⟩ P z.mem).rowArgs hV.ok hG
  generalize P.gateRows.getD G ⟨0, 0, 0⟩ = r at g₂ g₃ ⊢
  have ha : z.mem (b + 1) = P.aux := by rw [hC.mem]; exact hV.img.aux
  have f₁ : Fits w (b + (G + G + G + 5) + 1 + 1) := hV.haddr.of_le (by omega)
  have f₂ : Fits w (P.aux <<< 2) := fits_shiftLeft_two hV.ok.aux_lt hV.hw
  have f₃ := hV.maskFits.aux
  have f₁₁ := fits_11 hV.h4
  have f₁₀ : Fits w 10 := f₁₁.of_le (by decide)
  have f₉ : Fits w 9 := f₁₁.of_le (by decide)
  have h1 : Fits w 1 := f₁₁.of_le (by decide)
  have hbit : ∀ d : Bool, Fits w d.toNat := fun d => h1.of_le (Bool.toNat_le d)
  obtain ⟨y, e, m, t, v, k⟩ : ∃ y, ExecWithin w minHit z y 26 ∧ y.mem = z.mem ∧
      y.regs Reg.argA = (if rowAuxIn P r then 9 else if P.out / 2 - 2 = G then 11 else 10) ∧
      y.regs Reg.passVar = G ∧ ∀ i ∈ kept, y.regs i = z.regs i := by
    refine WP.exists_execWithin ?_
    unfold minHit
    cases hax : ((P.aux <<< 2).testBit r.left || (P.aux <<< 2).testBit r.right) <;>
      by_cases hu : P.out / 2 - 2 = G
    all_goals
      wram_exec [hC.base, hC.u, hF, g₂, g₃, ha, f₁, f₂, f₃, f₉, f₁₀, f₁₁, h1, hbit, hax, hu,
        Nat.shiftRight_and_one, toNat_or_toNat]
      refine ⟨rfl, ?_, by wram_simp, fun i hi => by
        fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
      wram_simp
      simp only [rowAuxIn, codeIn, hax, hu, Bool.false_eq_true, ↓reduceIte]
  have hC' := hC.of_kept m k
  refine ⟨y, e, hC'.mem, ?_, hC'.lim, hC'.base, hC'.argN, hC'.numE, hC'.numIn⟩
  split_ifs at t ⊢
  · exact ⟨t, v⟩
  · exact t
  · exact ⟨t, v⟩

open Reg in
/-- Case 5a on the gate `Reg.wT`: its paired argument into `Reg.argQ`, and the tag `11`
if the output reads the gate, else `8`. -/
private def aopHit : Code .standard 32 := ram[
  passVar ← wT; c1 ← passVar + passVar; c1 ← c1 + passVar; c2 ← #5; c1 ← c1 + c2;
  c1 ← base + c1; c3 ← #1; c1 ← c1 + c3; c4 ← *c1; c1 ← c1 + c3; c5 ← *c1;
  c6 ← #2; c7 ← c4 - c6; c8 ← mPair >>> c7; c8 ← c8 &&& c3;
  if c8 = c3 then [ argQ ← c7 ] else [ argQ ← c5 - c6 ];
  if cU = passVar then [ argA ← #11 ] else [ argA ← #8 ] ]

private theorem exec_aopHit (hV : Env w b N E n P mem₀) {G : ℕ} (hG : G < N) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) (hF : z.regs Reg.wT = G) :
    ∃ y, ExecWithin w aopHit z y 21 ∧ Post b N E n mem₀
      (if P.out / 2 - 2 = G then none else some (.andOnPair G
        (if (pPairMasks N E P).1.testBit ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2) then
          (P.gateRows.getD G ⟨0, 0, 0⟩).left - 2
        else (P.gateRows.getD G ⟨0, 0, 0⟩).right - 2))) y := by
  obtain ⟨g₂, g₃⟩ := (hC.mem ▸ hV.img : Stored ⟨b, N, E, n⟩ P z.mem).rowArgs hV.ok hG
  obtain ⟨-, hl, hr⟩ := hV.ok.rowLt_getD G
  generalize P.gateRows.getD G ⟨0, 0, 0⟩ = r at g₂ g₃ hl hr ⊢
  have hfN : Fits w (N + 2) := (fits_self w).of_le hV.hw
  have f₁ : Fits w (b + (G + G + G + 5) + 1 + 1) := hV.haddr.of_le (by omega)
  have f₂ := hV.maskFits.pair
  have f₃ : Fits w r.left := hfN.of_le hl.le
  have f₄ : Fits w r.right := hfN.of_le hr.le
  have f₁₁ := fits_11 hV.h4
  have f₈ : Fits w 8 := f₁₁.of_le (by decide)
  have h1 : Fits w 1 := f₁₁.of_le (by decide)
  have hbit : ∀ d : Bool, Fits w d.toNat := fun d => h1.of_le (Bool.toNat_le d)
  obtain ⟨y, e, m, t, v, q, k⟩ : ∃ y, ExecWithin w aopHit z y 21 ∧ y.mem = z.mem ∧
      y.regs Reg.argA = (if P.out / 2 - 2 = G then 11 else 8) ∧ y.regs Reg.passVar = G ∧
      y.regs Reg.argQ = (if (pPairMasks N E P).1.testBit (r.left - 2) then r.left - 2
        else r.right - 2) ∧ ∀ i ∈ kept, y.regs i = z.regs i := by
    refine WP.exists_execWithin ?_
    unfold aopHit
    cases hb : (pPairMasks N E P).1.testBit (r.left - 2) <;> by_cases hu : P.out / 2 - 2 = G
    all_goals
      wram_exec [hC.base, hC.u, hC.pair, hF, g₂, g₃, f₁, f₂, f₃, f₄, f₈, f₁₁, h1, hbit, hb, hu,
        Nat.shiftRight_and_one]
      refine ⟨rfl, ?_, by wram_simp, ?_, fun i hi => by
        fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
      · wram_simp
        simp only [hu, ↓reduceIte]
      · first
          | (wram_simp; done)
          | (wram_simp; simp only [Bool.false_eq_true, ↓reduceIte])
  have hC' := hC.of_kept m k
  refine ⟨y, e, hC'.mem, ?_, hC'.lim, hC'.base, hC'.argN, hC'.numE, hC'.numIn⟩
  by_cases hu : P.out / 2 - 2 = G
  · rw [ite_eq_left hu] at t ⊢
    exact t
  · rw [ite_eq_right hu] at t ⊢
    exact ⟨t, v, q⟩

open Reg in
/-- Between the two scans of `(D4)`: the name found into `Reg.passVar` and `Reg.argQ`, then the
equation table. -/
private def d4Mid : Code .standard 32 := ram[
  passVar ← wT; argQ ← wT; c1 ← argN + argN; c1 ← c1 + argN; c2 ← #5;
  c1 ← c1 + c2; passBase ← base + c1; passLen ← numE ]

open Reg in
/-- After the two scans of `(D4)`: no hit if the first scan had none. -/
private def d4Fin : Code .standard 32 := ram[
  if passVar = argN then [ wT ← passLen ] else [ wT ← wT ] ]

open Reg in
/-- The step of `(D4)`: the equation found into `Reg.argQ`, and the tag. -/
private def d4Hit : Code .standard 32 := ram[ argQ ← wT; argA ← #3 ]

/-- The scan of `(D4)`: the least name of `pUnitMask`, then the least alive equation with that
name. -/
private def sD4 : Code .standard 32 :=
  .seq (.seq gD4 bothBitsCode) (.seq d4Mid (.seq (scanCode eqnBitTest) d4Fin))

/-- The equation of `(D4)`, if there is a name and an equation. -/
private abbrev d4Eqn (N E : ℕ) (P : PackedState) : Option ℕ :=
  (lowBit? N (pUnitMask N E P)).bind fun x =>
    (List.range E).find? fun e => (eqnMask N P e).testBit x

private theorem exec_sD4 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ z', ExecWithin w sD4 z z' (13 * N + 16 * E + 31) ∧ z'.mem = z.mem ∧
      z'.regs Reg.wT = (d4Eqn N E P).getD E ∧ z'.regs Reg.passLen = E ∧
      z'.regs Reg.passVar = (lowBit? N (pUnitMask N E P)).getD N ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  have hF := hV.maskFits
  have hfN : Fits w (N + 1) := hV.fits_succ
  have hWf : Fits w (pUnitMask N E P) := andNot_lt _ (Nat.and_lt_two_pow _ hF.eq)
  obtain ⟨z₁, e₁, m₁, F₁, L₁, -, k₁⟩ := scan_lowBit gD4 z hWf hfN (exec_gD4 hV z hC)
  have hC₁ := hC.of_kept m₁ k₁
  generalize hX : (lowBit? N (pUnitMask N E P)).getD N = X at F₁
  obtain ⟨z₂, e₂, m₂, V₂, Q₂, p₂, l₂, k₂⟩ : ∃ y, ExecWithin w d4Mid z₁ y 8 ∧ y.mem = z₁.mem ∧
      y.regs Reg.passVar = X ∧ y.regs Reg.argQ = X ∧ y.regs Reg.passBase = b + 5 + 3 * N ∧
      y.regs Reg.passLen = E ∧ ∀ i ∈ kept, y.regs i = z₁.regs i := by
    have f₁ : Fits w (b + (N + N + N + 5)) := hV.haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [d4Mid, hC₁.base, hC₁.argN, hC₁.numE, F₁, f₁]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp; omega, by wram_simp, fun i hi => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  have hC₂ := hC₁.of_kept m₂ k₂
  obtain ⟨z₃, e₃, m₃, r₃, F₃⟩ := exec_eqnBitScan (b := b) z₂ hC₂.argN p₂ l₂ Q₂ hV.hw
    (hV.haddr.of_le (by omega)) (by rw [hC₂.mem]; exact hV.img) hV.ok
  obtain ⟨F, hFdef⟩ : ∃ F, F = ((List.range E).find? fun e => (eqnMask N P e).testBit X).getD E :=
    ⟨_, rfl⟩
  rw [← hFdef] at F₃
  obtain ⟨z₄, e₄, m₄, F₄, r₄⟩ : ∃ y, ExecWithin w d4Fin z₃ y 3 ∧ y.mem = z₃.mem ∧
      y.regs Reg.wT = (if X = N then E else F) ∧
      ∀ i : Fin 32, i ≠ Reg.wT → y.regs i = z₃.regs i := by
    have hV₃ : z₃.regs Reg.passVar = X := (r₃ _ (by decide)).trans V₂
    have hN₃ : z₃.regs Reg.argN = N := (r₃ _ (by decide)).trans hC₂.argN
    have hL₃ : z₃.regs Reg.passLen = E := (r₃ _ (by decide)).trans l₂
    refine WP.exists_execWithin ?_
    unfold d4Fin
    by_cases hXN : X = N
    all_goals
      wram_exec [hV₃, hN₃, hL₃, F₃, hXN]
      exact ⟨rfl, by wram_simp; simp [hXN], fun i h₁ => by
        fin_cases i <;> first | exact absurd rfl h₁ | wram_simp⟩
  refine ⟨z₄, ((e₁.seq (e₂.seq (e₃.seq e₄)))).mono (by omega), by rw [m₄, m₃, m₂, m₁], ?_,
    (r₄ _ (by decide)).trans ((r₃ _ (by decide)).trans l₂),
    (r₄ _ (by decide)).trans ((r₃ _ (by decide)).trans V₂), fun i hi => ?_⟩
  · rw [F₄]
    subst hX hFdef
    cases h : lowBit? N (pUnitMask N E P) with
    | none => simp [d4Eqn, h]
    | some x =>
      have hx := lowBit?_lt h
      simp [d4Eqn, h, Nat.ne_of_lt hx]
  · rw [r₄ i (by revert i; decide), r₃ i (by revert i; decide), k₂ i hi, k₁ i hi]

private theorem exec_d4Hit (hV : Env w b N E n P mem₀) {x e : ℕ} (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) (hx : z.regs Reg.passVar = x)
    (hF : z.regs Reg.wT = e) :
    ∃ y, ExecWithin w d4Hit z y 2 ∧ Post b N E n mem₀ (some (.deleteUnitParam x e)) y := by
  have f₃ : Fits w 3 := (fits_11 hV.h4).of_le (by decide)
  obtain ⟨y, ey, m, t, v, q, k⟩ : ∃ y, ExecWithin w d4Hit z y 2 ∧ y.mem = z.mem ∧
      y.regs Reg.argA = 3 ∧ y.regs Reg.passVar = x ∧ y.regs Reg.argQ = e ∧
      ∀ i ∈ kept, y.regs i = z.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec [d4Hit, hx, hF, f₃]
    exact ⟨rfl, by wram_simp, by wram_simp; exact hx, by wram_simp, fun i hi => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  have hC' := hC.of_kept m k
  exact ⟨y, ey, hC'.mem, ⟨t, v, q⟩, hC'.lim, hC'.base, hC'.argN, hC'.numE, hC'.numIn⟩

end Hits

/-! ### The searches in the order of `chooseStep?` -/

/-- Case 5b on the minimal gate. -/
private def stMin : Code .standard 32 := stage (.seq gMin bothBitsCode) minHit noneCode
/-- Case 5a, then `stMin`. -/
private def stAop : Code .standard 32 := stage (.seq gGate (scanCode aopTest)) aopHit stMin
/-- Case 4, then `stAop`. -/
private def stSys : Code .standard 32 := stage (.seq gSys bothBitsCode) (hitCode 7) stAop
/-- Case 3, then `stSys`. -/
private def stShare : Code .standard 32 := stage (.seq gShare bothBitsCode) (hitCode 6) stSys
/-- Case 2, then `stShare`. -/
private def stDeg : Code .standard 32 := stage (.seq gDeg bothBitsCode) (hitCode 5) stShare
/-- The movable gate, then `stDeg`. -/
private def stMov : Code .standard 32 := stage (.seq gGate (scanCode movTest)) (hitCode 4) stDeg
/-- `(D4)`, then `stMov`. -/
private def stD4 : Code .standard 32 := stage sD4 d4Hit stMov
/-- `(D3)`, then `stD4`. -/
private def stD3 : Code .standard 32 := stage (.seq gEqn (scanCode d3Test)) (hitCode 2) stD4
/-- `(D2)`, then `stD3`. -/
private def stD2 : Code .standard 32 := stage (.seq gD2 bothBitsCode) (hitCode 1) stD3
/-- `(D1)`, then `stD2`. -/
private def stD1 : Code .standard 32 := stage (.seq gGate (scanCode d1Test)) (hitCode 0) stD2

section Stages

variable {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}

private theorem Env.fits_tag (hV : Env w b N E n P mem₀) {t : ℕ} (ht : t ≤ 11) : Fits w t :=
  (fits_11 hV.h4).of_le ht

/-- A scan of the gate rows after `gGate`. -/
private theorem scan_gate (hV : Env w b N E n P mem₀) {T : ℕ} {r : Option ℕ}
    (test : Code .standard 32) (z : Data 32) (hC : Ctx b N E n P mem₀ z)
    (hscan : ∀ x : Data 32, x.regs Reg.base = b → x.regs Reg.passBase = b + 5 →
      x.regs Reg.passLen = N → x.regs mPair = (pPairMasks N E P).1 → x.mem = mem₀ →
      ∃ y, ExecWithin w (scanCode test) x y T ∧ y.mem = x.mem ∧
        (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧ y.regs Reg.wT = r.getD N) :
    ∃ z', ExecWithin w (.seq gGate (scanCode test)) z z' (T + 3) ∧ z'.mem = z.mem ∧
      z'.regs Reg.wT = r.getD N ∧ z'.regs Reg.passLen = N ∧ True ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  obtain ⟨z₁, e₁, m₁, p₁, l₁, k₁⟩ := exec_gGate hV z hC
  have hC₁ := hC.of_kept m₁ k₁
  obtain ⟨z₂, e₂, m₂, r₂, F₂⟩ := hscan z₁ hC₁.base p₁ l₁ hC₁.pair hC₁.mem
  exact ⟨z₂, (e₁.seq e₂).mono (by omega), by rw [m₂, m₁], F₂, (r₂ _ (by decide)).trans l₁,
    trivial, fun i hi => by rw [r₂ i (by revert i; decide), k₁ i hi]⟩

private theorem exec_stMin (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stMin z y (13 * N + 40) ∧
      Post b N E n mem₀ (pChooseMin N P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := N) (lowBit? N P.gates)
    (fun j hj => lowBit?_lt hj) (fun _ => True) (.seq gMin bothBitsCode) minHit noneCode none
    (fun G => if rowAuxIn P (P.gateRows.getD G ⟨0, 0, 0⟩) then some (.swapAuxIn G)
      else if P.out / 2 - 2 = G then none else some (.pairCreation G)) z hC
    (scan_lowBit gMin z hV.maskFits.gates hV.fits_succ (exec_gMin hV z hC))
    (fun z' hC' => exec_noneCode hV.h4 z' hC')
    (fun j hj z' hC' _ hF' => exec_minHit hV (lowBit?_lt hj) z' hC' hF')
  have hEq : pChooseMin N P (P.out / 2 - 2) = (lowBit? N P.gates).elim none fun G =>
      if rowAuxIn P (P.gateRows.getD G ⟨0, 0, 0⟩) then some (.swapAuxIn G)
      else if P.out / 2 - 2 = G then none else some (.pairCreation G) := by
    unfold pChooseMin
    cases lowBit? N P.gates <;> rfl
  rw [hEq]
  exact ⟨y, ey.mono (by omega), hy⟩

private theorem exec_stAop (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stAop z y (62 * N + 72) ∧
      Post b N E n mem₀ (pChooseAndOnPair N E P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := N)
    ((List.range N).find? fun G => P.gates.testBit G &&
      rowAndOnPair P (pPairMasks N E P).1 (P.gateRows.getD G ⟨0, 0, 0⟩))
    (fun j hj => List.mem_range.1 (List.mem_of_find?_eq_some hj)) (fun _ => True)
    (.seq gGate (scanCode aopTest)) aopHit stMin (pChooseMin N P (P.out / 2 - 2))
    (fun G => if P.out / 2 - 2 = G then none else some (.andOnPair G
      (if (pPairMasks N E P).1.testBit ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2) then
        (P.gateRows.getD G ⟨0, 0, 0⟩).left - 2
      else (P.gateRows.getD G ⟨0, 0, 0⟩).right - 2))) z hC
    (scan_gate hV aopTest z hC fun x hb hp hl hM hm =>
      exec_aopScan x hb hp hl hM hV.maskFits.pair hV.h4 hV.hw
        (hV.haddr.of_le (by omega)) (hm ▸ hV.img) hV.ok)
    (fun z' hC' => exec_stMin hV z' hC')
    (fun j hj z' hC' _ hF' =>
      exec_aopHit hV (List.mem_range.1 (List.mem_of_find?_eq_some hj)) z' hC' hF')
  have hEq : pChooseAndOnPair N E P (P.out / 2 - 2) =
      ((List.range N).find? fun G => P.gates.testBit G &&
        rowAndOnPair P (pPairMasks N E P).1 (P.gateRows.getD G ⟨0, 0, 0⟩)).elim
        (pChooseMin N P (P.out / 2 - 2)) fun G =>
          if P.out / 2 - 2 = G then none else some (.andOnPair G
            (if (pPairMasks N E P).1.testBit ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2) then
              (P.gateRows.getD G ⟨0, 0, 0⟩).left - 2
            else (P.gateRows.getD G ⟨0, 0, 0⟩).right - 2)) := by
    unfold pChooseAndOnPair pFindAndOnPair
    cases (List.range N).find? fun G => P.gates.testBit G &&
      rowAndOnPair P (pPairMasks N E P).1 (P.gateRows.getD G ⟨0, 0, 0⟩) <;> rfl
  rw [hEq]
  exact ⟨y, ey.mono (by omega), hy⟩

private theorem exec_stSys (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stSys z y (75 * N + 87) ∧
      Post b N E n mem₀ (pChooseInSystem N E P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := N) (lowBit? N (pInSystemMask N E P))
    (fun j hj => lowBit?_lt hj) (fun _ => True) (.seq gSys bothBitsCode) (hitCode 7) stAop
    (pChooseAndOnPair N E P (P.out / 2 - 2)) (fun p => some (.pairInSystem p)) z hC
    (scan_lowBit gSys z (Nat.and_lt_two_pow _ hV.maskFits.eq) hV.fits_succ (exec_gSys hV z hC))
    (fun z' hC' => exec_stAop hV z' hC')
    (fun j _ z' hC' _ hF' => exec_hitCode (.pairInSystem j) (fun _ h₁ h₂ => ⟨h₁, h₂⟩)
      (hV.fits_tag (by decide)) z' hC' hF')
  have hEq : pChooseInSystem N E P (P.out / 2 - 2) = (lowBit? N (pInSystemMask N E P)).elim
      (pChooseAndOnPair N E P (P.out / 2 - 2)) fun p => some (.pairInSystem p) := by
    unfold pChooseInSystem
    cases lowBit? N (pInSystemMask N E P) <;> rfl
  rw [hEq]
  exact ⟨y, ey.mono (by omega), hy⟩

private theorem exec_stShare (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stShare z y (88 * N + 101) ∧
      Post b N E n mem₀ (pChooseShare N E P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := N) (lowBit? N (pShareMask N E P))
    (fun j hj => lowBit?_lt hj) (fun _ => True) (.seq gShare bothBitsCode) (hitCode 6) stSys
    (pChooseInSystem N E P (P.out / 2 - 2)) (fun p => some (.partnersShareChild p)) z hC
    (scan_lowBit gShare z (Nat.and_lt_two_pow _ hV.maskFits.share) hV.fits_succ
      (exec_gShare hV z hC))
    (fun z' hC' => exec_stSys hV z' hC')
    (fun j _ z' hC' _ hF' => exec_hitCode (.partnersShareChild j) (fun _ h₁ h₂ => ⟨h₁, h₂⟩)
      (hV.fits_tag (by decide)) z' hC' hF')
  have hEq : pChooseShare N E P (P.out / 2 - 2) = (lowBit? N (pShareMask N E P)).elim
      (pChooseInSystem N E P (P.out / 2 - 2)) fun p => some (.partnersShareChild p) := by
    unfold pChooseShare
    cases lowBit? N (pShareMask N E P) <;> rfl
  rw [hEq]
  exact ⟨y, ey.mono (by omega), hy⟩

private theorem exec_stDeg (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stDeg z y (101 * N + 117) ∧
      Post b N E n mem₀ (pChooseDegPair N E P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := N) (lowBit? N (pDegPairMask N E P))
    (fun j hj => lowBit?_lt hj) (fun _ => True) (.seq gDeg bothBitsCode) (hitCode 5) stShare
    (pChooseShare N E P (P.out / 2 - 2)) (fun p => some (.degeneratePair p)) z hC
    (scan_lowBit gDeg z (andNot_lt _ (Nat.and_lt_two_pow _ hV.maskFits.pair)) hV.fits_succ
      (exec_gDeg hV z hC))
    (fun z' hC' => exec_stShare hV z' hC')
    (fun j _ z' hC' _ hF' => exec_hitCode (.degeneratePair j) (fun _ h₁ h₂ => ⟨h₁, h₂⟩)
      (hV.fits_tag (by decide)) z' hC' hF')
  have hEq : pChooseDegPair N E P (P.out / 2 - 2) = (lowBit? N (pDegPairMask N E P)).elim
      (pChooseShare N E P (P.out / 2 - 2)) fun p => some (.degeneratePair p) := by
    unfold pChooseDegPair
    cases lowBit? N (pDegPairMask N E P) <;> rfl
  rw [hEq]
  exact ⟨y, ey.mono (by omega), hy⟩

private theorem exec_stMov (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stMov z y (141 * N + 130) ∧
      Post b N E n mem₀ (pChooseMovable N E P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := N) (pFindMovable N P)
    (fun j hj => List.mem_range.1 (List.mem_of_find?_eq_some hj)) (fun _ => True)
    (.seq gGate (scanCode movTest)) (hitCode 4) stDeg (pChooseDegPair N E P (P.out / 2 - 2))
    (fun J => some (.moveAffine J)) z hC
    (scan_gate hV movTest z hC fun x hb hp hl _ hm =>
      exec_movScan x hb hp hl hV.h4 hV.hw (hV.haddr.of_le (by omega))
        (hm ▸ hV.img) hV.ok)
    (fun z' hC' => exec_stDeg hV z' hC')
    (fun j _ z' hC' _ hF' => exec_hitCode (.moveAffine j) (fun _ h₁ h₂ => ⟨h₁, h₂⟩)
      (hV.fits_tag (by decide)) z' hC' hF')
  have hEq : pChooseMovable N E P (P.out / 2 - 2) = (pFindMovable N P).elim
      (pChooseDegPair N E P (P.out / 2 - 2)) fun J => some (.moveAffine J) := by
    unfold pChooseMovable
    cases pFindMovable N P <;> rfl
  rw [hEq]
  exact ⟨y, ey.mono (by omega), hy⟩

private theorem exec_stD4 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stD4 z y (154 * N + 16 * E + 171) ∧
      Post b N E n mem₀ (pChooseD4 N E P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := E) (d4Eqn N E P)
    (fun j hj => by
      obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 hj
      exact List.mem_range.1 (List.mem_of_find?_eq_some hx))
    (fun z' => z'.regs Reg.passVar = (lowBit? N (pUnitMask N E P)).getD N) sD4 d4Hit stMov
    (pChooseMovable N E P (P.out / 2 - 2))
    (fun e => some (.deleteUnitParam ((lowBit? N (pUnitMask N E P)).getD N) e)) z hC
    (exec_sD4 hV z hC)
    (fun z' hC' => exec_stMov hV z' hC')
    (fun j _ z' hC' hx hF' => exec_d4Hit hV z' hC' hx hF')
  have hEq : pChooseD4 N E P (P.out / 2 - 2) = (d4Eqn N E P).elim
      (pChooseMovable N E P (P.out / 2 - 2))
      fun e => some (.deleteUnitParam ((lowBit? N (pUnitMask N E P)).getD N) e) := by
    unfold pChooseD4 pFindD4 d4Eqn
    cases lowBit? N (pUnitMask N E P) with
    | none => rfl
    | some x =>
      rw [Option.bind_some, Option.bind_some]
      cases (List.range E).find? fun e => (eqnMask N P e).testBit x <;> rfl
  rw [hEq]
  exact ⟨y, ey.mono (by omega), hy⟩

private theorem exec_stD3 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stD3 z y (154 * N + 39 * E + 187) ∧
      Post b N E n mem₀ (pChooseD3 N E P (P.out / 2 - 2)) y := by
  have hscan : ∃ z', ExecWithin w (.seq gEqn (scanCode d3Test)) z z' (23 * E + 12) ∧
      z'.mem = z.mem ∧ z'.regs Reg.wT = (pFindD3 N E P).getD E ∧
      z'.regs Reg.passLen = E ∧ True ∧ ∀ i ∈ kept, z'.regs i = z.regs i := by
    obtain ⟨z₁, e₁, m₁, p₁, l₁, k₁⟩ := exec_gEqn hV z hC
    have hC₁ := hC.of_kept m₁ k₁
    obtain ⟨z₂, e₂, m₂, r₂, F₂⟩ := exec_d3Scan z₁ hC₁.argN p₁ l₁ hV.hw
      (hV.haddr.of_le (by omega)) (hC₁.mem ▸ hV.img) hV.ok
    exact ⟨z₂, (e₁.seq e₂).mono (by omega), by rw [m₂, m₁], F₂, (r₂ _ (by decide)).trans l₁,
      trivial, fun i hi => by rw [r₂ i (by revert i; decide), k₁ i hi]⟩
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := E) (pFindD3 N E P)
    (fun j hj => List.mem_range.1 (List.mem_of_find?_eq_some hj)) (fun _ => True)
    (.seq gEqn (scanCode d3Test)) (hitCode 2) stD4 (pChooseD4 N E P (P.out / 2 - 2))
    (fun e => some (.deleteShortEqn e)) z hC hscan
    (fun z' hC' => exec_stD4 hV z' hC')
    (fun j _ z' hC' _ hF' => exec_hitCode (.deleteShortEqn j) (fun _ h₁ h₂ => ⟨h₁, h₂⟩)
      (hV.fits_tag (by decide)) z' hC' hF')
  have hEq : pChooseD3 N E P (P.out / 2 - 2) = (pFindD3 N E P).elim
      (pChooseD4 N E P (P.out / 2 - 2)) fun e => some (.deleteShortEqn e) := by
    unfold pChooseD3
    cases pFindD3 N E P <;> rfl
  rw [hEq]
  exact ⟨y, ey.mono (by omega), hy⟩

private theorem exec_stD2 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stD2 z y (167 * N + 39 * E + 205) ∧
      Post b N E n mem₀ (pChooseD2 N E P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := N) (lowBit? N (pDeadMask N P))
    (fun j hj => lowBit?_lt hj) (fun _ => True) (.seq gD2 bothBitsCode) (hitCode 1) stD3
    (pChooseD3 N E P (P.out / 2 - 2)) (fun J => some (.deleteDeadGate J)) z hC
    (scan_lowBit gD2 z (andNot_lt _ hV.maskFits.gates) hV.fits_succ (exec_gD2 hV z hC))
    (fun z' hC' => exec_stD3 hV z' hC')
    (fun j _ z' hC' _ hF' => exec_hitCode (.deleteDeadGate j) (fun _ h₁ h₂ => ⟨h₁, h₂⟩)
      (hV.fits_tag (by decide)) z' hC' hF')
  have hEq : pChooseD2 N E P (P.out / 2 - 2) = (lowBit? N (pDeadMask N P)).elim
      (pChooseD3 N E P (P.out / 2 - 2)) fun J => some (.deleteDeadGate J) := by
    unfold pChooseD2
    cases lowBit? N (pDeadMask N P) <;> rfl
  rw [hEq]
  exact ⟨y, ey.mono (by omega), hy⟩

private theorem exec_stD1 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stD1 z y (196 * N + 39 * E + 218) ∧
      Post b N E n mem₀ (pChooseD1 N E P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := N) (pFindD1 P)
    (fun j hj => by
      have := List.mem_range.1 (List.mem_of_find?_eq_some hj)
      rwa [hV.ok.gateRows_length] at this) (fun _ => True)
    (.seq gGate (scanCode d1Test)) (hitCode 0) stD2 (pChooseD2 N E P (P.out / 2 - 2))
    (fun J => some (.deleteConstantGate J)) z hC
    (scan_gate hV d1Test z hC fun x hb hp hl _ hm =>
      exec_d1Scan x hb hp hl hV.hw (hV.haddr.of_le (by omega)) (hm ▸ hV.img)
        hV.ok)
    (fun z' hC' => exec_stD2 hV z' hC')
    (fun j _ z' hC' _ hF' => exec_hitCode (.deleteConstantGate j) (fun _ h₁ h₂ => ⟨h₁, h₂⟩)
      (hV.fits_tag (by decide)) z' hC' hF')
  have hEq : pChooseD1 N E P (P.out / 2 - 2) = (pFindD1 P).elim
      (pChooseD2 N E P (P.out / 2 - 2)) fun J => some (.deleteConstantGate J) := by
    unfold pChooseD1
    cases pFindD1 P <;> rfl
  rw [hEq]
  exact ⟨y, ey.mono (by omega), hy⟩

end Stages


/-! ### The choice program -/

/-- The choice program on the memory image: the masks, then no step if the output is a constant
or a parameter, else the searches in the order of `chooseStep?` (`exec_chooseCode`). -/
def chooseCode : Code .standard 32 :=
  .seq maskCode (.seq outCode (.branch (.lt c1 c3) noneCode (.branch (.eq c4 c2) noneCode stD1)))

/-- The instruction bound of `chooseCode` for `N` names, `E` equation words and `k` pair
records, in the library's Word-RAM cost model. -/
@[expose] def chooseTime (N E k : ℕ) : ℕ :=
  224 * N + 58 * E + k * (31 * N + 19 * E + 52) + 266

/-- `chooseTime` is monotone in the number of pair records. -/
theorem chooseTime_mono (N E : ℕ) {k k' : ℕ} (h : k ≤ k') :
    chooseTime N E k ≤ chooseTime N E k' := by
  have h₁ : k * (31 * N + 19 * E + 52) ≤ k' * (31 * N + 19 * E + 52) :=
    Nat.mul_le_mul_right _ h
  unfold chooseTime
  omega

/-- **The step choice on the memory image.** With the base address `b`, the name bound `N` and
the numbers `E` and `n` of equation words and parameter rows in `Reg.base`, `Reg.argN`,
`Reg.numE` and `Reg.numIn`, on the image of a packed state `P` with `CodeOK`, at every width
`w ≥ 4`, `w ≥ N + 2` at which `b + 5 + 3 N + E + n + 2 k` fits (the address past the `k` pair
records), `chooseCode` leaves the choice `pChooseStep? N E P` in the registers
(`ChoiceRegs`: the tag and the arguments of the step as `stepCode` reads them, or the tag `11`
for no step) and `11` in `chooseLimit`, within `chooseTime N E k` instructions. It keeps the
memory and the four registers `Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`. -/
theorem exec_chooseCode {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w chooseCode x y (chooseTime N E P.pairs.length) ∧ y.mem = x.mem ∧
      ChoiceRegs y.regs (pChooseStep? N E P) ∧ y.regs chooseLimit = 11 ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧
      y.regs Reg.numIn = n := by
  have hV : Env w b N E n P x.mem := ⟨h4, hw, haddr, hI, hP⟩
  obtain ⟨x₀, e₀, m₀, R₀, O₀, Q₀, P₀, S₀, b₀, N₀, E₀, n₀⟩ :=
    exec_maskCode x hb hN hE hn hw haddr hI hP
  obtain ⟨x₁, e₁, hC, C1, C2, C3, C4⟩ := exec_outCode hV x₀ m₀ b₀ N₀ E₀ n₀ R₀ O₀ Q₀ P₀ S₀
  by_cases h₁ : P.out / 2 < 2
  · obtain ⟨y, ey, hy⟩ := exec_noneCode h4 x₁ hC
    have hc : (Cond.lt c1 c3).Holds x₁ := by rw [Cond.holds_lt, C1, C3]; exact h₁
    have hEq : pChooseStep? N E P = none := by rw [pChooseStep?, ite_eq_left h₁]
    rw [hEq]
    refine ⟨y, (e₀.seq (e₁.seq (ExecWithin.branch_pos hc ey))).mono ?_, hy⟩
    unfold chooseTime maskTime
    omega
  · have hc : ¬ (Cond.lt c1 c3).Holds x₁ := by rw [Cond.holds_lt, C1, C3]; exact h₁
    cases h₂ : P.params.testBit (P.out / 2 - 2) with
    | true =>
      obtain ⟨y, ey, hy⟩ := exec_noneCode h4 x₁ hC
      have hc' : (Cond.eq c4 c2).Holds x₁ := by rw [Cond.holds_eq, C4, C2, h₂]; rfl
      have hEq : pChooseStep? N E P = none := by
        rw [pChooseStep?, ite_eq_right h₁, ite_eq_left h₂]
      rw [hEq]
      refine ⟨y, (e₀.seq (e₁.seq (ExecWithin.branch_neg hc
        (ExecWithin.branch_pos hc' ey)))).mono ?_, hy⟩
      unfold chooseTime maskTime
      omega
    | false =>
      obtain ⟨y, ey, hy⟩ := exec_stD1 hV x₁ hC
      have hc' : ¬ (Cond.eq c4 c2).Holds x₁ := by
        rw [Cond.holds_eq, C4, C2, h₂]
        decide
      have hEq : pChooseStep? N E P = pChooseD1 N E P (P.out / 2 - 2) := by
        rw [pChooseStep?, ite_eq_right h₁, ite_eq_right (by rw [h₂]; decide)]
      rw [hEq]
      refine ⟨y, (e₀.seq (e₁.seq (ExecWithin.branch_neg hc
        (ExecWithin.branch_neg hc' ey)))).mono ?_, hy⟩
      unfold chooseTime maskTime
      omega

/-- **The step choice of the refuter on the memory image.** On the image of a packed state that
represents a valid state `S`, under the width hypotheses of `exec_chooseCode`, `chooseCode`
leaves the choice `chooseStep? S` of the refuter in the registers (`ChoiceRegs`) and `11` in
`chooseLimit`, within `chooseTime N E k` instructions, `k` the number of pair records. It keeps
the memory and the four registers `Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`. -/
theorem Rep.exec_chooseCode {n w b N E : ℕ} {P : PackedState}
    {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n}
    {f : BooleanFunction n} (h : Rep N E P S) (hS : S.Valid f) (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y, ExecWithin w chooseCode x y (chooseTime N E P.pairs.length) ∧ y.mem = x.mem ∧
      ChoiceRegs y.regs (chooseStep? S) ∧ y.regs chooseLimit = 11 ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧
      y.regs Reg.numIn = n := by
  rw [← h.pChooseStep?_eq hS]
  exact Refuter4n.exec_chooseCode x hb hN hE hn h4 hw haddr hI (h.codeOK hS)

end Cslib.Algorithms.WordRAM.Refuter4n
