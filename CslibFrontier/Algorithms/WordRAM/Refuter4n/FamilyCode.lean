/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.CandidateCode
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedAffineRepCode
import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedSearchCode
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import Mathlib.Data.List.GetD

/-!
# Word-RAM code for the candidate family of the packed `4n - 9d` refuter

The final search of the refuter of issue `#4322` (Milestone 4) tries the candidates of a family
that depends on the terminal state only. `familyCode` is the fixed standard-basis Word-RAM program
that computes this family once, as the six words `pFamilyWords` of `PackedCandidates`, from the
memory image of the packed terminal state. Its execution theorem `exec_familyCode` is stated in
the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every instruction is charged). The
candidates themselves are the code of `CandidateCode`; no running time is claimed for the refuter
as a whole here.

**Program.** One pass over the pair records gives the masks of the first members, of the first
members with bias `true` and of all members. The code of the output argument then decides the
case, as `pFamilyWords` does:

* a constant output: no pin;
* a parameter, or an auxiliary variable over no gates: the pivot is the least free parameter of
  its affine representation. The representation of an auxiliary variable is computed by the step
  program `findAffineRepCode`, called once; the pivot by the scan `bothBitsCode`;
* otherwise the row of the output gate is read. If the Case 5a test `rowAndOnPair` holds, the pair
  of its paired argument is found by the step program `pairSearchCode`, called once, and both
  members are pinned; if not, the first argument of the gate is pinned.

No gate is scanned: on a terminal state the output gate decides the case.

**Calls.** The step programs run in the first `32` of the `48` registers (`stepBank`), by
`Code.rename`. The registers from `32` on are outside that bank, so a call keeps them
(`ExecWithin.rename_post`); the four registers of the image are kept by the step programs
themselves.

**Registers.** `stepBank` is exposed: the composition reads the registers of the image through
it. The private names `sScanFirst`, `sPassLen`, `sArgA`, `sArgB`, `sArgD`, `sArgQ`, `sPairFst`,
`sPairSnd`, `sTmp₁`, `sTmp₂` are the registers `Reg.wT`, ... of the step programs in the
register file of `48`. The registers `43` to `47` are scratch of the family code (the
representation of the output, then the row of the output gate; the mask of the paired names; the
name of the output); the search overwrites `43` to `45` before it reads them.

**The pair pass.** The pass over the pair records is written here: `maskCode` of
`PackedMaskCode` computes the paired names together with the gate and equation masks of the step
choice, and its private pair fold tests two names per record with scans, but it does not compute
the first members; the family needs three masks of the records and nothing else.

**Hypothesis.** `exec_familyCode` assumes that `P` represents a valid terminal state
(`Rep N E P S`, `S.Valid f`, `chooseStep? S = none`). It gives the bounds of the image
(`Rep.codeOK`, `Rep.length_pairs_le`) and, in the Case 5a branch, the existence of the pair of the
paired argument (`findPair_isSome`, as in `Rep.candidateFamily_eq`).

**Proof structure.** Each sub-program has its own execution lemma: the masks (`pairMaskCode`), the
pivot (`pivotCode`), the row of the output gate (`rowHead`), the Case 5a pins (`andPins`,
`andTail`), the minimal gate (`minTail`), the representation of an auxiliary output (`repAux`),
and the three levels of the case split (`gateCase`, `auxCase`, `familyRest`).

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.familyCode`: the program.
* `Cslib.Algorithms.WordRAM.Refuter4n.familyTime`: its instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_familyCode`: on the image of a valid terminal
  represented state, `familyCode` leaves `pFamilyWords N E P` in the six registers of the family
  within `familyTime N E` instructions, with masks below `2 ^ N`, and keeps the image and every
  cell outside the scratch window of `findAffineRepCode`.

Supporting declarations: `stepBank` (the bank of the step programs, also used by the refuter
code) and `stepBank_injective`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.SemiCircuit Cslib.Circuits.Boolean.AffineDisperserCore

/-! ### Registers -/

/-- The bank of the step programs in the register file of the search: the first `32`
registers. -/
@[expose] def stepBank : Fin 32 → Fin 48 := Fin.castLE (by decide)

/-- The bank of the step programs is injective. -/
theorem stepBank_injective : Function.Injective stepBank := Fin.castLE_injective _

/-- The mask of the paired names. -/
private abbrev fPaired : Fin 48 := 46
/-- The name of the output. -/
private abbrev fU : Fin 48 := 47
/-- Scratch registers. -/
private abbrev q0 : Fin 48 := 0
private abbrev q1 : Fin 48 := 1
private abbrev q2 : Fin 48 := 2
private abbrev q3 : Fin 48 := 3
private abbrev q4 : Fin 48 := 4
private abbrev q5 : Fin 48 := 5
private abbrev q6 : Fin 48 := 6
private abbrev q7 : Fin 48 := 7

/-! ### The pair masks -/

/-- The three masks of the pair fold: first members, first members with bias `true`, members. -/
private def maskStep (m : ℕ × ℕ × ℕ) (c : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (m.1 ||| 1 <<< (c.1 >>> 1), m.2.1 ||| (1 <<< (c.1 >>> 1)) * (c.1 &&& 1),
    m.2.2 ||| 1 <<< (c.1 >>> 1) ||| 1 <<< (c.2 >>> 1))

private theorem foldl_maskStep (N E : ℕ) (P : PackedState) (l : List (ℕ × ℕ)) (a b : ℕ × ℕ) :
    l.foldl maskStep (a.1, a.2, b.1) =
      ((l.foldl fstStep a).1, (l.foldl fstStep a).2, (l.foldl (pairStep N E P) b).1) := by
  induction l generalizing a b with
  | nil => rfl
  | cons c l ih =>
    have h := ih (fstStep a c) (pairStep N E P b c)
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, ← h]
    congr 1
    have h2 : c.1 >>> 1 = c.1 / 2 := Nat.shiftRight_eq_div_pow _ 1
    have h3 : c.2 >>> 1 = c.2 / 2 := Nat.shiftRight_eq_div_pow _ 1
    simp only [maskStep, fstStep, pairStep, Nat.one_shiftLeft, h2, h3, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one c.1 with hc | hc <;> simp [hc]

open SReg in
/-- The number of pair records, the address of the first one, and the empty masks. -/
private def maskInit : Code .standard 48 := ram[
  q5 ← #1; q6 ← #4; q6 ← base + q6; q1 ← *q6; q2 ← argN + argN; q2 ← q2 + argN; q6 ← #5;
  q2 ← q2 + q6; q2 ← base + q2; q2 ← q2 + numE; q2 ← q2 + numIn; q0 ← #0; free ← #0;
  fixed ← #0; fPaired ← #0 ]

open SReg in
/-- One pair record into the three masks (`maskStep`). -/
private def maskBody : Code .standard 48 := ram[
  q3 ← *q2; q2 ← q2 + q5; q4 ← *q2; q2 ← q2 + q5; q7 ← q3 >>> q5; q6 ← q5 <<< q7;
  free ← free ||| q6; fPaired ← fPaired ||| q6; q7 ← q3 &&& q5; q7 ← q6 * q7;
  fixed ← fixed ||| q7; q7 ← q4 >>> q5; q6 ← q5 <<< q7; fPaired ← fPaired ||| q6;
  q0 ← q0 + q5 ]

open SReg in
/-- The free parameters: the parameters that are not a first member. -/
private def maskFin : Code .standard 48 := ram[
  q6 ← *base; q7 ← q6 &&& free; free ← q6 ^^^ q7 ]

/-- The masks of the family: the free parameters into `SReg.free`, the bias mask into
`SReg.fixed`, the paired names into `fPaired` (`exec_pairMaskCode`). -/
private def pairMaskCode : Code .standard 48 :=
  .seq maskInit (.seq (.loop (.lt q0 q1) maskBody) maskFin)

/-- **The masks of the family.** On the image of `P` with `k` pair records, `pairMaskCode` leaves
`andNot P.params (pFstMasks P).1` in `SReg.free`, `(pFstMasks P).2` in `SReg.fixed` and
`(pPairMasks N E P).1` in `fPaired` within `17 k + 20` instructions. It keeps the memory and the
registers of `Kept` other than these three. -/
private theorem exec_pairMaskCode {w b N E n : ℕ} {P : PackedState} (x : Data 48)
    (hb : x.regs SReg.base = b) (hN : x.regs SReg.argN = N) (hE : x.regs SReg.numE = E)
    (hn : x.regs SReg.numIn = n) (hw : N + 2 ≤ w) (h3 : 3 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w pairMaskCode x y (17 * P.pairs.length + 20) ∧ y.mem = x.mem ∧
      y.regs SReg.free = andNot P.params (pFstMasks P).1 ∧
      y.regs SReg.fixed = (pFstMasks P).2 ∧ y.regs fPaired = (pPairMasks N E P).1 ∧
      (pFstMasks P).1 < 2 ^ N ∧ (pFstMasks P).2 < 2 ^ N ∧ (pPairMasks N E P).1 < 2 ^ N ∧
      ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.free → j ≠ SReg.fixed → j ≠ fPaired →
        y.regs j = x.regs j := by
  have hNw : (2 : ℕ) ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h8 : (8 : ℕ) ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by decide) h3
  have hf1 : Fits w 1 := Nat.lt_of_lt_of_le (by decide) h8
  obtain ⟨k, hk⟩ : ∃ k, k = P.pairs.length := ⟨_, rfl⟩
  rw [← hk] at haddr ⊢
  obtain ⟨R, hR⟩ : ∃ R, R = b + (N + N + N + 5) + E + n := ⟨_, rfl⟩
  let fold (j : ℕ) : ℕ × ℕ × ℕ := (P.pairs.take j).foldl maskStep (0, 0, 0)
  have hfin : fold k = ((pFstMasks P).1, (pFstMasks P).2, (pPairMasks N E P).1) := by
    simp only [fold, hk, List.take_length]
    exact foldl_maskStep N E P P.pairs (0, 0) (0, 0)
  have hpres : ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.free → j ≠ SReg.fixed → j ≠ fPaired →
      pairMaskCode.Preserves j := by decide
  have hkm : x.mem (b + 4) = k := by rw [hI.pairCount, hk]
  obtain ⟨y, hy, hmy, hfy, hxy, hpy, l₁, l₂, l₃⟩ : ∃ y,
      ExecWithin w pairMaskCode x y (17 * k + 20) ∧
      y.mem = x.mem ∧ y.regs SReg.free = andNot P.params (pFstMasks P).1 ∧
      y.regs SReg.fixed = (pFstMasks P).2 ∧ y.regs fPaired = (pPairMasks N E P).1 ∧
      (pFstMasks P).1 < 2 ^ N ∧ (pFstMasks P).2 < 2 ^ N ∧ (pPairMasks N E P).1 < 2 ^ N := by
    refine WP.exists_execWithin ?_
    wram_exec [pairMaskCode, maskInit, hb, hN, hE, hn, hkm]
    refine WP.loop_count (N := k) (T := 15)
      (fun j z => z.mem = x.mem ∧ z.regs SReg.free = (fold j).1 ∧
        z.regs SReg.fixed = (fold j).2.1 ∧ z.regs fPaired = (fold j).2.2 ∧ z.regs q2 = R + 2 * j ∧
        (fold j).1 < 2 ^ N ∧ (fold j).2.1 < 2 ^ N ∧ (fold j).2.2 < 2 ^ N)
      (by decide) (by wram_simp) (by wram_simp; exact Nat.zero_le _)
      ⟨by wram_simp, by wram_simp; rfl, by wram_simp; rfl, by wram_simp; rfl, by wram_simp; omega,
        Nat.two_pow_pos N, Nat.two_pow_pos N, Nat.two_pow_pos N⟩ ?_ ?_
    · intro j hj v m hidx ⟨hmz, hfz, hxz, hpz, haz, l₁, l₂, l₃⟩
      wram_simp at hidx hmz hfz hxz hpz haz
      subst hmz
      obtain ⟨c₁, c₂⟩ := hI.pair (hk ▸ hj)
      have t₁ : x.mem (R + 2 * j) = (P.pairs.getD j (0, 0)).1 := by
        rw [hR, ← c₁]; congr 1; simp only [Layout.pairAddr]; omega
      have t₂ : x.mem (R + 2 * j + 1) = (P.pairs.getD j (0, 0)).2 := by
        rw [hR, ← c₂]; congr 1; simp only [Layout.pairAddr]; omega
      have hstep : fold (j + 1) = maskStep (fold j) (P.pairs.getD j (0, 0)) := by
        simp only [fold, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (hk ▸ hj),
          Option.toList_some, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ (hk ▸ hj)]
      have hcl := hP.pair_lt (P.pairs.getD j (0, 0)) (by
        rw [List.getD_eq_getElem _ _ (hk ▸ hj)]
        exact List.getElem_mem _)
      generalize P.pairs.getD j (0, 0) = c at t₁ t₂ hstep hcl
      rcases hF : fold j with ⟨A, B, D⟩
      rw [hF] at hfz hxz hpz l₁ l₂ l₃ hstep
      simp only [maskStep] at hstep
      have p₁ : 1 <<< (c.1 >>> 1) < 2 ^ N := by
        rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      have p₂ : 1 <<< (c.2 >>> 1) < 2 ^ N := by
        rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      have p₃ : (1 <<< (c.1 >>> 1)) * (c.1 &&& 1) < 2 ^ N :=
        Nat.lt_of_le_of_lt ((Nat.mul_le_mul_left _ Nat.and_le_right).trans (Nat.mul_one _).le) p₁
      have n₀ := Nat.or_lt_two_pow l₃ p₁
      have n₁ := Nat.or_lt_two_pow l₁ p₁
      have n₂ := Nat.or_lt_two_pow l₂ p₃
      have n₃ := Nat.or_lt_two_pow n₀ p₂
      have hc₁ : c.1 < 2 ^ w := Nat.lt_of_lt_of_le hcl.1 (haddr.of_le (by omega)).le
      have hc₂ : c.2 < 2 ^ w := Nat.lt_of_lt_of_le hcl.2 (haddr.of_le (by omega)).le
      have u₁ : Fits w (1 <<< (c.1 >>> 1)) := p₁.trans_le hNw
      have u₂ : Fits w (1 <<< (c.2 >>> 1)) := p₂.trans_le hNw
      have u₃ : Fits w ((1 <<< (c.1 >>> 1)) * (c.1 &&& 1)) := p₃.trans_le hNw
      have u₄ : Fits w (D ||| 1 <<< (c.1 >>> 1)) := n₀.trans_le hNw
      have u₅ : Fits w (A ||| 1 <<< (c.1 >>> 1)) := n₁.trans_le hNw
      have u₆ : Fits w (B ||| (1 <<< (c.1 >>> 1)) * (c.1 &&& 1)) := n₂.trans_le hNw
      have u₇ : Fits w (D ||| 1 <<< (c.1 >>> 1) ||| 1 <<< (c.2 >>> 1)) := n₃.trans_le hNw
      wram_exec [maskBody, haz, t₁, t₂, hfz, hxz, hpz, hidx, u₁, u₂, u₃, u₄, u₅, u₆, u₇]
      exact ⟨by wram_simp, by wram_simp, by wram_simp; rw [hstep], by wram_simp; rw [hstep],
        by wram_simp; rw [hstep], by wram_simp; omega, by rw [hstep]; exact n₁,
        by rw [hstep]; exact n₂, by rw [hstep]; exact n₃⟩
    · rintro v m hidx ⟨hmz, hfz, hxz, hpz, -, l₁, l₂, l₃⟩
      wram_simp at hidx hmz hfz hxz hpz
      subst hmz
      rw [hfin] at hfz hxz hpz l₁ l₂ l₃
      have hpm : x.mem b = P.params := hI.params
      have g₁ : Fits w (P.params &&& (pFstMasks P).1) :=
        (Nat.lt_of_le_of_lt Nat.and_le_left hP.params_lt).trans_le hNw
      have g₂ : Fits w (P.params ^^^ (P.params &&& (pFstMasks P).1)) :=
        (andNot_lt _ hP.params_lt).trans_le hNw
      wram_exec [maskFin, hb, hpm, hfz, g₁, g₂]
      exact ⟨by wram_simp, by wram_simp; rfl, by wram_simp; exact hxz, by wram_simp; exact hpz,
        l₁, l₂, l₃⟩
  exact ⟨y, hy, hmy, hfy, hxy, hpy, l₁, l₂, l₃,
    fun j hj h₁ h₂ h₃ => hy.regs_eq (hpres j hj h₁ h₂ h₃)⟩

/-! ### Calls of the step programs -/

/-- The widths of the routines below: `2 ^ N`, `2 ^ (N + 1)` and `16` fit in `2 ^ w`. -/
private theorem widths {w N : ℕ} (hw : N + 2 ≤ w) (h4 : 4 ≤ w) :
    (2 : ℕ) ^ N ≤ 2 ^ w ∧ (2 : ℕ) ^ (N + 1) ≤ 2 ^ w ∧ (16 : ℕ) ≤ 2 ^ w :=
  ⟨Nat.pow_le_pow_right (by decide) (by omega), Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (n := 2) (by decide) h4⟩

/-- A width that fits `2 ^ k` is above `k`. -/
private theorem lt_of_fits_two_pow {w k : ℕ} (h : Fits w (2 ^ k)) : k < w :=
  (Nat.pow_lt_pow_iff_right (by decide)).1 h

/-- A row with constant bit `b` as a word: the mask `m` with bit `N` set to `b`. -/
private theorem or_toNat_shiftLeft (N m : ℕ) (b : Bool) : m ||| b.toNat <<< N = affRow N m b := by
  cases b <;> simp [affRow, Nat.one_shiftLeft]

private theorem toNat_shiftLeft_eq_affRow (N : ℕ) (b : Bool) : b.toNat <<< N = affRow N 0 b := by
  rw [← or_toNat_shiftLeft, Nat.zero_or]

private theorem toNat_shiftLeft_lt (N : ℕ) (b : Bool) : b.toNat <<< N < 2 ^ (N + 1) := by
  rw [Nat.shiftLeft_eq]
  exact Nat.lt_of_le_of_lt ((Nat.mul_le_mul_right _ (Bool.toNat_le b)).trans (Nat.one_mul _).le)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self N))

/-- After a call of a step program that keeps the four registers of the image, the registers of
`Kept` are kept. -/
private theorem kept_call {y z : Data 48}
    (hin : ∀ i : Fin 32, i.val ∈ [18, 27, 28, 29] → z.regs (stepBank i) = y.regs (stepBank i))
    (hout : ∀ i, (∀ j, stepBank j ≠ i) → z.regs i = y.regs i) :
    ∀ j : Fin 48, SReg.Kept j → z.regs j = y.regs j := by
  -- a register of `Kept` is outside the bank, or one of the four registers of the image in it
  have key : ∀ j : Fin 48, SReg.Kept j →
      (∀ i, stepBank i ≠ j) ∨ ∃ i : Fin 32, stepBank i = j ∧ i.val ∈ [18, 27, 28, 29] := by
    decide
  intro j hj
  rcases key j hj with h | ⟨i, rfl, hi⟩
  · exact hout j h
  · exact hin i hi

/-! ### The pivot of an affine output -/

/-- The mask of the representation of the output. -/
private abbrev fM : Fin 48 := 43
/-- The constant of the representation of the output. -/
private abbrev fC : Fin 48 := 44
/-- `Reg.wT` in the register file of the search. -/
private abbrev sScanFirst : Fin 48 := 12
/-- `Reg.passLen` in the register file of the search. -/
private abbrev sPassLen : Fin 48 := 15
/-- `Reg.argA` in the register file of the search. -/
private abbrev sArgA : Fin 48 := 23
/-- `Reg.argD` in the register file of the search. -/
private abbrev sArgD : Fin 48 := 26

open SReg in
/-- The arguments of the pivot search. -/
private def pivotHead : Code .standard 48 := ram[ sArgA ← free; sArgD ← fM; sPassLen ← argN ]

open SReg in
/-- The pin of the pivot: its mask (or `0`), the free parameters without it, and its row. -/
private def pivotTail : Code .standard 48 := ram[
  q5 ← #1;
  if sScanFirst = sPassLen then [ pin₁ ← #0 ] else [ pin₁ ← q5 <<< sScanFirst ];
  q6 ← free &&& pin₁; free ← free ^^^ q6; q6 ← fM &&& pin₁; q6 ← fM ^^^ q6; q7 ← #3;
  q7 ← base + q7; q7 ← *q7; q7 ← q7 &&& q5; q7 ← fC ^^^ q7; q7 ← q7 <<< argN; row₁ ← q6 ||| q7;
  pin₂ ← #0; row₂ ← #0 ]

/-- The family of an affine output from its representation in `fC` and `fM`
(`exec_pivotCode`). -/
private def pivotCode : Code .standard 48 :=
  .seq pivotHead (.seq (bothBitsCode.rename stepBank) pivotTail)

/-- The one-bit mask of the pivot, or `0`. -/
private abbrev pivotMask (N t : ℕ) : ℕ :=
  match lowBit? N t with
  | some pivot => 2 ^ pivot
  | none => 0

private theorem pivotMask_lt (N t : ℕ) : pivotMask N t < 2 ^ N := by
  unfold pivotMask
  cases h : lowBit? N t with
  | none => exact Nat.two_pow_pos N
  | some v => exact Nat.pow_lt_pow_right (by decide) (lowBit?_lt h)

/-- **The pivot.** With the mask `F` of the free parameters, the representation `(c, M)` of the
output in `fC` and `fM`, on the image of `P`, `pivotCode` leaves the family of the affine output:
the free parameters without the pivot, the mask of the pivot and its row, and no second pin,
within `13 N + 30` instructions. -/
private theorem exec_pivotCode {w b N E n F M : ℕ} {c : Bool} {P : PackedState} (x : Data 48)
    (hb : x.regs SReg.base = b) (hN : x.regs SReg.argN = N) (hF : x.regs SReg.free = F)
    (hM : x.regs fM = M) (hC : x.regs fC = c.toNat) (hw : N + 2 ≤ w) (h4 : 4 ≤ w)
    (hFN : F < 2 ^ N) (hMN : M < 2 ^ N) (haddr : Fits w (b + 3))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y, ExecWithin w pivotCode x y (13 * N + 30) ∧ y.mem = x.mem ∧
      y.regs SReg.free = andNot F (pivotMask N (F &&& M)) ∧
      y.regs SReg.pin₁ = pivotMask N (F &&& M) ∧
      y.regs SReg.row₁ =
        affRow N (andNot M (pivotMask N (F &&& M))) (c ^^ decide (P.out % 2 = 1)) ∧
      y.regs SReg.pin₂ = 0 ∧ y.regs SReg.row₂ = 0 ∧
      ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.free → j ≠ SReg.pin₁ → j ≠ SReg.row₁ → j ≠ SReg.pin₂ →
        j ≠ SReg.row₂ → j ≠ SReg.point → j ≠ SReg.value → y.regs j = x.regs j := by
  obtain ⟨hNw, hNw1, h16⟩ := widths hw h4
  have hf1 : Fits w 1 := Nat.lt_of_lt_of_le (by decide) h16
  have hfN : Fits w (N + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self hNw1
  -- the arguments
  obtain ⟨y₁, e₁, m₁, a₁, d₁, l₁⟩ : ∃ y, ExecWithin w pivotHead x y 3 ∧ y.mem = x.mem ∧
      y.regs sArgA = F ∧ y.regs sArgD = M ∧ y.regs sPassLen = N := by
    refine WP.exists_execWithin ?_
    wram_exec [pivotHead, hF, hM, hN]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp⟩
  -- the search
  obtain ⟨y₂, e₂, ⟨(m₂ : y₂.mem = y₁.mem), k₂, s₂⟩, o₂⟩ := ExecWithin.rename_post
    stepBank_injective (x := y₁)
    (Q := fun y => y.mem = y₁.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = (y₁.comap stepBank).regs i) ∧
      y.regs Reg.wT = ((List.range N).find? fun i => F.testBit i && M.testBit i).getD N)
    (exec_bothBitsCode (w := w) (N := N) (W := F) (A := M) (y₁.comap stepBank) a₁ d₁ l₁
      (hFN.trans_le hNw) (hMN.trans_le hNw) hfN)
  have hlow : lowBit? N (F &&& M) = (List.range N).find? fun i => F.testBit i && M.testBit i :=
    List.find?_congr rfl fun i _ => Nat.testBit_and F M i
  have hS : y₂.regs sScanFirst = (lowBit? N (F &&& M)).getD N := by rw [hlow]; exact s₂
  have hL : y₂.regs sPassLen = N := (k₂ 15 (by decide)).trans l₁
  -- the search keeps `SReg.Kept` (its frame), the head writes only its three arguments
  have keep₂ : ∀ j : Fin 48, SReg.Kept j → y₂.regs j = y₁.regs j :=
    kept_call (fun i hi => k₂ i (by revert hi; revert i; decide)) o₂
  have hH : ∀ j : Fin 48, SReg.Kept j → pivotHead.Preserves j := by decide
  have kF : y₂.regs SReg.free = F := by regs_frame
  have kM : y₂.regs fM = M := by regs_frame
  have kC : y₂.regs fC = c.toNat := by regs_frame
  have kb : y₂.regs SReg.base = b := by regs_frame
  have kN : y₂.regs SReg.argN = N := by regs_frame
  have hout : y₂.mem (b + 3) = P.out := by rw [m₂, m₁]; exact hI.out
  -- the pin
  have hbit : c.toNat ^^^ (P.out &&& 1) = (c ^^ decide (P.out % 2 = 1)).toNat := by
    rw [Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one P.out with h | h <;> cases c <;> simp [h]
  have hFw : F < 2 ^ w := hFN.trans_le hNw
  have hMw : M < 2 ^ w := hMN.trans_le hNw
  have g₅ : Fits w (c.toNat ^^^ (P.out &&& 1)) := by
    rw [hbit]
    exact hf1.of_le (Bool.toNat_le _)
  have g₆ : Fits w ((c.toNat ^^^ (P.out &&& 1)) <<< N) := by
    rw [hbit]
    exact (toNat_shiftLeft_lt N _).trans_le hNw1
  obtain ⟨y₃, e₃, m₃, F₃, p₃, w₃, P₃, W₃⟩ : ∃ y, ExecWithin w pivotTail y₂ y 17 ∧
      y.mem = y₂.mem ∧ y.regs SReg.free = andNot F (pivotMask N (F &&& M)) ∧
      y.regs SReg.pin₁ = pivotMask N (F &&& M) ∧
      y.regs SReg.row₁ =
        affRow N (andNot M (pivotMask N (F &&& M))) (c ^^ decide (P.out % 2 = 1)) ∧
      y.regs SReg.pin₂ = 0 ∧ y.regs SReg.row₂ = 0 := by
    have hrowfit : ∀ m : ℕ, m < 2 ^ N → Fits w (M ^^^ (M &&& m) |||
        (c.toNat ^^^ (P.out &&& 1)) <<< N) := fun m _ =>
      Nat.or_lt_two_pow ((andNot_lt m hMN).trans_le hNw) g₆
    cases hp : lowBit? N (F &&& M) with
    | none =>
      have hpm0 : pivotMask N (F &&& M) = 0 := by simp only [pivotMask, hp]
      rw [hp] at hS
      have hS' : y₂.regs sScanFirst = N := hS
      have g₈ : Fits w (F ^^^ (F &&& 0)) := (andNot_lt 0 hFN).trans_le hNw
      have g₁₀ : Fits w (M ^^^ (M &&& 0)) := (andNot_lt 0 hMN).trans_le hNw
      have g₁₁ := hrowfit 0 (Nat.two_pow_pos N)
      rw [hpm0]
      refine WP.exists_execWithin ?_
      wram_exec [pivotTail, hS', hL, kF, kM, kC, kb, kN, hout, hf1, g₅, g₆, g₈, g₁₀, g₁₁]
      exact ⟨rfl, by wram_simp; rfl, by wram_simp, by wram_simp; rw [hbit, or_toNat_shiftLeft]; rfl,
        by wram_simp, by wram_simp⟩
    | some v =>
      have hv := lowBit?_lt hp
      have hpmv : pivotMask N (F &&& M) = 2 ^ v := by simp only [pivotMask, hp]
      rw [hp] at hS
      have hS' : y₂.regs sScanFirst = v := hS
      have hne : v ≠ N := Nat.ne_of_lt hv
      have g₁ : Fits w (1 <<< v) := by
        rw [Nat.one_shiftLeft]
        exact (Nat.pow_lt_pow_right (by decide) hv).trans_le hNw
      have g₈ : Fits w (F ^^^ (F &&& 1 <<< v)) := (andNot_lt _ hFN).trans_le hNw
      have g₁₀ : Fits w (M ^^^ (M &&& 1 <<< v)) := (andNot_lt _ hMN).trans_le hNw
      have g₁₁ := hrowfit (1 <<< v) (by
        rw [Nat.one_shiftLeft]
        exact Nat.pow_lt_pow_right (by decide) hv)
      rw [hpmv, ← Nat.one_shiftLeft]
      refine WP.exists_execWithin ?_
      wram_exec [pivotTail, hS', hL, kF, kM, kC, kb, kN, hout, hne, hf1, g₁, g₅, g₆, g₈, g₁₀, g₁₁]
      exact ⟨rfl, by wram_simp; rfl, by wram_simp, by wram_simp; rw [hbit, or_toNat_shiftLeft]; rfl,
        by wram_simp, by wram_simp⟩
  -- among the registers of `Kept`, the tail writes only the five words of the family
  have hT : ∀ j : Fin 48, SReg.Kept j → pivotTail.Preserves j ∨
      j ∈ [SReg.free, SReg.pin₁, SReg.row₁, SReg.pin₂, SReg.row₂] := by decide
  exact ⟨y₃, (e₁.seq (e₂.seq e₃)).mono (by omega), by rw [m₃, m₂, m₁], F₃, p₃, w₃, P₃, W₃,
    fun j hj h₁ h₂ h₃ h₄ h₅ _ _ => by
      rw [e₃.regs_eq ((hT j hj).resolve_right (by simp [h₁, h₂, h₃, h₄, h₅])), keep₂ j hj,
        e₁.regs_eq (hH j hj)]⟩

/-! ### The row of the output gate -/

/-- The truth table of the output gate. -/
private abbrev fTT : Fin 48 := 43
/-- The left argument of the output gate. -/
private abbrev fL : Fin 48 := 44
/-- The right argument of the output gate. -/
private abbrev fR : Fin 48 := 45
private abbrev q8 : Fin 48 := 8

private theorem cond_bools : ∀ g t a pl b pr ql qr : Bool,
    ((((g.toNat &&& t.toNat) &&& (a && pl).toNat) &&& (b && pr).toNat) &&&
      ((a && ql).toNat ||| (b && qr).toNat)) =
      (g && (!!t && (a && pl) && (b && pr) && (ql || qr))).toNat := by
  decide

/-- The Case 5a test on words, as `rowHead` computes it. -/
private theorem rowCond_words (P : PackedState) (paired G u : ℕ) (r : GateRow)
    (hne : r.left ≠ r.right) :
    ((((((G >>> u) &&& 1) &&& ((r.tt ^^^ r.tt >>> 1 ^^^ r.tt >>> 2 ^^^ r.tt >>> 3) &&& 1)) &&&
      (((P.params <<< 2) >>> r.left) &&& 1)) &&& (((P.params <<< 2) >>> r.right) &&& 1)) &&&
      ((((paired <<< 2) >>> r.left) &&& 1) ||| (((paired <<< 2) >>> r.right) &&& 1))) =
      (G.testBit u && rowAndOnPair P paired r).toNat := by
  have hl : ∀ m : ℕ, (m <<< 2).testBit r.left = (decide (2 ≤ r.left) && m.testBit (r.left - 2)) :=
    fun m => Nat.testBit_shiftLeft m
  have hr : ∀ m : ℕ, (m <<< 2).testBit r.right =
      (decide (2 ≤ r.right) && m.testBit (r.right - 2)) := fun m => Nat.testBit_shiftLeft m
  have hbne : (r.left != r.right) = true := by simpa using hne
  have h1 : ∀ a : ℕ, a &&& 1 = (a.testBit 0).toNat := fun a => by
    simpa using Nat.shiftRight_and_one a 0
  rw [h1 (r.tt ^^^ r.tt >>> 1 ^^^ r.tt >>> 2 ^^^ r.tt >>> 3)]
  simp only [Nat.shiftRight_and_one, hl, hr]
  rw [cond_bools]
  congr 1
  simp only [rowAndOnPair, rowAffine, codeIn, hl, hr, hbne, Bool.and_true]
  rw [h1]
  cases (r.tt ^^^ r.tt >>> 1 ^^^ r.tt >>> 2 ^^^ r.tt >>> 3).testBit 0 <;> rfl

open SReg in
/-- The row of the output gate into `fTT`, `fL` and `fR`, the Case 5a test into `q3`, and whether
the left argument is paired into `q8`. -/
private def rowHead : Code .standard 48 := ram[
  q5 ← #1; q6 ← #2; q2 ← fU + fU; q2 ← q2 + fU; q7 ← #5; q2 ← q2 + q7; q2 ← base + q2;
  fTT ← *q2; q2 ← q2 + q5; fL ← *q2; q2 ← q2 + q5; fR ← *q2;
  q3 ← base + q6; q3 ← *q3; q3 ← q3 >>> fU; q3 ← q3 &&& q5;
  q4 ← fTT >>> q5; q4 ← fTT ^^^ q4; q7 ← fTT >>> q6; q4 ← q4 ^^^ q7; q7 ← #3; q7 ← fTT >>> q7;
  q4 ← q4 ^^^ q7; q4 ← q4 &&& q5; q3 ← q3 &&& q4;
  q7 ← *base; q7 ← q7 <<< q6; q4 ← q7 >>> fL; q4 ← q4 &&& q5; q3 ← q3 &&& q4; q4 ← q7 >>> fR;
  q4 ← q4 &&& q5; q3 ← q3 &&& q4;
  q7 ← fPaired <<< q6; q8 ← q7 >>> fL; q8 ← q8 &&& q5; q4 ← q7 >>> fR; q4 ← q4 &&& q5;
  q4 ← q8 ||| q4; q3 ← q3 &&& q4;
  if fL = fR then [ q3 ← #0 ] else [ q3 ← q3 ] ]

/-- **The row of the output gate.** With the name `u < N` of the output in `fU` and the mask
`paired` of the paired names in `fPaired`, on the image of `P`, `rowHead` leaves the row of `u` in
`fTT`, `fL`, `fR`, the Case 5a test of that row in `q3`, whether its left argument is paired in
`q8`, and `1` in `q5`, within `43` instructions. -/
private theorem exec_rowHead {w b N E n u paired : ℕ} {P : PackedState} (x : Data 48)
    (hb : x.regs SReg.base = b) (hu : x.regs fU = u) (hp : x.regs fPaired = paired)
    (hw : N + 2 ≤ w) (h4 : 4 ≤ w) (huN : u < N) (hpN : paired < 2 ^ N)
    (haddr : Fits w (b + 5 + 3 * N)) (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w rowHead x y 43 ∧ y.mem = x.mem ∧
      y.regs fTT = (P.gateRows.getD u ⟨0, 0, 0⟩).tt ∧
      y.regs fL = (P.gateRows.getD u ⟨0, 0, 0⟩).left ∧
      y.regs fR = (P.gateRows.getD u ⟨0, 0, 0⟩).right ∧
      y.regs q3 = (P.gates.testBit u &&
        rowAndOnPair P paired (P.gateRows.getD u ⟨0, 0, 0⟩)).toNat ∧
      y.regs q8 = (codeIn paired (P.gateRows.getD u ⟨0, 0, 0⟩).left).toNat ∧ y.regs q5 = 1 ∧
      ∀ j : Fin 48, SReg.Kept j → j ≠ fTT → j ≠ fL → j ≠ fR → y.regs j = x.regs j := by
  obtain ⟨hNw, -, h16⟩ := widths hw h4
  have hNw2 : (2 : ℕ) ^ (N + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h8 : (8 : ℕ) ≤ 2 ^ w := le_trans (by decide) h16
  have hf1 : Fits w 1 := Nat.lt_of_lt_of_le (by decide) h8
  have hbit : ∀ a : ℕ, Fits w (a &&& 1) := fun a => hf1.of_le Nat.and_le_right
  obtain ⟨t₁, t₂, t₃⟩ := hI.gateRow (by rw [hP.gateRows_length]; exact huN)
  obtain ⟨r₁, r₂, r₃⟩ := hP.gateRow_lt (P.gateRows.getD u ⟨0, 0, 0⟩) (by
    rw [List.getD_eq_getElem _ _ (by rw [hP.gateRows_length]; exact huN)]
    exact List.getElem_mem _)
  generalize P.gateRows.getD u ⟨0, 0, 0⟩ = r at t₁ t₂ t₃ r₁ r₂ r₃ ⊢
  have ht₁ : x.mem (b + (u + u + u + 5)) = r.tt := by
    rw [← t₁]; congr 1; simp only [Layout.rowAddr]; omega
  have ht₂ : x.mem (b + (u + u + u + 5) + 1) = r.left := by
    rw [← t₂]; congr 1; simp only [Layout.rowAddr]; omega
  have ht₃ : x.mem (b + (u + u + u + 5) + 1 + 1) = r.right := by
    rw [← t₃]; congr 1; simp only [Layout.rowAddr]; omega
  have hg : x.mem (b + 2) = P.gates := hI.gates
  have hpar : x.mem b = P.params := hI.params
  have htt : r.tt < 2 ^ w := Nat.lt_of_lt_of_le r₁ h16
  have hsr : ∀ a c : ℕ, a < 2 ^ w → Fits w (a >>> c) := fun a c ha =>
    (Nat.shiftRight_le _ _).trans_lt ha
  have hxor : ∀ a c : ℕ, a < 2 ^ w → c < 2 ^ w → Fits w (a ^^^ c) := fun a c ha hc =>
    Nat.xor_lt_two_pow ha hc
  have hgl : P.gates < 2 ^ w := hP.gates_lt.trans_le hNw
  have hsl : ∀ m : ℕ, m < 2 ^ N → m <<< 2 < 2 ^ w := fun m hm => by
    rw [Nat.shiftLeft_eq]
    calc m * 2 ^ 2 < 2 ^ N * 2 ^ 2 := Nat.mul_lt_mul_of_pos_right hm (by decide)
      _ = 2 ^ (N + 2) := (pow_add 2 N 2).symm
      _ ≤ 2 ^ w := hNw2
  have a₃ : Fits w 5 := Nat.lt_of_lt_of_le (by decide) h8
  have a₉ : Fits w 2 := Nat.lt_of_lt_of_le (by decide) h8
  have a₀ : Fits w 3 := Nat.lt_of_lt_of_le (by decide) h8
  have z₀ : Fits w 0 := Nat.two_pow_pos w
  have f₁ : Fits w (P.gates >>> u) := hsr _ _ hgl
  have f₂ : Fits w (r.tt >>> 1) := hsr _ _ htt
  have f₃ : Fits w (r.tt ^^^ r.tt >>> 1) := hxor _ _ htt f₂
  have f₄ : Fits w (r.tt >>> 2) := hsr _ _ htt
  have f₅ : Fits w (r.tt ^^^ r.tt >>> 1 ^^^ r.tt >>> 2) := hxor _ _ f₃ f₄
  have f₆ : Fits w (r.tt >>> 3) := hsr _ _ htt
  have f₇ : Fits w (r.tt ^^^ r.tt >>> 1 ^^^ r.tt >>> 2 ^^^ r.tt >>> 3) := hxor _ _ f₅ f₆
  have f₈ : Fits w (P.params <<< 2) := hsl _ hP.params_lt
  have f₉ : Fits w ((P.params <<< 2) >>> r.left) := hsr _ _ f₈
  have f₁₀ : Fits w ((P.params <<< 2) >>> r.right) := hsr _ _ f₈
  have f₁₁ : Fits w (paired <<< 2) := hsl _ hpN
  have f₁₂ : Fits w ((paired <<< 2) >>> r.left) := hsr _ _ f₁₁
  have f₁₃ : Fits w ((paired <<< 2) >>> r.right) := hsr _ _ f₁₁
  have hand : ∀ a c : ℕ, Fits w ((a &&& 1) &&& c) := fun a c =>
    hf1.of_le (Nat.and_le_left.trans Nat.and_le_right)
  have hand' : ∀ a c : ℕ, Fits w (a &&& (c &&& 1)) := fun a c =>
    hf1.of_le (Nat.and_le_right.trans Nat.and_le_right)
  have hor : ∀ a c : ℕ, Fits w ((a &&& 1) ||| (c &&& 1)) := fun a c =>
    Nat.or_lt_two_pow (hbit a) (hbit c)
  have hand'' : ∀ a c e : ℕ, Fits w (a &&& ((c &&& 1) ||| (e &&& 1))) := fun a c e =>
    Nat.lt_of_le_of_lt Nat.and_le_right (hor c e)
  have hq8 : ((paired <<< 2) >>> r.left) &&& 1 = (codeIn paired r.left).toNat := by
    rw [Nat.shiftRight_and_one, codeIn]
  have hpres : ∀ j : Fin 48, SReg.Kept j → j ≠ fTT → j ≠ fL → j ≠ fR → rowHead.Preserves j := by
    decide
  obtain ⟨y, hy, hm, v₁, v₂, v₃, v₄, v₅, v₆⟩ : ∃ y, ExecWithin w rowHead x y 43 ∧ y.mem = x.mem ∧
      y.regs fTT = r.tt ∧ y.regs fL = r.left ∧ y.regs fR = r.right ∧
      y.regs q3 = (P.gates.testBit u && rowAndOnPair P paired r).toNat ∧
      y.regs q8 = (codeIn paired r.left).toNat ∧ y.regs q5 = 1 := by
    refine WP.exists_execWithin ?_
    by_cases hlr : r.left = r.right
    · have hfalse : (P.gates.testBit u && rowAndOnPair P paired r) = false := by
        have : (r.left != r.right) = false := by simpa using hlr
        simp [rowAndOnPair, this]
      rcases r with ⟨tt, l, rr⟩
      dsimp only at *
      subst hlr
      wram_exec [rowHead, hb, hu, hp, ht₁, ht₂, ht₃, hg, hpar, hf1, hbit, hand, hand', hor,
        hand'', haddr, a₃, a₉, a₀, z₀, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀,
        f₁₁, f₁₂, f₁₃]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp; rw [hfalse]; rfl,
        by wram_simp; exact hq8, by wram_simp⟩
    · wram_exec [rowHead, hb, hu, hp, ht₁, ht₂, ht₃, hg, hpar, hlr, hf1, hbit, hand, hand', hor,
        hand'', haddr, a₃, a₉, a₀, z₀, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀,
        f₁₁, f₁₂, f₁₃]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp; exact rowCond_words P paired P.gates u r hlr, by wram_simp; exact hq8,
        by wram_simp⟩
  exact ⟨y, hy, hm, v₁, v₂, v₃, v₄, v₅, v₆, fun j hj h₁ h₂ h₃ => hy.regs_eq (hpres j hj h₁ h₂ h₃)⟩

/-! ### The gate cases -/

/-- `Reg.argB` in the register file of the search. -/
private abbrev sArgB : Fin 48 := 24
/-- `Reg.pairFst` in the register file of the search. -/
private abbrev sPairFst : Fin 48 := 21
/-- `Reg.pairSnd` in the register file of the search. -/
private abbrev sPairSnd : Fin 48 := 22

private theorem lt_of_testBit {m N i : ℕ} (hm : m < 2 ^ N) (hi : m.testBit i = true) : i < N :=
  (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit hi).trans_lt hm)

private theorem xor_shift_and_one (t k : ℕ) :
    (t ^^^ t >>> k) &&& 1 = (!decide (t.testBit 0 = t.testBit k)).toNat := by
  rw [← (Nat.shiftRight_zero : (t ^^^ t >>> k) >>> 0 = _), Nat.shiftRight_and_one, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.add_zero]
  cases t.testBit 0 <;> cases t.testBit k <;> rfl

open SReg in
/-- The paired argument of the Case 5a gate, into `fU` and `Reg.argB`. -/
private def andHead : Code .standard 48 := ram[
  q6 ← #2; if q8 = q5 then [ fU ← fL - q6 ] else [ fU ← fR - q6 ]; sArgB ← fU ]

open SReg in
/-- The free parameters without the second member of the pair, and the pin of the argument. -/
private def andMid : Code .standard 48 := ram[
  q5 ← #1; q6 ← #2; q0 ← sPairFst >>> q5; q1 ← sPairSnd >>> q5; q7 ← q5 <<< q1;
  q4 ← free &&& q7; free ← free ^^^ q4; pin₁ ← q5 <<< fU; q7 ← fU + q6;
  if fR = q7 then [ q4 ← fTT >>> q6 ] else [ q4 ← fTT >>> q5 ];
  q4 ← fTT ^^^ q4; q4 ← q4 &&& q5; row₁ ← q4 <<< argN ]

open SReg in
/-- The pin of the partner. -/
private def andFin : Code .standard 48 := ram[
  if q0 = fU then [ pin₂ ← q5 <<< q1; q4 ← sPairSnd &&& q5 ]
    else [ pin₂ ← q5 <<< q0; q4 ← sPairFst &&& q5 ];
  row₂ ← q4 <<< argN ]

/-- The pins of the Case 5a gate: the middle block and the end (`exec_andPins`). -/
private def andPins : Code .standard 48 := .seq andMid andFin

/-- **The pins of the Case 5a gate.** With the pair `pr` of the paired argument `p` as two
codes in `sPairFst`, `sPairSnd`, the free parameters `F`, the row `r` of the gate and `p` in
`fU`, `andPins` leaves the free parameters without the second member of the pair, the pin of `p`
and the pin of its partner. -/
private theorem exec_andPins {w N F p : ℕ} {r : GateRow} {pr : ZeroPair} (z : Data 48)
    (kfst : z.regs sPairFst = 2 * pr.fst + pr.fstBias.toNat)
    (ksnd : z.regs sPairSnd = 2 * pr.snd + pr.sndBias.toNat) (kF : z.regs SReg.free = F)
    (ktt : z.regs fTT = r.tt) (kr : z.regs fR = r.right) (kN : z.regs SReg.argN = N)
    (ku : z.regs fU = p) (hfs : pr.fst < N ∧ pr.snd < N) (hpN : p < N) (hw : N + 2 ≤ w)
    (h4 : 4 ≤ w) (hFN : F < 2 ^ N) (hrt : r.tt < 16) :
    ∃ y, ExecWithin w andPins z y 20 ∧ y.mem = z.mem ∧
      y.regs SReg.free = andNot F (2 ^ pr.snd) ∧ y.regs SReg.pin₁ = 2 ^ p ∧
      y.regs SReg.row₁ = affRow N 0 (rowFixArg r p).1 ∧ y.regs SReg.pin₂ = 2 ^ pr.partner p ∧
      y.regs SReg.row₂ = affRow N 0 (pr.partnerBias p) := by
  obtain ⟨hNw, hNw1, h16⟩ := widths hw h4
  have hf1 : Fits w 1 := Nat.lt_of_lt_of_le (by decide) h16
  have hf2 : Fits w 2 := Nat.lt_of_lt_of_le (by decide) h16
  have hbl₁ := Bool.toNat_le pr.fstBias
  have hbl₂ := Bool.toNat_le pr.sndBias
  have d₁ : (2 * pr.fst + pr.fstBias.toNat) >>> 1 = pr.fst := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have d₂ : (2 * pr.snd + pr.sndBias.toNat) >>> 1 = pr.snd := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have d₃ : (2 * pr.fst + pr.fstBias.toNat) &&& 1 = pr.fstBias.toNat := by
    rw [Nat.and_one_is_mod]; omega
  have d₄ : (2 * pr.snd + pr.sndBias.toNat) &&& 1 = pr.sndBias.toNat := by
    rw [Nat.and_one_is_mod]; omega
  have hshl : ∀ v : ℕ, v < N → Fits w (1 <<< v) := fun v hv => by
    rw [Nat.one_shiftLeft]
    exact (Nat.pow_lt_pow_right (by decide) hv).trans_le hNw
  have httw : r.tt < 2 ^ w := Nat.lt_of_lt_of_le hrt h16
  have hbitN : ∀ c : Bool, Fits w (c.toNat <<< N) := fun c =>
    (toNat_shiftLeft_lt N c).trans_le hNw1
  have g₁ : Fits w pr.fst := Nat.lt_of_lt_of_le hfs.1 (Nat.lt_two_pow_self.le.trans hNw)
  have g₂ : Fits w pr.snd := Nat.lt_of_lt_of_le hfs.2 (Nat.lt_two_pow_self.le.trans hNw)
  have g₃ := hshl pr.snd hfs.2
  have g₄ := hshl pr.fst hfs.1
  have g₅ : Fits w (F ^^^ (F &&& 1 <<< pr.snd)) := (andNot_lt _ hFN).trans_le hNw
  have g₆ := hshl p hpN
  have g₇ : Fits w (p + 2) := Nat.lt_of_lt_of_le (by omega : p + 2 < N + 2)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hw))
  have g₁₁ : ∀ k : ℕ, Fits w (((r.tt ^^^ r.tt >>> k) &&& 1) <<< N) := fun k => by
    rw [xor_shift_and_one]
    exact hbitN _
  have hfree : F ^^^ (F &&& 1 <<< pr.snd) = andNot F (2 ^ pr.snd) := by
    rw [Nat.one_shiftLeft]
    rfl
  refine WP.exists_execWithin ?_
  by_cases hrp : r.right = p + 2 <;> by_cases hfp : pr.fst = p <;>
    simp only [ZeroPair.partner, ZeroPair.partnerBias, hfp, ↓reduceIte] <;>
    wram_exec [andPins, andMid, andFin, kfst, ksnd, d₁, d₂, d₃, d₄, kF, ktt, kr, kN, ku, hrp,
      hfp, hf1, hf2, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₁₁, hbitN] <;>
    exact ⟨rfl, by wram_simp; exact hfree, by wram_simp; exact Nat.one_shiftLeft p,
      by wram_simp; rw [xor_shift_and_one, toNat_shiftLeft_eq_affRow]; congr 1
         first | rw [rowFixArg, ite_eq_left hrp]; rfl | rw [rowFixArg, ite_eq_right hrp]; rfl,
      by wram_simp; exact Nat.one_shiftLeft _, by wram_simp; exact toNat_shiftLeft_eq_affRow N _⟩

/-- The family of the Case 5a gate (`exec_andTail`). -/
private def andTail : Code .standard 48 :=
  .seq andHead (.seq (pairSearchCode.rename stepBank) andPins)

/-- **The Case 5a gate.** With the row `r` of the output gate in `fTT`, `fL`, `fR`, on which the
Case 5a test holds, whether its left argument is paired in `q8`, and the pair `pr` of its paired
argument `p`, `andTail` leaves the family of the gate: the free parameters without the second
member of the pair, the pin of `p` and the pin of its partner. -/
private theorem exec_andTail {w b N E n F paired : ℕ} {P : PackedState} {r : GateRow}
    {pr : ZeroPair} (x : Data 48)
    (hb : x.regs SReg.base = b) (hN : x.regs SReg.argN = N) (hE : x.regs SReg.numE = E)
    (hn : x.regs SReg.numIn = n) (hF : x.regs SReg.free = F) (htt : x.regs fTT = r.tt)
    (hl : x.regs fL = r.left) (hr : x.regs fR = r.right)
    (h8 : x.regs q8 = (codeIn paired r.left).toNat) (h1 : x.regs q5 = 1)
    (hw : N + 2 ≤ w) (h4 : 4 ≤ w) (hf8 : Fits w (8 * N + 1))
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length + 1)) (hFN : F < 2 ^ N)
    (hrl : RowLt N r) (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P)
    (hcond : rowAndOnPair P paired r = true)
    (hpr : pFindPair N (if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2)
      P = some pr) :
    ∃ y, ExecWithin w andTail x y (8 * N * (12 * P.pairs.length + 32) + 70) ∧ y.mem = x.mem ∧
      y.regs SReg.free = andNot F (2 ^ pr.snd) ∧
      y.regs SReg.pin₁ =
        2 ^ (if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2) ∧
      y.regs SReg.row₁ = affRow N 0 (rowFixArg r
        (if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2)).1 ∧
      y.regs SReg.pin₂ = 2 ^ pr.partner
        (if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2) ∧
      y.regs SReg.row₂ = affRow N 0 (pr.partnerBias
        (if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2)) ∧
      (if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2) < N ∧
      pr.partner (if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2) < N ∧
      ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.free → j ≠ SReg.pin₁ → j ≠ SReg.row₁ → j ≠ SReg.pin₂ →
        j ≠ SReg.row₂ → j ≠ fU → y.regs j = x.regs j := by
  obtain ⟨hNw, -, h16⟩ := widths hw h4
  have hf2 : Fits w 2 := Nat.lt_of_lt_of_le (by decide) h16
  obtain ⟨r₁, r₂, r₃⟩ := hrl
  -- what the test says
  simp only [rowAndOnPair, Bool.and_eq_true, codeIn] at hcond
  obtain ⟨⟨⟨⟨-, hcl⟩, hcr⟩, -⟩, -⟩ := hcond
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hcl hcr
  obtain ⟨h2l, hpl⟩ := hcl
  obtain ⟨h2r, hpr'⟩ := hcr
  have hq8 : (codeIn paired r.left).toNat = (paired.testBit (r.left - 2)).toNat := by
    rw [codeIn, Nat.testBit_shiftLeft, decide_eq_true h2l, Bool.true_and]
  rw [hq8] at h8
  generalize hp : (if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2) = p
    at hpr ⊢
  have hpN : p < N := by
    rw [← hp]
    split_ifs
    · exact lt_of_testBit hP.params_lt hpl
    · exact lt_of_testBit hP.params_lt hpr'
  -- from register `18` on, the head writes `fU` and `sArgB`, the pins the five family words
  have hH : ∀ j : Fin 48, SReg.Kept j → andHead.Preserves j ∨ j = fU := by decide
  -- the argument
  obtain ⟨y₁, e₁, m₁, u₁, a₁⟩ : ∃ y, ExecWithin w andHead x y 5 ∧ y.mem = x.mem ∧
      y.regs fU = p ∧ y.regs sArgB = p := by
    have g₁ : Fits w (r.left - 2) := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_lt_of_le r₂ (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide) hw)).le)
    have g₂ : Fits w (r.right - 2) := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_lt_of_le r₃ (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide) hw)).le)
    refine WP.exists_execWithin ?_
    cases hq : paired.testBit (r.left - 2) <;> rw [hq] at h8 hp <;> simp only [↓reduceIte,
      Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true] at h8 hp <;>
      wram_exec [andHead, h8, h1, hl, hr, hf2, g₁, g₂] <;>
      exact ⟨rfl, by wram_simp; exact hp, by wram_simp; exact hp⟩
  -- the pair
  obtain ⟨y₂, e₂, ⟨(m₂ : y₂.mem = y₁.mem), s₂, c₂, k₂⟩, o₂⟩ := ExecWithin.rename_post
    stepBank_injective (x := y₁)
    (Q := fun y => y.mem = (y₁.comap stepBank).mem ∧
      y.regs Reg.wT = ((List.range (8 * N)).find? fun q =>
        P.params.testBit (q / 8) && decide (pairCode (pairCand p q) ∈ P.pairs)).getD (8 * N) ∧
      (y.regs Reg.wT < 8 * N →
        y.regs Reg.pairFst = (pairCode (pairCand p (y.regs Reg.wT))).1 ∧
        y.regs Reg.pairSnd = (pairCode (pairCand p (y.regs Reg.wT))).2) ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.argD → i ≠ Reg.passBase →
        i ≠ Reg.passLen → i ≠ Reg.pairFst → i ≠ Reg.pairSnd →
        y.regs i = (y₁.comap stepBank).regs i)
    (exec_pairSearchCode (w := w) (b := b) (N := N) (E := E) (n := n) (p := p) (P := P)
      (y₁.comap stepBank) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) a₁ hpN
      rfl h4 hf8 haddr (m₁ ▸ hI) (hP.params_lt.trans_le hNw))
  have keep₂ : ∀ j : Fin 48, SReg.Kept j → y₂.regs j = y₁.regs j :=
    kept_call (fun i hi => by apply k₂ i <;> revert hi <;> revert i <;> decide) o₂
  -- the pair found is `pr`
  generalize (y₂.comap stepBank).regs Reg.wT = Q at s₂ c₂
  rw [pFindPair_eq_getD, ← s₂] at hpr
  have hQ : Q < 8 * N := by
    by_contra h
    rw [ite_eq_right h] at hpr
    exact absurd hpr (by simp)
  rw [ite_eq_left hQ] at hpr
  obtain ⟨c₁', c₂'⟩ := c₂ hQ
  rw [Option.some.inj hpr] at c₁' c₂'
  have hfs : pr.fst < N ∧ pr.snd < N := by
    rw [← Option.some.inj hpr, pairCand, pairCandidate]
    split_ifs
    · exact ⟨hpN, show Q / 8 < N by omega⟩
    · exact ⟨show Q / 8 < N by omega, hpN⟩
  have kfst : y₂.regs sPairFst = 2 * pr.fst + pr.fstBias.toNat := c₁'
  have ksnd : y₂.regs sPairSnd = 2 * pr.snd + pr.sndBias.toNat := c₂'
  have hpart : pr.partner p < N := by
    rw [ZeroPair.partner]
    split_ifs
    · exact hfs.2
    · exact hfs.1
  have hrt : r.tt < 16 := r₁
  obtain ⟨y₃, e₃, m₃, F₃, p₃, w₃, P₄, W₄⟩ := exec_andPins y₂ kfst ksnd (by regs_frame)
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hfs hpN hw h4 hFN hrt
  have hPins : ∀ j : Fin 48, SReg.Kept j → andPins.Preserves j ∨
      j ∈ [SReg.free, SReg.pin₁, SReg.row₁, SReg.pin₂, SReg.row₂] := by decide
  refine ⟨y₃, (e₁.seq (e₂.seq e₃)).mono (by omega), by rw [m₃, m₂, m₁], F₃, p₃, w₃, P₄, W₄, hpN,
    hpart, fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  rw [e₃.regs_eq ((hPins j hj).resolve_right (by simp [h₁, h₂, h₃, h₄, h₅])), keep₂ j hj,
    e₁.regs_eq ((hH j hj).resolve_right h₆)]

open SReg in
/-- The family of the minimal gate (`exec_minTail`). -/
private def minTail : Code .standard 48 := ram[
  q6 ← #2;
  if fL < q6 then [ q0 ← #0 ] else [ q0 ← fL - q6 ];
  q7 ← q5 <<< q0; pin₁ ← q7; q4 ← free &&& q7; free ← free ^^^ q4; q4 ← fTT >>> q6; q7 ← #3;
  q7 ← fTT >>> q7; q4 ← q4 ^^^ q7; q4 ← q4 ^^^ q5; q4 ← q4 &&& q5; row₁ ← q4 <<< argN;
  pin₂ ← #0; row₂ ← #0 ]

/-- **The minimal gate.** With the row `r` of the output gate in `fTT`, `fL`, `fR`, `minTail`
leaves the family of the minimal gate: the free parameters without its first argument `t₁`, and
the pin of `t₁`. -/
private theorem exec_minTail {w N F : ℕ} {r : GateRow} (x : Data 48)
    (hN : x.regs SReg.argN = N) (hF : x.regs SReg.free = F) (htt : x.regs fTT = r.tt)
    (hl : x.regs fL = r.left) (h1 : x.regs q5 = 1) (hw : N + 2 ≤ w) (h4 : 4 ≤ w)
    (hN0 : 0 < N) (hFN : F < 2 ^ N) (hrl : RowLt N r) :
    ∃ y, ExecWithin w minTail x y 18 ∧ y.mem = x.mem ∧
      y.regs SReg.free = andNot F (2 ^ (if 2 ≤ r.left then r.left - 2 else 0)) ∧
      y.regs SReg.pin₁ = 2 ^ (if 2 ≤ r.left then r.left - 2 else 0) ∧
      y.regs SReg.row₁ =
        affRow N 0 (r.tt.testBit (idx true false) == r.tt.testBit (idx true true)) ∧
      y.regs SReg.pin₂ = 0 ∧ y.regs SReg.row₂ = 0 ∧
      (if 2 ≤ r.left then r.left - 2 else 0) < N ∧
      ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.free → j ≠ SReg.pin₁ → j ≠ SReg.row₁ → j ≠ SReg.pin₂ →
        j ≠ SReg.row₂ → y.regs j = x.regs j := by
  obtain ⟨hNw, hNw1, h16⟩ := widths hw h4
  have hf1 : Fits w 1 := Nat.lt_of_lt_of_le (by decide) h16
  have hf2 : Fits w 2 := Nat.lt_of_lt_of_le (by decide) h16
  have hf3 : Fits w 3 := Nat.lt_of_lt_of_le (by decide) h16
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  obtain ⟨r₁, r₂, -⟩ := hrl
  have httw : r.tt < 2 ^ w := Nat.lt_of_lt_of_le r₁ h16
  have hbit : (((r.tt >>> 2) ^^^ (r.tt >>> 3)) ^^^ 1) &&& 1 =
      (r.tt.testBit (idx true false) == r.tt.testBit (idx true true)).toNat := by
    rw [← (Nat.shiftRight_zero : ((r.tt >>> 2) ^^^ (r.tt >>> 3) ^^^ 1) >>> 0 = _),
      Nat.shiftRight_and_one, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight]
    change _ = (r.tt.testBit 2 == r.tt.testBit 3).toNat
    cases r.tt.testBit 2 <;> cases r.tt.testBit 3 <;> rfl
  have g₁ : Fits w (r.tt >>> 2) := (Nat.shiftRight_le _ _).trans_lt httw
  have g₂ : Fits w (r.tt >>> 3) := (Nat.shiftRight_le _ _).trans_lt httw
  have g₃ : Fits w ((r.tt >>> 2) ^^^ (r.tt >>> 3)) := Nat.xor_lt_two_pow g₁ g₂
  have g₄ : Fits w (((r.tt >>> 2) ^^^ (r.tt >>> 3)) ^^^ 1) := Nat.xor_lt_two_pow g₃ hf1
  have g₅ : Fits w ((((r.tt >>> 2) ^^^ (r.tt >>> 3)) ^^^ 1) &&& 1) := hf1.of_le Nat.and_le_right
  have g₆ : Fits w (((((r.tt >>> 2) ^^^ (r.tt >>> 3)) ^^^ 1) &&& 1) <<< N) := by
    rw [hbit]
    exact (toNat_shiftLeft_lt N _).trans_le hNw1
  have hshl : ∀ v : ℕ, v < N → Fits w (1 <<< v) := fun v hv => by
    rw [Nat.one_shiftLeft]
    exact (Nat.pow_lt_pow_right (by decide) hv).trans_le hNw
  have hand : ∀ v : ℕ, Fits w (F &&& 1 <<< v) := fun v =>
    Nat.lt_of_le_of_lt Nat.and_le_left (hFN.trans_le hNw)
  have hxor : ∀ v : ℕ, Fits w (F ^^^ (F &&& 1 <<< v)) := fun v => (andNot_lt _ hFN).trans_le hNw
  have hfree : ∀ v : ℕ, F ^^^ (F &&& 1 <<< v) = andNot F (2 ^ v) := fun v => by
    rw [Nat.one_shiftLeft]
    rfl
  have hpres : ∀ j : Fin 48, SReg.Kept j → minTail.Preserves j ∨
      j ∈ [SReg.free, SReg.pin₁, SReg.row₁, SReg.pin₂, SReg.row₂] := by decide
  obtain ⟨y, hy, hm, v₁, v₂, v₃, v₄, v₅⟩ : ∃ y, ExecWithin w minTail x y 18 ∧ y.mem = x.mem ∧
      y.regs SReg.free = andNot F (2 ^ (if 2 ≤ r.left then r.left - 2 else 0)) ∧
      y.regs SReg.pin₁ = 2 ^ (if 2 ≤ r.left then r.left - 2 else 0) ∧
      y.regs SReg.row₁ =
        affRow N 0 (r.tt.testBit (idx true false) == r.tt.testBit (idx true true)) ∧
      y.regs SReg.pin₂ = 0 ∧ y.regs SReg.row₂ = 0 := by
    refine WP.exists_execWithin ?_
    by_cases h2 : 2 ≤ r.left
    · have hlt : ¬ r.left < 2 := not_lt.2 h2
      have hv : r.left - 2 < N := by omega
      have g₇ : Fits w (r.left - 2) := Nat.lt_of_lt_of_le hv (Nat.lt_two_pow_self.le.trans hNw)
      have g₈ := hshl _ hv
      rw [ite_eq_left h2]
      wram_exec [minTail, hN, hF, htt, hl, h1, hlt, hf0, hf2, hf3, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈,
        hand, hxor]
      exact ⟨rfl, by wram_simp; exact hfree _, by wram_simp; exact Nat.one_shiftLeft _,
        by wram_simp; rw [hbit, toNat_shiftLeft_eq_affRow], by wram_simp, by wram_simp⟩
    · have hlt : r.left < 2 := not_le.1 h2
      have g₈ := hshl 0 hN0
      rw [ite_eq_right h2]
      wram_exec [minTail, hN, hF, htt, hl, h1, hlt, hf0, hf2, hf3, g₁, g₂, g₃, g₄, g₅, g₆, g₈,
        hand, hxor]
      exact ⟨rfl, by wram_simp; exact hfree _, by wram_simp; exact Nat.one_shiftLeft _,
        by wram_simp; rw [hbit, toNat_shiftLeft_eq_affRow], by wram_simp, by wram_simp⟩
  exact ⟨y, hy, hm, v₁, v₂, v₃, v₄, v₅, by split_ifs <;> omega,
    fun j hj h₁ h₂ h₃ h₄ h₅ =>
      hy.regs_eq ((hpres j hj).resolve_right (by simp [h₁, h₂, h₃, h₄, h₅]))⟩

/-! ### The family -/

/-- `Reg.argQ` in the register file of the search. -/
private abbrev sArgQ : Fin 48 := 20
/-- `Reg.tmp₁` in the register file of the search. -/
private abbrev sTmp₁ : Fin 48 := 30
/-- `Reg.tmp₂` in the register file of the search. -/
private abbrev sTmp₂ : Fin 48 := 31

open SReg in
/-- The code of the output argument, and the constants `1` and `2`. -/
private def famHead : Code .standard 48 := ram[
  q5 ← #1; q6 ← #2; q7 ← #3; q7 ← base + q7; q3 ← *q7; q4 ← q3 >>> q5 ]

open SReg in
/-- No pin: the output is a constant. -/
private def constTail : Code .standard 48 := ram[ pin₁ ← #0; row₁ ← #0; pin₂ ← #0; row₂ ← #0 ]

open SReg in
/-- The name of the output, and whether it is a parameter. -/
private def paramHead : Code .standard 48 := ram[
  fU ← q4 - q6; q3 ← *base; q3 ← q3 >>> fU; q3 ← q3 &&& q5 ]

/-- The representation of a parameter: itself. -/
private def repParam : Code .standard 48 := ram[ fC ← #0; fM ← q5 <<< fU ]

open SReg in
/-- The gate mask, and `0`. -/
private def gatesHead : Code .standard 48 := ram[ q3 ← base + q6; q3 ← *q3; q7 ← #0 ]

/-- The representation of an auxiliary output, by the step program `findAffineRepCode`
(`exec_repAux`). -/
private def repAux : Code .standard 48 :=
  .seq (ram[ sArgQ ← fU ]) (.seq (findAffineRepCode.rename stepBank)
    (ram[ fC ← sTmp₁; fM ← sTmp₂ ]))

/-- **The representation of an auxiliary output.** With the name `u < N` of the output in `fU`,
on the image of `P`, `repAux` leaves the affine representation `pFindAffineRep N E u P` in `fC`
and `fM` within `findAffineRepTime N E + 3` instructions. It keeps the image, every cell outside
the scratch window of `findAffineRepCode`, and the registers of `Kept` other than `fC`, `fM`. -/
private theorem exec_repAux {w b N E n u : ℕ} {P : PackedState} (x : Data 48)
    (hb : x.regs SReg.base = b) (hN : x.regs SReg.argN = N) (hE : x.regs SReg.numE = E)
    (hn : x.regs SReg.numIn = n) (hu : x.regs fU = u) (huN : u < N) (hw : N + 2 ≤ w)
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w repAux x y (findAffineRepTime N E + 3) ∧ Stored ⟨b, N, E, n⟩ P y.mem ∧
      (∀ c, (c < Layout.top ⟨b, N, E, n⟩ ∨ Layout.top ⟨b, N, E, n⟩ + E + N + 1 ≤ c) →
        y.mem c = x.mem c) ∧
      y.regs fC = (pFindAffineRep N E u P).1.toNat ∧ y.regs fM = (pFindAffineRep N E u P).2 ∧
      ∀ j : Fin 48, SReg.Kept j → j ≠ fC → j ≠ fM → y.regs j = x.regs j := by
  have hNw : (2 : ℕ) ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨y₁, e₁, m₁, q₁⟩ : ∃ y, ExecWithin w (ram[ sArgQ ← fU ] : Code .standard 48) x y 1 ∧
      y.mem = x.mem ∧ y.regs sArgQ = u := by
    refine WP.exists_execWithin ?_
    wram_exec [hu]
    exact ⟨rfl, by wram_simp⟩
  obtain ⟨y₂, e₂, ⟨c₂, M₂, -, k₂, I₂, f₂⟩, o₂⟩ := ExecWithin.rename_post stepBank_injective
    (x := y₁)
    (Q := fun z => z.regs Reg.tmp₁ = (pFindAffineRep N E u P).1.toNat ∧
      z.regs Reg.tmp₂ = (pFindAffineRep N E u P).2 ∧ z.regs Reg.argC = N ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
        z.regs i = (y₁.comap stepBank).regs i) ∧
      Stored ⟨b, N, E, n⟩ P z.mem ∧
      ∀ c, (c < Layout.top ⟨b, N, E, n⟩ ∨ Layout.top ⟨b, N, E, n⟩ + E + N + 1 ≤ c) →
        z.mem c = (y₁.comap stepBank).mem c)
    (exec_findAffineRepCode (w := w) (b := b) (N := N) (E := E) (n := n) (a := u) (P := P)
      (y₁.comap stepBank) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) q₁ huN
      hw haddr (by rw [show (y₁.comap stepBank).mem = y₁.mem from rfl, m₁]; exact hI)
      hP.gateRows_length.le hP.eqnRows_length hP.phiRows_length.le hk
      (hP.params_lt.trans_le hNw) fun e he => hP.fits_eqn hw e he)
  have keep₂ : ∀ j : Fin 48, SReg.Kept j → y₂.regs j = y₁.regs j :=
    kept_call (fun i hi => by apply k₂ i <;> revert hi <;> revert i <;> decide) o₂
  obtain ⟨y₃, e₃, m₃, C₃, M₃⟩ : ∃ y, ExecWithin w (ram[ fC ← sTmp₁; fM ← sTmp₂ ] :
      Code .standard 48) y₂ y 2 ∧ y.mem = y₂.mem ∧
      y.regs fC = (pFindAffineRep N E u P).1.toNat ∧ y.regs fM = (pFindAffineRep N E u P).2 := by
    have c₂' : y₂.regs sTmp₁ = (pFindAffineRep N E u P).1.toNat := c₂
    have M₂' : y₂.regs sTmp₂ = (pFindAffineRep N E u P).2 := M₂
    refine WP.exists_execWithin ?_
    wram_exec [c₂', M₂']
    exact ⟨rfl, by wram_simp, by wram_simp⟩
  have p₁ : ∀ j : Fin 48, SReg.Kept j → (ram[ sArgQ ← fU ] : Code .standard 48).Preserves j := by
    decide
  have p₃ : ∀ j : Fin 48, j ≠ fC → j ≠ fM →
      (ram[ fC ← sTmp₁; fM ← sTmp₂ ] : Code .standard 48).Preserves j := by decide
  refine ⟨y₃, (e₁.seq (e₂.seq e₃)).mono (by omega), by rw [m₃]; exact I₂, fun c hc => ?_, C₃, M₃,
    fun j hj h₁ h₂ => by rw [e₃.regs_eq (p₃ j h₁ h₂), keep₂ j hj, e₁.regs_eq (p₁ j hj)]⟩
  have h := f₂ c hc
  rw [m₃]
  exact h.trans (congrFun m₁ c)

/-- **The pair of the Case 5a gate exists.** On a valid terminal state represented by `P`, if
the output is a gate `u` that is not a parameter and its row is an AND on a paired argument, the
search finds a pair of that argument (`Rep.andOnPair_packed`). -/
private theorem pFindPair_isSome {n N E u : ℕ} {P : PackedState} {f : BooleanFunction n}
    {S : Boolean.AffineDisperser4n.State n} (h : Rep N E P S) (hS : S.Valid f)
    (hterm : chooseStep? S = none)
    (hc : ¬ P.out / 2 < 2) (hu : u = P.out / 2 - 2) (hpb : ¬ P.params.testBit u = true)
    (hrow : (P.gates.testBit u && rowAndOnPair P (pPairMasks N E P).1
      (P.gateRows.getD u ⟨0, 0, 0⟩)) = true) :
    (pFindPair N (if (pPairMasks N E P).1.testBit ((P.gateRows.getD u ⟨0, 0, 0⟩).left - 2) = true
      then (P.gateRows.getD u ⟨0, 0, 0⟩).left - 2
      else (P.gateRows.getD u ⟨0, 0, 0⟩).right - 2) P).isSome := by
  have hdiv : P.out / 2 = argCode S.out.arg := by rw [h.out, litCode_div_two]
  rcases harg : S.out.arg with b | v
  · have := Bool.toNat_le b
    rw [hdiv, harg, argCode] at hc
    omega
  obtain rfl : u = v := by rw [hu, hdiv, harg, argCode]; omega
  have hup : u ∉ S.params := by simpa [h.testBit_params] using hpb
  have hG : u ∈ S.gates := by simpa [h.testBit_gates] using (Bool.and_eq_true_iff.1 hrow).1
  have hr := (Bool.and_eq_true_iff.1 hrow).2
  rw [h.gateRow u hG] at hr ⊢
  rcases hAOP : findAndOnPair S with _ | ⟨G, p⟩
  · have hpa := (h.andOnPair_body u).symm.trans
      (List.findSome?_eq_none_iff.1 hAOP u ((Finset.mem_sort _).2 hG))
    rw [ite_eq_left hr] at hpa
    exact absurd hpa (by simp)
  obtain rfl : u = G := terminal_andOnPair hterm harg hup hAOP
  obtain ⟨-, -, hp', hsome⟩ := h.andOnPair_packed hS hAOP
  rw [hp', h.pFindPair_eq]
  exact hsome

/-- The family of an output gate (`exec_gateCase`): its row, then the Case 5a gate or the minimal
gate. -/
private def gateCase : Code .standard 48 := .seq rowHead (.branch (.eq q3 q5) andTail minTail)

/-- **An output gate.** With the masks of the family in `SReg.free`, `SReg.fixed`, `fPaired` and
the name `u` of an output gate that is not a parameter in `fU`, on the image of a valid terminal
state represented by `P`, `gateCase` leaves the words `pFamilyWords N E P`. It keeps the memory and
the four registers of the image. -/
private theorem exec_gateCase {w b N E n u : ℕ} {P : PackedState} (x : Data 48)
    (hb : x.regs SReg.base = b) (hN : x.regs SReg.argN = N) (hE : x.regs SReg.numE = E)
    (hn : x.regs SReg.numIn = n) (hF : x.regs SReg.free = andNot P.params (pFstMasks P).1)
    (hX : x.regs SReg.fixed = (pFstMasks P).2) (hD : x.regs fPaired = (pPairMasks N E P).1)
    (hu : x.regs fU = u) (hw : N + 2 ≤ w) (h4 : 4 ≤ w) (hf8 : Fits w (8 * N + 1))
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) (hDN : (pPairMasks N E P).1 < 2 ^ N)
    {f : BooleanFunction n} {S : Boolean.AffineDisperser4n.State n} (hR : Rep N E P S)
    (hS : S.Valid f) (hterm : chooseStep? S = none) (hc : ¬ P.out / 2 < 2)
    (hu' : u = P.out / 2 - 2) (hB : ¬ (P.params.testBit u || P.gates == 0) = true) :
    ∃ y, ExecWithin w gateCase x y (8 * N * (12 * P.pairs.length + 32) + 115) ∧ y.mem = x.mem ∧
      (⟨y.regs SReg.free, y.regs SReg.fixed, y.regs SReg.pin₁, y.regs SReg.row₁,
        y.regs SReg.pin₂, y.regs SReg.row₂⟩ : FamilyWords) = pFamilyWords N E P ∧
      y.regs SReg.pin₁ < 2 ^ N ∧ y.regs SReg.pin₂ < 2 ^ N ∧ y.regs SReg.base = b ∧
      y.regs SReg.argN = N ∧ y.regs SReg.numE = E ∧ y.regs SReg.numIn = n := by
  have huN : u < N := by
    have := hP.out_lt
    omega
  have lF : andNot P.params (pFstMasks P).1 < 2 ^ N := andNot_lt _ hP.params_lt
  obtain ⟨y₁, e₁, m₁, tt₁, l₁, r₁, c₁, a₁, o₁, k₁⟩ := exec_rowHead (w := w) (P := P) x hb hu hD hw
    h4 huN hDN (haddr.of_le (by omega)) hI hP
  have hrl : RowLt N (P.gateRows.getD u ⟨0, 0, 0⟩) := hP.gateRow_lt _ (by
    rw [List.getD_eq_getElem _ _ (by rw [hP.gateRows_length]; exact huN)]
    exact List.getElem_mem _)
  by_cases hrow : (P.gates.testBit u && rowAndOnPair P (pPairMasks N E P).1
      (P.gateRows.getD u ⟨0, 0, 0⟩)) = true
  · -- the Case 5a gate
    rcases hpr : pFindPair N (if (pPairMasks N E P).1.testBit
        ((P.gateRows.getD u ⟨0, 0, 0⟩).left - 2) = true
        then (P.gateRows.getD u ⟨0, 0, 0⟩).left - 2
        else (P.gateRows.getD u ⟨0, 0, 0⟩).right - 2) P with _ | pr
    · exact absurd (pFindPair_isSome hR hS hterm hc hu' (fun h => hB (by simp [h])) hrow)
        (by rw [hpr]; simp)
    obtain ⟨y₂, e₂, m₂, F₂, p₂, w₂, P₂, W₂, lp, lq, k₂⟩ := exec_andTail (w := w) (P := P)
      (paired := (pPairMasks N E P).1) y₁ (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) tt₁ l₁ r₁ a₁ o₁ hw h4 hf8 haddr lF hrl (m₁ ▸ hI) hP
      (Bool.and_eq_true_iff.1 hrow).2 hpr
    refine ⟨y₂, (e₁.seq (ExecWithin.branch_pos (by rw [Cond.holds_eq, c₁, o₁, hrow]; rfl)
      e₂)).mono (by omega), by rw [m₂, m₁], ?_,
      by rw [p₂]; exact Nat.pow_lt_pow_right (by decide) lp,
      by rw [P₂]; exact Nat.pow_lt_pow_right (by decide) lq, by regs_frame, by regs_frame,
      by regs_frame, by regs_frame⟩
    have hX₂ : y₂.regs SReg.fixed = (pFstMasks P).2 := by regs_frame
    simp only [pFamilyWords, hc, ↓reduceIte, hB, ← hu', hrow, hpr, Bool.false_eq_true]
    rw [F₂, p₂, w₂, P₂, W₂, hX₂]
  · -- the minimal gate
    have hrow' : (P.gates.testBit u && rowAndOnPair P (pPairMasks N E P).1
        (P.gateRows.getD u ⟨0, 0, 0⟩)) = false := by simpa using hrow
    obtain ⟨y₂, e₂, m₂, F₂, p₂, w₂, P₂, W₂, lp, k₂⟩ := exec_minTail (w := w) (N := N) y₁
      (by regs_frame) (by regs_frame) tt₁ l₁ o₁ hw h4 (Nat.zero_lt_of_lt huN) lF hrl
    refine ⟨y₂, (e₁.seq (ExecWithin.branch_neg (by rw [Cond.holds_eq, c₁, o₁, hrow']; decide)
      e₂)).mono (by omega), by rw [m₂, m₁], ?_,
      by rw [p₂]; exact Nat.pow_lt_pow_right (by decide) lp,
      by rw [P₂]; exact Nat.two_pow_pos N, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame⟩
    have hX₂ : y₂.regs SReg.fixed = (pFstMasks P).2 := by regs_frame
    simp only [pFamilyWords, hc, ↓reduceIte, hB, ← hu', hrow', Bool.false_eq_true]
    rw [F₂, p₂, w₂, P₂, W₂, hX₂]

/-- The family of an output that is not a parameter (`exec_auxCase`): an auxiliary variable over
no gates by the pivot of its representation, otherwise the output gate. -/
private def auxCase : Code .standard 48 :=
  .seq gatesHead (.branch (.eq q3 q7) (.seq repAux pivotCode) gateCase)

/-- **An output that is not a parameter.** With the masks of the family in `SReg.free`,
`SReg.fixed`, `fPaired`, `2` in `q6` and the name `u` of an output that is not a parameter in
`fU`, on the image of a valid terminal state represented by `P`, `auxCase` leaves the words
`pFamilyWords N E P`. It keeps the image, every cell outside the scratch window of
`findAffineRepCode`, and the four registers of the image. -/
private theorem exec_auxCase {w b N E n u : ℕ} {P : PackedState} (x : Data 48)
    (hb : x.regs SReg.base = b) (hN : x.regs SReg.argN = N) (hE : x.regs SReg.numE = E)
    (hn : x.regs SReg.numIn = n) (hF : x.regs SReg.free = andNot P.params (pFstMasks P).1)
    (hX : x.regs SReg.fixed = (pFstMasks P).2) (hD : x.regs fPaired = (pPairMasks N E P).1)
    (hu : x.regs fU = u) (h2 : x.regs q6 = 2) (hw : N + 2 ≤ w) (h4 : 4 ≤ w)
    (hf8 : Fits w (8 * N + 1)) (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * N + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N)
    (hDN : (pPairMasks N E P).1 < 2 ^ N) {f : BooleanFunction n}
    {S : Boolean.AffineDisperser4n.State n} (hR : Rep N E P S) (hS : S.Valid f)
    (hterm : chooseStep? S = none) (hc : ¬ P.out / 2 < 2) (hu' : u = P.out / 2 - 2)
    (hpb : P.params.testBit u = false) :
    ∃ y, ExecWithin w auxCase x y
        (findAffineRepTime N E + 13 * N + 8 * N * (12 * P.pairs.length + 32) + 120) ∧
      Stored ⟨b, N, E, n⟩ P y.mem ∧
      (∀ c, (c < b + 5 + 3 * N + E + n + 2 * N ∨
        b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → y.mem c = x.mem c) ∧
      (⟨y.regs SReg.free, y.regs SReg.fixed, y.regs SReg.pin₁, y.regs SReg.row₁,
        y.regs SReg.pin₂, y.regs SReg.row₂⟩ : FamilyWords) = pFamilyWords N E P ∧
      y.regs SReg.pin₁ < 2 ^ N ∧ y.regs SReg.pin₂ < 2 ^ N ∧ y.regs SReg.base = b ∧
      y.regs SReg.argN = N ∧ y.regs SReg.numE = E ∧ y.regs SReg.numIn = n := by
  have huN : u < N := by
    have := hP.out_lt
    omega
  obtain ⟨y₁, e₁, m₁, g₁, z₁⟩ : ∃ y, ExecWithin w gatesHead x y 3 ∧ y.mem = x.mem ∧
      y.regs q3 = P.gates ∧ y.regs q7 = 0 := by
    have hg : x.mem (b + 2) = P.gates := hI.gates
    have hf0 : Fits w 0 := Nat.two_pow_pos w
    have a₁ : Fits w (b + 2) := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [gatesHead, hb, h2, hg, hf0, a₁]
    exact ⟨rfl, by wram_simp, by wram_simp⟩
  have hI₁ : Stored ⟨b, N, E, n⟩ P y₁.mem := m₁ ▸ hI
  by_cases hg : P.gates = 0
  · -- an auxiliary output over no gates: the pivot of its representation
    obtain ⟨y₂, e₂, I₂, f₂, C₂, M₂, k₂⟩ := exec_repAux (w := w) (P := P) y₁ (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) huN hw
      (haddr.of_le (by dsimp only [Layout.top]; omega)) hI₁ hP hk
    obtain ⟨y₃, e₃, m₃, F₃, p₃, w₃, P₃, W₃, k₃⟩ := exec_pivotCode (w := w) (P := P)
      (c := (pFindAffineRep N E u P).1) y₂ (by regs_frame) (by regs_frame) (by regs_frame) M₂ C₂
      hw (by omega) (andNot_lt (pFstMasks P).1 hP.params_lt) (pFindAffineRep_snd_lt N E u P)
      (haddr.of_le (by omega)) I₂
    refine ⟨y₃, (e₁.seq (ExecWithin.branch_pos (by rw [Cond.holds_eq, g₁, z₁, hg])
      (e₂.seq e₃))).mono (by omega), by rw [m₃]; exact I₂, fun c hc' => by
        rw [m₃, f₂ c (by dsimp only [Layout.top]; omega), m₁], ?_,
      by rw [p₃]; exact pivotMask_lt _ _, by rw [P₃]; exact Nat.two_pow_pos N, by regs_frame,
      by regs_frame, by regs_frame, by regs_frame⟩
    have hX₃ : y₃.regs SReg.fixed = (pFstMasks P).2 := by regs_frame
    simp only [pFamilyWords, hc, ↓reduceIte, ← hu', hpb, hg, Bool.false_eq_true,
      beq_self_eq_true, Bool.or_true]
    rw [F₃, p₃, w₃, P₃, W₃, hX₃]
    rfl
  · -- the output gate
    obtain ⟨y₂, e₂, m₂, W₂, l₁, l₂, kb, kN, kE, kn⟩ := exec_gateCase (w := w) (P := P) y₁
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) hw h4 hf8 (haddr.of_le (by omega)) hI₁ hP
      hDN hR hS hterm hc hu' (by rw [hpb]; simpa using hg)
    exact ⟨y₂, (e₁.seq (ExecWithin.branch_neg (by rw [Cond.holds_eq, g₁, z₁]; exact hg)
      e₂)).mono (by omega), by rw [m₂]; exact hI₁, fun c _ => by rw [m₂, m₁], W₂, l₁, l₂, kb, kN,
      kE, kn⟩

/-- The family after the masks and the code of the output (`exec_familyRest`): a constant
output, a parameter with the pivot of itself, or an output that is not a parameter. -/
private def familyRest : Code .standard 48 :=
  .branch (.lt q4 q6) constTail
    (.seq paramHead (.branch (.eq q3 q5) (.seq repParam pivotCode) auxCase))

/-- **The family after the masks.** With the masks of the family in `SReg.free`, `SReg.fixed`,
`fPaired`, `1` and `2` in `q5` and `q6` and the argument code of the output in `q4`, on the image
of a valid terminal state represented by `P`, `familyRest` leaves the words
`pFamilyWords N E P`. It keeps the image, every cell outside the scratch window of
`findAffineRepCode`, and the four registers of the image. -/
private theorem exec_familyRest {w b N E n : ℕ} {P : PackedState} (x : Data 48)
    (hb : x.regs SReg.base = b) (hN : x.regs SReg.argN = N) (hE : x.regs SReg.numE = E)
    (hn : x.regs SReg.numIn = n) (hF : x.regs SReg.free = andNot P.params (pFstMasks P).1)
    (hX : x.regs SReg.fixed = (pFstMasks P).2) (hD : x.regs fPaired = (pPairMasks N E P).1)
    (h1 : x.regs q5 = 1) (h2 : x.regs q6 = 2) (ho : x.regs q4 = P.out / 2) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * N + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hDN : (pPairMasks N E P).1 < 2 ^ N)
    {f : BooleanFunction n} {S : Boolean.AffineDisperser4n.State n} (hR : Rep N E P S)
    (hS : S.Valid f) (hterm : chooseStep? S = none) :
    ∃ y, ExecWithin w familyRest x y
        (findAffineRepTime N E + 13 * N + 8 * N * (12 * P.pairs.length + 32) + 128) ∧
      Stored ⟨b, N, E, n⟩ P y.mem ∧
      (∀ c, (c < b + 5 + 3 * N + E + n + 2 * N ∨
        b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → y.mem c = x.mem c) ∧
      (⟨y.regs SReg.free, y.regs SReg.fixed, y.regs SReg.pin₁, y.regs SReg.row₁,
        y.regs SReg.pin₂, y.regs SReg.row₂⟩ : FamilyWords) = pFamilyWords N E P ∧
      y.regs SReg.pin₁ < 2 ^ N ∧ y.regs SReg.pin₂ < 2 ^ N ∧ y.regs SReg.base = b ∧
      y.regs SReg.argN = N ∧ y.regs SReg.numE = E ∧ y.regs SReg.numIn = n := by
  have hP := hR.codeOK hS
  have hk := hR.length_pairs_le hS
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  by_cases hc : P.out / 2 < 2
  · -- a constant output
    obtain ⟨y₁, e₁, m₁, p₁, w₁, P₁, W₁⟩ : ∃ y, ExecWithin w constTail x y 4 ∧ y.mem = x.mem ∧
        y.regs SReg.pin₁ = 0 ∧ y.regs SReg.row₁ = 0 ∧ y.regs SReg.pin₂ = 0 ∧
        y.regs SReg.row₂ = 0 := by
      refine WP.exists_execWithin ?_
      wram_exec [constTail, hf0]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    refine ⟨y₁, (ExecWithin.branch_pos (by rw [Cond.holds_lt, ho, h2]; exact hc) e₁).mono
      (by omega), m₁ ▸ hI, fun c _ => by rw [m₁], ?_, by rw [p₁]; exact Nat.two_pow_pos N,
      by rw [P₁]; exact Nat.two_pow_pos N, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame⟩
    have hF₁ : y₁.regs SReg.free = andNot P.params (pFstMasks P).1 := by regs_frame
    have hX₁ : y₁.regs SReg.fixed = (pFstMasks P).2 := by regs_frame
    simp only [pFamilyWords, hc, ↓reduceIte]
    rw [hF₁, hX₁, p₁, w₁, P₁, W₁]
  have hcond₁ : ¬ (Cond.lt q4 q6).Holds x := by
    rw [Cond.holds_lt, ho, h2]
    exact hc
  obtain ⟨u, hu⟩ : ∃ u, u = P.out / 2 - 2 := ⟨_, rfl⟩
  have huN : u < N := by
    have := hP.out_lt
    omega
  -- a name exists, so the scratch window ends at `12` or later: `4 ≤ w`, and `8 N + 1` fits
  have h4 : 4 ≤ w := lt_of_fits_two_pow (k := 3) (haddr.of_le (by omega))
  have hf8 : Fits w (8 * N + 1) := by
    rcases Nat.lt_or_ge N 3 with hN3 | hN3
    · exact haddr.of_le (by omega)
    · have e₁ : N - 3 < 2 ^ (N - 3) := Nat.lt_two_pow_self
      have e₂ : 2 ^ (N + 2) = 2 ^ (N - 3) * 32 := by
        rw [show N + 2 = N - 3 + 5 by omega, Nat.pow_add]
      exact Fits.mono (show 8 * N + 1 < 2 ^ (N + 2) by rw [e₂]; omega) hw
  obtain ⟨hNw, -, h16⟩ := widths hw h4
  have hf1 : Fits w 1 := Nat.lt_of_lt_of_le (by decide) h16
  -- the name of the output
  obtain ⟨y₁, e₁, m₁, u₁, b₁⟩ : ∃ y, ExecWithin w paramHead x y 4 ∧ y.mem = x.mem ∧
      y.regs fU = u ∧ y.regs q3 = (P.params.testBit u).toNat := by
    have hpar : x.mem b = P.params := hI.params
    have g₁ : Fits w (P.out / 2 - 2) := Nat.lt_of_lt_of_le (hu ▸ huN)
      (Nat.lt_two_pow_self.le.trans hNw)
    have g₂ : Fits w (P.params >>> (P.out / 2 - 2)) := (Nat.shiftRight_le _ _).trans_lt
      (hP.params_lt.trans_le hNw)
    have g₃ : Fits w (P.params >>> (P.out / 2 - 2) &&& 1) := hf1.of_le Nat.and_le_right
    have hle : 2 ≤ P.out / 2 := not_lt.1 hc
    refine WP.exists_execWithin ?_
    wram_exec [paramHead, ho, h2, h1, hb, hpar, g₁, g₂, g₃]
    exact ⟨rfl, by wram_simp; exact hu.symm, by wram_simp; rw [hu, Nat.shiftRight_and_one]⟩
  have o₁ : y₁.regs q5 = 1 := by regs_frame
  by_cases hpb : P.params.testBit u = true
  · -- the output is a parameter: the pivot of itself
    obtain ⟨y₂, e₂, m₂, C₂, M₂⟩ : ∃ y, ExecWithin w repParam y₁ y 2 ∧ y.mem = y₁.mem ∧
        y.regs fC = false.toNat ∧ y.regs fM = 2 ^ u := by
      have g₁ : Fits w (1 <<< u) := by
        rw [Nat.one_shiftLeft]
        exact (Nat.pow_lt_pow_right (by decide) huN).trans_le hNw
      refine WP.exists_execWithin ?_
      wram_exec [repParam, o₁, u₁, hf0, g₁]
      exact ⟨rfl, by wram_simp; rfl, by wram_simp; exact Nat.one_shiftLeft u⟩
    obtain ⟨y₃, e₃, m₃, F₃, p₃, w₃, P₃, W₃, k₃⟩ := exec_pivotCode (w := w) (P := P) (c := false)
      y₂ (by regs_frame) (by regs_frame) (by regs_frame) M₂ C₂ hw (by omega)
      (andNot_lt (pFstMasks P).1 hP.params_lt) (Nat.pow_lt_pow_right (by decide) huN)
      (haddr.of_le (by omega))
      (by rw [m₂, m₁]; exact hI)
    refine ⟨y₃, (ExecWithin.branch_neg hcond₁ (e₁.seq (ExecWithin.branch_pos
      (by rw [Cond.holds_eq, b₁, o₁, hpb]; rfl) (e₂.seq e₃)))).mono (by omega),
      by rw [m₃, m₂, m₁]; exact hI, fun c _ => by rw [m₃, m₂, m₁], ?_,
      by rw [p₃]; exact pivotMask_lt _ _, by rw [P₃]; exact Nat.two_pow_pos N, by regs_frame,
      by regs_frame, by regs_frame, by regs_frame⟩
    have hX₃ : y₃.regs SReg.fixed = (pFstMasks P).2 := by regs_frame
    simp only [pFamilyWords, hc, ↓reduceIte, ← hu, hpb]
    rw [F₃, p₃, w₃, P₃, W₃, hX₃]
    rfl
  · -- an output that is not a parameter
    have hpb' : P.params.testBit u = false := by simpa using hpb
    obtain ⟨y₂, e₂, I₂, f₂, W₂, l₁, l₂, kb, kN, kE, kn⟩ := exec_auxCase (w := w) (P := P) y₁
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) u₁ (by regs_frame) hw h4 hf8 haddr (m₁ ▸ hI) hP hk hDN hR
      hS hterm hc hu hpb'
    exact ⟨y₂, (ExecWithin.branch_neg hcond₁ (e₁.seq (ExecWithin.branch_neg
      (by rw [Cond.holds_eq, b₁, o₁, hpb']; decide) e₂))).mono (by omega), I₂,
      fun c hc' => by rw [f₂ c hc', m₁], W₂, l₁, l₂, kb, kN, kE, kn⟩

/-- **The family as code.** On the image of a packed terminal state: the masks of the pairs, then
the case of the output (a constant; a parameter, or an auxiliary variable over no gates, with the
pivot of its representation; the Case 5a gate; the minimal gate). It leaves the six words
`pFamilyWords` in the registers `SReg.free`, `SReg.fixed`, `SReg.pin₁`, `SReg.row₁`,
`SReg.pin₂`, `SReg.row₂` on a valid terminal state (`exec_familyCode`). The step programs
`findAffineRepCode`, `bothBitsCode` and `pairSearchCode` run in the first `32` registers, each at
most once. -/
def familyCode : Code .standard 48 :=
  .seq pairMaskCode (.seq famHead familyRest)

/-- The instruction bound of `familyCode`, in the library's Word-RAM cost model: one pass over at
most `N` pair records, at most one affine representation, one pivot scan and one pair search. -/
@[expose] def familyTime (N E : ℕ) : ℕ :=
  17 * N + findAffineRepTime N E + 13 * N + 8 * N * (12 * N + 32) + 220

private theorem pFamilyWords_free_lt {N E : ℕ} {P : PackedState}
    (h : andNot P.params (pFstMasks P).1 < 2 ^ N) : (pFamilyWords N E P).free < 2 ^ N := by
  unfold pFamilyWords
  simp only
  by_cases hc : P.out / 2 < 2
  · simpa only [hc, ↓reduceIte] using h
  simp only [hc, ↓reduceIte]
  by_cases hB : (P.params.testBit (P.out / 2 - 2) || P.gates == 0) = true
  · simp only [hB, ↓reduceIte]
    exact andNot_lt _ h
  simp only [hB, Bool.false_eq_true, ↓reduceIte]
  by_cases hrow : (P.gates.testBit (P.out / 2 - 2) && rowAndOnPair P (pPairMasks N E P).1
      (P.gateRows.getD (P.out / 2 - 2) ⟨0, 0, 0⟩)) = true
  · simp only [hrow, ↓reduceIte]
    generalize pFindPair N _ P = o
    rcases o with _ | pr
    · exact h
    · exact andNot_lt _ h
  · simp only [hrow, Bool.false_eq_true, ↓reduceIte]
    exact andNot_lt _ h

/-- **The family on the Word-RAM.** With the base address, the name bound and the numbers of
equation words and parameter rows in `SReg.base`, `SReg.argN`, `SReg.numE`, `SReg.numIn`, on the
image of a packed state `P` that represents a valid terminal state, at a width `w ≥ N + 2` at
which the end of the scratch window fits, `familyCode` leaves the words `pFamilyWords N E P` in
the six registers of the family within `familyTime N E` instructions, in the library's Word-RAM
cost model. The four masks are below `2 ^ N`. The image is kept, every cell outside the scratch
window `[Z, Z + E + N + 1)` at `Z = b + 5 + 3 N + E + n + 2 N` is kept, and so are the four
registers of the image. -/
theorem exec_familyCode {w b N E n : ℕ} {P : PackedState} (x : Data 48)
    (hb : x.regs SReg.base = b) (hN : x.regs SReg.argN = N) (hE : x.regs SReg.numE = E)
    (hn : x.regs SReg.numIn = n) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * N + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) {f : BooleanFunction n}
    {S : Boolean.AffineDisperser4n.State n} (hR : Rep N E P S) (hS : S.Valid f)
    (hterm : chooseStep? S = none) :
    ∃ y, ExecWithin w familyCode x y (familyTime N E) ∧ Stored ⟨b, N, E, n⟩ P y.mem ∧
      (∀ c, (c < b + 5 + 3 * N + E + n + 2 * N ∨
        b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → y.mem c = x.mem c) ∧
      (⟨y.regs SReg.free, y.regs SReg.fixed, y.regs SReg.pin₁, y.regs SReg.row₁,
        y.regs SReg.pin₂, y.regs SReg.row₂⟩ : FamilyWords) = pFamilyWords N E P ∧
      y.regs SReg.free < 2 ^ N ∧ y.regs SReg.fixed < 2 ^ N ∧ y.regs SReg.pin₁ < 2 ^ N ∧
      y.regs SReg.pin₂ < 2 ^ N ∧ y.regs SReg.base = b ∧ y.regs SReg.argN = N ∧
      y.regs SReg.numE = E ∧ y.regs SReg.numIn = n := by
  have hP := hR.codeOK hS
  have hk := hR.length_pairs_le hS
  have hf1 : Fits w 1 := haddr.of_le (by omega)
  have hf2 : Fits w 2 := haddr.of_le (by omega)
  have hf3 : Fits w 3 := haddr.of_le (by omega)
  have hkk : 8 * N * (12 * P.pairs.length + 32) ≤ 8 * N * (12 * N + 32) :=
    Nat.mul_le_mul_left _ (by omega)
  -- the masks
  obtain ⟨y₁, e₁, m₁, F₁, X₁, D₁, -, lX, lD, k₁⟩ := exec_pairMaskCode (w := w) x hb hN hE hn hw
    (lt_of_fits_two_pow (k := 2) (haddr.of_le (by omega))) (haddr.of_le (by omega)) hI hP
  -- the code of the output
  obtain ⟨y₂, e₂, m₂, o₂, t₂, a₂⟩ : ∃ y, ExecWithin w famHead y₁ y 6 ∧ y.mem = y₁.mem ∧
      y.regs q5 = 1 ∧ y.regs q6 = 2 ∧ y.regs q4 = P.out / 2 := by
    have kb₁ : y₁.regs SReg.base = b := by regs_frame
    have hout : y₁.mem (b + 3) = P.out := by rw [m₁]; exact hI.out
    have g₁ : Fits w (b + 3) := haddr.of_le (by omega)
    have g₂ : Fits w (P.out >>> 1) := (Nat.shiftRight_le _ _).trans_lt
      (Nat.lt_of_lt_of_le hP.out_lt (haddr.of_le (by omega)).le)
    refine WP.exists_execWithin ?_
    wram_exec [famHead, kb₁, hout, hf1, hf2, hf3, g₁, g₂]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp; exact Nat.shiftRight_eq_div_pow _ 1⟩
  -- the rest
  obtain ⟨y, e, I, fy, W, l₁, l₂, kb, kN, kE, kn⟩ := exec_familyRest (w := w) (P := P) y₂
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
    (by regs_frame) (by regs_frame) o₂ t₂ a₂ hw haddr (by rw [m₂, m₁]; exact hI) lD
    hR hS hterm
  have hfree : y.regs SReg.free = (pFamilyWords N E P).free := congrArg FamilyWords.free W
  -- the bias mask of every family is `(pFstMasks P).2`
  have hX : y.regs SReg.fixed = (pFstMasks P).2 := (congrArg FamilyWords.fixed W).trans (by
    simp only [pFamilyWords]
    split_ifs <;> (try split) <;> rfl)
  refine ⟨y, (e₁.seq (e₂.seq e)).mono ?_, I, fun c hc => by rw [fy c hc, m₂, m₁], W,
    hfree ▸ pFamilyWords_free_lt (andNot_lt (pFstMasks P).1 hP.params_lt), hX ▸ lX, l₁, l₂, kb,
    kN, kE, kn⟩
  simp only [familyTime]
  omega

end Cslib.Algorithms.WordRAM.Refuter4n
