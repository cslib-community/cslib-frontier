/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.DropRight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM edit distance and longest common subsequence

Checked Word-RAM implementations and `O((|x| + 1)(|y| + 1))` running-time bounds for the dynamic
programs of `CslibFrontier.Algorithms.Lean.EditDistance`:

* **General-cost Wagner–Fischer edit distance** (`weightedEditDistProgram`) over a finite alphabet
  `Fin σ` with arbitrary natural-number letter costs (`Costs (Fin σ)`), laid out in input memory as
  `[σ, |x|, |y|]`, the words `x` and `y`, the `σ`-entry `del` and `ins` tables, and the `σ²`-entry
  row-major `sub` table. The program computes `editDist I.costs I.src I.tgt` using a single working
  row of `|y| + 1` words in at most `28 (|x| + 1)(|y| + 1)` standard-basis instructions.
* **Unit-cost Levenshtein edit distance** (`unitEditDistProgram`) over arbitrary `w`-bit word
  sequences `x, y : List ℕ` (`WordSeqPair`), laid out as `[|x|, |y|] ++ x ++ y` with no alphabet
  table. The program computes `editDist Costs.unit I.src I.tgt` in at most
  `26 (|x| + 1)(|y| + 1)` instructions.
* **Longest-common-subsequence length** (`lcsLengthProgram`) over arbitrary `w`-bit word sequences
  `x, y : List ℕ` (`WordSeqPair`), computing `lcsLength I.src I.tgt` in at most
  `20 (|x| + 1)(|y| + 1)` instructions.

All three instantiate a shared private `GridDP` execution engine that fills the suffix table
`D.value (x.rtake s) (y.rtake k)` in place across one `(n + 1)`-word row using an
explicit diagonal register. Every address calculation, table read/write, comparison, arithmetic
instruction, loop branch/jump, and final `halt` is charged by the Word-RAM semantics.

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.WeightedInstance`: edit-distance instance over `Fin σ`
  with general letter costs, its word layout `WeightedInstance.encode`, and word-width condition
  `WeightedInstance.FitsWidth`.
* `Cslib.Algorithms.WordRAM.EditDistance.WordSeqPair`: pair of word-encoded sequences `List ℕ`,
  its word layout `WordSeqPair.encode`, and word-width condition `WordSeqPair.FitsWidth`.
* `Cslib.Algorithms.WordRAM.EditDistance.weightedEditDistProgram`,
  `unitEditDistProgram`, `lcsLengthProgram`: fixed `Program .standard 22` programs.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.WeightedInstance.FitsWidth.inputFits`: `FitsWidth` implies
  `InputFits w I.encode`.
* `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_weightedEditDist`,
  `uniformComputableInTime_weightedEditDist`: general-cost Wagner–Fischer edit distance runs in at
  most `28 (|x| + 1)(|y| + 1)` Word-RAM instructions at fitting widths.
* `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_unitEditDist`,
  `uniformComputableInTime_unitEditDist`: unit-cost Levenshtein edit distance on word sequences
  runs in at most `26 (|x| + 1)(|y| + 1)` Word-RAM instructions at fitting widths.
* `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_lcsLength`,
  `uniformComputableInTime_lcsLength`: longest-common-subsequence length on word sequences runs in
  at most `20 (|x| + 1)(|y| + 1)` Word-RAM instructions at fitting widths.

## References

* [R. A. Wagner and M. J. Fischer, *The string-to-string correction problem*][WagnerFischer1974]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.Algorithms.Lean.EditDistance
open Cslib.WordRAM

/-! ## Shared register layout and `GridDP` row engine -/

private abbrev regM : Fin 22 := 0
private abbrev regN : Fin 22 := 1
private abbrev regXBase : Fin 22 := 2
private abbrev regYBase : Fin 22 := 3
private abbrev regDPBase : Fin 22 := 4
private abbrev regSigma : Fin 22 := 5
private abbrev regDelBase : Fin 22 := 6
private abbrev regInsBase : Fin 22 := 7
private abbrev regSubBase : Fin 22 := 8
private abbrev regOne : Fin 22 := 9
private abbrev regS : Fin 22 := 10
private abbrev regT : Fin 22 := 11
private abbrev regA : Fin 22 := 12
private abbrev regB : Fin 22 := 13
private abbrev regDiag : Fin 22 := 14
private abbrev regUp : Fin 22 := 15
private abbrev regRowAux0 : Fin 22 := 16
private abbrev regRowAux1 : Fin 22 := 17
private abbrev regCur : Fin 22 := 18
private abbrev regNext : Fin 22 := 19
private abbrev regTmp0 : Fin 22 := 20
private abbrev regTmp1 : Fin 22 := 21

private structure GridFixedRegs (x₀ st : Data 22) : Prop where
  m : st.regs regM = x₀.regs regM
  n : st.regs regN = x₀.regs regN
  xb : st.regs regXBase = x₀.regs regXBase
  yb : st.regs regYBase = x₀.regs regYBase
  dpb : st.regs regDPBase = x₀.regs regDPBase
  sig : st.regs regSigma = x₀.regs regSigma
  delb : st.regs regDelBase = x₀.regs regDelBase
  insb : st.regs regInsBase = x₀.regs regInsBase
  subb : st.regs regSubBase = x₀.regs regSubBase

private def gridSetup (nilNilVal : ℕ) : Code .standard 22 :=
  ram[ regOne ← #1; regCur ← #nilNilVal; *regDPBase ← regCur; regT ← #0 ]

private def gridInitPre : Code .standard 22 :=
  ram[
    regTmp0 ← regYBase + regN;
    regTmp0 ← regTmp0 - regOne;
    regTmp0 ← regTmp0 - regT;
    regB ← *regTmp0 ]

private def gridInitPost : Code .standard 22 :=
  ram[ regT ← regT + regOne; regTmp0 ← regDPBase + regT; *regTmp0 ← regCur ]

private def gridInitBody (initCell : Code .standard 22) : Code .standard 22 :=
  .seq gridInitPre (.seq initCell gridInitPost)

private def gridOuterPre : Code .standard 22 :=
  ram[
    regTmp0 ← regXBase + regM;
    regTmp0 ← regTmp0 - regOne;
    regTmp0 ← regTmp0 - regS;
    regA ← *regTmp0;
    regDiag ← *regDPBase ]

private def gridOuterMid : Code .standard 22 :=
  ram[ *regDPBase ← regCur; regT ← #0 ]

private def gridInnerPre : Code .standard 22 :=
  .seq gridInitPre
    (ram[
      regTmp0 ← regDPBase + regT;
      regTmp0 ← regTmp0 + regOne;
      regUp ← *regTmp0 ])

private def gridInnerPost : Code .standard 22 :=
  ram[
    regTmp0 ← regDPBase + regT;
    regTmp0 ← regTmp0 + regOne;
    *regTmp0 ← regNext;
    regDiag ← regUp;
    regCur ← regNext;
    regT ← regT + regOne ]

private def gridInnerBody (innerCell : Code .standard 22) : Code .standard 22 :=
  .seq gridInnerPre (.seq innerCell gridInnerPost)

private def gridOuterBody (borderCell innerCell : Code .standard 22) : Code .standard 22 :=
  .seq gridOuterPre
    (.seq borderCell
      (.seq gridOuterMid
        (.seq (.loop (.lt regT regN) (gridInnerBody innerCell))
          (ram[ regS ← regS + regOne ]))))

private def gridFinalLoad : Code .standard 22 :=
  ram[ regTmp0 ← regDPBase + regN; regCur ← *regTmp0 ]

/-- Structured `GridDP` table evaluator parameterized by the corner constant `nilNilVal` and the
three cell-update blocks `initCell`, `borderCell`, and `innerCell`. Expects `regM = |x|`,
`regN = |y|`, `regXBase`, `regYBase`, `regDPBase` initialized by the caller, and leaves
`D.value x y` in `regCur`. -/
private def gridCode (nilNilVal : ℕ)
    (initCell borderCell innerCell : Code .standard 22) : Code .standard 22 :=
  .seq (gridSetup nilNilVal)
    (.seq (.loop (.lt regT regN) (gridInitBody initCell))
      (.seq (ram[ regS ← #0 ])
        (.seq (.loop (.lt regS regM) (gridOuterBody borderCell innerCell))
          gridFinalLoad)))

/-- The suffix `l.rtake (k + 1)` puts the `k`-th letter of `l` from the end before `l.rtake k`. -/
private theorem rtake_succ {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) :
    l.rtake (k + 1) = l[l.length - 1 - k] :: l.rtake k := by
  rw [List.rtake, List.rtake, show l.length - (k + 1) = l.length - 1 - k by
    omega, List.drop_eq_getElem_cons (by omega), show l.length - 1 - k + 1 = l.length - k by omega]

/-- The working row of `gridCode` once the cells `0, …, t` of suffix row `s` are written: cell
`k ≤ t` holds `D.value (x.rtake s) (y.rtake k)`, a later cell holds the previous suffix row
`s - 1` (when `0 < s`), and memory outside the row is `mem₀`. -/
private def dpMem {α : Type*} (mem₀ : ℕ → ℕ) (dpBase : ℕ) (D : GridDP α ℕ) (x y : List α)
    (s t addr : ℕ) : ℕ :=
  if dpBase ≤ addr ∧ addr ≤ dpBase + t then D.value (x.rtake s) (y.rtake (addr - dpBase))
  else if 0 < s ∧ dpBase ≤ addr ∧ addr ≤ dpBase + y.length then
    D.value (x.rtake (s - 1)) (y.rtake (addr - dpBase))
  else mem₀ addr

section dpMem

variable {α : Type*} (mem₀ : ℕ → ℕ) (dpBase : ℕ) (D : GridDP α ℕ) (x y : List α)

private theorem dpMem_zero :
    Function.update mem₀ dpBase D.nilNil = dpMem mem₀ dpBase D x y 0 0 := by
  funext a
  simp only [Function.update, dpMem]
  split_ifs <;> first | omega | simp_all

private theorem dpMem_succ (s : ℕ) {t : ℕ} (ht : t < y.length) :
    Function.update (dpMem mem₀ dpBase D x y s t) (dpBase + t + 1)
      (D.value (x.rtake s) (y.rtake (t + 1))) = dpMem mem₀ dpBase D x y s (t + 1) := by
  funext a
  simp only [Function.update, dpMem]
  split_ifs
  all_goals first
    | omega
    | (subst_vars
       simp only [Nat.add_assoc, Nat.add_sub_cancel_left])

private theorem dpMem_newRow (s : ℕ) :
    Function.update (dpMem mem₀ dpBase D x y s y.length) dpBase
      (D.value (x.rtake (s + 1)) []) = dpMem mem₀ dpBase D x y (s + 1) 0 := by
  funext a
  simp only [Function.update, dpMem]
  split_ifs
  all_goals first
    | omega
    | (subst_vars
       simp)

private theorem dpMem_read (s : ℕ) {t k : ℕ} (hk : k ≤ t) :
    dpMem mem₀ dpBase D x y s t (dpBase + k) = D.value (x.rtake s) (y.rtake k) := by
  rw [dpMem, ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem dpMem_read_prev (s : ℕ) {t : ℕ} (ht : t < y.length) :
    dpMem mem₀ dpBase D x y (s + 1) t (dpBase + t + 1) =
      D.value (x.rtake s) (y.rtake (t + 1)) := by
  rw [dpMem, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_assoc,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel]

private theorem dpMem_lt (s t : ℕ) {a : ℕ} (ha : a < dpBase) :
    dpMem mem₀ dpBase D x y s t a = mem₀ a := by
  rw [dpMem, ite_eq_right (by omega), ite_eq_right (by omega)]

end dpMem

/-- Read the `k`-th letter from the end of `l` out of memory below `dpBase`. -/
private theorem read_rev_of_lt {α : Type*} {mem mem₀ : ℕ → ℕ} {base dpBase : ℕ}
    {l : List α} {encSym : α → ℕ}
    (hdisj : base + l.length ≤ dpBase)
    (hlmem : ∀ i (hi : i < l.length), mem₀ (base + i) = encSym l[i])
    (hlt : ∀ a < dpBase, mem a = mem₀ a) {k : ℕ} (hk : k < l.length) :
    mem (base + l.length - 1 - k) = encSym l[l.length - 1 - k] := by
  rw [hlt _ (by omega), ← hlmem _ (by omega)]
  congr 1
  omega

private theorem exec_gridInitLoop {α : Type*} {w : ℕ} (Ti : ℕ) (D : GridDP α ℕ) (encSym : α → ℕ)
    (x y : List α) (x₀ st₀ : Data 22) (initCell : Code .standard 22)
    (hinitPres : ∀ i : Fin 22, i.val < 16 → initCell.Preserves i)
    (hn : x₀.regs regN = y.length)
    (hydisj : x₀.regs regYBase + y.length ≤ x₀.regs regDPBase)
    (hymem : ∀ j (hj : j < y.length), x₀.mem (x₀.regs regYBase + j) = encSym y[j])
    (hfitDP : Fits w (x₀.regs regDPBase + y.length + 1))
    (hfix₀ : GridFixedRegs x₀ st₀) (hone₀ : st₀.regs regOne = 1) (ht₀ : st₀.regs regT = 0)
    (hcur₀ : st₀.regs regCur = D.nilNil)
    (hmem₀ : st₀.mem = dpMem x₀.mem (x₀.regs regDPBase) D x y 0 0)
    (hinit : ∀ (t : ℕ) (ht : t < y.length) (st : Data 22),
      GridFixedRegs x₀ st → st.regs regOne = 1 →
      (∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr) →
      st.regs regB = encSym y[y.length - 1 - t] →
      st.regs regCur = D.value [] (y.rtake t) →
      ∃ st', ExecWithin w initCell st st' Ti ∧ st'.mem = st.mem ∧
        st'.regs regCur = D.nilCons y[y.length - 1 - t] (st.regs regCur)) :
    ∃ st₁, ExecWithin w (.loop (.lt regT regN) (gridInitBody initCell)) st₀ st₁
        (y.length * (Ti + 9) + 2) ∧
      GridFixedRegs x₀ st₁ ∧ st₁.regs regOne = 1 ∧
      st₁.mem = dpMem x₀.mem (x₀.regs regDPBase) D x y 0 y.length := by
  let dpBase := x₀.regs regDPBase
  wram_fold (fun rest z => z.regs regT + rest.length = y.length ∧ GridFixedRegs x₀ z ∧
      z.regs regOne = 1 ∧ z.regs regCur = D.value [] (y.rtake (z.regs regT)) ∧
      z.mem = dpMem x₀.mem dpBase D x y 0 (z.regs regT))
    over (List.replicate y.length ()) cost (fun _ => Ti + 7)
  case init =>
    exact ⟨by simp [ht₀], hfix₀, hone₀, by simp [ht₀, hcur₀], by rw [ht₀]; exact hmem₀⟩
  case exit =>
    rintro v m ⟨hk, hfix, -⟩
    have := hfix.n
    omega
  case step =>
    rintro _ as v m ⟨hk, hfix, hone, hcur, hmem⟩
    generalize hz : Data.havoc (gridInitBody initCell) _ v m = z at *
    obtain rfl : m = z.mem := hz ▸ (Data.havoc_mem _ _ _ _).symm
    clear hz
    generalize ht : z.regs regT = t at hk hcur hmem
    have := hfix.n
    have hlt (a) (ha : a < dpBase) : z.mem a = x₀.mem a := by
      rw [hmem, dpMem_lt _ _ _ _ _ _ _ ha]
    have hy_rev := read_rev_of_lt hydisj hymem hlt (k := t) (by omega)
    refine ⟨by omega, ?_⟩
    wram_exec * [gridInitBody, gridInitPre, hy_rev]
    wram_call (hinit t ..) with st ⟨hmem', hcur'⟩
    have hfr (i) (hi : i.val < 16) := ‹ExecWithin w initCell _ st Ti›.regs_eq (hinitPres i hi)
    wram_exec * [gridInitPost]
    wram_simp *
    have hval :=
      (congrArg (D.value []) (rtake_succ y (k := t) (by omega))).trans (D.value_nil_cons _ _)
    refine ⟨by omega, by regs_frame, by rw [hcur, hval], ?_⟩
    simp only [hmem', Data.set_mem, hmem, ← hval, ← Nat.add_assoc]
    simpa using dpMem_succ x₀.mem dpBase D x y 0 (t := t) (by omega)
  case post =>
    rintro v m ⟨hk, hfix, hone, -, hmem⟩
    refine ⟨by
      simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
      ring_nf
      omega, hfix, hone, ?_⟩
    rw [hmem, hk]

private theorem exec_gridInnerLoop {α : Type*} {w : ℕ} (Tc : ℕ) (D : GridDP α ℕ) (encSym : α → ℕ)
    (x y : List α) (x₀ st₀ : Data 22) (innerCell : Code .standard 22)
    (RowInv : α → ℕ → ℕ → Prop)
    (hinnerPres : ∀ i : Fin 22, i.val < 18 → innerCell.Preserves i)
    (hn : x₀.regs regN = y.length)
    (hydisj : x₀.regs regYBase + y.length ≤ x₀.regs regDPBase)
    (hymem : ∀ j (hj : j < y.length), x₀.mem (x₀.regs regYBase + j) = encSym y[j])
    (hfitDP : Fits w (x₀.regs regDPBase + y.length + 1))
    {s : ℕ} (hs_lt : s < x.length)
    (hfix₀ : GridFixedRegs x₀ st₀) (hone₀ : st₀.regs regOne = 1)
    (hs₀ : st₀.regs regS = s) (ht₀ : st₀.regs regT = 0)
    (ha₀ : st₀.regs regA = encSym x[x.length - 1 - s])
    (hinv₀ : RowInv x[x.length - 1 - s] (st₀.regs regRowAux0) (st₀.regs regRowAux1))
    (hdiag₀ : st₀.regs regDiag = D.value (x.rtake s) [])
    (hcur₀ : st₀.regs regCur = D.value (x.rtake (s + 1)) [])
    (hmem₀ : st₀.mem = dpMem x₀.mem (x₀.regs regDPBase) D x y (s + 1) 0)
    (hinner : ∀ (s t : ℕ) (hs : s < x.length) (ht : t < y.length) (st : Data 22),
      GridFixedRegs x₀ st → st.regs regOne = 1 →
      (∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr) →
      RowInv x[x.length - 1 - s] (st.regs regRowAux0) (st.regs regRowAux1) →
      st.regs regA = encSym x[x.length - 1 - s] →
      st.regs regB = encSym y[y.length - 1 - t] →
      st.regs regDiag = D.value (x.rtake s) (y.rtake t) →
      st.regs regUp = D.value (x.rtake s) (y.rtake (t + 1)) →
      st.regs regCur = D.value (x.rtake (s + 1)) (y.rtake t) →
      ∃ st', ExecWithin w innerCell st st' Tc ∧ st'.mem = st.mem ∧
        st'.regs regNext = D.consCons x[x.length - 1 - s] y[y.length - 1 - t]
          (st.regs regDiag) (st.regs regUp) (st.regs regCur)) :
    ∃ st₁, ExecWithin w (.loop (.lt regT regN) (gridInnerBody innerCell)) st₀ st₁
        (y.length * (Tc + 15) + 2) ∧
      GridFixedRegs x₀ st₁ ∧ st₁.regs regOne = 1 ∧ st₁.regs regS = s ∧
      st₁.mem = dpMem x₀.mem (x₀.regs regDPBase) D x y (s + 1) y.length := by
  let dpBase := x₀.regs regDPBase
  wram_fold (fun rest q => q.regs regT + rest.length = y.length ∧ GridFixedRegs x₀ q ∧
      q.regs regOne = 1 ∧ q.regs regS = s ∧ q.regs regA = encSym x[x.length - 1 - s] ∧
      RowInv x[x.length - 1 - s] (q.regs regRowAux0) (q.regs regRowAux1) ∧
      q.regs regDiag = D.value (x.rtake s) (y.rtake (q.regs regT)) ∧
      q.regs regCur = D.value (x.rtake (s + 1)) (y.rtake (q.regs regT)) ∧
      q.mem = dpMem x₀.mem dpBase D x y (s + 1) (q.regs regT))
    over (List.replicate y.length ()) cost (fun _ => Tc + 13)
  case init =>
    exact ⟨by simp [ht₀], hfix₀, hone₀, hs₀, ha₀, hinv₀,
      by simp [ht₀, hdiag₀], by simp [ht₀, hcur₀], by rw [ht₀]; exact hmem₀⟩
  case exit =>
    rintro v m ⟨hk, hfix, -⟩
    have := hfix.n
    omega
  case step =>
    rintro _ as v m ⟨hk, hfix, hone, hs, ha, hinv, hdiag, hcur, hmem⟩
    generalize hq : Data.havoc (gridInnerBody innerCell) _ v m = q at *
    obtain rfl : m = q.mem := hq ▸ (Data.havoc_mem _ _ _ _).symm
    clear hq
    generalize ht : q.regs regT = t at hk hdiag hcur hmem
    have := hfix.n
    have hlt (a) (ha' : a < dpBase) : q.mem a = x₀.mem a := by
      rw [hmem, dpMem_lt _ _ _ _ _ _ _ ha']
    have hy_rev := read_rev_of_lt hydisj hymem hlt (k := t) (by omega)
    have hup : q.mem (x₀.regs regDPBase + t + 1) = D.value (x.rtake s) (y.rtake (t + 1)) :=
      hmem ▸ dpMem_read_prev x₀.mem dpBase D x y s (by omega)
    refine ⟨by omega, ?_⟩
    wram_exec * [gridInnerBody, gridInnerPre, gridInitPre, hy_rev, hup]
    wram_call (hinner s t ..) with q₂ ⟨hm₂, hnext⟩
    have hfr₂ (i) (hi : i.val < 18) := ‹ExecWithin w innerCell _ q₂ Tc›.regs_eq (hinnerPres i hi)
    wram_exec * [gridInnerPost]
    wram_simp *
    have hval := (congrArg₂ D.value (rtake_succ x (k := s) (by omega))
      (rtake_succ y (k := t) (by omega))).trans (D.value_cons_cons _ _ _ _)
    rw [← rtake_succ x (by omega), ← rtake_succ y (by omega)] at hval
    refine ⟨by omega, by regs_frame, by regs_frame, hval.symm, ?_⟩
    simp only [hm₂, Data.set_mem, hmem, ← hval]
    exact dpMem_succ x₀.mem dpBase D x y (s + 1) (t := t) (by omega)
  case post =>
    rintro v m ⟨hk, hfix, hone, hs, -, -, -, -, hmem⟩
    refine ⟨by
      simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
      ring_nf
      omega, hfix, hone, hs, ?_⟩
    rw [hmem, hk]

private theorem exec_gridOuterBody {α : Type*} {w : ℕ} (Tb Tc : ℕ) (D : GridDP α ℕ) (encSym : α → ℕ)
    (x y : List α) (x₀ z : Data 22) (borderCell innerCell : Code .standard 22)
    (RowInv : α → ℕ → ℕ → Prop)
    (hborderPres : ∀ i : Fin 22, i.val < 16 → borderCell.Preserves i)
    (hinnerPres : ∀ i : Fin 22, i.val < 18 → innerCell.Preserves i)
    (hm : x₀.regs regM = x.length) (hn : x₀.regs regN = y.length)
    (hxdisj : x₀.regs regXBase + x.length ≤ x₀.regs regDPBase)
    (hydisj : x₀.regs regYBase + y.length ≤ x₀.regs regDPBase)
    (hxmem : ∀ i (hi : i < x.length), x₀.mem (x₀.regs regXBase + i) = encSym x[i])
    (hymem : ∀ j (hj : j < y.length), x₀.mem (x₀.regs regYBase + j) = encSym y[j])
    (hfitDP : Fits w (x₀.regs regDPBase + y.length + 1))
    (hfitM : Fits w (x.length + 1))
    {s : ℕ} (hs_lt : s < x.length)
    (hfix : GridFixedRegs x₀ z) (hone : z.regs regOne = 1) (hs : z.regs regS = s)
    (hmem : z.mem = dpMem x₀.mem (x₀.regs regDPBase) D x y s y.length)
    (hborder : ∀ (s : ℕ) (hs : s < x.length) (st : Data 22),
      GridFixedRegs x₀ st → st.regs regOne = 1 →
      (∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr) →
      st.regs regA = encSym x[x.length - 1 - s] →
      st.regs regDiag = D.value (x.rtake s) [] →
      ∃ st', ExecWithin w borderCell st st' Tb ∧ st'.mem = st.mem ∧
        RowInv x[x.length - 1 - s] (st'.regs regRowAux0) (st'.regs regRowAux1) ∧
        st'.regs regCur = D.consNil x[x.length - 1 - s] (st.regs regDiag))
    (hinner : ∀ (s t : ℕ) (hs : s < x.length) (ht : t < y.length) (st : Data 22),
      GridFixedRegs x₀ st → st.regs regOne = 1 →
      (∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr) →
      RowInv x[x.length - 1 - s] (st.regs regRowAux0) (st.regs regRowAux1) →
      st.regs regA = encSym x[x.length - 1 - s] →
      st.regs regB = encSym y[y.length - 1 - t] →
      st.regs regDiag = D.value (x.rtake s) (y.rtake t) →
      st.regs regUp = D.value (x.rtake s) (y.rtake (t + 1)) →
      st.regs regCur = D.value (x.rtake (s + 1)) (y.rtake t) →
      ∃ st', ExecWithin w innerCell st st' Tc ∧ st'.mem = st.mem ∧
        st'.regs regNext = D.consCons x[x.length - 1 - s] y[y.length - 1 - t]
          (st.regs regDiag) (st.regs regUp) (st.regs regCur)) :
    ∃ z', ExecWithin w (gridOuterBody borderCell innerCell) z z'
        (y.length * (Tc + 15) + Tb + 10) ∧
      z'.regs regS = s + 1 ∧ GridFixedRegs x₀ z' ∧ z'.regs regOne = 1 ∧
      z'.mem = dpMem x₀.mem (x₀.regs regDPBase) D x y (s + 1) y.length := by
  let dpBase := x₀.regs regDPBase
  have := hfix.m
  have hlt (a) (ha : a < dpBase) : z.mem a = x₀.mem a := by
    rw [hmem, dpMem_lt _ _ _ _ _ _ _ ha]
  have hx_rev := read_rev_of_lt hxdisj hxmem hlt (k := s) hs_lt
  have hdiag : z.mem (x₀.regs regDPBase) = D.value (x.rtake s) [] := by
    simpa [hmem] using dpMem_read x₀.mem dpBase D x y s (Nat.zero_le y.length)
  wram_exec * [gridOuterBody, gridOuterPre, hx_rev, hdiag]
  wram_call (hborder s ..) with st ⟨hbm, hbinv, hbcur⟩
  have hbfr (i) (hi : i.val < 16) :=
    ‹ExecWithin w borderCell _ st Tb›.regs_eq (hborderPres i hi)
  wram_exec * [gridOuterMid]
  have hval :=
    (congrArg (D.value · []) (rtake_succ x (k := s) hs_lt)).trans (D.value_cons_nil _ _)
  wram_call (exec_gridInnerLoop Tc D encSym x y x₀ _ innerCell RowInv hinnerPres hn hydisj hymem
      hfitDP hs_lt (by regs_frame) (by wram_simp *) (by wram_simp *) (by wram_simp *)
      (by wram_simp *)
      (by
        wram_simp *
        exact hbinv)
      (by wram_simp *)
      (by
        wram_simp *
        exact hval.symm)
      (by
        wram_simp *
        simp only [hbm, Data.set_mem, hmem, ← hval]
        exact dpMem_newRow x₀.mem dpBase D x y s) hinner) with q ⟨hqfix, hqone, hqs, hqmem⟩
  wram_exec *
  exact ⟨by wram_simp *, by regs_frame, by wram_simp *, hqmem⟩

/-- Execute `gridCode` on any `GridDP α ℕ` whose corner, border, and interior updates are
implemented by `initCell`, `borderCell`, and `innerCell`. The corner and border cells write only
registers from `regRowAux0` on, and the interior cell only from `regCur` on; the border cell
establishes the row invariant `RowInv` on `regRowAux0` and `regRowAux1` that the interior cells of
its row use. -/
private theorem exec_gridCode {α : Type*} {w : ℕ} (Ti Tb Tc : ℕ)
    (D : GridDP α ℕ) (encSym : α → ℕ)
    (x y : List α) (x₀ : Data 22)
    (initCell borderCell innerCell : Code .standard 22)
    (RowInv : α → ℕ → ℕ → Prop)
    (hinitPres : ∀ i : Fin 22, i.val < 16 → initCell.Preserves i)
    (hborderPres : ∀ i : Fin 22, i.val < 16 → borderCell.Preserves i)
    (hinnerPres : ∀ i : Fin 22, i.val < 18 → innerCell.Preserves i)
    (hm : x₀.regs regM = x.length)
    (hn : x₀.regs regN = y.length)
    (hxdisj : x₀.regs regXBase + x.length ≤ x₀.regs regDPBase)
    (hydisj : x₀.regs regYBase + y.length ≤ x₀.regs regDPBase)
    (hxmem : ∀ i (hi : i < x.length), x₀.mem (x₀.regs regXBase + i) = encSym x[i])
    (hymem : ∀ j (hj : j < y.length), x₀.mem (x₀.regs regYBase + j) = encSym y[j])
    (hfit1 : Fits w 1)
    (hfitNil : Fits w D.nilNil)
    (hfitDP : Fits w (x₀.regs regDPBase + y.length + 1))
    (hfitM : Fits w (x.length + 1))
    (hinit : ∀ (t : ℕ) (ht : t < y.length) (st : Data 22),
      GridFixedRegs x₀ st →
      st.regs regOne = 1 →
      (∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr) →
      st.regs regB = encSym y[y.length - 1 - t] →
      st.regs regCur = D.value [] (y.rtake t) →
      ∃ st', ExecWithin w initCell st st' Ti ∧ st'.mem = st.mem ∧
        st'.regs regCur = D.nilCons y[y.length - 1 - t] (st.regs regCur))
    (hborder : ∀ (s : ℕ) (hs : s < x.length) (st : Data 22),
      GridFixedRegs x₀ st →
      st.regs regOne = 1 →
      (∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr) →
      st.regs regA = encSym x[x.length - 1 - s] →
      st.regs regDiag = D.value (x.rtake s) [] →
      ∃ st', ExecWithin w borderCell st st' Tb ∧ st'.mem = st.mem ∧
        RowInv x[x.length - 1 - s] (st'.regs regRowAux0) (st'.regs regRowAux1) ∧
        st'.regs regCur = D.consNil x[x.length - 1 - s] (st.regs regDiag))
    (hinner : ∀ (s t : ℕ) (hs : s < x.length) (ht : t < y.length) (st : Data 22),
      GridFixedRegs x₀ st →
      st.regs regOne = 1 →
      (∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr) →
      RowInv x[x.length - 1 - s] (st.regs regRowAux0) (st.regs regRowAux1) →
      st.regs regA = encSym x[x.length - 1 - s] →
      st.regs regB = encSym y[y.length - 1 - t] →
      st.regs regDiag = D.value (x.rtake s) (y.rtake t) →
      st.regs regUp = D.value (x.rtake s) (y.rtake (t + 1)) →
      st.regs regCur = D.value (x.rtake (s + 1)) (y.rtake t) →
      ∃ st', ExecWithin w innerCell st st' Tc ∧ st'.mem = st.mem ∧
        st'.regs regNext = D.consCons x[x.length - 1 - s] y[y.length - 1 - t]
          (st.regs regDiag) (st.regs regUp) (st.regs regCur)) :
    ∃ xf, ExecWithin w (gridCode D.nilNil initCell borderCell innerCell) x₀ xf
      (x.length * y.length * (Tc + 15) + x.length * (Tb + 12) + y.length * (Ti + 9) + 11) ∧
      xf.regs regCur = D.value x y := by
  let dpBase := x₀.regs regDPBase
  wram_exec * [gridCode, gridSetup, hfit1, hfitNil]
  wram_call (exec_gridInitLoop Ti D encSym x y x₀ _ initCell hinitPres hn hydisj hymem hfitDP
      (by regs_frame) (by wram_simp) (by wram_simp) (by wram_simp)
      (by
        wram_simp
        exact dpMem_zero x₀.mem dpBase D x y) hinit) with st₁ ⟨hfix₁, hone₁, hmem₁⟩
  wram_exec *
  wram_fold (fun rest z => z.regs regS + rest.length = x.length ∧ GridFixedRegs x₀ z ∧
      z.regs regOne = 1 ∧ z.mem = dpMem x₀.mem dpBase D x y (z.regs regS) y.length)
    over (List.replicate x.length ()) cost (fun _ => y.length * (Tc + 15) + Tb + 10)
  case init =>
    wram_simp *
    exact ⟨by simp, by regs_frame, hmem₁⟩
  case exit =>
    rintro v m ⟨hk, hfix, -⟩
    have := hfix.m
    omega
  case step =>
    rintro _ as v m ⟨hk, hfix, hone, hmem⟩
    generalize hz : Data.havoc (gridOuterBody borderCell innerCell) _ v m = z at *
    obtain rfl : m = z.mem := hz ▸ (Data.havoc_mem _ _ _ _).symm
    clear hz
    generalize hs : z.regs regS = s at hk hmem
    have := hfix.m
    refine ⟨by omega, ?_⟩
    wram_call (exec_gridOuterBody Tb Tc D encSym x y x₀ z borderCell innerCell RowInv
        hborderPres hinnerPres hm hn hxdisj hydisj hxmem hymem hfitDP hfitM (by omega)
        hfix hone hs hmem hborder hinner) with z' ⟨hs', hfix', hone', hmem'⟩
    exact ⟨le_rfl, by omega, hfix', hone', by rw [hs']; exact hmem'⟩
  case post =>
    rintro v m ⟨hk, hfix, -, hmem⟩
    wram_exec * [gridFinalLoad]
    wram_simp *
    refine ⟨by
      simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
      ring_nf
      omega, ?_⟩
    rw [hmem, hk, dpMem_read _ _ _ _ _ _ le_rfl]
    simp [List.rtake]

/-! ## Shared three-way minimum tail -/

/-- Set `regNext` to `min (regs regNext) (min (regs regTmp0) (regs regTmp1))` in `≤ 6` steps,
modifying only `regNext` and `regTmp0`. -/
private def min3Tail : Code .standard 22 :=
  .seq
    (.branch (.lt regTmp0 regTmp1)
      (ram[ regTmp0 ← regTmp0 ])
      (ram[ regTmp0 ← regTmp1 ]))
    (.branch (.lt regNext regTmp0)
      (ram[ regNext ← regNext ])
      (ram[ regNext ← regTmp0 ]))

private theorem exec_min3Tail {w : ℕ} (st : Data 22) :
    ∃ st', ExecWithin w min3Tail st st' 6 ∧
      st'.mem = st.mem ∧
      st'.regs regNext = min (st.regs regNext) (min (st.regs regTmp0) (st.regs regTmp1)) := by
  wram_exec * [min3Tail]
  all_goals
    refine ⟨rfl, ?_⟩
    wram_simp
    omega

/-! ## Word-encoded sequence pairs: LCS length and unit-cost edit distance -/

/-- A pair of word-encoded sequences `src, tgt : List ℕ` for longest-common-subsequence length and
unit-cost Levenshtein edit distance on the Word-RAM. Letters may be arbitrary `w`-bit words. -/
structure WordSeqPair where
  /-- Source sequence `x`. -/
  src : List ℕ
  /-- Target sequence `y`. -/
  tgt : List ℕ

namespace WordSeqPair

/-- Word-RAM input layout `[|src|, |tgt|] ++ src ++ tgt` of length `2 + |src| + |tgt|`. -/
@[expose] def encode (I : WordSeqPair) : List ℕ :=
  [I.src.length, I.tgt.length] ++ I.src ++ I.tgt

@[simp]
theorem length_encode (I : WordSeqPair) : I.encode.length = 2 + I.src.length + I.tgt.length := by
  simp [encode]
  omega

/-- Word-width condition for `WordSeqPair`: one-past-end working-row addresses and all DP entries
fit in `w` bits. -/
abbrev FitsWidth (I : WordSeqPair) (w : ℕ) : Prop :=
  Fits w (I.src.length + 2 * I.tgt.length + 4)

/-- Every `WordSeqPair` admits a fitting word width. -/
theorem inputAdmissible : InputAdmissible (fun _ => encode) FitsWidth := by
  intro I
  obtain ⟨w, hw, hfit⟩ := InputFits.exists_width I.encode (I.src.length + 2 * I.tgt.length + 4)
  exact ⟨w, (fits_self _).mono hw, hfit⟩

end WordSeqPair

private def seqPairSetup : Code .standard 22 :=
  ram[
    regTmp0 ← #1; regM ← *regTmp0;
    regTmp0 ← #2; regN ← *regTmp0;
    regXBase ← #3;
    regYBase ← regXBase + regM;
    regDPBase ← regYBase + regN ]

private theorem exec_seqPairSetup {w : ℕ} (I : WordSeqPair) (hw : I.FitsWidth w) :
    ∃ x₀, ExecWithin w seqPairSetup (.init I.encode) x₀ 7 ∧
      x₀.mem = (Data.init I.encode : Data 22).mem ∧
      x₀.regs regM = I.src.length ∧
      x₀.regs regN = I.tgt.length ∧
      x₀.regs regXBase = 3 ∧
      x₀.regs regYBase = 3 + I.src.length ∧
      x₀.regs regDPBase = 3 + I.src.length + I.tgt.length := by
  dsimp only [WordSeqPair.FitsWidth] at hw
  have hm1 : (Data.init I.encode : Data 22).mem 1 = I.src.length := by simp [WordSeqPair.encode]
  have hm2 : (Data.init I.encode : Data 22).mem 2 = I.tgt.length := by simp [WordSeqPair.encode]
  wram_exec * [seqPairSetup]
  exact ⟨rfl, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *⟩

private theorem seqPair_read_src (I : WordSeqPair) {i : ℕ} (hi : i < I.src.length) :
    (Data.init I.encode : Data 22).mem (3 + i) = I.src[i] :=
  Data.init_mem_slice (r := 22) I.encode [I.src.length, I.tgt.length] I.src I.tgt
    (by simp [WordSeqPair.encode]) hi

private theorem seqPair_read_tgt (I : WordSeqPair) {j : ℕ} (hj : j < I.tgt.length) :
    (Data.init I.encode : Data 22).mem (3 + I.src.length + j) = I.tgt[j] :=
  Data.init_mem_slice (r := 22) I.encode ([I.src.length, I.tgt.length] ++ I.src) I.tgt []
    (by simp [WordSeqPair.encode]) hj

/-- Shared execution of `.seq seqPairSetup (gridCode 0 initCell borderCell innerCell)` for
`WordSeqPair` programs with `D.nilNil = 0` and no per-row auxiliary invariant. -/
private theorem exec_seqPairGrid {w : ℕ} (Ti Tb Tc : ℕ) (D : GridDP ℕ ℕ)
    (hNil : D.nilNil = 0) (I : WordSeqPair) (hw : I.FitsWidth w)
    (initCell borderCell innerCell : Code .standard 22)
    (hinitPres : ∀ i : Fin 22, i.val < 16 → initCell.Preserves i)
    (hborderPres : ∀ i : Fin 22, i.val < 16 → borderCell.Preserves i)
    (hinnerPres : ∀ i : Fin 22, i.val < 18 → innerCell.Preserves i)
    (hinit : ∀ (t : ℕ) (_ht : t < I.tgt.length) (st : Data 22),
      st.regs regOne = 1 →
      st.regs regCur = D.value [] (I.tgt.rtake t) →
      ∃ st', ExecWithin w initCell st st' Ti ∧ st'.mem = st.mem ∧
        st'.regs regCur = D.nilCons I.tgt[I.tgt.length - 1 - t] (st.regs regCur))
    (hborder : ∀ (s : ℕ) (_hs : s < I.src.length) (st : Data 22),
      st.regs regOne = 1 →
      st.regs regDiag = D.value (I.src.rtake s) [] →
      ∃ st', ExecWithin w borderCell st st' Tb ∧ st'.mem = st.mem ∧
        st'.regs regCur = D.consNil I.src[I.src.length - 1 - s] (st.regs regDiag))
    (hinner : ∀ (s t : ℕ) (_hs : s < I.src.length) (_ht : t < I.tgt.length) (st : Data 22),
      st.regs regOne = 1 →
      st.regs regA = I.src[I.src.length - 1 - s] →
      st.regs regB = I.tgt[I.tgt.length - 1 - t] →
      st.regs regDiag = D.value (I.src.rtake s) (I.tgt.rtake t) →
      st.regs regUp = D.value (I.src.rtake s) (I.tgt.rtake (t + 1)) →
      st.regs regCur = D.value (I.src.rtake (s + 1)) (I.tgt.rtake t) →
      ∃ st', ExecWithin w innerCell st st' Tc ∧ st'.mem = st.mem ∧
        st'.regs regNext = D.consCons I.src[I.src.length - 1 - s] I.tgt[I.tgt.length - 1 - t]
          (st.regs regDiag) (st.regs regUp) (st.regs regCur)) :
    ∃ xf, ExecWithin w (.seq seqPairSetup (gridCode 0 initCell borderCell innerCell))
        (.init I.encode) xf
        (I.src.length * I.tgt.length * (Tc + 15) + I.src.length * (Tb + 12) +
          I.tgt.length * (Ti + 9) + 18) ∧
      xf.regs regCur = D.value I.src I.tgt := by
  obtain ⟨x₀, hsetup, hmem0, hm, hn, hxb, hyb, hdpb⟩ := exec_seqPairSetup I hw
  dsimp only [WordSeqPair.FitsWidth] at hw
  have hgrid := exec_gridCode Ti Tb Tc D id I.src I.tgt x₀
    initCell borderCell innerCell (fun _ _ _ => True) hinitPres hborderPres hinnerPres
    hm hn (by omega) (by omega)
    (fun i hi => by
      rw [hmem0, hxb]
      exact seqPair_read_src I hi)
    (fun j hj => by
      rw [hmem0, hyb]
      exact seqPair_read_tgt I hj)
    (by fits) (hNil ▸ fits_zero w)
    (by
      rw [hdpb]
      fits)
    (by fits)
    (fun t ht st _ hone _ _ hcur => hinit t ht st hone hcur)
    (fun s hs st _ hone _ _ hdiag => (hborder s hs st hone hdiag).imp fun _ ⟨he, hm, hcur⟩ =>
      ⟨he, hm, trivial, hcur⟩)
    (fun s t hs ht st _ hone _ _ ha hb => hinner s t hs ht st hone ha hb)
  rw [hNil] at hgrid
  obtain ⟨xf, hexec, hres⟩ := hgrid
  exact ⟨xf, (hsetup.seq hexec).mono (by omega), hres⟩

/-! ### Longest common subsequence on the Word-RAM -/

private def lcsInnerCell : Code .standard 22 :=
  .branch (.eq regA regB)
    (ram[ regNext ← regDiag + regOne ])
    (.branch (.lt regUp regCur)
      (ram[ regNext ← regCur ])
      (ram[ regNext ← regUp ]))

private def lcsLengthCode : Code .standard 22 :=
  .seq seqPairSetup
    (gridCode 0 (ram[ regCur ← regCur ]) (ram[ regCur ← regDiag ]) lcsInnerCell)

/-- Fixed standard-basis Word-RAM program computing `lcsLength I.src I.tgt` on `I : WordSeqPair`. -/
def lcsLengthProgram : Program .standard 22 :=
  lcsLengthCode.program regCur

private theorem exec_lcsLengthCode {w : ℕ} (I : WordSeqPair) (hw : I.FitsWidth w) :
    ∃ xf, ExecWithin w lcsLengthCode (.init I.encode) xf
        (20 * I.src.length * I.tgt.length + 13 * I.src.length + 10 * I.tgt.length + 18) ∧
      xf.regs regCur = lcsLength I.src I.tgt := by
  obtain ⟨xf, hexec, hres⟩ := exec_seqPairGrid 1 1 5 (lcsTable (α := ℕ)) rfl I hw
    (ram[ regCur ← regCur ]) (ram[ regCur ← regDiag ]) lcsInnerCell (by decide) (by decide)
    (by decide)
    (fun _ _ st _ _ => by
      wram_exec *
      refine ⟨rfl, ?_⟩
      wram_simp *
      rfl)
    (fun _ _ st _ _ => by
      wram_exec *
      refine ⟨rfl, ?_⟩
      wram_simp *
      rfl)
    (fun s t hs _ht st hone ha hb hdiag hup hcur => by
      dsimp only [WordSeqPair.FitsWidth] at hw
      have hd_le : lcsTable.value (I.src.rtake s) (I.tgt.rtake t) ≤ I.src.length :=
        (lcsLength_le_left _ _).trans (List.drop_sublist _ _).length_le
      wram_exec * [lcsInnerCell]
      all_goals refine ⟨rfl, ?_⟩
      all_goals wram_simp *
      all_goals
        change _ = ite _ _ _
        split_ifs
        omega)
  exact ⟨xf, hexec.mono (le_of_eq (by ring)), hres⟩

/-- **Word-RAM running time of longest common subsequence.** The fixed standard-basis program
`lcsLengthProgram` computes `lcsLength I.src I.tgt` in at most `20 (|x| + 1)(|y| + 1)`
instructions (including input header reads and `halt`) at every fitting word width `w`. -/
theorem computesInTime_lcsLength :
    lcsLengthProgram.ComputesInTime (fun _ => WordSeqPair.encode)
      (fun I _ => 20 * (I.src.length + 1) * (I.tgt.length + 1))
      WordSeqPair.FitsWidth (fun I => lcsLength I.src I.tgt) := by
  refine (lcsLengthCode.computesInTime_program regCur
    (time := fun I _ =>
      20 * I.src.length * I.tgt.length + 13 * I.src.length + 10 * I.tgt.length + 18) ?_).mono ?_
    (fun _ _ h => h)
  · intro I w hw _
    exact exec_lcsLengthCode I hw
  · intro I _
    nlinarith

/-- Uniform Word-RAM computability of longest-common-subsequence length in
`20 (|x| + 1)(|y| + 1)` instructions, bundling width admissibility
(`WordSeqPair.inputAdmissible`). -/
theorem uniformComputableInTime_lcsLength :
    UniformComputableInTime .standard (fun I : WordSeqPair => lcsLength I.src I.tgt)
      (fun _ => WordSeqPair.encode)
      (fun I _ => 20 * (I.src.length + 1) * (I.tgt.length + 1))
      WordSeqPair.FitsWidth :=
  ⟨22, lcsLengthProgram, computesInTime_lcsLength, WordSeqPair.inputAdmissible⟩

/-! ### Unit-cost Levenshtein edit distance on the Word-RAM -/

private def unitInnerCell : Code .standard 22 :=
  .seq
    (.seq
      (.branch (.eq regA regB)
        (ram[ regNext ← regDiag ])
        (ram[ regNext ← regDiag + regOne ]))
      (ram[ regTmp0 ← regUp + regOne; regTmp1 ← regCur + regOne ]))
    min3Tail

private def unitEditDistCode : Code .standard 22 :=
  .seq seqPairSetup
    (gridCode 0
      (ram[ regCur ← regCur + regOne ])
      (ram[ regCur ← regDiag + regOne ])
      unitInnerCell)

/-- Fixed standard-basis Word-RAM program computing `editDist Costs.unit I.src I.tgt` on
`I : WordSeqPair`. -/
def unitEditDistProgram : Program .standard 22 :=
  unitEditDistCode.program regCur

private theorem editDist_unit_sub_fits {I : WordSeqPair} {w : ℕ} (hw : I.FitsWidth w)
    (xs ys : List ℕ) (hxs : xs.length ≤ I.src.length := by simp [List.rtake])
    (hys : ys.length ≤ I.tgt.length := by simp [List.rtake]) :
    Fits w ((wagnerFischer (Costs.unit (α := ℕ))).value xs ys + 1) := by
  dsimp only [WordSeqPair.FitsWidth] at hw
  have h : (wagnerFischer (Costs.unit (α := ℕ))).value xs ys ≤ xs.length + ys.length :=
    editDist_unit_le_add xs ys
  fits

private theorem exec_unitEditDistCode {w : ℕ} (I : WordSeqPair) (hw : I.FitsWidth w) :
    ∃ xf, ExecWithin w unitEditDistCode (.init I.encode) xf
        (26 * I.src.length * I.tgt.length + 13 * I.src.length + 10 * I.tgt.length + 18) ∧
      xf.regs regCur = editDist Costs.unit I.src I.tgt := by
  obtain ⟨xf, hexec, hres⟩ := exec_seqPairGrid 1 1 11 (wagnerFischer (Costs.unit (α := ℕ))) rfl I hw
    (ram[ regCur ← regCur + regOne ]) (ram[ regCur ← regDiag + regOne ]) unitInnerCell
    (by decide) (by decide) (by decide)
    (fun t ht st hone hcur => by
      wram_exec *
      · refine ⟨rfl, ?_⟩
        wram_simp *
        exact Nat.add_comm _ 1
      · exact editDist_unit_sub_fits hw _ _)
    (fun s hs st hone hdiag => by
      wram_exec *
      · refine ⟨rfl, ?_⟩
        wram_simp *
        exact Nat.add_comm _ 1
      · exact editDist_unit_sub_fits hw _ _)
    (fun s t hs ht st hone ha hb hdiag hup hcur => by
      wram_exec * [unitInnerCell]
      all_goals first
        | exact editDist_unit_sub_fits hw _ _
        | wram_call (exec_min3Tail _) with s₂ ⟨hm₂, hmin⟩
          wram_simp *
          refine ⟨hm₂, ?_⟩
          dsimp only [wagnerFischer, Costs.unit_sub, Costs.unit_del, Costs.unit_ins]
          split_ifs
          omega)
  exact ⟨xf, hexec.mono (le_of_eq (by ring)), hres⟩

/-- **Word-RAM running time of unit-cost edit distance (Levenshtein).** The fixed standard-basis
program `unitEditDistProgram` computes `editDist Costs.unit I.src I.tgt` in at most
`26 (|x| + 1)(|y| + 1)` instructions at every fitting word width `w`. -/
theorem computesInTime_unitEditDist :
    unitEditDistProgram.ComputesInTime (fun _ => WordSeqPair.encode)
      (fun I _ => 26 * (I.src.length + 1) * (I.tgt.length + 1))
      WordSeqPair.FitsWidth (fun I => editDist Costs.unit I.src I.tgt) := by
  refine (unitEditDistCode.computesInTime_program regCur
    (time := fun I _ =>
      26 * I.src.length * I.tgt.length + 13 * I.src.length + 10 * I.tgt.length + 18) ?_).mono ?_
    (fun _ _ h => h)
  · intro I w hw _
    exact exec_unitEditDistCode I hw
  · intro I _
    nlinarith

/-- Uniform Word-RAM computability of unit-cost Levenshtein edit distance in
`26 (|x| + 1)(|y| + 1)` instructions, bundling width admissibility
(`WordSeqPair.inputAdmissible`). -/
theorem uniformComputableInTime_unitEditDist :
    UniformComputableInTime .standard (fun I : WordSeqPair => editDist Costs.unit I.src I.tgt)
      (fun _ => WordSeqPair.encode)
      (fun I _ => 26 * (I.src.length + 1) * (I.tgt.length + 1))
      WordSeqPair.FitsWidth :=
  ⟨22, unitEditDistProgram, computesInTime_unitEditDist, WordSeqPair.inputAdmissible⟩

/-! ## General-cost Wagner–Fischer edit distance on the Word-RAM -/

/-- An edit-distance instance over a finite integer alphabet `Fin sigma` with arbitrary
natural-number letter costs (`Costs (Fin sigma)`). -/
structure WeightedInstance where
  /-- Alphabet size `σ`. -/
  sigma : ℕ
  /-- Deletion, insertion, and substitution costs over `Fin sigma`. -/
  costs : Costs (Fin sigma)
  /-- Source word `x`. -/
  src : List (Fin sigma)
  /-- Target word `y`. -/
  tgt : List (Fin sigma)

namespace WeightedInstance

/-- Flattened row-major `σ × σ` substitution-cost table `[costs.sub a b | a, b < σ]`. -/
@[expose] def subTable (I : WeightedInstance) : List ℕ :=
  List.ofFn fun idx : Fin (I.sigma * I.sigma) =>
    I.costs.sub ⟨idx.val / I.sigma, Nat.div_lt_of_lt_mul idx.isLt⟩
      ⟨idx.val % I.sigma, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))⟩

/-- All `2σ + σ²` letter-operation cost entries of `I`. -/
@[expose] def opCosts (I : WeightedInstance) : List ℕ :=
  List.ofFn I.costs.del ++ List.ofFn I.costs.ins ++ I.subTable

/-- Word-RAM input layout `[σ, |src|, |tgt|] ++ src ++ tgt ++ del ++ ins ++ sub` of length
`3 + |src| + |tgt| + 2σ + σ²`. -/
@[expose] def encode (I : WeightedInstance) : List ℕ :=
  [I.sigma, I.src.length, I.tgt.length] ++
    I.src.map Fin.val ++ I.tgt.map Fin.val ++ I.opCosts

@[simp]
theorem length_subTable (I : WeightedInstance) : I.subTable.length = I.sigma * I.sigma := by
  simp [subTable]

@[simp]
theorem length_encode (I : WeightedInstance) :
    I.encode.length = 3 + I.src.length + I.tgt.length + 2 * I.sigma + I.sigma * I.sigma := by
  simp [encode, opCosts]
  omega

/-- Largest single letter-operation cost entry in `I`. -/
@[expose] def maxOpCost (I : WeightedInstance) : ℕ :=
  I.opCosts.foldr max 0

/-- Upper bound on all DP entries and candidate sums during Wagner–Fischer execution on `I`:
deleting all of `src` plus inserting all of `tgt`, plus `maxOpCost`. -/
@[expose] def valueBound (I : WeightedInstance) : ℕ :=
  (I.src.map I.costs.del).sum + (I.tgt.map I.costs.ins).sum + I.maxOpCost

/-- Word-width condition for `WeightedInstance`: working-row addresses and all candidate DP sums
fit in `w` bits. -/
abbrev FitsWidth (I : WeightedInstance) (w : ℕ) : Prop :=
  Fits w (I.encode.length + I.tgt.length + 4) ∧ Fits w I.valueBound

/-- `FitsWidth` already bounds the length, header words, `< σ` symbols, and `≤ maxOpCost` cost
entries of `I.encode`, so callers need not discharge `InputFits` separately. -/
theorem FitsWidth.inputFits {I : WeightedInstance} {w : ℕ} (hw : I.FitsWidth w) :
    InputFits w I.encode := by
  obtain ⟨hwAddr, hwVal⟩ := hw
  dsimp only [WeightedInstance.valueBound] at hwVal
  have hlen := I.length_encode
  refine ⟨by fits, fun v hv => ?_⟩
  simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hv
  rcases hv with hhead | hcost
  · rcases hhead with ((rfl | rfl | rfl) | ⟨a, _, rfl⟩) | ⟨b, _, rfl⟩ <;> fits
  · have hle : v ≤ I.maxOpCost := List.le_max_of_le' 0 hcost le_rfl
    fits

/-- Every `WeightedInstance` admits a fitting word width. -/
theorem inputAdmissible : InputAdmissible (fun _ => encode) FitsWidth := by
  intro I
  let B := max (I.encode.length + I.tgt.length + 4) I.valueBound
  obtain ⟨w, hw0, _⟩ := InputFits.exists_width I.encode B
  have hwB : Fits w B := (fits_self B).mono hw0
  have hw : I.FitsWidth w := ⟨hwB.of_le (le_max_left _ _), hwB.of_le (le_max_right _ _)⟩
  exact ⟨w, hw, hw.inputFits⟩

end WeightedInstance

private theorem subTable_getElem (I : WeightedInstance) (a b : Fin I.sigma) :
    I.subTable[a.val * I.sigma + b.val]'(by
      rw [WeightedInstance.length_subTable]
      exact List.mul_add_lt_sq a.isLt b.isLt) = I.costs.sub a b := by
  simp only [WeightedInstance.subTable, List.getElem_ofFn]
  exact congrArg₂ I.costs.sub (Fin.ext (List.rowMajor_div_eq b.isLt))
    (Fin.ext (List.rowMajor_mod_eq b.isLt))

private theorem del_le_maxOpCost (I : WeightedInstance) (a : Fin I.sigma) :
    I.costs.del a ≤ I.maxOpCost :=
  List.le_max_of_le' 0
    (by
      simp only [WeightedInstance.opCosts, List.mem_append]
      exact Or.inl (Or.inl (List.mem_ofFn.2 ⟨a, rfl⟩))) le_rfl

private theorem ins_le_maxOpCost (I : WeightedInstance) (b : Fin I.sigma) :
    I.costs.ins b ≤ I.maxOpCost :=
  List.le_max_of_le' 0
    (by
      simp only [WeightedInstance.opCosts, List.mem_append]
      exact Or.inl (Or.inr (List.mem_ofFn.2 ⟨b, rfl⟩))) le_rfl

private theorem sub_le_maxOpCost (I : WeightedInstance) (a b : Fin I.sigma) :
    I.costs.sub a b ≤ I.maxOpCost :=
  List.le_max_of_le' 0
    (by
      simp only [WeightedInstance.opCosts, List.mem_append]
      refine Or.inr ?_
      rw [← subTable_getElem I a b]
      exact List.getElem_mem _) le_rfl

private def weightedSetup : Code .standard 22 :=
  ram[
    regTmp0 ← #1; regSigma ← *regTmp0;
    regTmp0 ← #2; regM ← *regTmp0;
    regTmp0 ← #3; regN ← *regTmp0;
    regXBase ← #4;
    regYBase ← regXBase + regM;
    regDelBase ← regYBase + regN;
    regInsBase ← regDelBase + regSigma;
    regSubBase ← regInsBase + regSigma;
    regTmp0 ← #0; regDPBase ← *regTmp0;
    regOne ← #1; regDPBase ← regDPBase + regOne ]

private def weightedInitCell : Code .standard 22 :=
  ram[
    regTmp0 ← regInsBase + regB;
    regTmp0 ← *regTmp0;
    regCur ← regTmp0 + regCur ]

private def weightedBorderCell : Code .standard 22 :=
  ram[
    regTmp0 ← regDelBase + regA;
    regRowAux0 ← *regTmp0;
    regCur ← regRowAux0 + regDiag;
    regTmp0 ← regA * regSigma;
    regRowAux1 ← regSubBase + regTmp0 ]

private def weightedInnerCell : Code .standard 22 :=
  .seq
    (ram[
      regTmp0 ← regRowAux1 + regB;
      regTmp0 ← *regTmp0;
      regNext ← regTmp0 + regDiag;
      regTmp0 ← regInsBase + regB;
      regTmp1 ← *regTmp0;
      regTmp1 ← regTmp1 + regCur;
      regTmp0 ← regRowAux0 + regUp ])
    min3Tail

private def weightedEditDistCode : Code .standard 22 :=
  .seq weightedSetup
    (gridCode 0 weightedInitCell weightedBorderCell weightedInnerCell)

/-- Fixed standard-basis Word-RAM program computing `editDist I.costs I.src I.tgt` on
`I : WeightedInstance`. -/
def weightedEditDistProgram : Program .standard 22 :=
  weightedEditDistCode.program regCur

private theorem weighted_read_src (I : WeightedInstance) {i : ℕ} (hi : i < I.src.length) :
    (Data.init I.encode : Data 22).mem (4 + i) = (I.src[i]).val := by
  rw [← List.getElem_map Fin.val]
  exact Data.init_mem_slice (r := 22) I.encode [I.sigma, I.src.length, I.tgt.length]
    (I.src.map Fin.val) (I.tgt.map Fin.val ++ I.opCosts)
    (by simp [WeightedInstance.encode, List.append_assoc])
    (by simpa using hi)

private theorem weighted_read_tgt (I : WeightedInstance) {j : ℕ} (hj : j < I.tgt.length) :
    (Data.init I.encode : Data 22).mem (4 + I.src.length + j) = (I.tgt[j]).val := by
  rw [← List.getElem_map Fin.val]
  exact Data.init_mem_slice (r := 22) I.encode
    ([I.sigma, I.src.length, I.tgt.length] ++ I.src.map Fin.val)
    (I.tgt.map Fin.val) I.opCosts
    (by simp [WeightedInstance.encode, List.append_assoc])
    (by simpa using hj)

private theorem weighted_read_del (I : WeightedInstance) (a : Fin I.sigma) :
    (Data.init I.encode : Data 22).mem (4 + I.src.length + I.tgt.length + a.val) =
      I.costs.del a := by
  rw [← List.getElem_ofFn (f := I.costs.del) (i := a.val) (by simp)]
  exact Data.init_mem_slice (r := 22) I.encode
    ([I.sigma, I.src.length, I.tgt.length] ++ I.src.map Fin.val ++ I.tgt.map Fin.val)
    (List.ofFn I.costs.del) (List.ofFn I.costs.ins ++ I.subTable)
    (by simp [WeightedInstance.encode, WeightedInstance.opCosts, List.append_assoc])
    (by simp)

private theorem weighted_read_ins (I : WeightedInstance) (b : Fin I.sigma) :
    (Data.init I.encode : Data 22).mem (4 + I.src.length + I.tgt.length + I.sigma + b.val) =
      I.costs.ins b := by
  rw [← List.getElem_ofFn (f := I.costs.ins) (i := b.val) (by simp)]
  exact Data.init_mem_slice (r := 22) I.encode
    ([I.sigma, I.src.length, I.tgt.length] ++ I.src.map Fin.val ++ I.tgt.map Fin.val ++
      List.ofFn I.costs.del)
    (List.ofFn I.costs.ins) I.subTable
    (by simp [WeightedInstance.encode, WeightedInstance.opCosts, List.append_assoc])
    (by simp)

private theorem weighted_read_sub (I : WeightedInstance) (a b : Fin I.sigma) :
    (Data.init I.encode : Data 22).mem
        (4 + I.src.length + I.tgt.length + 2 * I.sigma + a.val * I.sigma + b.val) =
      I.costs.sub a b := by
  have hab : a.val * I.sigma + b.val < I.subTable.length := by
    rw [WeightedInstance.length_subTable]
    exact List.mul_add_lt_sq a.isLt b.isLt
  rw [← subTable_getElem I a b]
  exact Data.init_mem_slice (r := 22) I.encode
    ([I.sigma, I.src.length, I.tgt.length] ++ I.src.map Fin.val ++ I.tgt.map Fin.val ++
      List.ofFn I.costs.del ++ List.ofFn I.costs.ins)
    I.subTable []
    (by simp [WeightedInstance.encode, WeightedInstance.opCosts, List.append_assoc])
    hab

private theorem weighted_entry_le (I : WeightedInstance) (s t : ℕ) :
    (wagnerFischer I.costs).value (I.src.rtake s) (I.tgt.rtake t) ≤
      (I.src.map I.costs.del).sum + (I.tgt.map I.costs.ins).sum := by
  have h := editDist_le_sum_del_ins I.costs (I.src.rtake s) (I.tgt.rtake t)
  have h1 := ((List.drop_sublist (I.src.length - s) I.src).map I.costs.del).sum_le_sum
    (fun _ _ => Nat.zero_le _)
  have h2 := ((List.drop_sublist (I.tgt.length - t) I.tgt).map I.costs.ins).sum_le_sum
    (fun _ _ => Nat.zero_le _)
  dsimp only [editDist, List.rtake] at h ⊢
  omega

private theorem exec_weightedSetup {w : ℕ} (I : WeightedInstance)
    (hwAddr : Fits w (I.encode.length + I.tgt.length + 4)) :
    ∃ x₀, ExecWithin w weightedSetup (.init I.encode) x₀ 15 ∧
      x₀.mem = (Data.init I.encode : Data 22).mem ∧
      x₀.regs regM = I.src.length ∧
      x₀.regs regN = I.tgt.length ∧
      x₀.regs regXBase = 4 ∧
      x₀.regs regYBase = 4 + I.src.length ∧
      x₀.regs regDPBase = I.encode.length + 1 ∧
      x₀.regs regSigma = I.sigma ∧
      x₀.regs regDelBase = 4 + I.src.length + I.tgt.length ∧
      x₀.regs regInsBase = 4 + I.src.length + I.tgt.length + I.sigma ∧
      x₀.regs regSubBase = 4 + I.src.length + I.tgt.length + 2 * I.sigma := by
  have hlen := I.length_encode
  have hm0 : (Data.init I.encode : Data 22).mem 0 = I.encode.length := rfl
  have hm1 : (Data.init I.encode : Data 22).mem 1 = I.sigma := by simp [WeightedInstance.encode]
  have hm2 : (Data.init I.encode : Data 22).mem 2 = I.src.length := by
    simp [WeightedInstance.encode]
  have hm3 : (Data.init I.encode : Data 22).mem 3 = I.tgt.length := by
    simp [WeightedInstance.encode]
  wram_exec * [weightedSetup]
  refine ⟨rfl, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *,
    by wram_simp *, by wram_simp *, by wram_simp *, ?_⟩
  wram_simp *
  omega

private theorem mul_lt_sq {σ a : ℕ} (ha : a < σ) : a * σ < σ * σ :=
  Nat.mul_lt_mul_of_pos_right ha (Nat.zero_lt_of_lt ha)

private structure WeightedCtx (w : ℕ) (I : WeightedInstance) (x₀ : Data 22) : Prop where
  hwAddr : Fits w (I.encode.length + I.tgt.length + 4)
  hwVal : Fits w I.valueBound
  mem : x₀.mem = (Data.init I.encode : Data 22).mem
  dpb : x₀.regs regDPBase = I.encode.length + 1
  sig : x₀.regs regSigma = I.sigma
  delb : x₀.regs regDelBase = 4 + I.src.length + I.tgt.length
  insb : x₀.regs regInsBase = 4 + I.src.length + I.tgt.length + I.sigma
  subb : x₀.regs regSubBase = 4 + I.src.length + I.tgt.length + 2 * I.sigma

private theorem weighted_read_del_mem {w : ℕ} {I : WeightedInstance} {x₀ st : Data 22}
    (ctx : WeightedCtx w I x₀) (hmemlt : ∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr)
    (a : Fin I.sigma) :
    st.mem (4 + I.src.length + I.tgt.length + a.val) = I.costs.del a :=
  (hmemlt _ (Nat.lt_of_lt_of_eq
    (by linarith [I.length_encode, a.isLt, Nat.zero_le (I.sigma * I.sigma)])
    ctx.dpb.symm)).trans (ctx.mem ▸ weighted_read_del I a)

private theorem weighted_read_ins_mem {w : ℕ} {I : WeightedInstance} {x₀ st : Data 22}
    (ctx : WeightedCtx w I x₀) (hmemlt : ∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr)
    (b : Fin I.sigma) :
    st.mem (4 + I.src.length + I.tgt.length + I.sigma + b.val) = I.costs.ins b :=
  (hmemlt _ (Nat.lt_of_lt_of_eq
    (by linarith [I.length_encode, b.isLt, Nat.zero_le (I.sigma * I.sigma)])
    ctx.dpb.symm)).trans (ctx.mem ▸ weighted_read_ins I b)

private theorem weighted_read_sub_mem {w : ℕ} {I : WeightedInstance} {x₀ st : Data 22}
    (ctx : WeightedCtx w I x₀) (hmemlt : ∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr)
    (a b : Fin I.sigma) :
    st.mem (4 + I.src.length + I.tgt.length + 2 * I.sigma + a.val * I.sigma + b.val) =
      I.costs.sub a b :=
  (hmemlt _ (Nat.lt_of_lt_of_eq (by linarith [I.length_encode, List.mul_add_lt_sq a.isLt b.isLt])
    ctx.dpb.symm)).trans (ctx.mem ▸ weighted_read_sub I a b)

private def WeightedRowInv (I : WeightedInstance) (a : Fin I.sigma) (aux0 aux1 : ℕ) : Prop :=
  aux0 = I.costs.del a ∧ aux1 = 4 + I.src.length + I.tgt.length + 2 * I.sigma + a.val * I.sigma

private theorem exec_weightedInitCell {w : ℕ} {I : WeightedInstance} {x₀ : Data 22}
    (ctx : WeightedCtx w I x₀)
    (t : ℕ) (ht : t < I.tgt.length) (st : Data 22)
    (hfix : GridFixedRegs x₀ st) (_hone : st.regs regOne = 1)
    (hmemlt : ∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr)
    (hb : st.regs regB = (I.tgt[I.tgt.length - 1 - t]).val)
    (hcur : st.regs regCur = (wagnerFischer I.costs).value [] (I.tgt.rtake t)) :
    ∃ st', ExecWithin w weightedInitCell st st' 3 ∧ st'.mem = st.mem ∧
      st'.regs regCur = (wagnerFischer I.costs).nilCons I.tgt[I.tgt.length - 1 - t]
        (st.regs regCur) := by
  have hwAddr := ctx.hwAddr
  have hwVal := ctx.hwVal
  dsimp only [WeightedInstance.valueBound] at hwVal
  have hlen := I.length_encode
  have hb_lt : (I.tgt[I.tgt.length - 1 - t]).val < I.sigma :=
    (I.tgt[I.tgt.length - 1 - t]).isLt
  have hread_ins := weighted_read_ins_mem ctx hmemlt I.tgt[I.tgt.length - 1 - t]
  have h1 := ins_le_maxOpCost I I.tgt[I.tgt.length - 1 - t]
  have h2 := weighted_entry_le I 0 t
  rw [List.rtake_zero] at h2
  wram_exec * [weightedInitCell, ctx.insb, hread_ins]
  refine ⟨rfl, ?_⟩
  wram_simp * [ctx.insb, hread_ins]
  rfl

private theorem exec_weightedBorderCell {w : ℕ} {I : WeightedInstance} {x₀ : Data 22}
    (ctx : WeightedCtx w I x₀)
    (s : ℕ) (hs : s < I.src.length) (st : Data 22)
    (hfix : GridFixedRegs x₀ st) (_hone : st.regs regOne = 1)
    (hmemlt : ∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr)
    (ha : st.regs regA = (I.src[I.src.length - 1 - s]).val)
    (hdiag : st.regs regDiag = (wagnerFischer I.costs).value (I.src.rtake s) []) :
    ∃ st', ExecWithin w weightedBorderCell st st' 5 ∧ st'.mem = st.mem ∧
      WeightedRowInv I I.src[I.src.length - 1 - s] (st'.regs regRowAux0) (st'.regs regRowAux1) ∧
      st'.regs regCur = (wagnerFischer I.costs).consNil I.src[I.src.length - 1 - s]
        (st.regs regDiag) := by
  have hwAddr := ctx.hwAddr
  have hwVal := ctx.hwVal
  dsimp only [WeightedInstance.valueBound] at hwVal
  have hlen := I.length_encode
  have ha_lt : (I.src[I.src.length - 1 - s]).val < I.sigma :=
    (I.src[I.src.length - 1 - s]).isLt
  have hmul_lt : (I.src[I.src.length - 1 - s]).val * I.sigma < I.sigma * I.sigma :=
    mul_lt_sq ha_lt
  have hread_del := weighted_read_del_mem ctx hmemlt I.src[I.src.length - 1 - s]
  have h1 := del_le_maxOpCost I I.src[I.src.length - 1 - s]
  have h2 := weighted_entry_le I s 0
  rw [List.rtake_zero] at h2
  wram_exec * [weightedBorderCell, ctx.delb, ctx.sig, ctx.subb, hread_del]
  refine ⟨rfl, ⟨by wram_simp * [ctx.delb, hread_del], by wram_simp * [ctx.sig, ctx.subb]⟩, ?_⟩
  wram_simp * [ctx.delb, hread_del]
  rfl

private theorem exec_weightedInnerCell {w : ℕ} {I : WeightedInstance} {x₀ : Data 22}
    (ctx : WeightedCtx w I x₀)
    (s t : ℕ) (hs : s < I.src.length) (ht : t < I.tgt.length) (st : Data 22)
    (hfix : GridFixedRegs x₀ st) (_hone : st.regs regOne = 1)
    (hmemlt : ∀ addr < x₀.regs regDPBase, st.mem addr = x₀.mem addr)
    (hinv : WeightedRowInv I I.src[I.src.length - 1 - s] (st.regs regRowAux0) (st.regs regRowAux1))
    (_ha : st.regs regA = (I.src[I.src.length - 1 - s]).val)
    (hb : st.regs regB = (I.tgt[I.tgt.length - 1 - t]).val)
    (hdiag : st.regs regDiag = (wagnerFischer I.costs).value (I.src.rtake s) (I.tgt.rtake t))
    (hup : st.regs regUp = (wagnerFischer I.costs).value (I.src.rtake s) (I.tgt.rtake (t + 1)))
    (hcur : st.regs regCur =
      (wagnerFischer I.costs).value (I.src.rtake (s + 1)) (I.tgt.rtake t)) :
    ∃ st', ExecWithin w weightedInnerCell st st' 13 ∧ st'.mem = st.mem ∧
      st'.regs regNext = (wagnerFischer I.costs).consCons I.src[I.src.length - 1 - s]
        I.tgt[I.tgt.length - 1 - t] (st.regs regDiag) (st.regs regUp) (st.regs regCur) := by
  obtain ⟨hra0, hra1⟩ := hinv
  have hwAddr := ctx.hwAddr
  have hwVal := ctx.hwVal
  dsimp only [WeightedInstance.valueBound] at hwVal
  have hlen := I.length_encode
  have hb_lt : (I.tgt[I.tgt.length - 1 - t]).val < I.sigma :=
    (I.tgt[I.tgt.length - 1 - t]).isLt
  have hprod_lt : (I.src[I.src.length - 1 - s]).val * I.sigma +
      (I.tgt[I.tgt.length - 1 - t]).val < I.sigma * I.sigma :=
    List.mul_add_lt_sq (I.src[I.src.length - 1 - s]).isLt hb_lt
  have hread_sub :=
    weighted_read_sub_mem ctx hmemlt I.src[I.src.length - 1 - s] I.tgt[I.tgt.length - 1 - t]
  have hread_ins := weighted_read_ins_mem ctx hmemlt I.tgt[I.tgt.length - 1 - t]
  have hs_max := sub_le_maxOpCost I I.src[I.src.length - 1 - s] I.tgt[I.tgt.length - 1 - t]
  have hd_max := del_le_maxOpCost I I.src[I.src.length - 1 - s]
  have hi_max := ins_le_maxOpCost I I.tgt[I.tgt.length - 1 - t]
  have he_d := weighted_entry_le I s t
  have he_u := weighted_entry_le I s (t + 1)
  have he_l := weighted_entry_le I (s + 1) t
  wram_exec * [weightedInnerCell, ctx.insb, hread_sub, hread_ins]
  wram_call (exec_min3Tail _) with s₂ ⟨hm₂, hmin⟩
  wram_simp * [ctx.insb, hread_sub, hread_ins]
  exact ⟨by simp only [hm₂, Data.set_mem], rfl⟩

private theorem exec_weightedEditDistCode {w : ℕ} (I : WeightedInstance) (hw : I.FitsWidth w) :
    ∃ xf, ExecWithin w weightedEditDistCode (.init I.encode) xf
        (28 * I.src.length * I.tgt.length + 17 * I.src.length + 12 * I.tgt.length + 26) ∧
      xf.regs regCur = editDist I.costs I.src I.tgt := by
  obtain ⟨hwAddr, hwVal⟩ := hw
  have hlen := I.length_encode
  obtain ⟨x₀, hsetup, hx₀_mem, hm, hn, hxb, hyb, hdpb, hsig, hdelb, hinsb, hsubb⟩ :=
    exec_weightedSetup I hwAddr
  let ctx : WeightedCtx w I x₀ :=
    ⟨hwAddr, hwVal, hx₀_mem, hdpb, hsig, hdelb, hinsb, hsubb⟩
  have hgrid := exec_gridCode 3 5 13 (wagnerFischer I.costs) Fin.val I.src I.tgt x₀
    weightedInitCell weightedBorderCell weightedInnerCell (WeightedRowInv I)
    (by decide) (by decide) (by decide) hm hn
    (by
      rw [hxb, hdpb]
      omega)
    (by
      rw [hyb, hdpb]
      omega)
    (fun i hi => by
      rw [hx₀_mem, hxb]
      exact weighted_read_src I hi)
    (fun j hj => by
      rw [hx₀_mem, hyb]
      exact weighted_read_tgt I hj)
    (by fits) (fits_zero w)
    (by
      rw [hdpb]
      fits)
    (by fits)
    (exec_weightedInitCell ctx)
    (exec_weightedBorderCell ctx)
    (exec_weightedInnerCell ctx)
  obtain ⟨xf, hexec, hres⟩ := hgrid
  refine ⟨xf, (hsetup.seq hexec).mono ?_, hres⟩
  nlinarith

/-- **Word-RAM running time of Wagner–Fischer edit distance under arbitrary letter costs.** The
fixed standard-basis program `weightedEditDistProgram` computes `editDist I.costs I.src I.tgt`
in at most `28 (|x| + 1)(|y| + 1)` instructions (including input header reads and `halt`) at
every fitting word width `w`. -/
theorem computesInTime_weightedEditDist :
    weightedEditDistProgram.ComputesInTime (fun _ => WeightedInstance.encode)
      (fun I _ => 28 * (I.src.length + 1) * (I.tgt.length + 1))
      WeightedInstance.FitsWidth (fun I => editDist I.costs I.src I.tgt) := by
  refine (weightedEditDistCode.computesInTime_program regCur
    (time := fun I _ =>
      28 * I.src.length * I.tgt.length + 17 * I.src.length + 12 * I.tgt.length + 26) ?_).mono ?_
    (fun _ _ h => h)
  · intro I w hw _
    exact exec_weightedEditDistCode I hw
  · intro I _
    nlinarith

/-- Uniform Word-RAM computability of general-cost Wagner–Fischer edit distance in
`28 (|x| + 1)(|y| + 1)` instructions, bundling width admissibility
(`WeightedInstance.inputAdmissible`). -/
theorem uniformComputableInTime_weightedEditDist :
    UniformComputableInTime .standard (fun I : WeightedInstance => editDist I.costs I.src I.tgt)
      (fun _ => WeightedInstance.encode)
      (fun I _ => 28 * (I.src.length + 1) * (I.tgt.length + 1))
      WeightedInstance.FitsWidth :=
  ⟨22, weightedEditDistProgram, computesInTime_weightedEditDist,
    WeightedInstance.inputAdmissible⟩

end Cslib.Algorithms.WordRAM.EditDistance
