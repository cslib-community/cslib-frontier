/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.Basic
public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.Probabilistic
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits

import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMFMT
import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMSubroutines
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Width-Blind Randomized Word-RAM Realization of LPTWY `GF(2)` `SAT`

Assembles the deterministic evaluation, 2-FMT, voting, and verification subroutines together with
uniform bit-slice sampling (`Cslib.WordRAM.sampleBits`) into the complete width-blind standard-basis
Word-RAM program `lptwyProgram`, and establishes its exact distributional, soundness, detection,
instruction-count, and entropy-bit guarantees:

* `not_readsWidth_lptwyProgram`: `lptwyProgram` never inspects the word width (`¬ReadsWidth`).
* `LptwyInternal.lptwyProgram_halts_calls_law`, `LptwyInternal.randBitsBounded_lptwyProgram`:
  halting, call/entropy-bit budgets, and exact acceptance distribution
  `lptwyAmplifiedPMF reps d sys` (assembled into `lptwyProgram_spec` in
  `CslibFrontier.Algorithms.SAT.F2PolySystemSAT`).

## Main definitions

* `Cslib.Algorithms.SAT.lptwyProgram`: compiled width-blind randomized `Basis.standard` Word-RAM
  decider for degree-`≤ d` `GF(2)` polynomial-system satisfiability.

## Main results

* `Cslib.Algorithms.SAT.not_readsWidth_lptwyProgram`: width-blindness of `lptwyProgram`.

## Implementation notes

* The internal Word-RAM submodules (`WordRAMFMT`, `WordRAMEval`, `WordRAMSubroutines`) are imported
  privately, keeping `lptwyProgram` opaque and preserving a minimal public surface.
* Sampling `(R_ℓ, G_ℓ)` uses `sampleBits` followed by the `Equiv` transports `flatToMat` and
  `flatToMask`, matching `PMF.uniformOfFintype (LptwyCopyRand n₂ m)` identically.

## References

* [D. Lokshtanov, R. Paturi, S. Tamaki, R. R. Williams, H. Yu, *Beating Brute Force for Systems of
  Polynomial Equations over Finite Fields*][LokshtanovPaturiTamakiWilliamsYu2017]
-/

public section

namespace Cslib.Algorithms.SAT

open Cslib Cslib.BitString Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Yates
open Cslib.Algorithms.SAT.LptwyInternal
open Cslib.Probability Cslib.WordRAM Cslib.WordRAM.Block Finset
open scoped BigOperators ENNReal

attribute [local wram_arith] F2PolySystem.syntaxSize lptwyWordBound lptwyWordRAMTime
  lptwyValsBase lptwyRBase lptwyGBase lptwyTblBase lptwyVotesBase

/-! ### Internal Randomized LPTWY Program Assembly -/

private def sampleRCode : Code .standard 38 :=
  open LptwyReg in sampleBits zero one rBase rmReg iReg vVal addr

private def sampleGCode : Code .standard 38 :=
  open LptwyReg in sampleBits zero one gBase powN2 iReg vVal addr

private def copyDetCode : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪fillTblCode⟫;
  ⟪f2FmtSub zero one tblBase powN1 sAcc fAcc ptr iReg mLim mCnt polyVal⟫;
  ⟪maskLowDegCode⟫;
  ⟪f2FmtSub zero one tblBase powN1 sAcc fAcc ptr iReg mLim mCnt polyVal⟫;
  ⟪accVotesCode⟫;
  copyIdx ← copyIdx + one ]

private def copyBody : Code .standard 38 := ram[
  ⟪sampleRCode⟫;
  ⟪sampleGCode⟫;
  ⟪copyDetCode⟫ ]

private def copyLoop : Code .standard 38 :=
  .loop (.lt LptwyReg.copyIdx LptwyReg.tReg) copyBody

private def roundVerifyCode : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪verifyScanCode⟫;
  foundReg ← foundReg ||| sAcc;
  repIdx ← repIdx + one ]

private def roundBody : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪zeroVotesCode⟫;
  copyIdx ← zero;
  ⟪copyLoop⟫;
  ⟪roundVerifyCode⟫ ]

private def roundsLoop : Code .standard 38 :=
  .loop (.lt LptwyReg.repIdx LptwyReg.repsReg) roundBody

private def lptwySetupBlockCode : Code .standard 38 :=
  open LptwyReg in ram[
  zero ← #0;
  one ← #1;
  addr ← #1;
  nReg ← *addr;
  addr ← #2;
  dReg ← *addr;
  addr ← #3;
  mReg ← *addr;
  addr ← #4;
  repsReg ← *addr;
  vVal ← nReg + nReg;
  addr ← #18;
  polyVal ← addr * dReg;
  addr ← #2;
  polyVal ← polyVal + addr;
  if vVal < polyVal then [
    n2Reg ← zero
  ] else [
    vVal ← vVal - polyVal;
    addr ← #6;
    polyVal ← addr * dReg;
    addr ← #5;
    polyVal ← polyVal + addr;
    n2Reg ← vVal / polyVal
  ] ]

private def lptwySetupTailCode : Code .standard 38 :=
  open LptwyReg in ram[
  n1Reg ← nReg - n2Reg;
  powN1 ← one <<< n1Reg;
  powN2 ← one <<< n2Reg;
  addr ← #3;
  rReg ← n2Reg + addr;
  rmReg ← rReg * mReg;
  tReg ← n2Reg + n2Reg;
  tReg ← tReg + one;
  kReg ← rReg * dReg;
  addr ← n1Reg - n2Reg;
  bReg ← one <<< addr;
  sysBase ← #5;
  valsBase ← *zero;
  valsBase ← valsBase + one;
  rBase ← valsBase + mReg;
  gBase ← rBase + rmReg;
  tblBase ← gBase + powN2;
  votesBase ← tblBase + powN1;
  repIdx ← zero;
  foundReg ← zero ]

private def lptwySetupCode : Code .standard 38 := ram[
  ⟪lptwySetupBlockCode⟫;
  ⟪lptwySetupTailCode⟫ ]

/-- Complete structured randomized LPTWY `reps`-round `GF(2)` degree-`d` polynomial-system `SAT`
decider on `Code .standard 38`. -/
private def lptwyCode : Code .standard 38 := ram[
  ⟪lptwySetupCode⟫;
  ⟪roundsLoop⟫ ]

/-- Compiled width-blind randomized standard-basis Word-RAM program returning `foundReg` (`1` iff a
verified common root was found). -/
def lptwyProgram : Program .standard 38 :=
  lptwyCode.program LptwyReg.foundReg

/-- `lptwyProgram` does not read the word width (`¬ReadsWidth`). -/
theorem not_readsWidth_lptwyProgram : ¬lptwyProgram.ReadsWidth := by
  refine Code.not_readsWidth_program ?_ LptwyReg.foundReg
  unfold lptwyCode lptwySetupCode lptwySetupBlockCode lptwySetupTailCode roundsLoop roundBody
    roundVerifyCode zeroVotesCode copyLoop copyBody sampleRCode sampleGCode sampleBits copyDetCode
    fillTblCode fillTblXBody fillTblYBody popcountCode popcountBody evalSysCode evalPolyBody
    evalMonoBody evalLitBody evalFRCode evalFRRowBody evalFRColBody f2FmtSub f2FmtOuterBody
    f2FmtMidBody f2FmtInnerBody maskLowDegCode accVotesCode verifyScanCode verifyXBody verifyYBody
  decide

/-! ### Sampling Equivalences and Invariant Structures -/

private abbrev lptwyCopyCost {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : ℕ :=
  (50 * (n - lptwyBlock n d) + 20 * sys.syntaxSize + 20 * ((lptwyBlock n d + 3) * m) +
    15 * (lptwyBlock n d + 3) + 120) * 2 ^ (n - lptwyBlock n d)

private abbrev lptwyRoundCost {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : ℕ :=
  (2 * lptwyBlock n d + 1) * lptwyCopyCost d sys +
    (20 * sys.syntaxSize + 64) * 2 ^ (n - lptwyBlock n d)

/-- Postcondition of `sampleBits` on `[base, base + len)` within the LPTWY register file. -/
private structure SampledRegion (base len : ℕ) (x y : Data 38) : Prop where
  /-- Every sampled cell holds `0` or `1`. -/
  bits_le_one : ∀ k < len, y.mem (base + k) ≤ 1
  /-- Memory outside `[base, base + len)` is unchanged. -/
  mem_outside : ∀ a, ¬(base ≤ a ∧ a < base + len) → y.mem a = x.mem a
  /-- Registers `< 24` are unchanged. -/
  regs_lt : ∀ i : Fin 38, i.val < 24 → y.regs i = x.regs i

/-- Read the current `2 ^ n₁`-entry prefix vote vector from `lptwyVotesBase d sys`. -/
private def votesAt {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) (mem : ℕ → ℕ) :
    Fin (2 ^ (n - lptwyBlock n d)) → ℕ :=
  fun idx => mem (lptwyVotesBase d sys + idx.val)

/-- Postcondition preserved across one copy iteration (`copyDetCode` and `copyBody`). -/
private structure CopyStepInv {n m : ℕ} (d reps curCopy : ℕ) (sys : F2PolySystem n m)
    (x y : Data 38) : Prop where
  /-- Execution frame is preserved. -/
  frame : LptwyFrame d reps sys y
  /-- Copy counter has incremented to `curCopy + 1`. -/
  copyIdx_eq : y.regs LptwyReg.copyIdx = curCopy + 1
  /-- Every prefix vote count is bounded by `curCopy + 1`. -/
  votes_le : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)), votesAt d sys y.mem idx ≤ curCopy + 1
  /-- Outer round registers `< 23` are preserved. -/
  regs_lt : ∀ i : Fin 38, i.val < 23 → y.regs i = x.regs i

/-- Postcondition preserved across one amplification round (`roundVerifyCode` and `roundBody`). -/
private structure RoundStepInv {n m : ℕ} (d reps curRep : ℕ) (sys : F2PolySystem n m)
    (y : Data 38) : Prop where
  /-- Execution frame is preserved. -/
  frame : LptwyFrame d reps sys y
  /-- Round counter has incremented to `curRep + 1`. -/
  repIdx_eq : y.regs LptwyReg.repIdx = curRep + 1
  /-- `foundReg` remains `0/1`-valued. -/
  found_bool : y.regs LptwyReg.foundReg = (decide (y.regs LptwyReg.foundReg = 1)).toNat

/-- Postcondition of `lptwySetupBlockCode`: header registers and `n₂ = lptwyBlock n d` loaded
without modifying input memory. -/
private structure SetupBlockPost {n m : ℕ} (d reps : ℕ) (sys : F2PolySystem n m)
    (y : Data 38) : Prop where
  zero_eq : y.regs LptwyReg.zero = 0
  one_eq : y.regs LptwyReg.one = 1
  n_eq : y.regs LptwyReg.nReg = n
  d_eq : y.regs LptwyReg.dReg = d
  m_eq : y.regs LptwyReg.mReg = m
  reps_eq : y.regs LptwyReg.repsReg = reps
  n2_eq : y.regs LptwyReg.n2Reg = lptwyBlock n d
  mem_eq : y.mem = (Data.init (encodeLptwyInput d reps sys) : Data 38).mem

private def flatToMat (r m : ℕ) :
    (Fin (r * m) → Bool) ≃ Matrix (Fin r) (Fin m) (ZMod 2) :=
  (Equiv.arrowCongr (finProdFinEquiv (m := r) (n := m)).symm
    ({ toFun := fun b => if b then 1 else 0
       invFun := fun a => decide (a = 1)
       left_inv := fun b => by cases b <;> decide
       right_inv := fun a => by rcases ZMod.eq_zero_or_one a with rfl | rfl <;> decide } :
      Bool ≃ ZMod 2)).trans
    (Equiv.curry (Fin r) (Fin m) (ZMod 2))

private theorem flatToMat_apply {r m : ℕ} (f : Fin (r * m) → Bool) (j : Fin r) (i : Fin m) :
    flatToMat r m f j i =
      if f ⟨j.val * m + i.val, by
        simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt j.isLt i.isLt⟩
      then 1 else 0 := by
  have hlt : j.val * m + i.val < r * m := by
    simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt j.isLt i.isLt
  have heq : finProdFinEquiv (j, i) = ⟨j.val * m + i.val, hlt⟩ := by
    refine Fin.ext ?_
    change i.val + m * j.val = j.val * m + i.val
    ring
  change (if f (finProdFinEquiv (j, i)) then (1 : ZMod 2) else 0) = _
  rw [heq]

private def flatToMask (n₂ : ℕ) : (Fin (2 ^ n₂) → Bool) ≃ (BitString n₂ → ZMod 2) where
  toFun f y := if f (BitString.equivFin n₂ y) then 1 else 0
  invFun g idx := decide (g ((BitString.equivFin n₂).symm idx) = 1)
  left_inv f := by
    funext idx
    simp only [Equiv.apply_symm_apply]
    cases f idx <;> decide
  right_inv g := by
    funext y
    simp only [Equiv.symm_apply_apply]
    rcases ZMod.eq_zero_or_one (g y) with h | h <;> rw [h] <;> decide

private theorem bit_mem_eq_val {mem : ℕ → ℕ} {base len : ℕ} (hbits : ∀ k < len, mem (base + k) ≤ 1)
    (k : Fin len) :
    mem (base + k.val) = ((if bitsAt mem base len k then (1 : ZMod 2) else 0)).val := by
  have hk := hbits k.val k.isLt
  by_cases h1 : mem (base + k.val) = 1
  · simp [bitsAt, h1, ZMod.val_one]
  · have h0 : mem (base + k.val) = 0 := by omega
    simp [bitsAt, h0]

private theorem pmf_bind_map_update {α γ : Type*} {n : ℕ} [Fintype α] [Nonempty α]
    (i : Fin n) (F : (Fin n → α) → γ) (g : α → (Fin n → α) → γ)
    (hg : ∀ a ω, g a ω = F (Function.update ω i a)) :
    (PMF.uniformOfFintype α).bind (fun a => (PMF.uniformOfFintype (Fin n → α)).map (g a)) =
      (PMF.uniformOfFintype (Fin n → α)).map F := by
  calc _ = (PMF.uniformOfFintype α).bind (fun a =>
          ((PMF.uniformOfFintype (Fin n → α)).map fun ω => Function.update ω i a).map F) := by
        congr 1 with a : 1
        rw [PMF.map_comp]
        exact congrArg (PMF.map · _) (funext (hg a))
    _ = ((PMF.uniformOfFintype α).bind fun a =>
          (PMF.uniformOfFintype (Fin n → α)).map fun ω => Function.update ω i a).map F := by
        rw [PMF.map_bind]
    _ = _ := by rw [PMF.uniformOfFintype_update]

private theorem sampleBits_lptwy_law {w base len : ℕ} {α : Type} [Fintype α] [Nonempty α]
    {baseReg nReg : Fin 38}
    (hnd : [LptwyReg.one, baseReg, nReg, LptwyReg.iReg, LptwyReg.vVal, LptwyReg.addr].Nodup)
    (e : (Fin len → Bool) ≃ α) (x : Data 38)
    (hfit1 : Fits w 1) (hfitEnd : Fits w (base + len))
    (hzero : x.regs LptwyReg.zero = 0) (hone : x.regs LptwyReg.one = 1)
    (hbase : x.regs baseReg = base) (hlen : x.regs nReg = len) :
    ExecRandLaw w
      (sampleBits LptwyReg.zero LptwyReg.one baseReg nReg LptwyReg.iReg LptwyReg.vVal LptwyReg.addr)
      x (SampledRegion base len x) (6 * len + 3) len
      (fun y => e (bitsAt y.mem base len)) (PMF.uniformOfFintype α) := by
  have hraw := sampleBits_law (w := w) (base := base) (n := len)
    (zero := LptwyReg.zero) (one := LptwyReg.one) (baseReg := baseReg) (nReg := nReg)
    (cnt := LptwyReg.iReg) (val := LptwyReg.vVal) (addr := LptwyReg.addr)
    hnd hfit1 hfitEnd hzero hone hbase hlen
  refine ((hraw.map e).congr_law (PMF.uniformOfFintype_map_equiv e)).mono ?_ le_rfl le_rfl
  rintro y ⟨hbits, hout, hregs⟩
  exact ⟨hbits, hout, fun i hi =>
    hregs i (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
      (fun h => absurd (h ▸ hi) (by decide))⟩

/-! ### Copy-Loop, Round-Loop, and Setup Specifications -/

section ProgramLaws

variable {w n m d reps : ℕ}

private theorem lptwyFmtStep_spec (sys : F2PolySystem n m)
    (t : Vector (ZMod 2) (2 ^ (n - lptwyBlock n d))) (s : Data 38)
    (hs_frame : LptwyFrame d reps sys s)
    (hs_tbl : ∀ (idx : ℕ) (hidx : idx < 2 ^ (n - lptwyBlock n d)),
      s.mem (lptwyTblBase d sys + idx) = (t[idx]).val)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ s', ExecWithin w
        (f2FmtSub LptwyReg.zero LptwyReg.one LptwyReg.tblBase LptwyReg.powN1
          LptwyReg.sAcc LptwyReg.fAcc LptwyReg.ptr LptwyReg.iReg LptwyReg.mLim
          LptwyReg.mCnt LptwyReg.polyVal) s s'
        (15 * (n - lptwyBlock n d) * 2 ^ (n - lptwyBlock n d) + 3) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ (n - lptwyBlock n d)),
        s'.mem (lptwyTblBase d sys + idx) = ((Yates.zeta t)[idx]).val) ∧
      (∀ a, ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d)) →
        s'.mem a = s.mem a) ∧
      (∀ i : Fin 38, i.val < 24 → s'.regs i = s.regs i) ∧
      LptwyFrame d reps sys s' := by
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  obtain ⟨s', hs'_exec, hs'_post⟩ :=
    f2FmtSub_spec (w := w) (k := n - lptwyBlock n d) (base := lptwyTblBase d sys)
      (zero := LptwyReg.zero) (one := LptwyReg.one) (baseReg := LptwyReg.tblBase)
      (powNReg := LptwyReg.powN1) (stepReg := LptwyReg.sAcc) (blkReg := LptwyReg.fAcc)
      (jReg := LptwyReg.ptr) (loAddr := LptwyReg.iReg) (hiAddr := LptwyReg.mLim)
      (aVal := LptwyReg.mCnt) (bVal := LptwyReg.polyVal)
      (by decide) t s hs_frame.zero_eq hs_frame.one_eq hs_frame.tblBase_eq
      hs_frame.powN1_eq hs_tbl (by fits [votes_end_le_wordBound d reps sys])
  have hs'_lt24 : ∀ i : Fin 38, i.val < 24 → s'.regs i = s.regs i := fun i hi =>
    hs'_post.regs_preserved i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => absurd (h ▸ hi) (by decide), fun h => absurd (h ▸ hi) (by decide),
        fun h => absurd (h ▸ hi) (by decide), fun h => absurd (h ▸ hi) (by decide),
        fun h => absurd (h ▸ hi) (by decide), fun h => absurd (h ▸ hi) (by decide),
        fun h => absurd (h ▸ hi) (by decide)⟩)
  exact ⟨s', hs'_exec, hs'_post.mem_table, hs'_post.mem_outside, hs'_lt24,
    hs_frame.of_delimit (fun i hi => hs'_lt24 i (by omega))
      (fun a ha => hs'_post.mem_outside a (by omega))⟩

private theorem copyDetCode_spec (sys : F2PolySystem n m)
    (rg : LptwyCopyRand (lptwyBlock n d) m) (votes0 : Fin (2 ^ (n - lptwyBlock n d)) → ℕ)
    (curCopy : ℕ) (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hcopy : x.regs LptwyReg.copyIdx = curCopy) (hcopy_lt : curCopy < 2 * lptwyBlock n d + 1)
    (hrand : LptwyRandMem d sys rg x.mem)
    (hvotes : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + idx.val) = votes0 idx)
    (hvbound : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)), votes0 idx ≤ curCopy)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w copyDetCode x y
        ((42 * (n - lptwyBlock n d) + 15 * sys.syntaxSize + 9 * ((lptwyBlock n d + 3) * m) +
          10 * (lptwyBlock n d + 3) + 70) * 2 ^ (n - lptwyBlock n d) + 18) ∧
      CopyStepInv d reps curCopy sys x y ∧
      ∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
        votesAt d sys y.mem idx =
          votes0 idx +
            ((lptwyCopyTable (lptwyPrefix_add_block n d) d sys rg)[idx.val]).val := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let r := n₂ + 3
  let K := r * d
  let N := 2 ^ n₁
  let hsplit := lptwyPrefix_add_block n d
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  -- Phase 1: fill truncated table, apply first FMT, mask degree `> K`, apply second FMT.
  obtain ⟨s1, hs1_exec, hs1_post⟩ := fillTblCode_spec sys rg x hframe hrand hw
  have hs1_frame := hframe.of_delimit (fun i hi => hs1_post.regs_lt i (by omega))
    (fun a ha => hs1_post.mem_outside a (by omega) (by omega))
  set t1 := truncTable n₁ K (lptwyCopySum hsplit sys rg)
  obtain ⟨s2, hs2_exec, hs2_tbl, hs2_out, hs2_lt24, hs2_frame⟩ :=
    lptwyFmtStep_spec sys t1 s1 hs1_frame hs1_post.tbl_mem hw
  obtain ⟨s3, hs3_exec, hs3_post⟩ :=
    maskLowDegCode_spec sys (Yates.zeta t1) s2 hs2_frame hs2_tbl hw
  have hs3_frame := hs2_frame.of_delimit (fun i hi => hs3_post.regs_lt i (by omega))
    (fun a ha => hs3_post.mem_outside a (by omega))
  set t3 := maskLowDeg n₁ K (Yates.zeta t1)
  obtain ⟨s4, hs4_exec, hs4_tbl, hs4_out, hs4_lt24, hs4_frame⟩ :=
    lptwyFmtStep_spec sys t3 s3 hs3_frame hs3_post.tbl_mem hw
  -- Phase 2: accumulate the 2-FMT table into `votesBase` and advance `copyIdx`.
  have hs4_votes : ∀ idx : Fin N, s4.mem (lptwyVotesBase d sys + idx.val) = votes0 idx :=
    fun idx => by
      rw [hs4_out _ (by omega), hs3_post.mem_outside _ (by omega), hs2_out _ (by omega),
        hs1_post.mem_outside _ (by omega) (by omega)]
      exact hvotes idx
  obtain ⟨s5, hs5_exec, hs5_post⟩ :=
    accVotesCode_spec sys (Yates.zeta t3) votes0 s4 hs4_frame hs4_tbl hs4_votes
      (fun idx => (hvbound idx).trans hcopy_lt.le) hw
  have hs5_frame := hs4_frame.of_delimit (fun i hi => hs5_post.regs_lt i (by omega))
    (fun a ha => hs5_post.mem_outside a (by omega))
  have hs5_lt24 : ∀ i : Fin 38, i.val < 24 → s5.regs i = x.regs i := fun i hi =>
    (hs5_post.regs_lt i hi).trans ((hs4_lt24 i hi).trans
      ((hs3_post.regs_lt i hi).trans ((hs2_lt24 i hi).trans (hs1_post.regs_lt i hi))))
  have hfit_c1 : Fits w (curCopy + 1) := by
    dsimp only [lptwyWordBound] at hw
    fits [two_mul_lptwyBlock_le n d]
  have hs5_copy : s5.regs LptwyReg.copyIdx = curCopy :=
    (hs5_lt24 LptwyReg.copyIdx (by decide)).trans hcopy
  let s6 := s5.set LptwyReg.copyIdx (curCopy + 1)
  have hs6_exec : ExecWithin w
      (.op (.bin .add LptwyReg.copyIdx LptwyReg.copyIdx LptwyReg.one)) s5 s6 1 :=
    ⟨1, le_rfl, Exec.op (by
      simp [Op.eval_bin, BinOp.eval, hs5_copy, hs5_frame.one_eq, Data.put, hfit_c1, s6])⟩
  have hvotes_le : ∀ idx : Fin N, votesAt d sys s6.mem idx ≤ curCopy + 1 := fun idx => by
    change s5.mem (lptwyVotesBase d sys + idx.val) ≤ curCopy + 1
    rw [hs5_post.votes_mem idx]
    have hvb_idx := hvbound idx
    have hz_le := zmod2_val_le_one ((Yates.zeta t3)[idx.val])
    omega
  refine ⟨s6,
    (hs1_exec.seq (hs2_exec.seq (hs3_exec.seq (hs4_exec.seq (hs5_exec.seq hs6_exec))))).mono ?_,
    ⟨hs5_frame.of_delimit (fun i hi => by
        rw [Data.set_regs, Function.update_of_ne (fun h => absurd (h ▸ hi) (by decide))])
      (fun _ _ => rfl),
      rfl, hvotes_le, fun i hi => by
        rw [Data.set_regs, Function.update_of_ne (fun h => absurd (h ▸ hi) (by decide))]
        exact hs5_lt24 i (by omega)⟩,
    hs5_post.votes_mem⟩
  nlinarith [h2n1]

/-- Exact randomized law for the second half of `copyBody`: sampling `G` and running `copyDetCode`
given an already-sampled matrix `R` at `lptwyRBase sys`. -/
private theorem sampleG_copyDet_law (sys : F2PolySystem n m)
    (votes0 : Fin (2 ^ (n - lptwyBlock n d)) → ℕ) (curCopy : ℕ) (x s1 : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hcopy : x.regs LptwyReg.copyIdx = curCopy) (hcopy_lt : curCopy < 2 * lptwyBlock n d + 1)
    (hvotes : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + idx.val) = votes0 idx)
    (hvbound : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)), votes0 idx ≤ curCopy)
    (hw : Fits w (lptwyWordBound d reps sys))
    (hs1 : SampledRegion (lptwyRBase sys) ((lptwyBlock n d + 3) * m) x s1) :
    ExecRandLaw w (ram[⟪sampleGCode⟫; ⟪copyDetCode⟫]) s1
      (CopyStepInv d reps curCopy sys x)
      ((6 * 2 ^ lptwyBlock n d + 3) +
        ((42 * (n - lptwyBlock n d) + 15 * sys.syntaxSize + 9 * ((lptwyBlock n d + 3) * m) +
          10 * (lptwyBlock n d + 3) + 70) * 2 ^ (n - lptwyBlock n d) + 18))
      (2 ^ lptwyBlock n d)
      (fun y => votesAt d sys y.mem)
      ((PMF.uniformOfFintype (BitString (lptwyBlock n d) → ZMod 2)).map fun G idx =>
        votes0 idx +
          ((lptwyCopyTable (lptwyPrefix_add_block n d) d sys
            (flatToMat (lptwyBlock n d + 3) m
              (bitsAt s1.mem (lptwyRBase sys) ((lptwyBlock n d + 3) * m)), G))[idx.val]).val) := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let r := n₂ + 3
  let hsplit := lptwyPrefix_add_block n d
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hwend := votes_end_le_wordBound d reps sys
  have hs1_frame := hframe.of_delimit (fun i hi => hs1.regs_lt i (by omega))
    (fun a ha => hs1.mem_outside a (by omega))
  have hfit_g : Fits w (lptwyGBase d sys + 2 ^ n₂) := by
    dsimp only [n₂]
    fits
  have hG_law := sampleBits_lptwy_law (w := w) (base := lptwyGBase d sys) (len := 2 ^ n₂)
    (baseReg := LptwyReg.gBase) (nReg := LptwyReg.powN2) (by decide) (flatToMask n₂) s1
    (by fits) hfit_g hs1_frame.zero_eq hs1_frame.one_eq hs1_frame.gBase_eq hs1_frame.powN2_eq
  let Rmat := flatToMat r m (bitsAt s1.mem (lptwyRBase sys) (r * m))
  have hseq := ExecRandLaw.seq
    (Q := CopyStepInv d reps curCopy sys x)
    (κ := fun G => PMF.pure fun idx =>
      votes0 idx + ((lptwyCopyTable hsplit d sys (Rmat, G))[idx.val]).val) hG_law
    fun s2 hs2 => by
      have hs2_x : ∀ i : Fin 38, i.val < 24 → s2.regs i = x.regs i :=
        fun i hi => (hs2.regs_lt i hi).trans (hs1.regs_lt i hi)
      have hs2_frame := hs1_frame.of_delimit (fun i hi => hs2.regs_lt i (by omega))
        (fun a ha => hs2.mem_outside a (by omega))
      let Gfn := flatToMask n₂ (bitsAt s2.mem (lptwyGBase d sys) (2 ^ n₂))
      have hs2_rand : LptwyRandMem d sys (Rmat, Gfn) s2.mem :=
        ⟨fun j i => by
          have hlt : j.val * m + i.val < (lptwyBlock n d + 3) * m := by
            simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt j.isLt i.isLt
          have hout : ¬(lptwyGBase d sys ≤ lptwyRBase sys + (j.val * m + i.val) ∧
              lptwyRBase sys + (j.val * m + i.val) < lptwyGBase d sys + 2 ^ n₂) := by
            dsimp only [n₂] at hlt ⊢
            omega
          rw [Nat.add_assoc, hs2.mem_outside _ hout]
          dsimp only [Rmat]
          rw [flatToMat_apply]
          exact bit_mem_eq_val hs1.bits_le_one ⟨j.val * m + i.val, hlt⟩,
         fun yIdx => by
          simpa only [Gfn, flatToMask, n₂, Equiv.coe_fn_mk, Equiv.apply_symm_apply] using
            bit_mem_eq_val hs2.bits_le_one yIdx⟩
      have hs2_votes (idx : Fin (2 ^ n₁)) :
          s2.mem (lptwyVotesBase d sys + idx.val) = votes0 idx := by
        have hout2 : ¬(lptwyGBase d sys ≤ lptwyVotesBase d sys + idx.val ∧
            lptwyVotesBase d sys + idx.val < lptwyGBase d sys + 2 ^ n₂) := by
          dsimp only [n₂]
          omega
        have hout1 : ¬(lptwyRBase sys ≤ lptwyVotesBase d sys + idx.val ∧
            lptwyVotesBase d sys + idx.val < lptwyRBase sys + r * m) := by
          dsimp only [r, n₂]
          omega
        rw [hs2.mem_outside _ hout2, hs1.mem_outside _ hout1]
        exact hvotes idx
      obtain ⟨y, hy_exec, hy_inv, hy_votes⟩ :=
        copyDetCode_spec sys (Rmat, Gfn) votes0 curCopy s2 hs2_frame
          ((hs2_x LptwyReg.copyIdx (by decide)).trans hcopy) hcopy_lt hs2_rand hs2_votes
          hvbound hw
      have hfn_eq : (fun idx =>
            votes0 idx + ((lptwyCopyTable hsplit d sys (Rmat, Gfn))[idx.val]).val) =
          votesAt d sys y.mem := (funext hy_votes).symm
      rw [hfn_eq]
      exact ExecRandLaw.of_execWithin hy_exec
        ⟨hy_inv.frame, hy_inv.copyIdx_eq, hy_inv.votes_le,
          fun i hi => (hy_inv.regs_lt i hi).trans (hs2_x i (by omega))⟩
  refine (hseq.congr_law ?_).mono (fun _ h => h) le_rfl ?_
  · rw [← PMF.bind_pure_comp]
    rfl
  · dsimp only [n₂]
    omega

private theorem copyBody_law (sys : F2PolySystem n m)
    (votes0 : Fin (2 ^ (n - lptwyBlock n d)) → ℕ) (curCopy : ℕ) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hcopy : x.regs LptwyReg.copyIdx = curCopy) (hcopy_lt : curCopy < 2 * lptwyBlock n d + 1)
    (hvotes : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + idx.val) = votes0 idx)
    (hvbound : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)), votes0 idx ≤ curCopy)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ExecRandLaw w copyBody x (CopyStepInv d reps curCopy sys x)
      (lptwyCopyCost d sys - 2) ((lptwyBlock n d + 3) * m + 2 ^ lptwyBlock n d)
      (fun y => votesAt d sys y.mem)
      ((PMF.uniformOfFintype (LptwyCopyRand (lptwyBlock n d) m)).map fun rg idx =>
        votes0 idx +
          ((lptwyCopyTable (lptwyPrefix_add_block n d) d sys rg)[idx.val]).val) := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let r := n₂ + 3
  let N := 2 ^ n₁
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hwend := votes_end_le_wordBound d reps sys
  have hfit_r : Fits w (lptwyRBase sys + r * m) := by
    dsimp only [r, n₂]
    fits
  have h1 := sampleBits_lptwy_law (w := w) (base := lptwyRBase sys) (len := r * m)
    (baseReg := LptwyReg.rBase) (nReg := LptwyReg.rmReg) (by decide) (flatToMat r m) x
    (by fits) hfit_r hframe.zero_eq hframe.one_eq hframe.rBase_eq hframe.rm_eq
  have hcomp := ExecRandLaw.seq
    (κ := fun R => (PMF.uniformOfFintype (BitString n₂ → ZMod 2)).map fun G idx =>
      votes0 idx + ((lptwyCopyTable (lptwyPrefix_add_block n d) d sys (R, G))[idx.val]).val)
    h1 (fun s1 hs1 =>
      sampleG_copyDet_law sys votes0 curCopy x s1 hframe hcopy hcopy_lt hvotes hvbound hw hs1)
  refine (hcomp.congr_law ?_).mono (fun _ h => h) ?_ le_rfl
  · rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    congr 1 with R : 1
    rw [PMF.map_comp]
    rfl
  · have h2N : 2 ^ n₂ ≤ N := two_pow_lptwyBlock_le_prefix n d
    have hrmN : r * m ≤ (r * m) * N := Nat.le_mul_of_pos_right _ (by positivity)
    apply Nat.le_sub_of_add_le
    dsimp only [lptwyCopyCost, N, n₁, n₂, r] at h2N hrmN ⊢
    nlinarith [h2n1]

private theorem copyLoop_law (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∀ (rem curCopy : ℕ) (votes0 : Fin (2 ^ (n - lptwyBlock n d)) → ℕ) (x : Data 38),
      curCopy + rem = 2 * lptwyBlock n d + 1 →
      LptwyFrame d reps sys x →
      x.regs LptwyReg.copyIdx = curCopy →
      (∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
        x.mem (lptwyVotesBase d sys + idx.val) = votes0 idx) →
      (∀ idx : Fin (2 ^ (n - lptwyBlock n d)), votes0 idx ≤ curCopy) →
      ExecRandLaw w copyLoop x
        (fun y => LptwyFrame d reps sys y ∧ ∀ i : Fin 38, i.val < 23 → y.regs i = x.regs i)
        (rem * lptwyCopyCost d sys + 2)
        (rem * ((lptwyBlock n d + 3) * m + 2 ^ lptwyBlock n d))
        (fun y => votesAt d sys y.mem)
        ((PMF.uniformOfFintype (LptwyRoundRand (lptwyBlock n d) m)).map fun ω idx =>
          votes0 idx + #(Finset.univ.filter fun ℓ : Fin (2 * lptwyBlock n d + 1) =>
            curCopy ≤ ℓ.val ∧
              (lptwyCopyTable (lptwyPrefix_add_block n d) d sys (ω ℓ))[idx.val] = 1)) := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let r := n₂ + 3
  let t := 2 * n₂ + 1
  let hsplit := lptwyPrefix_add_block n d
  intro rem
  induction rem with
  | zero =>
    intro curCopy votes0 x hcur hframe hcopy hvotes _
    have hct : curCopy = 2 * lptwyBlock n d + 1 := by omega
    have hcond : ¬(Cond.lt LptwyReg.copyIdx LptwyReg.tReg).Holds x := by
      rw [Cond.holds_lt, hcopy, hct, hframe.t_eq]
      exact lt_irrefl _
    have hconst : (fun ω : LptwyRoundRand n₂ m => fun idx : Fin (2 ^ n₁) =>
        votes0 idx + #(Finset.univ.filter fun ℓ : Fin t =>
          curCopy ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1)) =
        Function.const _ (votesAt d sys x.mem) := by
      funext ω idx
      have hempty : (Finset.univ.filter fun ℓ : Fin t =>
          curCopy ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1) = ∅ := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := ℓ.isLt
        omega
      simp only [Function.const_apply, hempty, Finset.card_empty, Nat.add_zero, votesAt, hvotes idx]
    rw [hconst, PMF.map_const]
    exact (ExecRandLaw.loop_exit hcond ⟨hframe, fun _ _ => rfl⟩).mono (fun _ h => h) (by omega)
      (by omega)
  | succ rem ih =>
    intro curCopy votes0 x hcur hframe hcopy hvotes hvbound
    have hclt : curCopy < t := by omega
    have hcond : (Cond.lt LptwyReg.copyIdx LptwyReg.tReg).Holds x := by
      rw [Cond.holds_lt, hcopy, hframe.t_eq]
      exact hclt
    have hb := copyBody_law sys votes0 curCopy x hframe hcopy hclt hvotes hvbound hw
    have hiter := ExecRandLaw.loop_iter
      (Q := fun z => LptwyFrame d reps sys z ∧ ∀ i : Fin 38, i.val < 23 → z.regs i = x.regs i)
      (κ := fun (v : Fin (2 ^ n₁) → ℕ) =>
        (PMF.uniformOfFintype (LptwyRoundRand n₂ m)).map fun ω idx =>
          v idx + #(Finset.univ.filter fun ℓ : Fin t =>
            curCopy + 1 ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1))
      hcond hb fun y hy =>
      (ih (curCopy + 1) (votesAt d sys y.mem) y (by omega) hy.frame hy.copyIdx_eq (fun _ => rfl)
        hy.votes_le).mono
        (fun z ⟨hzf, hzregs⟩ => ⟨hzf, fun i hi => (hzregs i hi).trans (hy.regs_lt i hi)⟩)
        le_rfl le_rfl
    have hstep_time :
        (lptwyCopyCost d sys - 2) + (rem * lptwyCopyCost d sys + 2) + 2 ≤
          (rem + 1) * lptwyCopyCost d sys + 2 := by
      have h2 : 2 ≤ lptwyCopyCost d sys :=
        (show 2 ≤ 120 * 1 by decide).trans (Nat.mul_le_mul (by omega) Nat.one_le_two_pow)
      have hmul : (rem + 1) * lptwyCopyCost d sys =
          lptwyCopyCost d sys + rem * lptwyCopyCost d sys := by ring
      omega
    have hstep_rand : (r * m + 2 ^ n₂) + rem * (r * m + 2 ^ n₂) ≤
        (rem + 1) * (r * m + 2 ^ n₂) := by
      ring_nf
      omega
    refine (hiter.congr_law ?_).mono (fun _ h => h) hstep_time hstep_rand
    rw [PMF.bind_map]
    refine pmf_bind_map_update ⟨curCopy, hclt⟩
      (fun ω idx => votes0 idx + #(Finset.univ.filter fun ℓ : Fin t =>
        curCopy ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1))
      (fun rg ω idx => (votes0 idx + ((lptwyCopyTable hsplit d sys rg)[idx.val]).val) +
        #(Finset.univ.filter fun ℓ : Fin t =>
          curCopy + 1 ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1))
      fun rg ω => funext fun idx => ?_
    simp only [Finset.card_filter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨curCopy, hclt⟩ : Fin t)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨curCopy, hclt⟩ : Fin t))]
    have hcur_lhs : (if curCopy + 1 ≤ curCopy ∧
        (lptwyCopyTable hsplit d sys (ω ⟨curCopy, hclt⟩))[idx.val] = 1
        then 1 else 0) = 0 := ite_eq_right (by omega)
    have hcur_rhs : (if curCopy ≤ curCopy ∧
        (lptwyCopyTable hsplit d sys
          (Function.update ω ⟨curCopy, hclt⟩ rg ⟨curCopy, hclt⟩))[idx.val] = 1
        then 1 else 0) = ((lptwyCopyTable hsplit d sys rg)[idx.val]).val := by
      simp only [Function.update_self, le_refl, true_and]
      rcases ZMod.eq_zero_or_one ((lptwyCopyTable hsplit d sys rg)[idx.val]) with h | h <;>
        rw [h] <;> decide
    have herase :
        (∑ ℓ ∈ Finset.univ.erase (⟨curCopy, hclt⟩ : Fin t),
          if curCopy + 1 ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1 then 1 else 0) =
        ∑ ℓ ∈ Finset.univ.erase (⟨curCopy, hclt⟩ : Fin t),
          if curCopy ≤ ℓ.val ∧
            (lptwyCopyTable hsplit d sys (Function.update ω ⟨curCopy, hclt⟩ rg ℓ))[idx.val] = 1
          then 1 else 0 := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hne : ℓ ≠ ⟨curCopy, hclt⟩ := (Finset.mem_erase.mp hℓ).left
      have hval_ne : ℓ.val ≠ curCopy := fun h => hne (Fin.ext h)
      have hle_iff : curCopy + 1 ≤ ℓ.val ↔ curCopy ≤ ℓ.val := by omega
      simp only [Function.update_of_ne hne, hle_iff]
    rw [hcur_lhs, hcur_rhs, herase]
    omega

private theorem roundVerifyCode_spec (sys : F2PolySystem n m)
    (curRep : ℕ) (curFound : Bool) (s : Data 38) (hframe : LptwyFrame d reps sys s)
    (hrep : s.regs LptwyReg.repIdx = curRep) (hrep_lt : curRep < reps)
    (hfound : s.regs LptwyReg.foundReg = curFound.toNat)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ExecRandLaw w roundVerifyCode s (RoundStepInv d reps curRep sys)
      ((15 * sys.syntaxSize + 35) * 2 ^ (n - lptwyBlock n d) + 8) 0
      (fun y => decide (y.regs LptwyReg.foundReg = 1))
      (PMF.pure (curFound ||
        (cappedVerifyScan (lptwyPrefix_add_block n d) sys
          (fun b => decide (lptwyBlock n d + 1 ≤
            votesAt d sys s.mem (BitString.equivFin (n - lptwyBlock n d) b)))
          (List.finRange (2 ^ (n - lptwyBlock n d)))
          (2 ^ (n - lptwyBlock n d - lptwyBlock n d))).isSome)) := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let hsplit := lptwyPrefix_add_block n d
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  let vfn : BitString n₁ → ℕ := fun b => votesAt d sys s.mem (BitString.equivFin n₁ b)
  set resB := (cappedVerifyScan hsplit sys (fun b => decide (n₂ + 1 ≤ vfn b))
    (List.finRange (2 ^ n₁)) (2 ^ (n₁ - n₂))).isSome
  dsimp only [lptwyWordBound] at hw
  have hfit_r1 : Fits w (curRep + 1) := by fits
  have hor_eq : (curFound.toNat ||| resB.toNat) = (curFound || resB).toNat := by
    cases curFound <;> cases resB <;> decide
  have hfit_or : Fits w (curFound || resB).toNat := by fits [Bool.toNat_le (curFound || resB)]
  obtain ⟨s4, hs4_exec, hs4_post⟩ :=
    verifyScanCode_spec sys vfn s hframe
      (fun xIdx => congrArg (votesAt d sys s.mem)
        (Equiv.apply_symm_apply (BitString.equivFin n₁) xIdx).symm) hw
  have hs4_sacc' : s4.regs LptwyReg.sAcc = resB.toNat := hs4_post.sAcc_eq
  have hs4_frame := hframe.of_delimit (fun i hi => hs4_post.regs_lt i (by omega))
    (fun a ha => hs4_post.mem_outside a (by omega))
  have hs4_found := (hs4_post.regs_lt LptwyReg.foundReg (by decide)).trans hfound
  have hs4_rep := (hs4_post.regs_lt LptwyReg.repIdx (by decide)).trans hrep
  let s5 := s4.set LptwyReg.foundReg (curFound || resB).toNat
  let s6 := s5.set LptwyReg.repIdx (curRep + 1)
  have hs5_exec : ExecWithin (B := .standard) w
      (.op (.bin .or LptwyReg.foundReg LptwyReg.foundReg LptwyReg.sAcc)) s4 s5 1 :=
    ⟨1, le_rfl, Exec.op (by
      simp [Op.eval_bin, BinOp.eval, hs4_found, hs4_sacc', Data.put, hor_eq, hfit_or, s5])⟩
  have hs5_rep : s5.regs LptwyReg.repIdx = curRep :=
    (set_regs_of_lt (by decide)).trans hs4_rep
  have hs5_one : s5.regs LptwyReg.one = 1 :=
    (set_regs_of_lt (by decide)).trans hs4_frame.one_eq
  have hs6_exec : ExecWithin (B := .standard) w
      (.op (.bin .add LptwyReg.repIdx LptwyReg.repIdx LptwyReg.one)) s5 s6 1 :=
    ⟨1, le_rfl, Exec.op (by
      simp [Op.eval_bin, BinOp.eval, hs5_rep, hs5_one, Data.put, hfit_r1, s6])⟩
  have hs6_found : s6.regs LptwyReg.foundReg = (curFound || resB).toNat := by
    rw [Data.set_regs, Function.update_of_ne (by decide), Data.set_regs, Function.update_self]
  have hs6_obs : decide (s6.regs LptwyReg.foundReg = 1) = (curFound || resB) := by
    rw [hs6_found]
    cases (curFound || resB) <;> decide
  change ExecRandLaw w roundVerifyCode s _ _ _ _ (PMF.pure (curFound || resB))
  rw [← hs6_obs]
  refine ExecRandLaw.of_execWithin
    ((hs4_exec.seq (hs5_exec.seq hs6_exec)).mono (by omega))
    ⟨hs4_frame.of_delimit (fun i hi => by
        simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only
          [s6, s5, set_regs_of_lt])
      (fun _ _ => rfl), rfl, by rw [hs6_obs, hs6_found]⟩

private theorem roundBody_law (sys : F2PolySystem n m)
    (curRep : ℕ) (curFound : Bool) (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hrep : x.regs LptwyReg.repIdx = curRep) (hrep_lt : curRep < reps)
    (hfound : x.regs LptwyReg.foundReg = curFound.toNat)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ExecRandLaw w roundBody x (RoundStepInv d reps curRep sys)
      (lptwyRoundCost d sys - 2)
      ((2 * lptwyBlock n d + 1) * ((lptwyBlock n d + 3) * m + 2 ^ lptwyBlock n d))
      (fun y => decide (y.regs LptwyReg.foundReg = 1))
      ((PMF.uniformOfFintype (LptwyRoundRand (lptwyBlock n d) m)).map fun ω =>
        curFound || lptwyDecide d sys ω) := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let r := n₂ + 3
  let t := 2 * n₂ + 1
  let hsplit := lptwyPrefix_add_block n d
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  obtain ⟨s1, hs1_exec, hs1_post⟩ := zeroVotesCode_spec sys x hframe hw
  have hs1_frame := hframe.of_delimit (fun i hi => hs1_post.regs_lt i (by omega))
    (fun a ha => hs1_post.mem_outside a (by omega))
  let s2 := s1.set LptwyReg.copyIdx 0
  have hs2_exec :
      ExecWithin (B := .standard) w (.op (.copy LptwyReg.copyIdx LptwyReg.zero)) s1 s2 1 :=
    ⟨1, le_rfl, Exec.op (by simp only [Op.eval, hs1_frame.zero_eq, s2])⟩
  have hs2_frame := hs1_frame.of_delimit (y := s2)
    (fun i hi => by
      simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [s2, set_regs_of_lt])
    (fun _ _ => rfl)
  have hcopy := copyLoop_law sys hw t 0 (fun _ => 0) s2 (by omega) hs2_frame rfl
    hs1_post.votes_mem (fun _ => le_rfl)
  have hs2_rep : s2.regs LptwyReg.repIdx = curRep :=
    (set_regs_of_lt (by decide)).trans ((hs1_post.regs_lt LptwyReg.repIdx (by decide)).trans hrep)
  have hs2_found : s2.regs LptwyReg.foundReg = curFound.toNat :=
    (set_regs_of_lt (by decide)).trans
      ((hs1_post.regs_lt LptwyReg.foundReg (by decide)).trans hfound)
  have hfull := ExecRandLaw.seq_det hs1_exec (ExecRandLaw.seq_det hs2_exec
    (ExecRandLaw.seq (κ := fun (v : Fin (2 ^ n₁) → ℕ) => PMF.pure (curFound ||
      (cappedVerifyScan hsplit sys (fun b => decide (n₂ + 1 ≤ v (BitString.equivFin n₁ b)))
        (List.finRange (2 ^ n₁)) (2 ^ (n₁ - n₂))).isSome)) hcopy
      fun s3 ⟨hs3_frame, hs3_regs⟩ =>
        roundVerifyCode_spec sys curRep curFound s3 hs3_frame
          ((hs3_regs LptwyReg.repIdx (by decide)).trans hs2_rep) hrep_lt
          ((hs3_regs LptwyReg.foundReg (by decide)).trans hs2_found) hw))
  refine (hfull.congr_law ?_).mono (fun _ h => h) ?_ (by
    dsimp only [t, r, n₂]
    omega)
  · rw [PMF.bind_map, ← PMF.bind_pure_comp]
    congr 1 with ω : 1
    simp only [Function.comp_apply]
    congr 1
    unfold lptwyDecide lptwyFind lptwyVotes
    dsimp only
    congr 2
    refine congrArg (fun p => cappedVerifyScan hsplit sys p
      (List.finRange (2 ^ n₁)) (2 ^ (n₁ - n₂))) (funext fun b => ?_)
    simp only [Nat.zero_add, Nat.zero_le, true_and]
    rfl
  · apply Nat.le_sub_of_add_le
    dsimp only [lptwyRoundCost, lptwyCopyCost, n₁, n₂, r, t]
    nlinarith [h2n1]

private theorem decide_or_exists_ge_succ {α : Type*} {reps curRep : ℕ} (hclt : curRep < reps)
    (P : α → Bool) (ω : α) (ωs : Fin reps → α) :
    (P ω || decide (∃ j : Fin reps, curRep + 1 ≤ j.val ∧ P (ωs j) = true)) =
      decide (∃ j : Fin reps,
        curRep ≤ j.val ∧ P (Function.update ωs ⟨curRep, hclt⟩ ω j) = true) := by
  have hP : P ω = decide (P ω = true) := by cases P ω <;> rfl
  rw [hP, ← Bool.decide_or]
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · rintro (h0 | ⟨j, hj, hdec⟩)
    · exact ⟨⟨curRep, hclt⟩, le_rfl, by simpa only [Function.update_self] using h0⟩
    · have hne : j ≠ ⟨curRep, hclt⟩ := fun h => by
        have hval := congrArg Fin.val h
        dsimp only at hval
        omega
      exact ⟨j, by omega, by simpa only [Function.update_of_ne hne] using hdec⟩
  · rintro ⟨j, hj, hdec⟩
    by_cases hjeq : j.val = curRep
    · have hj' : j = ⟨curRep, hclt⟩ := Fin.ext hjeq
      exact Or.inl (by simpa only [hj', Function.update_self] using hdec)
    · have hne : j ≠ ⟨curRep, hclt⟩ := fun h => hjeq (congrArg Fin.val h)
      exact Or.inr ⟨j, by omega, by simpa only [Function.update_of_ne hne] using hdec⟩

private theorem roundsLoop_law (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∀ (rem curRep : ℕ) (curFound : Bool) (x : Data 38),
      curRep + rem = reps →
      LptwyFrame d reps sys x →
      x.regs LptwyReg.repIdx = curRep →
      x.regs LptwyReg.foundReg = curFound.toNat →
      ExecRandLaw w roundsLoop x
        (fun y => LptwyFrame d reps sys y ∧
          y.regs LptwyReg.foundReg = (decide (y.regs LptwyReg.foundReg = 1)).toNat)
        (rem * lptwyRoundCost d sys + 2)
        (rem * ((2 * lptwyBlock n d + 1) * ((lptwyBlock n d + 3) * m + 2 ^ lptwyBlock n d)))
        (fun y => decide (y.regs LptwyReg.foundReg = 1))
        ((PMF.uniformOfFintype (Fin reps → LptwyRoundRand (lptwyBlock n d) m)).map fun ωs =>
          curFound || decide (∃ j : Fin reps,
            curRep ≤ j.val ∧ lptwyDecide d sys (ωs j) = true)) := by
  let n₂ := lptwyBlock n d
  let r := n₂ + 3
  let t := 2 * n₂ + 1
  intro rem
  induction rem with
  | zero =>
    intro curRep curFound x hcur hframe hrep hfound
    have hcr : curRep = reps := by omega
    have hcond : ¬(Cond.lt LptwyReg.repIdx LptwyReg.repsReg).Holds x := by
      rw [Cond.holds_lt, hrep, hcr, hframe.reps_eq]
      exact lt_irrefl _
    have hconst : (fun ωs : Fin reps → LptwyRoundRand n₂ m =>
        curFound || decide (∃ j : Fin reps, curRep ≤ j.val ∧ lptwyDecide d sys (ωs j) = true)) =
        Function.const _ curFound := by
      funext ωs
      have hno : ¬∃ j : Fin reps, curRep ≤ j.val ∧ lptwyDecide d sys (ωs j) = true := by
        rintro ⟨j, hj, _⟩
        have := j.isLt
        omega
      simp only [Function.const_apply, decide_eq_false hno, Bool.or_false]
    have hobs : decide (x.regs LptwyReg.foundReg = 1) = curFound := by
      rw [hfound]
      cases curFound <;> decide
    rw [hconst, PMF.map_const, ← hobs]
    exact (ExecRandLaw.loop_exit hcond ⟨hframe, by rw [hobs, hfound]⟩).mono
      (fun _ h => h) (by omega) (by omega)
  | succ rem ih =>
    intro curRep curFound x hcur hframe hrep hfound
    have hclt : curRep < reps := by omega
    have hcond : (Cond.lt LptwyReg.repIdx LptwyReg.repsReg).Holds x := by
      rw [Cond.holds_lt, hrep, hframe.reps_eq]
      exact hclt
    have hb := roundBody_law sys curRep curFound x hframe hrep hclt hfound hw
    have hiter := ExecRandLaw.loop_iter
      (κ := fun b' => (PMF.uniformOfFintype (Fin reps → LptwyRoundRand n₂ m)).map fun ωs =>
        b' || decide (∃ j : Fin reps, curRep + 1 ≤ j.val ∧ lptwyDecide d sys (ωs j) = true))
      hcond hb fun y hy =>
      ih (curRep + 1) (decide (y.regs LptwyReg.foundReg = 1)) y (by omega)
        hy.frame hy.repIdx_eq hy.found_bool
    have htime :
        (lptwyRoundCost d sys - 2) + (rem * lptwyRoundCost d sys + 2) + 2 ≤
          (rem + 1) * lptwyRoundCost d sys + 2 := by
      have h2 : 2 ≤ lptwyRoundCost d sys := by
        have h64 : 2 ≤ (20 * sys.syntaxSize + 64) * 2 ^ (n - lptwyBlock n d) :=
          (show 2 ≤ 64 * 1 by decide).trans (Nat.mul_le_mul (by omega) Nat.one_le_two_pow)
        dsimp only [lptwyRoundCost]
        omega
      have hmul : (rem + 1) * lptwyRoundCost d sys =
          lptwyRoundCost d sys + rem * lptwyRoundCost d sys := by ring
      omega
    have hrand : t * (r * m + 2 ^ n₂) + rem * (t * (r * m + 2 ^ n₂)) ≤
        (rem + 1) * (t * (r * m + 2 ^ n₂)) := by
      ring_nf
      omega
    refine (hiter.congr_law ?_).mono (fun _ h => h) htime hrand
    rw [PMF.bind_map]
    refine pmf_bind_map_update ⟨curRep, hclt⟩
      (fun ωs => curFound ||
        decide (∃ j : Fin reps, curRep ≤ j.val ∧ lptwyDecide d sys (ωs j) = true))
      (fun ω ωs => (curFound || lptwyDecide d sys ω) ||
        decide (∃ j : Fin reps, curRep + 1 ≤ j.val ∧ lptwyDecide d sys (ωs j) = true))
      fun ω ωs => ?_
    rw [Bool.or_assoc, decide_or_exists_ge_succ hclt (lptwyDecide d sys) ω ωs]

private theorem lptwySetupBlockCode_spec (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w lptwySetupBlockCode (Data.init (encodeLptwyInput d reps sys)) y 30 ∧
      SetupBlockPost d reps sys y := by
  have hm1 : (Data.init (encodeLptwyInput d reps sys) : Data 38).mem 1 = n := rfl
  have hm2 : (Data.init (encodeLptwyInput d reps sys) : Data 38).mem 2 = d := rfl
  have hm3 : (Data.init (encodeLptwyInput d reps sys) : Data 38).mem 3 = m := rfl
  have hm4 : (Data.init (encodeLptwyInput d reps sys) : Data 38).mem 4 = reps := rfl
  dsimp only [lptwyWordBound] at hw
  have h1pow : 1 ≤ 2 ^ (n - lptwyBlock n d) := Nat.one_le_two_pow
  have hblk_le := lptwyBlock_le n d
  by_cases hlt : n + n < 18 * d + 2
  · have hblk0 : lptwyBlock n d = 0 := by rw [lptwyBlock, ite_eq_right (by omega)]
    wram_exec (disch := first | assumption | fits | omega)
      [lptwySetupBlockCode, hm1, hm2, hm3, hm4, hlt]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hblk0], rfl⟩
  · have hblk_eq : (n + n - (18 * d + 2)) / (6 * d + 5) = lptwyBlock n d := by
      rw [lptwyBlock, ite_eq_left (by omega), two_mul]
    wram_exec (disch := first | assumption | fits | omega)
      [lptwySetupBlockCode, hm1, hm2, hm3, hm4, hlt, hblk_eq]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, rfl⟩

private theorem lptwySetupCode_spec (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w lptwySetupCode (Data.init (encodeLptwyInput d reps sys)) y 60 ∧
      LptwyFrame d reps sys y ∧ y.regs LptwyReg.repIdx = 0 ∧ y.regs LptwyReg.foundReg = 0 := by
  have hm0 : (Data.init (encodeLptwyInput d reps sys) : Data 38).mem 0 = 4 + sys.syntaxSize :=
    length_encodeLptwyInput d reps sys
  have hsys_mem : HoldsList 5 (encodePolys sys)
      (Data.init (encodeLptwyInput d reps sys) : Data 38).mem := by
    have hin := Block.holdsList_init (r := 38) (encodeLptwyInput d reps sys)
    simp only [encodeLptwyInput, holdsList_cons_iff] at hin
    obtain ⟨_, _, _, _, htail⟩ := hin
    exact htail
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hwend := votes_end_le_wordBound d reps sys
  have h2pow := two_pow_lptwyBlock_le_prefix n d
  have h2mul := two_mul_lptwyBlock_le n d
  have hB_le : 2 ^ (n - lptwyBlock n d - lptwyBlock n d) ≤ 2 ^ (n - lptwyBlock n d) :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hshl1 : 1 <<< (n - lptwyBlock n d) = 2 ^ (n - lptwyBlock n d) := by
    simp only [Nat.shiftLeft_eq, one_mul]
  have hshl2 : 1 <<< lptwyBlock n d = 2 ^ lptwyBlock n d := by
    simp only [Nat.shiftLeft_eq, one_mul]
  have hshlb : 1 <<< (n - lptwyBlock n d - lptwyBlock n d) =
      2 ^ (n - lptwyBlock n d - lptwyBlock n d) := by
    simp only [Nat.shiftLeft_eq, one_mul]
  have hvals : 4 + sys.syntaxSize + 1 = lptwyValsBase sys := by wram_omega
  have hrbase : lptwyValsBase sys + m = lptwyRBase sys := rfl
  have hgbase : lptwyRBase sys + (lptwyBlock n d + 3) * m = lptwyGBase d sys := rfl
  have htblbase : lptwyGBase d sys + 2 ^ lptwyBlock n d = lptwyTblBase d sys := rfl
  have hvotesbase : lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d) = lptwyVotesBase d sys := rfl
  have ht_eq : lptwyBlock n d + lptwyBlock n d + 1 = 2 * lptwyBlock n d + 1 := by omega
  refine WP.exists_execWithin (w := w) (c := lptwySetupCode) ?_
  dsimp only [lptwySetupCode]
  apply WP.seq
  refine WP.of_spec (lptwySetupBlockCode_spec sys hw) fun s hs => ?_
  have hsm0 : s.mem 0 = 4 + sys.syntaxSize := hs.mem_eq ▸ hm0
  dsimp only [lptwyWordBound] at hw
  wram_exec (disch := first | assumption | fits | omega)
    [lptwySetupTailCode, hs.zero_eq, hs.one_eq, hs.n_eq, hs.d_eq, hs.m_eq, hs.reps_eq, hs.n2_eq,
      hsm0, hshl1, hshl2, hshlb, hvals, hrbase, hgbase, htblbase, hvotesbase, ht_eq]
  refine ⟨⟨by wram_simp [hs.zero_eq], by wram_simp [hs.one_eq], by wram_simp [hs.n_eq],
     by wram_simp [hs.d_eq], by wram_simp [hs.m_eq], by wram_simp [hs.reps_eq], by wram_simp,
     by wram_simp [hs.n2_eq], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
     by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
     by wram_simp, by wram_simp, fun j => by
       simpa only [Block.read, Data.set_mem, hs.mem_eq] using hsys_mem j⟩,
    by wram_simp, by wram_simp⟩

/-- Structured randomized execution law of `lptwyCode` from
`Data.init (encodeLptwyInput d reps sys)`. -/
private theorem lptwyCode_law (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ExecRandLaw w lptwyCode (Data.init (encodeLptwyInput d reps sys))
      (fun y => y.regs LptwyReg.foundReg = (decide (y.regs LptwyReg.foundReg = 1)).toNat)
      (lptwyWordRAMTime d reps sys - 1) (lptwyRandCalls (n := n) (m := m) d reps)
      (fun y => decide (y.regs LptwyReg.foundReg = 1))
      (lptwyAmplifiedPMF reps d sys) := by
  obtain ⟨y0, hy0, hframe0, hrep0, hfound0⟩ := lptwySetupCode_spec sys hw
  have hloop := roundsLoop_law sys hw reps 0 false y0 (by omega) hframe0 hrep0 hfound0
  have hseq := ExecRandLaw.seq_det hy0 hloop
  have hrand_le : reps * ((2 * lptwyBlock n d + 1) *
      ((lptwyBlock n d + 3) * m + 2 ^ lptwyBlock n d)) ≤
      lptwyRandCalls (n := n) (m := m) d reps := by
    unfold lptwyRandCalls
    ring_nf
    omega
  refine (hseq.congr_law ?_).mono (fun _ h => h.right) ?_ hrand_le
  · rw [LptwyInternal.lptwyAmplifiedPMF_def]
    congr 1 with ωs : 1
    simp only [Bool.false_or, Nat.zero_le, true_and]
  · dsimp only [lptwyRoundCost, lptwyCopyCost]
    wram_omega

/-- Entropy-bit bound for `lptwyProgram`: every execution path consumes at most
`lptwyRandCalls d reps` random bits (`RandBitsBounded`). -/
theorem LptwyInternal.randBitsBounded_lptwyProgram {T : ℕ}
    (sys : F2PolySystem n m) (hw : Fits w (lptwyWordBound d reps sys))
    (hT : lptwyWordRAMTime d reps sys ≤ T) :
    RandBitsBounded w lptwyProgram (State.init (encodeLptwyInput d reps sys)) T
      (lptwyRandCalls (n := n) (m := m) d reps) := by
  obtain ⟨y0, ⟨t0, ht0, he0⟩, hframe0, hrep0, hfound0⟩ := lptwySetupCode_spec sys hw
  obtain ⟨ml, hml, hql, hsupl, -⟩ :=
    roundsLoop_law sys hw reps 0 false y0 (by omega) hframe0 hrep0 hfound0
  have hseq : ExecRand w lptwyCode (Data.init (encodeLptwyInput d reps sys))
      ((fun z => (z.fst, t0 + z.snd)) <$> ml) := he0.seqRand hml
  have hrun := hseq.runRand_program LptwyReg.foundReg (T := T) fun z hz => by
    obtain ⟨z0, hz0, rfl⟩ := Cslib.OracleComp.mem_supportWith_map_iff.mp hz
    have hbound := (hsupl z0 hz0).right
    dsimp only [lptwyRoundCost, lptwyCopyCost] at hbound
    wram_omega
  have ⟨hpres, huses⟩ : roundsLoop.Preserves LptwyReg.one ∧
      roundsLoop.usesRandSrc LptwyReg.one = true := by
    unfold roundsLoop roundBody roundVerifyCode zeroVotesCode copyLoop copyBody sampleRCode
      sampleGCode sampleBits copyDetCode fillTblCode fillTblXBody fillTblYBody popcountCode
      popcountBody evalSysCode evalPolyBody evalMonoBody evalLitBody evalFRCode evalFRRowBody
      evalFRColBody f2FmtSub f2FmtOuterBody f2FmtMidBody f2FmtInnerBody maskLowDegCode accVotesCode
      verifyScanCode verifyXBody verifyYBody
    decide
  have hsat_ml : Cslib.OracleComp.QueriesSatisfy (· = 1) ml :=
    hml.queriesSatisfy_eq_of_usesRandSrc hframe0.one_eq hpres huses
  have hql_bound : reps * ((2 * lptwyBlock n d + 1) *
      ((lptwyBlock n d + 3) * m + 2 ^ lptwyBlock n d)) ≤
      lptwyRandCalls (n := n) (m := m) d reps := by
    unfold lptwyRandCalls
    ring_nf
    omega
  have hql' : ml.IsQueryBounded (lptwyRandCalls (n := n) (m := m) d reps) := hql.mono hql_bound
  have hcost_ml : Cslib.OracleComp.IsCostBounded unifBitCost ml
      (lptwyRandCalls (n := n) (m := m) d reps) := by
    have hmul := Cslib.OracleComp.IsQueryBounded.isCostBounded_mul
      (cost := unifBitCost) (c := 1) (p := (· = 1)) hql' hsat_ml
      fun u hu => by
        subst hu
        decide
    simpa only [Nat.mul_one] using hmul
  simpa only [RandBitsBounded, lptwyProgram, State.init, hrun, Functor.map_map,
    Cslib.OracleComp.isCostBounded_map_iff] using hcost_ml

/-- Halting, `rand`-call budget, and exact acceptance-law specification of `lptwyProgram`
derived from `lptwyCode_law`. -/
theorem LptwyInternal.lptwyProgram_halts_calls_law {T : ℕ} (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) (hT : lptwyWordRAMTime d reps sys ≤ T) :
    RandHaltsWithin w lptwyProgram (State.init (encodeLptwyInput d reps sys)) T ∧
      RandCallsBounded w lptwyProgram (State.init (encodeLptwyInput d reps sys)) T
        (lptwyRandCalls (n := n) (m := m) d reps) ∧
      (evalRand w lptwyProgram T (State.init (encodeLptwyInput d reps sys))).map RandCfg.accepts =
        lptwyAmplifiedPMF reps d sys := by
  have hTpos : 1 ≤ lptwyWordRAMTime d reps sys := by wram_omega
  obtain ⟨hhalt, hcalls, -, hlaw⟩ :=
    (lptwyCode_law sys hw).program LptwyReg.foundReg (T' := T) (by omega)
      RandCfg.accepts (fun _ _ => rfl)
  exact ⟨hhalt, hcalls, hlaw⟩

end ProgramLaws

end Cslib.Algorithms.SAT
