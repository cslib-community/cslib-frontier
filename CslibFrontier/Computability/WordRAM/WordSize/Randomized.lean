/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Compile
public import CslibFrontier.Computability.WordRAM.WordSize.Oversample
public import CslibFrontier.Computability.WordRAM.WordSize.Standalone
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.Resizable.Rename
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bidirectional randomized Word-RAM word-size lifting

This original module lifts randomized structured Word-RAM programs over either `Basis.standard`
(`isExact = false`) or `Basis.exact` (`isExact = true`) onto `Code .exact` and `RCode .exact`
running at any runtime target word width `2 ≤ w₂` obeying `w₁ ≤ C * w₂`, covering both word
growth (`w₁ ≤ w₂`) and word shrinkage (`w₂ < w₁`) uniformly in `w₂` while preserving tight packed
memory `packedWords S w₁ w₂ = (S * w₁ + w₂ - 1) / w₂` (zero slack words) and zero sampling bias.

Choosing limb-capacity parameter `oversampleCap C a = 2 * C + a + 1` gives scratch width
`7 * (3 * oversampleCap C a) + 14 = 42 * C + 21 * a + 35`, accommodating
`oversampleCode (3 * C) a` (`39 * C + 18 * a + 23` registers) and both `copyToScratch` and
`copyFromScratch` windows directly inside `compileCodeWithRand` and `compileRCodeWithRand`.

* **Growing fast path (`w₁ ≤ w₂`):** forwards each `rand` directly to a single native `rand`
  instruction in worst-case `O(1)` time (`singleStepFactor = 57`, `rSingleStepFactor = 67`),
  zero retries, exact distribution match, and one target `rand` call per source `rand` call.
* **Shrinking path (`w₂ < w₁ ≤ C * w₂`):** wraps `oversampleCode (3 * C) a` as `multiRandCode`
  inside the multi-limb scratch bank, giving zero-bias expected-time execution for `1 ≤ a`,
  deterministic-clock first-try probability deficit at most `R / 2 ^ (a * w₂)` (strictly below
  `R / M ^ a` when `1 ≤ R` and `M ≤ 2 ^ w₂`), and finite worst-case zero-retry execution for
  arbitrary `a` (including `a = 0`) whenever every executed source draw has dyadic cardinality
  `b + 1 = 2 ^ t`.
* **Fixed-memory `loopUntil` handling:** `compileCodeRand_execRCodeDist`,
  `compileCodeRand_program`, `compileCodeRand_firstTry_halted_le`, and
  `compileCodeRand_execRandBounded_two_pow` lift full `ExecRandBounded` derivations including
  `Code.loopUntil`. `compileCodeRand_execCodeDist` targets `ExecCodeDist`, which has no
  `loopUntil` iteration constructor, and accordingly requires `IsLoopUntilFree c`.
* **Resizable lifting:** `compileRCodeRand_program` lifts full `ExecRCodeDist` derivations
  (including `of_demonicExec` with `.grow`, `.shrink`, and `.rand`, `.loopUntil`, and unbounded
  `.loop_geometric`) on flat `(compileRCodeRand isExact C a c).program out` against every adaptive
  adversary, matching the exact peak frontier `base + packedWords S_peak w₁ w₂`, exact live
  frontier `base + packedWords y.frontier w₁ w₂`, preserved prefix memory `< base`, width-uniform
  expected step dilation, and exact limiting halting probability `μ y` on each decoded
  `rBidirHaltedFiber`. (Raw target `ExecRCodeDist` cannot hold when `.grow` runs because dead
  scratch registers retain adversary-dependent residue from newly grown words.)

## Main definitions

* `Cslib.WordRAM.WordSize.oversampleCap`, `Cslib.WordRAM.WordSize.randBidirRegs`,
  `Cslib.WordRAM.WordSize.rRandBidirRegs`: capacity parameter and bidirectional register counts.
* `Cslib.WordRAM.WordSize.multiRandFirstTrySteps`, `Cslib.WordRAM.WordSize.multiRandExpectedSteps`,
  `Cslib.WordRAM.WordSize.randMultiFirstTryFactor`, `Cslib.WordRAM.WordSize.randMultiStepFactor`,
  `Cslib.WordRAM.WordSize.randBidirOverhead`: width-uniform step bounds and dispatch overhead.
* `Cslib.WordRAM.WordSize.decodeMultiData`, `Cslib.WordRAM.WordSize.bidirHaltedFiber`,
  `Cslib.WordRAM.WordSize.rBidirHaltedFiber`: logical state decoder and disjoint halting fibers.
* `Cslib.WordRAM.WordSize.IsLoopUntilFree`: structural predicate excluding `Code.loopUntil`.
* `Cslib.WordRAM.WordSize.multiRandCode`: scratch-embedded multi-limb oversampling gadget.
* `Cslib.WordRAM.WordSize.compileCodeRand`, `Cslib.WordRAM.WordSize.compileRCodeRand`:
  parameterized bidirectional randomized compilers for `Code` and `RCode`.
* `Cslib.WordRAM.WordSize.compileCodeRandExpected`,
  `Cslib.WordRAM.WordSize.compileRCodeRandExpected`,
  `Cslib.WordRAM.WordSize.compileCodeRandPow2`: default-exponent front doors (`a = 1` for general
  expected-time lifting and `a = 0` for dyadic worst-case lifting).

## Main results

* `Cslib.WordRAM.WordSize.multiRandCode_execRandBounded_two_pow`,
  `Cslib.WordRAM.WordSize.multiRandCode_execCodeDist`,
  `Cslib.WordRAM.WordSize.multiRandCode_execRCodeDist`: dyadic worst-case, fixed-memory
  distributional, and frontier-preserving resizable specifications of `multiRandCode`.
* `Cslib.WordRAM.WordSize.compileCodeRand_execRandBounded_two_pow`,
  `Cslib.WordRAM.WordSize.compileCodeRandPow2_execRandBounded`: zero-retry worst-case lifting for
  dyadic draws.
* `Cslib.WordRAM.WordSize.compileCodeRand_execRCodeDist`,
  `Cslib.WordRAM.WordSize.compileCodeRand_program`,
  `Cslib.WordRAM.WordSize.compileCodeRand_execCodeDist`,
  `Cslib.WordRAM.WordSize.compileCodeRandExpected_execRCodeDist`,
  `Cslib.WordRAM.WordSize.compileCodeRandExpected_program`: zero-bias expected-time lifting for
  fixed-memory `Code`.
* `Cslib.WordRAM.WordSize.compileCodeRand_firstTry_halted_le`,
  `Cslib.WordRAM.WordSize.compileCodeRand_firstTry_halted_lt`: deterministic-clock first-try
  halting-probability bounds.
* `Cslib.WordRAM.WordSize.compileRCodeRand_program`,
  `Cslib.WordRAM.WordSize.compileRCodeRandExpected_program`: adaptive-adversary resizable lifting
  preserving exact live and peak packed frontiers.

## References

* [KuszmaulLiangZhou2026]
* [MitzenmacherUpfal2017]
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open Cslib.WordRAM.Multiword.Exact (divModRegs)
open Cslib.WordRAM.Resizable
open scoped ENNReal

/-! ## Section 1: Layout parameters, decoders, and compilers -/

/-- Capacity multiplier `2 * C + a + 1` passed to `compileCodeWithRand` and `compileRCodeWithRand`
so `oversampleCode (3 * C) a` and its full-width input/output copy windows fit in the multi-limb
scratch bank. -/
abbrev oversampleCap (C a : ℕ) : ℕ := 2 * C + a + 1

/-- Physical register count of `compileCodeRand isExact C a`. -/
abbrev randBidirRegs (r C a : ℕ) : ℕ := bidirRegs r (oversampleCap C a)

/-- Physical register count of `compileRCodeRand isExact C a`. -/
abbrev rRandBidirRegs (r C a : ℕ) : ℕ := rBidirRegs r (oversampleCap C a)

/-- Worst-case instruction count of `multiRandCode C a` when the first oversampling trial accepts
(adding `copyToScratch`, high-limb tail clearing, and `copyFromScratch`). -/
abbrev multiRandFirstTrySteps (C a : ℕ) : ℕ :=
  oversampleFirstTrySteps (3 * C) a + 15 * C + 9 * a + 11

/-- Expected instruction upper bound of `multiRandCode C a` for `1 ≤ a`. -/
abbrev multiRandExpectedSteps (C a : ℕ) : ℕ :=
  oversampleExpectedSteps (3 * C) a + 15 * C + 9 * a + 11

/-- Per-source-step first-try instruction dilation factor on the multi-limb path. -/
abbrev randMultiFirstTryFactor (C a maxBits : ℕ) : ℕ :=
  max (multiStepFactor (oversampleCap C a) maxBits) (multiRandFirstTrySteps C a)

/-- Per-source-step expected instruction dilation factor on the multi-limb path (`1 ≤ a`). -/
abbrev randMultiStepFactor (C a maxBits : ℕ) : ℕ :=
  max (multiStepFactor (oversampleCap C a) maxBits) (multiRandExpectedSteps C a)

/-- One-time dispatch and register-file conversion overhead on the growing (`w₁ ≤ w₂`) path. -/
abbrev randBidirOverhead (r C a : ℕ) : ℕ :=
  r * (13 * (3 * oversampleCap C a) + 25) + 3

/-- Decode a multi-limb target `Data (multiRegs r d)` back into a logical `Data r`, retaining
`tailMem` outside the packed active prefix `[0, S)`. -/
@[expose] def decodeMultiData (r d base S w₁ w₂ : ℕ) (tailMem : ℕ → ℕ)
    (tgt : Data (multiRegs r d)) : Data r :=
  ⟨fun i => value (radix w₂) tgt (multiLimbList r d i),
    fun a => if a < S then readWord base w₁ w₂ tgt.mem a else tailMem a⟩

/-- Disjoint set of halted fixed-memory target configurations decoding to logical state `y` under
`MultiRel`, agreeing with `srcMem` at addresses `≥ S` and preserving `tgtMem` strictly below
`base`. -/
@[expose] def bidirHaltedFiber (r C a base S w₁ w₂ : ℕ) (srcMem tgtMem : ℕ → ℕ) (y : Data r) :
    Set (RandCfg (randBidirRegs r C a)) :=
  {cfg | ∃ v d, cfg = .halted v d ∧
    MultiRel r (3 * oversampleCap C a) base S w₁ w₂ y (d.comap (Fin.castAdd r)) ∧
    (∀ addr, S ≤ addr → y.mem addr = srcMem addr) ∧
    ∀ addr < base, d.mem addr = tgtMem addr}

/-- Disjoint set of halted resizable target configurations decoding to logical state `y` under
`RMultiRel` (hence with live frontier `base + packedWords y.frontier w₁ w₂`) and preserving
`tgtMem` strictly below `base`. -/
@[expose] def rBidirHaltedFiber (r C a base w₁ w₂ : ℕ) (tgtMem : ℕ → ℕ) (y : RData r) :
    Set (RCfg (rRandBidirRegs r C a)) :=
  {cfg | ∃ v d, cfg = .halted v d ∧
    RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y
      (d.comap (rBidirMultiMap r (oversampleCap C a))) ∧
    ∀ addr < base, d.mem addr = tgtMem addr}

/-- Structural predicate asserting that `c : Code B r` contains no `Code.loopUntil` node. -/
@[expose] def IsLoopUntilFree {B : Basis} {r : ℕ} : Code B r → Prop
  | .skip | .op _ | .rand _ _ => True
  | .seq c₁ c₂ | .branch _ c₁ c₂ => IsLoopUntilFree c₁ ∧ IsLoopUntilFree c₂
  | .loop _ body => IsLoopUntilFree body
  | .loopUntil _ _ => False

private abbrev osInOff (C a : ℕ) : ℕ :=
  divModRegs (oversampleDigits (3 * C) a + 1) (3 * C + 1) + 3

private abbrev osOutOff (C a : ℕ) : ℕ :=
  divModRegs (oversampleDigits (3 * C) a + 1) (3 * C + 1) + 6 + 5 * (3 * C) + 9 * a

private abbrev osTailLen (C a : ℕ) : ℕ := 3 * C + 3 * a + 3

attribute [local wram_arith] oversampleCap osTailLen multiRandFirstTrySteps multiRandExpectedSteps
  multiStepFactor divModRegs

private theorem osInOff_le (C a : ℕ) :
    osInOff C a + 3 * oversampleCap C a ≤ 7 * (3 * oversampleCap C a) + 14 := by
  dsimp [osInOff, oversampleDigits, divModRegs, oversampleCap]
  omega

private theorem osRegs_le (C a : ℕ) :
    oversampleRegs (3 * C) a ≤ 7 * (3 * oversampleCap C a) + 14 := by
  dsimp [oversampleRegs, oversampleCap]
  omega

private theorem osTail_le (C a : ℕ) :
    osOutOff C a + 3 * C + osTailLen C a ≤ 7 * (3 * oversampleCap C a) + 14 := by
  dsimp [osOutOff, osTailLen, oversampleDigits, divModRegs, oversampleCap]
  omega

private theorem osOut_le (C a : ℕ) :
    osOutOff C a + 3 * oversampleCap C a ≤ 7 * (3 * oversampleCap C a) + 14 := by
  dsimp [osOutOff, oversampleDigits, divModRegs, oversampleCap]
  omega

private def clearScratchSlice {r d : ℕ} (start : ℕ) :
    (len : ℕ) → start + len ≤ 7 * d + 14 → Code .exact (multiRegs r d)
  | 0, _ => .skip
  | k + 1, h =>
    .seq (.op (.const (multiScratch r d ⟨start, by dsimp [multiScratchCount]; omega⟩) 0))
      (clearScratchSlice (start + 1) k (by omega))

private def singleRandCode (r : ℕ) (d s : Fin r) : Code .exact (singleRegs r) :=
  .rand (singleReg r d) (singleReg r s)

private def rSingleRandCode (r : ℕ) (d s : Fin r) : RCode .exact (rSingleRegs r) :=
  .rand (Fin.castAdd 3 (singleReg r d)) (Fin.castAdd 3 (singleReg r s))

/-- Scratch-embedded multi-limb uniform sampler over `Code .exact`: copies the `3 * C` active
limbs of logical register `s` into `oversampleCode (3 * C) a`, writes the sampled limbs back into
`d`, and zeroes the upper padding limbs of `d`. -/
def multiRandCode {r : ℕ} (C a : ℕ) (d s : Fin r) :
    Code .exact (multiRegs r (3 * oversampleCap C a)) :=
  let D := 3 * oversampleCap C a
  .seq (copyToScratch r D s (osInOff C a) (osInOff_le C a)) <|
  .seq ((oversampleCode (3 * C) a).rename
    (scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a))) <|
  .seq (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a)) <|
  copyFromScratch r D (osOutOff C a) (osOut_le C a) d

/-- Runtime-dispatched bidirectional randomized compiler for fixed-memory structured programs
`Code (wordBasis isExact) r` with width ratio bound `C` and oversampling exponent `a`. -/
def compileCodeRand (isExact : Bool) (C a : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (randBidirRegs r C a) :=
  compileCodeWithRand isExact (oversampleCap C a) (singleRandCode r) (multiRandCode C a) c

/-- Runtime-dispatched bidirectional randomized compiler for resizable structured programs
`RCode (wordBasis isExact) r` with width ratio bound `C` and oversampling exponent `a`. -/
def compileRCodeRand (isExact : Bool) (C a : ℕ) {r : ℕ} (c : RCode (wordBasis isExact) r) :
    RCode .exact (rRandBidirRegs r C a) :=
  compileRCodeWithRand isExact (oversampleCap C a) (rSingleRandCode r)
    (fun d s => (RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)) c

/-- Zero-extra-argument expected-time bidirectional randomized compiler for `Code` (`a = 1`). -/
def compileCodeRandExpected (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (randBidirRegs r C 1) :=
  compileCodeRand isExact C 1 c

/-- Zero-extra-argument expected-time bidirectional randomized compiler for `RCode` (`a = 1`). -/
def compileRCodeRandExpected (isExact : Bool) (C : ℕ) {r : ℕ} (c : RCode (wordBasis isExact) r) :
    RCode .exact (rRandBidirRegs r C 1) :=
  compileRCodeRand isExact C 1 c

/-- Zero-extra-argument zero-retry bidirectional compiler for `Code` with dyadic draws (`a = 0`). -/
def compileCodeRandPow2 (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (randBidirRegs r C 0) :=
  compileCodeRand isExact C 0 c

/-! ## Shared invariant, decoder, and PMF helpers -/

private theorem cap_mul_le {C a w₁ w₂ : ℕ} (hC : w₁ ≤ C * w₂) :
    w₁ ≤ oversampleCap C a * w₂ :=
  hC.trans (Nat.mul_le_mul_right w₂ (by dsimp [oversampleCap]; omega))

private theorem width_le_radix_three_mul {C w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    2 ^ w₁ ≤ radix w₂ ^ (3 * C) :=
  two_pow_le_radix_pow (hC.trans (by
    have hw : w₂ ≤ 3 * (w₂ / 2) := by omega
    calc C * w₂ ≤ C * (3 * (w₂ / 2)) := Nat.mul_le_mul_left C hw
      _ = 3 * C * (w₂ / 2) := by ring))

private theorem decodeSingle_eq {r base S w₁ w₂ : ℕ} {tailMem : ℕ → ℕ} {src : Data r}
    {tgt : Data (singleRegs r)} (hrel : SingleRel r base S w₁ w₂ src tgt)
    (htail : ∀ a, S ≤ a → src.mem a = tailMem a) :
    (⟨fun i => tgt.regs (singleReg r i),
      fun a => if a < S then readWord base w₁ w₂ tgt.mem a else tailMem a⟩ : Data r) = src := by
  ext i
  · exact hrel.reg_eq i
  · dsimp only
    split_ifs with hi
    · exact hrel.packed.read_eq i hi
    · exact (htail i (Nat.not_lt.mp hi)).symm

private theorem decodeMulti_eq {r d base S w₁ w₂ : ℕ} {tailMem : ℕ → ℕ} {src : Data r}
    {tgt : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src tgt)
    (htail : ∀ a, S ≤ a → src.mem a = tailMem a) :
    decodeMultiData r d base S w₁ w₂ tailMem tgt = src := by
  ext i
  · exact hrel.reg_eq i
  · dsimp only [decodeMultiData]
    split_ifs with hi
    · exact hrel.packed.read_eq i hi
    · exact (htail i (Nat.not_lt.mp hi)).symm

private theorem singleRel_set {r base S w₁ w₂ : ℕ} (hle : w₁ ≤ w₂) {src : Data r}
    {tgt : Data (singleRegs r)} (hrel : SingleRel r base S w₁ w₂ src tgt) (d : Fin r) {v : ℕ}
    (hv : Fits w₁ v) :
    SingleRel r base S w₁ w₂ (src.set d v) (tgt.set (singleReg r d) v) where
  tgt_bounded := hrel.tgt_bounded.set (hv.mono hle)
  src_regs_lt i := by
    rcases eq_or_ne i d with rfl | hne
    · simpa using hv
    · simpa [hne] using hrel.src_regs_lt i
  base_eq := by
    have hne : singleBaseReg r ≠ singleReg r d := by fin_index [singleBaseReg, singleReg]
    simpa [hne] using hrel.base_eq
  width_eq := by
    have hne : singleWidthReg r ≠ singleReg r d := by fin_index [singleWidthReg, singleReg]
    simpa [hne] using hrel.width_eq
  reg_eq i := by
    rcases eq_or_ne i d with rfl | hne
    · simp
    · have hne' : singleReg r i ≠ singleReg r d := by
        intro h
        exact hne (Fin.ext (by simpa [singleReg] using congrArg Fin.val h))
      simpa [hne, hne'] using hrel.reg_eq i
  packed := hrel.packed

private theorem multiRel_frame_ge {r d base S w₁ w₂ : ℕ} {src : Data r}
    {x y : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) (hyb : y.Bounded w₂)
    (hregs : ∀ j : Fin (multiRegs r d), j.val < r * d + 2 → y.regs j = x.regs j)
    (hmem : y.mem = x.mem) : MultiRel r d base S w₁ w₂ src y where
  tgt_bounded := hyb
  src_regs_lt := hrel.src_regs_lt
  base_eq := (hregs _ (by simp)).trans hrel.base_eq
  width_eq := (hregs _ (by simp)).trans hrel.width_eq
  limbs_bounded i j hj := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
    rw [hregs _ (Nat.lt_trans (multiLimb_lt r d i k) (by omega))]
    exact hrel.limbs_bounded i _ hj
  reg_eq i := (value_congr fun j hj => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
    exact hregs _ (Nat.lt_trans (multiLimb_lt r d i k) (by omega))).trans (hrel.reg_eq i)
  packed := hmem ▸ hrel.packed

private theorem execRandBounded_mem_tail {B : Basis} {r w S : ℕ} {c : Code B r} {src : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w S c src m) :
    ∀ z ∈ m.support, ∀ a, S ≤ a → z.1.mem a = src.mem a := by
  induction h with
  | skip | loop_exit _ | loopUntil_exit _ =>
    intro z hz a _
    supp_cases hz
    rfl
  | @op o x₀ y₀ hb ho =>
    intro z hz a ha
    supp_cases hz
    cases o with
    | const _ _ | copy _ _ | load _ _ =>
      simp only [Op.eval, Data.put] at ho
      try split_ifs at ho
      cases ho
      rfl
    | alu g d args =>
      simp only [Op.eval, Data.put, Option.bind_eq_bind] at ho
      cases h : B.interp w g (x₀.regs ∘ args) with
      | none => simp [h] at ho
      | some v => simp only [h, Option.bind_some] at ho; split_ifs at ho; cases ho; rfl
    | store addr srcR =>
      simp only [Op.eval, Op.BoundedAccess] at hb ho
      cases ho
      exact Function.update_of_ne (by omega) _ _
  | rand _ =>
    intro z hz a _
    supp_cases hz
    rfl
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    intro z hz a ha
    supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    exact (ih₂ z₁ hz₁ z₂ hz₂ a ha).trans (ih₁ z₁ hz₁ a ha)
  | branch_pos _ _ ih | branch_neg _ _ ih =>
    intro z hz a ha
    supp_cases hz with ⟨z₀, hz₀, rfl⟩
    exact ih z₀ hz₀ a ha

private theorem clearScratchSlice_exec {r d w₂ L start len : ℕ} (h : start + len ≤ 7 * d + 14)
    (x : Data (multiRegs r d)) :
    ∃ y, ExecBounded w₂ L (clearScratchSlice start len h) x y len ∧ y.mem = x.mem ∧
      (∀ j : Fin (multiRegs r d),
        r * d + 4 + start ≤ j.val → j.val < r * d + 4 + start + len → y.regs j = 0) ∧
      ∀ j : Fin (multiRegs r d),
        j.val < r * d + 4 + start ∨ r * d + 4 + start + len ≤ j.val → y.regs j = x.regs j := by
  induction len generalizing start x with
  | zero => exact ⟨x, ⟨0, le_rfl, .skip⟩, rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    let slot : Fin (multiRegs r d) := multiScratch r d ⟨start, by dsimp [multiScratchCount]; omega⟩
    obtain ⟨y, ⟨ny, hny, hey⟩, hym, hy0, hyf⟩ := ih (start := start + 1) (by omega) (x.set slot 0)
    refine ⟨y, ⟨1 + ny, by omega,
        .seq (.of_exec_regOnly trivial (.op (Data.put_of_fits (fits_zero w₂)))) hey⟩,
      hym, fun j h1 h2 => ?_, fun j hj => ?_⟩
    · rcases eq_or_lt_of_le h1 with hj | hj
      · rw [hyf j (Or.inl (by omega))]
        have : j = slot := Fin.ext hj.symm
        simp [this]
      · exact hy0 j (by omega) (by omega)
    · rw [hyf j (by omega)]
      have hne : j ≠ slot := fun he => by
        have := congrArg Fin.val he
        dsimp [slot, multiScratch] at this
        omega
      simp [hne]

private theorem data_bounded_extend {m n w : ℕ} {f : Fin m → Fin n} (hf : f.Injective)
    {u : Data m} {x : Data n} (hu : u.Bounded w) (hx : x.Bounded w) :
    (u.extend f x).Bounded w :=
  ⟨fun j => by
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      simpa [Data.extend, hf.extend_apply] using hu.1 i
    · simpa [Data.extend, Function.extend_apply' _ _ _ hj] using hx.1 j, hu.2⟩

private theorem execBounded_bounded {B : Basis} {n w L T : ℕ} {c : Code B n} {x y : Data n}
    (h : ExecBounded w L c x y T) (hx : x.Bounded w) : y.Bounded w := by
  obtain ⟨_, -, he⟩ := h
  exact he.toExec.bounded hx

private theorem multiRel_extend_scratch' {r d m base S w₁ w₂ : ℕ} (hm : m ≤ 7 * d + 14)
    {src : Data r} {x : Data (multiRegs r d)} {u : Data m}
    (hrel : MultiRel r d base S w₁ w₂ src x) (hub : u.Bounded w₂) (hmem : u.mem = x.mem) :
    MultiRel r d base S w₁ w₂ src (u.extend (scratchEmbed r d m hm) x) :=
  multiRel_frame_ge hrel
    (data_bounded_extend (scratchEmbed_injective r d m hm) hub hrel.tgt_bounded)
    (fun j hj => Function.extend_apply' u.regs x.regs j fun ⟨k, hk⟩ => by
      have hv := congrArg Fin.val hk
      dsimp [scratchEmbed] at hv
      omega) hmem

private theorem rMultiRel_unique {r d base w₁ w₂ : ℕ} {y₁ y₂ : RData r}
    {t : RData (rMultiRegs r d)}
    (h₁ : RMultiRel r d base w₁ w₂ y₁ t) (h₂ : RMultiRel r d base w₁ w₂ y₂ t) : y₁ = y₂ := by
  have hfr : y₁.frontier = y₂.frontier := h₁.size_eq.symm.trans h₂.size_eq
  ext i
  · exact (h₁.data_rel.reg_eq i).symm.trans (h₂.data_rel.reg_eq i)
  · by_cases hi : i < y₁.frontier
    · exact (h₁.data_rel.packed.read_eq i hi).symm.trans (h₂.data_rel.packed.read_eq i (hfr ▸ hi))
    · exact (h₁.src_bounded.2.2 i (Nat.not_lt.mp hi)).trans
        (h₂.src_bounded.2.2 i (hfr ▸ Nat.not_lt.mp hi)).symm
  · exact hfr

private theorem iSup_disjoint_fiber_eq {α β : Type*} (μ : PMF α) (ν : ℕ → PMF β)
    (fib : α → Set β) (all : Set β)
    (hmono : ∀ a, Monotone fun t => (ν t).toOuterMeasure (fib a))
    (hsub : ∀ a, fib a ⊆ all) (hdisj : Pairwise fun a₁ a₂ => Disjoint (fib a₁) (fib a₂))
    (hle : ∀ a, μ a ≤ ⨆ t, (ν t).toOuterMeasure (fib a)) :
    (⨆ t, (ν t).toOuterMeasure all) = 1 ∧
      ∀ a, (⨆ t, (ν t).toOuterMeasure (fib a)) = μ a := by
  have hsum_t (t : ℕ) :
      (∑' a, (ν t).toOuterMeasure (fib a)) ≤ (ν t).toOuterMeasure all := by
    have hunion : (⋃ a, fib a) ⊆ all := Set.iUnion_subset hsub
    refine le_trans ?_ ((ν t).toOuterMeasure.mono hunion)
    have hmem_ind : ∀ s : Set β, (ν t).toOuterMeasure s = ∑' b, s.indicator (ν t) b := fun s =>
      PMF.toOuterMeasure_apply (ν t) s
    change (∑' a, (ν t).toOuterMeasure (fib a)) ≤ (ν t).toOuterMeasure (⋃ a, fib a)
    simp_rw [hmem_ind]
    rw [tsum_comm]
    refine tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ ⋃ a, fib a
    · obtain ⟨a₀, ha₀⟩ := Set.mem_iUnion.mp hb
      rw [Set.indicator_of_mem hb, tsum_eq_single a₀]
      · rw [Set.indicator_of_mem ha₀]
      · intro a hne
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) ha₀) _
    · rw [Set.indicator_of_notMem hb]
      exact le_of_eq (tsum_eq_zero_iff.mpr fun a =>
        Set.indicator_of_notMem (fun ha => hb (Set.mem_iUnion.mpr ⟨a, ha⟩)) _)
  have hsum_le : (∑' a, ⨆ t, (ν t).toOuterMeasure (fib a)) ≤ ⨆ t, (ν t).toOuterMeasure all := by
    rw [ENNReal.tsum_iSup_of_monotone hmono]
    exact iSup_le fun t => (hsum_t t).trans (le_iSup (fun k => (ν k).toOuterMeasure all) t)
  have hall_eq : (⨆ t, (ν t).toOuterMeasure all) = 1 :=
    le_antisymm (iSup_le fun t => Cslib.Probability.PMF.toOuterMeasure_le_one (ν t) all)
      ((μ.tsum_coe ▸ tsum_le_tsum hle).trans hsum_le)
  have hzero : (∑' a, ((⨆ t, (ν t).toOuterMeasure (fib a)) - μ a)) = 0 := by
    refine nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp ?_)
    rw [← μ.tsum_coe, ← tsum_add, μ.tsum_coe, add_zero,
      tsum_congr fun a => add_tsub_cancel_of_le (hle a)]
    exact hsum_le.trans_eq hall_eq
  exact ⟨hall_eq, fun a => le_antisymm (tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp hzero a))
      (hle a)⟩

private theorem randMultiStepFactor_ge_cond (C a maxBits : ℕ) :
    6 * (3 * oversampleCap C a) + 7 ≤ randMultiStepFactor C a maxBits := by
  have h1 : multiStepFactor (oversampleCap C a) maxBits ≤ randMultiStepFactor C a maxBits :=
    le_max_left _ _
  have : 6 * (3 * oversampleCap C a) + 7 ≤ multiStepFactor (oversampleCap C a) maxBits := by
    wram_omega
  exact this.trans h1

private theorem randMultiFirstTryFactor_ge_cond (C a maxBits : ℕ) :
    6 * (3 * oversampleCap C a) + 7 ≤ randMultiFirstTryFactor C a maxBits := by
  have h1 : multiStepFactor (oversampleCap C a) maxBits ≤ randMultiFirstTryFactor C a maxBits :=
    le_max_left _ _
  have : 6 * (3 * oversampleCap C a) + 7 ≤ multiStepFactor (oversampleCap C a) maxBits := by
    wram_omega
  exact this.trans h1

/-! ## Section 2: Multi-limb register-embedded oversampling (`multiRandCode`) -/

private theorem multiRand_prepare {r C a base S w₁ w₂ L : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (s : Fin r) {src : Data r} {x : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x) :
    let D := 3 * oversampleCap C a
    let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
    ∃ y, ExecBounded w₂ L (copyToScratch r D s (osInOff C a) (osInOff_le C a)) x y (D + 1) ∧
      y.mem = x.mem ∧ MultiRel r D base S w₁ w₂ src y ∧
      Bounded (radix w₂) (y.comap emb) (oversampleIn (3 * C) a) ∧
      value (radix w₂) (y.comap emb) (oversampleIn (3 * C) a) = src.regs s := by
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  obtain ⟨y, hy, hym, hmap, hframe⟩ := copyToScratch_exec (L := L) (osInOff_le C a) s x
  have hrel_y : MultiRel r D base S w₁ w₂ src y :=
    multiRel_frame_ge hrel (execBounded_bounded hy hrel.tgt_bounded)
      (fun j hj => hframe j (Or.inl (by
        dsimp only [D] at hj
        dsimp only [osInOff, divModRegs, oversampleDigits]
        omega))) hym
  have htake_eq : (oversampleIn (3 * C) a).map (y.comap emb).regs =
      ((multiLimbList r D s).map x.regs).take (3 * C) := by
    rw [← hmap]
    apply List.ext_getElem (by dsimp only [D, oversampleCap]; simp; omega)
    intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn, Data.comap, Function.comp,
      emb, scratchEmbed, scratchSlice, oversampleIn, osInOff]
    congr 1; apply Fin.ext; dsimp only [D]; omega
  have hbd_all : ∀ v ∈ (multiLimbList r D s).map x.regs, v < radix w₂ :=
    List.forall_mem_map.mpr (hrel.limbs_bounded s)
  have hbd_in : Bounded (radix w₂) (y.comap emb) (oversampleIn (3 * C) a) := by
    intro j hj
    have hm : (y.comap emb).regs j ∈ ((multiLimbList r D s).map x.regs).take (3 * C) :=
      htake_eq ▸ List.mem_map_of_mem hj
    exact hbd_all _ (List.mem_of_mem_take hm)
  have hsplit := List.take_append_drop (3 * C) ((multiLimbList r D s).map x.regs)
  have hval_all : Nat.ofDigits (radix w₂) ((multiLimbList r D s).map x.regs) = src.regs s :=
    hrel.reg_eq s
  rw [← hsplit, Nat.ofDigits_append,
    List.length_take_of_le (by dsimp [D, oversampleCap]; simp; omega)] at hval_all
  have hlt : src.regs s < radix w₂ ^ (3 * C) :=
    lt_of_lt_of_le (hrel.src_regs_lt s) (width_le_radix_three_mul hw₂ hC)
  have hdrop0 : Nat.ofDigits (radix w₂) (((multiLimbList r D s).map x.regs).drop (3 * C)) = 0 := by
    by_contra hne
    have hpos : 1 ≤ Nat.ofDigits (radix w₂) (((multiLimbList r D s).map x.regs).drop (3 * C)) :=
      Nat.pos_of_ne_zero hne
    have hpow := Nat.mul_le_mul_left (radix w₂ ^ (3 * C)) hpos
    omega
  refine ⟨y, hy, hym, hrel_y, hbd_in, ?_⟩
  change Nat.ofDigits (radix w₂) ((oversampleIn (3 * C) a).map (y.comap emb).regs) = src.regs s
  rw [htake_eq]
  rw [hdrop0, mul_zero, add_zero] at hval_all
  exact hval_all

private theorem multiRand_finish {r C a base S w₁ w₂ L : ℕ} (d s : Fin r)
    {src : Data r} {y : Data (multiRegs r (3 * oversampleCap C a))}
    {u : Data (oversampleRegs (3 * C) a)}
    (hrel_y : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src y)
    (hin_val : value (radix w₂) (y.comap (scratchEmbed r (3 * oversampleCap C a)
      (oversampleRegs (3 * C) a) (osRegs_le C a))) (oversampleIn (3 * C) a) = src.regs s)
    (hpost : OversamplePost (3 * C) a w₂ (y.comap (scratchEmbed r (3 * oversampleCap C a)
      (oversampleRegs (3 * C) a) (osRegs_le C a))) u) :
    let D := 3 * oversampleCap C a
    let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
    let v := value (radix w₂) u (oversampleOut (3 * C) a)
    ∃ z, ExecBounded w₂ L
        (.seq (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a))
          (copyFromScratch r D (osOutOff C a) (osOut_le C a) d))
        (u.extend emb y) z (osTailLen C a + (D + 1)) ∧
      MultiRel r D base S w₁ w₂ (src.set d v) z ∧ z.mem = y.mem ∧ v ≤ src.regs s := by
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let v := value (radix w₂) u (oversampleOut (3 * C) a)
  obtain ⟨hub, hum, -, hob, hvle⟩ := hpost
  rw [hin_val] at hvle
  have hrel_u : MultiRel r D base S w₁ w₂ src (u.extend emb y) :=
    multiRel_extend_scratch' (osRegs_le C a) hrel_y hub hum
  obtain ⟨y₂, hy₂, hym₂, hy20, hy2f⟩ := clearScratchSlice_exec (r := r) (d := D) (w₂ := w₂)
    (L := L) (osTail_le C a) (u.extend emb y)
  have hrel_2 : MultiRel r D base S w₁ w₂ src y₂ :=
    multiRel_frame_ge hrel_u (execBounded_bounded hy₂ hrel_u.tgt_bounded)
      (fun j hj => hy2f j (Or.inl (by
        dsimp only [D, osOutOff, divModRegs, oversampleDigits] at hj ⊢
        omega))) hym₂
  have hslice_take : ((List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))).map
      y₂.regs).take (3 * C) = (oversampleOut (3 * C) a).map u.regs := by
    apply List.ext_getElem (by dsimp [D, oversampleCap]; simp; omega)
    intro i hi₁ hi₂
    have hi : i < 3 * C := by simpa using hi₂
    have hj := hy2f (scratchSlice r D (osOutOff C a) D (osOut_le C a)
      ⟨i, by dsimp [D, oversampleCap]; omega⟩) (Or.inl (by dsimp [scratchSlice]; omega))
    have hext := extend_slice_map (r := r) (d := D) (osRegs_le C a)
      (off := osOutOff C a) (len := 3 * C) (by
        dsimp [osOutOff, oversampleRegs, oversampleDigits, divModRegs]; omega) u y
    have hgi := congrArg (fun l => l[i]?) hext
    simp only [List.getElem?_map, List.getElem?_ofFn, hi, ↓reduceDIte, Option.map_some,
      Option.some.injEq] at hgi
    simp only [List.getElem_take, List.getElem_map, List.getElem_ofFn, oversampleOut]
    exact hj.trans hgi
  have hslice_drop : ∀ w ∈ ((List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))).map
      y₂.regs).drop (3 * C), w = 0 := by
    intro val hval
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hval
    simp only [List.getElem_drop, List.getElem_map, List.getElem_ofFn, scratchSlice]
    simp only [List.length_drop, List.length_map, List.length_ofFn] at hi
    exact hy20 _ (by simp; omega) (by
      dsimp only [osTailLen, D, oversampleCap] at hi ⊢
      omega)
  have hsp := List.take_append_drop (3 * C)
    ((List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))).map y₂.regs)
  have hbd_out : Bounded (radix w₂) y₂
      (List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))) := by
    intro j hj
    have hm : y₂.regs j ∈ _ ++ _ := hsp.symm ▸ List.mem_map_of_mem hj
    rcases List.mem_append.mp hm with h1 | h2
    · rw [hslice_take] at h1
      obtain ⟨k, hk, hku⟩ := List.mem_map.mp h1
      exact hku ▸ hob k hk
    · rw [hslice_drop _ h2]
      exact Nat.two_pow_pos _
  have hof0 : ∀ l : List ℕ, (∀ w ∈ l, w = 0) → Nat.ofDigits (radix w₂) l = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons hd tl ihl =>
      rw [Nat.ofDigits_cons, hl hd List.mem_cons_self,
        ihl fun b hb => hl b (List.mem_cons_of_mem hd hb)]
      simp
  have hval_out : value (radix w₂) y₂
      (List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))) = v := by
    rw [value, ← hsp, Nat.ofDigits_append, hslice_take, hof0 _ hslice_drop, mul_zero, add_zero]
    rfl
  obtain ⟨z, hz, hrel_z, hzm⟩ := copyFromScratch_exec (L := L) (osOut_le C a) hrel_2 d
    ((hrel_y.src_regs_lt s).of_le hvle) hbd_out hval_out
  exact ⟨z, hy₂.seq hz, hrel_z, hzm.trans (hym₂.trans hum), hvle⟩

private theorem mem_supp_bind {α β : Type*} {p : PMF α} {f : α → PMF β} {a : α} {b : β}
    (ha : a ∈ p.support) (hb : b ∈ (f a).support) : b ∈ (p.bind f).support :=
  (PMF.mem_support_iff _ _).mpr <| by
    rw [PMF.bind_apply]
    intro h0
    exact mul_ne_zero ((PMF.mem_support_iff _ _).mp ha) ((PMF.mem_support_iff _ _).mp hb)
      (tsum_eq_zero_iff.mp h0 a)

private theorem data_bounded_comap {m n w : ℕ} {x : Data n} (hx : x.Bounded w) (f : Fin m → Fin n) :
    (x.comap f).Bounded w :=
  ⟨fun i => hx.1 (f i), hx.2⟩

private theorem multiRand_decode_out {r C a base S w₁ w₂ L : ℕ} (d s : Fin r)
    {src : Data r} {y : Data (multiRegs r (3 * oversampleCap C a))}
    {u : Data (oversampleRegs (3 * C) a)}
    (hrel_y : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src y)
    (hin_val : value (radix w₂) (y.comap (scratchEmbed r (3 * oversampleCap C a)
      (oversampleRegs (3 * C) a) (osRegs_le C a))) (oversampleIn (3 * C) a) = src.regs s)
    (hpost : OversamplePost (3 * C) a w₂ (y.comap (scratchEmbed r (3 * oversampleCap C a)
      (oversampleRegs (3 * C) a) (osRegs_le C a))) u) :
    let D := 3 * oversampleCap C a
    let z := (multiRand_finish (L := L) d s hrel_y hin_val hpost).choose
    decodeMultiData r D base S w₁ w₂ src.mem z =
      src.set d (oversampleOutFin (3 * C) a w₂ (src.regs s) u).val := by
  have hsp := (multiRand_finish (L := L) d s hrel_y hin_val hpost).choose_spec
  have hmod : value (radix w₂) u (oversampleOut (3 * C) a) % (src.regs s + 1) =
      value (radix w₂) u (oversampleOut (3 * C) a) :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hin_val ▸ hpost.2.2.2.2))
  dsimp only
  have hd := decodeMulti_eq hsp.2.1 (tailMem := src.mem) (fun _ _ => rfl)
  rw [hd]
  exact congrArg (src.set d) hmod.symm

/-- Zero-retry worst-case specification of `multiRandCode C a d s` at any memory bound `L` when
`src.regs s + 1 = 2 ^ t` (valid for every `a : ℕ`, including `a = 0`). -/
theorem multiRandCode_execRandBounded_two_pow {r C a base S w₁ w₂ t L : ℕ} (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r}
    {x : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x)
    (hpow : src.regs s + 1 = 2 ^ t) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    ∃ m, ExecRandBounded w₂ L (multiRandCode C a d s) x m ∧
      m.IsQueryBounded (oversampleDigits (3 * C) a) ∧
      (∀ z ∈ m.support, z.2 ≤ multiRandFirstTrySteps C a ∧ z.1.mem = x.mem ∧
        ∃ k : Fin (b + 1), MultiRel r D base S w₁ w₂ (src.set d k.val) z.1) ∧
      (Prod.fst <$> m).eval.map (decodeMultiData r D base S w₁ w₂ src.mem) =
        (ProbComp.unifFin b).eval.map fun k => src.set d k.val := by
  classical
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  have hinj := scratchEmbed_injective r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let b := src.regs s
  obtain ⟨y, ⟨ny, hny, hey⟩, hym, hrel_y, hbd_in, hin_val⟩ :=
    multiRand_prepare (L := L) hw₂ hC s hrel
  obtain ⟨m_os, hmos, hqos, hsup_os, hlaw_os⟩ := oversampleCode_execRandBounded_two_pow (d := 3 * C)
    (a := a) (L := L) hw₂ (data_bounded_comap hrel_y.tgt_bounded emb) hbd_in
    ((congrArg (· + 1) hin_val).trans hpow)
  let pick (w : Data (multiRegs r D)) : ProbComp (Data (multiRegs r D) × ℕ) :=
    if h : OversamplePost (3 * C) a w₂ (y.comap emb) (w.comap emb) then
      let hc := multiRand_finish (L := L) d s hrel_y hin_val h
      pure (hc.choose, hc.choose_spec.1.choose)
    else pure (w, 0)
  have hpick {u} (hu : OversamplePost (3 * C) a w₂ (y.comap emb) u) :
      pick (u.extend emb y) =
        pure ((multiRand_finish (L := L) d s hrel_y hin_val hu).choose,
          (multiRand_finish (L := L) d s hrel_y hin_val hu).choose_spec.1.choose) := by
    dsimp only [pick]
    simp only [show (u.extend emb y).comap emb = u from Data.comap_extend hinj u y, hu, ↓reduceDIte]
  have hmid := ExecRandBounded.seq (hmos.rename hinj) (m₂ := pick) fun w hw => by
    supp_cases hw with ⟨u, hu, rfl⟩
    rw [hpick (hsup_os u hu).2]
    exact ExecRandBounded.of_execBoundedExact
      (multiRand_finish (L := L) d s hrel_y hin_val (hsup_os u hu).2).choose_spec.1.choose_spec.2
  let m_mid : ProbComp (Data (multiRegs r D) × ℕ) := do
    let z₁ ← (fun z : Data (oversampleRegs (3 * C) a) × ℕ => (z.1.extend emb y, z.2)) <$> m_os
    let z₂ ← pick z₁.1
    pure (z₂.1, z₁.2 + z₂.2)
  have hfull : ExecRandBounded w₂ L (multiRandCode C a d s) x
      (do let z₁ ← (pure (y, ny) : ProbComp _); let z₂ ← m_mid; pure (z₂.1, z₁.2 + z₂.2)) :=
    ExecRandBounded.seq (ExecRandBounded.of_execBoundedExact hey) (m₂ := fun _ => m_mid)
      fun w hw => by supp_cases hw; exact hmid
  refine ⟨_, hfull, ?_, fun z hz => ?_, ?_⟩
  · have hqmid : m_mid.IsQueryBounded (oversampleDigits (3 * C) a) := by
      have h1 : OracleComp.IsQueryBounded
          ((fun z : Data (oversampleRegs (3 * C) a) × ℕ => (z.1.extend emb y, z.2)) <$> m_os)
          (oversampleDigits (3 * C) a) := (OracleComp.isCostBounded_map_iff _ _ _).mpr hqos
      have h2 : ∀ z₁ : Data (multiRegs r D) × ℕ,
          OracleComp.IsQueryBounded (do let z₂ ← pick z₁.1; pure (z₂.1, z₁.2 + z₂.2)) 0 := by
        intro z₁
        have hpq : OracleComp.IsQueryBounded (pick z₁.1) 0 := by
          dsimp only [pick]; split_ifs <;> exact .pure _ 0
        exact hpq.bind fun z₂ => .pure (z₂.1, z₁.2 + z₂.2) 0
      simpa only [Nat.add_zero] using h1.bind h2
    have h0 : OracleComp.IsQueryBounded (pure (y, ny) : ProbComp (Data (multiRegs r D) × ℕ)) 0 :=
      .pure _ 0
    have h3 : ∀ z₁ : Data (multiRegs r D) × ℕ,
        OracleComp.IsQueryBounded (do let z₂ ← m_mid; pure (z₂.1, z₁.2 + z₂.2))
          (oversampleDigits (3 * C) a) := fun z₁ => by
      simpa only [Nat.add_zero] using hqmid.bind fun z₂ => .pure (z₂.1, z₁.2 + z₂.2) 0
    simpa only [Nat.zero_add] using h0.bind h3
  · supp_cases hz [m_mid] with ⟨z₂, ⟨z₁, ⟨u, hu, rfl⟩, z₃, hz₃, rfl⟩, rfl⟩
    rw [hpick (hsup_os u hu).2] at hz₃
    supp_cases hz₃
    have hsp := (multiRand_finish (L := L) d s hrel_y hin_val (hsup_os u hu).2).choose_spec
    have hnt := hsp.1.choose_spec.1
    have hut := (hsup_os u hu).1
    refine ⟨?_, hsp.2.2.1.trans hym, ⟨_, Nat.lt_succ_of_le hsp.2.2.2⟩, hsp.2.1⟩
    wram_omega
  · have hlaw' : (Prod.fst <$> m_os).eval.map (oversampleOutFin (3 * C) a w₂ b) =
        (ProbComp.unifFin b).eval := by
      dsimp only [b]
      rw [← hin_val]
      exact hlaw_os
    rw [← hlaw', PMF.map_comp]
    simp only [m_mid, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    rw [ProbComp.support_eval] at hu
    simp only [hpick (hsup_os u hu).2, ProbComp.eval_pure, PMF.pure_bind]
    exact congrArg PMF.pure (multiRand_decode_out (L := L) d s hrel_y hin_val (hsup_os u hu).2)

/-- Exact zero-bias fixed-memory distributional specification of `multiRandCode C a d s` for
`2 ≤ w₂` and `1 ≤ a`. -/
theorem multiRandCode_execCodeDist {r C a base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r}
    {x : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    ∃ μ, ExecCodeDist w₂ (multiRandCode C a d s) x μ (multiRandExpectedSteps C a) ∧
      (∀ z ∈ μ.support, z.mem = x.mem ∧
        ∃ k : Fin (b + 1), MultiRel r D base S w₁ w₂ (src.set d k.val) z) ∧
      μ.map (decodeMultiData r D base S w₁ w₂ src.mem) =
        (ProbComp.unifFin b).eval.map fun k => src.set d k.val := by
  classical
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  have hinj := scratchEmbed_injective r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let b := src.regs s
  obtain ⟨y, ⟨ny, hny, hey⟩, hym, hrel_y, hbd_in, hin_val⟩ :=
    multiRand_prepare (L := 0) hw₂ hC s hrel
  obtain ⟨μ_os, hmos, hsup_os, hlaw_os⟩ := oversampleCode_execCodeDist (d := 3 * C) (a := a) hw₂ ha
    (data_bounded_comap hrel_y.tgt_bounded emb) hbd_in
  let pick (w : Data (multiRegs r D)) : Data (multiRegs r D) :=
    if h : OversamplePost (3 * C) a w₂ (y.comap emb) (w.comap emb) then
      (multiRand_finish (L := 0) d s hrel_y hin_val h).choose
    else w
  have hpick {u} (hu : OversamplePost (3 * C) a w₂ (y.comap emb) u) :
      pick (u.extend emb y) = (multiRand_finish (L := 0) d s hrel_y hin_val hu).choose := by
    dsimp only [pick]
    simp only [show (u.extend emb y).comap emb = u from Data.comap_extend hinj u y, hu, ↓reduceDIte]
  have hmid := (hmos.rename hinj).seq_const (μ₂ := fun w => PMF.pure (pick w))
    (T₂ := fun _ => ((osTailLen C a + (D + 1) : ℕ) : ℝ≥0∞))
    (B₂ := ((osTailLen C a + (D + 1) : ℕ) : ℝ≥0∞))
    (fun w hw => by
      supp_cases hw with ⟨u, hu, rfl⟩
      rw [hpick (hsup_os u hu)]
      obtain ⟨ns, hns, hes⟩ := (multiRand_finish (L := 0) d s hrel_y hin_val
        (hsup_os u hu)).choose_spec.1
      exact ExecCodeDist.of_execWithin ⟨ns, hns, hes.toExec⟩)
    (fun _ _ => le_rfl)
  have hfull := ((ExecCodeDist.of_execWithin ⟨ny, hny, hey.toExec⟩).seq_pure hmid).mono
    (T' := (multiRandExpectedSteps C a : ℝ≥0∞)) (by
      have hle : D + 1 + (oversampleExpectedSteps (3 * C) a + (osTailLen C a + (D + 1))) =
          multiRandExpectedSteps C a := by
        wram_omega
      exact_mod_cast hle.le)
  refine ⟨_, hfull, fun z hz => ?_, ?_⟩
  · supp_cases hz with ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    rw [hpick (hsup_os u hu)]
    have hsp := (multiRand_finish (L := 0) d s hrel_y hin_val (hsup_os u hu)).choose_spec
    exact ⟨hsp.2.2.1.trans hym, ⟨_, Nat.lt_succ_of_le hsp.2.2.2⟩, hsp.2.1⟩
  · have hlaw' : μ_os.map (oversampleOutFin (3 * C) a w₂ b) = (ProbComp.unifFin b).eval := by
      dsimp only [b]; rw [← hin_val]; exact hlaw_os
    rw [← hlaw', PMF.map_comp, PMF.map_bind, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    dsimp only [Function.comp_def]
    rw [hpick (hsup_os u hu), PMF.pure_map]
    exact congrArg PMF.pure (multiRand_decode_out (L := 0) d s hrel_y hin_val (hsup_os u hu))

private noncomputable def liftRData {m n : ℕ} (f : Fin m → Fin n) (zeroMem : Bool) (x : RData n)
    (u : RData m) : RData n :=
  ⟨(u.toData.extend f x.toData).regs, if zeroMem then x.mem else u.mem, x.frontier⟩

private theorem evalResizable_liftRData {B : Basis} {m n w : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) (zeroMem : Bool) (x : RData n) {o : Op B m} {u v : RData m}
    (hu : if zeroMem then u.frontier = 0 else u.frontier = x.frontier)
    (he : evalResizable w o u = some v) :
    v.frontier = u.frontier ∧ (zeroMem → v.mem = u.mem) ∧
      evalResizable w (o.rename f) (liftRData f zeroMem x u) = some (liftRData f zeroMem x v) := by
  cases zeroMem with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, true_and] at hu ⊢
    have hfr : v.frontier = u.frontier := by
      cases o with
      | const _ _ | copy _ _ | load _ _ | store _ _ =>
        simp only [evalResizable, RData.put] at he
        try split_ifs at he
        cases he
        rfl
      | alu g d args =>
        simp only [evalResizable, RData.put] at he
        cases h : B.interp w g (u.regs ∘ args) with
        | none => simp [h] at he
        | some val =>
          simp only [h, Option.bind_eq_bind, Option.bind_some] at he
          split_ifs at he
          cases he
          rfl
    have hlu : liftRData f false x u = u.extend f x := RData.ext rfl rfl hu.symm
    have hlv : liftRData f false x v = v.extend f x := RData.ext rfl rfl (hfr.trans hu).symm
    refine ⟨hfr, ?_⟩
    rw [hlu, hlv, evalResizable_rename hf, RData.comap_extend hf, he]
    simp only [Option.map_some, Option.some.injEq]
    exact RData.ext (funext fun j => by
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hj
        simp [RData.extend, Data.extend, hf.extend_apply]
      · simp [RData.extend, Data.extend, Function.extend_apply' _ _ _ hj]) rfl rfl
  | true =>
    simp only [↓reduceIte, forall_const] at hu ⊢
    have hput {d : Fin m} {val : ℕ} (hp : u.put w d val = some v) :
        v.frontier = u.frontier ∧ v.mem = u.mem ∧
          (liftRData f true x u).put w (f d) val = some (liftRData f true x v) := by
      simp only [RData.put] at hp ⊢
      split_ifs at hp with hfit
      cases hp
      refine ⟨rfl, rfl, by
        simp only [hfit, ↓reduceIte]
        exact congrArg some (RData.ext (by
          simpa [liftRData] using congrArg Data.regs
            (Data.extend_set hf u.toData x.toData d val).symm) rfl rfl)⟩
    cases o with
    | const _ _ => exact hput he
    | copy d s =>
      cases he
      have hs : (Data.extend f u.toData x.toData).regs (f s) = u.regs s := hf.extend_apply _ _ s
      refine ⟨rfl, rfl, congrArg some (RData.ext ?_ rfl rfl)⟩
      simpa [liftRData, hs] using
        congrArg Data.regs (Data.extend_set hf u.toData x.toData d (u.regs s)).symm
    | alu g d args =>
      simp only [Op.rename, evalResizable] at he ⊢
      rw [show (liftRData f true x u).regs ∘ (f ∘ args) = u.regs ∘ args from
        funext fun i => hf.extend_apply u.regs x.regs (args i)]
      cases h : B.interp w g (u.regs ∘ args) with
      | none => simp [h] at he
      | some val =>
        simp only [h] at he ⊢
        exact hput he
    | load _ _ | store _ _ => simp [evalResizable, hu] at he

private theorem cond_holds_liftRData_aux {m n : ℕ} {f : Fin m → Fin n} (hf : f.Injective)
    (zeroMem : Bool) (x : RData n) (cond : Cond m) (u : RData m) :
    (cond.rename f).Holds (liftRData f zeroMem x u).toData ↔ cond.Holds u.toData := by
  cases cond <;> simp [Cond.rename, Cond.Holds, liftRData, Data.extend, hf.extend_apply]

private theorem rDemonicExec_lift_ofCode {B : Basis} {m n w L₀ T : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) (zeroMem : Bool) (x : RData n) {c : Code B m} {u : RData m}
    {P : RData m → Prop} (hL₀ : if zeroMem then L₀ = 0 else L₀ = x.frontier)
    (hu : if zeroMem then u.frontier = 0 else u.frontier = x.frontier)
    (h : RDemonicExec w L₀ (RCode.ofCode c) u T P) :
    RDemonicExec w x.frontier (RCode.ofCode (c.rename f)) (liftRData f zeroMem x u) T
      fun z => ∃ v, P v ∧ z = liftRData f zeroMem x v ∧
        (if zeroMem then v.frontier = 0 ∧ v.mem = u.mem else v.frontier = x.frontier) := by
  generalize hc : RCode.ofCode c = rc at h
  induction h generalizing c with
  | skip _ hp =>
    match c with
    | .skip => exact .skip le_rfl ⟨_, hp, rfl, by cases zeroMem <;> simp_all⟩
    | .op _ | .rand _ _ | .seq _ _ | .branch _ _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | @op o u₁ v₁ _ _ he hp =>
    match c with
    | .op o' =>
      cases hc
      obtain ⟨hfr, hmem, he'⟩ := evalResizable_liftRData hf zeroMem x hu he
      exact .op le_rfl he' ⟨v₁, hp, rfl, by cases zeroMem <;> simp_all⟩
    | .skip | .rand _ _ | .seq _ _ | .branch _ _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | grow _ _ _ | shrink _ _ _ =>
    match c with
    | .skip | .op _ | .rand _ _ | .seq _ _ | .branch _ _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | @rand d s u₁ _ _ hfit hp =>
    match c with
    | .rand d' s' =>
      cases hc
      refine .rand le_rfl (by simpa [liftRData, Data.extend, hf.extend_apply] using hfit)
        fun v hv => ?_
      have hv' : v ≤ u₁.regs s := by simpa [liftRData, Data.extend, hf.extend_apply] using hv
      refine ⟨u₁.set d v, hp v hv', RData.ext (by
        simpa [liftRData] using congrArg Data.regs (Data.extend_set hf u₁.toData x.toData d v).symm)
        rfl rfl, by cases zeroMem <;> simp_all⟩
    | .skip | .op _ | .seq _ _ | .branch _ _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | seq _ _ ih₁ ih₂ =>
    match c with
    | .seq c₁ c₂ =>
      cases hc
      refine .seq (ih₁ hu rfl) fun z ⟨v, hv, hz, hvf⟩ => ?_
      subst hz
      refine (ih₂ v hv (by cases zeroMem <;> simp_all) rfl).mono le_rfl
        fun w' ⟨v₂, hv₂, hw', hv₂f⟩ => ⟨v₂, hv₂, hw', by cases zeroMem <;> simp_all⟩
    | .skip | .op _ | .rand _ _ | .branch _ _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | branch_pos hcnd _ ih =>
    match c with
    | .branch cd p q =>
      cases hc
      exact .branch_pos ((cond_holds_liftRData_aux hf zeroMem x _ _).mpr hcnd) (ih hu rfl)
    | .skip | .op _ | .rand _ _ | .seq _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | branch_neg hcnd _ ih =>
    match c with
    | .branch cd p q =>
      cases hc
      exact .branch_neg (mt (cond_holds_liftRData_aux hf zeroMem x _ _).mp hcnd) (ih hu rfl)
    | .skip | .op _ | .rand _ _ | .seq _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | loop_exit _ hcnd hp =>
    match c with
    | .loop cd body =>
      cases hc
      exact .loop_exit le_rfl (mt (cond_holds_liftRData_aux hf zeroMem x _ _).mp hcnd)
        ⟨_, hp, rfl, by cases zeroMem <;> simp_all⟩
    | .skip | .op _ | .rand _ _ | .seq _ _ | .branch _ _ _ | .loopUntil _ _ => cases hc
  | loopUntil_exit _ hcnd hp =>
    match c with
    | .loopUntil cd body =>
      cases hc
      exact .loopUntil_exit le_rfl ((cond_holds_liftRData_aux hf zeroMem x _ _).mpr hcnd)
        ⟨_, hp, rfl, by cases zeroMem <;> simp_all⟩
    | .skip | .op _ | .rand _ _ | .seq _ _ | .branch _ _ _ | .loop _ _ => cases hc
  | loop_iter hcnd _ _ ih₁ ih₂ =>
    match c with
    | .loop cd body =>
      cases hc
      refine .loop_iter ((cond_holds_liftRData_aux hf zeroMem x _ _).mpr hcnd) (ih₁ hu rfl)
        fun z ⟨v, hv, hz, hvf⟩ => ?_
      subst hz
      exact (ih₂ v hv (c := .loop _ body) (by cases zeroMem <;> simp_all) rfl).mono le_rfl
        fun w' ⟨v₂, hv₂, hw', hv₂f⟩ => ⟨v₂, hv₂, hw', by cases zeroMem <;> simp_all⟩
    | .skip | .op _ | .rand _ _ | .seq _ _ | .branch _ _ _ | .loopUntil _ _ => cases hc
  | loopUntil_iter hcnd _ _ ih₁ ih₂ =>
    match c with
    | .loopUntil cd body =>
      cases hc
      refine .loopUntil_iter (mt (cond_holds_liftRData_aux hf zeroMem x _ _).mp hcnd)
        (ih₁ hu rfl) fun z ⟨v, hv, hz, hvf⟩ => ?_
      subst hz
      exact (ih₂ v hv (c := .loopUntil _ body) (by cases zeroMem <;> simp_all) rfl).mono le_rfl
        fun w' ⟨v₂, hv₂, hw', hv₂f⟩ => ⟨v₂, hv₂, hw', by cases zeroMem <;> simp_all⟩
    | .skip | .op _ | .rand _ _ | .seq _ _ | .branch _ _ _ | .loop _ _ => cases hc
  | mono _ hT hPQ ih =>
    exact (ih hu hc).mono hT fun z ⟨v, hv, hz, hvf⟩ => ⟨v, hPQ v hv, hz, hvf⟩

private theorem cond_holds_liftRData {m n : ℕ} {f : Fin m → Fin n} (hf : f.Injective)
    (zeroMem : Bool) (x : RData n) (cond : Cond m) (u : RData m) :
    (cond.rename f).Holds (liftRData f zeroMem x u).toData ↔ cond.Holds u.toData := by
  cases cond <;> simp [Cond.rename, Cond.Holds, liftRData, Data.extend, hf.extend_apply]

private def liftOk {m n : ℕ} (zeroMem : Bool) (x : RData n) (mem₀ : ℕ → ℕ)
    (z : RData m) : Prop :=
  if zeroMem then z.frontier = 0 ∧ z.mem = mem₀ else z.frontier = x.frontier

private def unliftRData {m n : ℕ} (f : Fin m → Fin n) (zeroMem : Bool) (x : RData n)
    (mem₀ : ℕ → ℕ) (z' : RData n) : RData m :=
  ⟨z'.regs ∘ f, if zeroMem then mem₀ else z'.mem, if zeroMem then 0 else x.frontier⟩

private theorem unlift_liftRData {m n : ℕ} {f : Fin m → Fin n} (hf : f.Injective)
    (zeroMem : Bool) (x : RData n) (mem₀ : ℕ → ℕ) {z : RData m}
    (hz : liftOk zeroMem x mem₀ z) :
    unliftRData f zeroMem x mem₀ (liftRData f zeroMem x z) = z := by
  cases zeroMem <;> simp only [liftOk, unliftRData, liftRData, ↓reduceIte,
    Bool.false_eq_true] at hz ⊢
  · exact RData.ext (funext fun i => hf.extend_apply _ _ i) rfl hz.symm
  · exact RData.ext (funext fun i => hf.extend_apply _ _ i) hz.2.symm hz.1.symm

private theorem execRCodeDist_lift_loopIter {m n : ℕ} {f : Fin m → Fin n} (hf : f.Injective)
    (zeroMem : Bool) (x : RData n) (mem₀ : ℕ → ℕ) {cond : Cond m} {I Q : RData m → Prop}
    {μ_body : RData m → PMF (RData m)}
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, RLoopStateInv cond I Q y)
    (hsb : ∀ z, I z → cond.Holds z.toData → liftOk zeroMem x mem₀ z →
      ∀ y ∈ (μ_body z).support, liftOk zeroMem x mem₀ y)
    (K : ℕ) {z : RData m} (hzi : RLoopStateInv cond I Q z) (hz : liftOk zeroMem x mem₀ z) :
    let g := liftRData f zeroMem x
    let μ' z' := (μ_body (unliftRData f zeroMem x mem₀ z')).map g
    (∀ y ∈ (loopIterRPMF cond μ_body K z).support, liftOk zeroMem x mem₀ y) ∧
      loopIterRPMF (cond.rename f) μ' K (g z) = (loopIterRPMF cond μ_body K z).map g := by
  induction K generalizing z with
  | zero =>
    refine ⟨fun y hy => by simp only [loopIterRPMF, PMF.support_pure,
        Set.mem_singleton_iff] at hy; exact hy ▸ hz,
      by simp [loopIterRPMF]⟩
  | succ K ih =>
    dsimp only
    rcases hzi with ⟨hc, hi⟩ | ⟨hc, _⟩
    · have hcb := (cond_holds_liftRData hf zeroMem x cond z).mpr hc
      rw [loopIterRPMF_succ, loopIterRPMF_succ, loopStepRPMF_of_holds hcb,
        loopStepRPMF_of_holds hc]
      refine ⟨fun y hy => ?_, ?_⟩
      · supp_cases hy with ⟨v, hv, hyv⟩
        exact (ih (hinv z hi hc v hv) (hsb z hi hc hz v hv)).1 y hyv
      · simp only [unlift_liftRData hf zeroMem x mem₀ hz, PMF.bind_map, PMF.map_bind]
        exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun v hv =>
          (ih (hinv z hi hc v hv) (hsb z hi hc hz v hv)).2
    · have hcb := mt (cond_holds_liftRData hf zeroMem x cond z).mp hc
      rw [loopIterRPMF_of_not_holds hcb, loopIterRPMF_of_not_holds hc, PMF.pure_map]
      exact ⟨fun y hy => by supp_cases hy; exact hz, rfl⟩

private theorem execRCodeDist_lift_loop {B : Basis} {m n w : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) (zeroMem : Bool) (x : RData n) {cond : Cond m} {body : Code B m}
    {I Q : RData m → Prop} {μ_body : RData m → PMF (RData m)} {T_body : RData m → ℝ≥0∞}
    {B_body p_exit : ℝ≥0∞} {u : RData m} (mem₀ : ℕ → ℕ)
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hB : ∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, RLoopStateInv cond I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (ih_body : ∀ z, I z → cond.Holds z.toData → liftOk zeroMem x mem₀ z →
      ExecRCodeDist w (RCode.ofCode (body.rename f)) (liftRData f zeroMem x z)
        ((μ_body z).map (liftRData f zeroMem x)) (T_body z) x.frontier ∧
      ∀ y ∈ (μ_body z).support, liftOk zeroMem x mem₀ y)
    (hu_inv : RLoopStateInv cond I Q u) (hu : liftOk zeroMem x mem₀ u) :
    ExecRCodeDist w (RCode.ofCode ((Code.loop cond body).rename f)) (liftRData f zeroMem x u)
      ((loopExitRPMF cond μ_body u).map (liftRData f zeroMem x)) ((B_body + 2) / p_exit + 2)
      x.frontier ∧
    ∀ y ∈ (loopExitRPMF cond μ_body u).support, liftOk zeroMem x mem₀ y := by
  classical
  let g : RData m → RData n := liftRData f zeroMem x
  let un : RData n → RData m := unliftRData f zeroMem x mem₀
  let ok : RData m → Prop := liftOk zeroMem x mem₀
  let I' z' := ∃ z, I z ∧ ok z ∧ z' = g z
  let Q' z' := ∃ z, Q z ∧ ok z ∧ z' = g z
  let μ' z' := (μ_body (un z')).map g
  have hch := cond_holds_liftRData hf zeroMem x cond
  have hun {z} (hz : ok z) : un (g z) = z := unlift_liftRData hf zeroMem x mem₀ hz
  have hinv_img {z} (h : RLoopStateInv cond I Q z) (hz : ok z) :
      RLoopStateInv (cond.rename f) I' Q' (g z) :=
    h.elim (fun ⟨hc, hi⟩ => Or.inl ⟨(hch z).mpr hc, z, hi, hz, rfl⟩)
      (fun ⟨hc, hq⟩ => Or.inr ⟨mt (hch z).mp hc, z, hq, hz, rfl⟩)
  have hinv' : ∀ z', I' z' → (cond.rename f).Holds z'.toData →
      ∀ y' ∈ (μ' z').support, RLoopStateInv (cond.rename f) I' Q' y' := by
    rintro _ ⟨z, hi, hz, rfl⟩ hcz y' hy'
    dsimp only [μ'] at hy'
    rw [hun hz] at hy'
    supp_cases hy' with ⟨y, hy, rfl⟩
    exact hinv_img (hinv z hi ((hch z).mp hcz) y hy) ((ih_body z hi ((hch z).mp hcz) hz).2 y hy)
  have hp_exit' : ∀ z', I' z' → (cond.rename f).Holds z'.toData →
      p_exit ≤ (μ' z').toOuterMeasure {y' | ¬(cond.rename f).Holds y'.toData} := by
    rintro _ ⟨z, hi, hz, rfl⟩ hcz
    have hset : g ⁻¹' {y' | ¬(cond.rename f).Holds y'.toData} = {y | ¬cond.Holds y.toData} :=
      Set.ext fun y => by simp only [Set.mem_preimage, Set.mem_ofPred_eq, g, hch y]
    simpa only [μ', hun hz, PMF.toOuterMeasure_map_apply, hset] using hp_exit z hi ((hch z).mp hcz)
  have hiter K := execRCodeDist_lift_loopIter hf zeroMem x mem₀ hinv
    (fun z hi hc hz => (ih_body z hi hc hz).2) K hu_inv hu
  have hloop := ExecRCodeDist.loop_geometric I' Q' hp_pos hp_top (μ_body := μ')
    (T_body := fun z' => T_body (un z')) (B_body := B_body) (x := g u) (L_peak := x.frontier)
    (by rintro _ ⟨z, hi, hz, rfl⟩ hcz
        simpa only [μ', hun hz] using (ih_body z hi ((hch z).mp hcz) hz).1)
    (by rintro _ ⟨z, hi, hz, rfl⟩ hcz
        simpa only [hun hz] using hB z hi ((hch z).mp hcz))
    hinv' hp_exit' (by rintro _ _ ⟨_, _, _, rfl⟩; exact le_rfl) (hinv_img hu_inv hu)
  refine ⟨hloop.congr_dist (PMF.ext fun z' => ?_) le_rfl, fun y hy => ?_⟩
  · rw [loopExitRPMF_apply_of_hasSum
      (hasSum_loopExitRDensity hp_pos hp_top hinv' hp_exit' (hinv_img hu_inv hu)), PMF.map_apply]
    simp_rw [loopExitRPMF_apply_of_hasSum
      (hasSum_loopExitRDensity hp_pos hp_top hinv hp_exit hu_inv)]
    trans (∑' a : RData m, ⨆ K : ℕ, if z' = liftRData f zeroMem x a then
        {z | ¬cond.Holds z.toData}.indicator (⇑(loopIterRPMF cond μ_body K u)) a else 0)
    swap
    · refine tsum_congr fun a => ?_
      split_ifs <;> simp
    rw [ENNReal.tsum_iSup_of_monotone fun y _ _ hK => by
      split_ifs
      · exact loopIterRPMF_indicator_mono cond μ_body u y hK
      · exact le_rfl]
    refine iSup_congr fun K => ?_
    rw [(hiter K).2]
    by_cases hcz' : ¬(cond.rename f).Holds z'.toData
    · rw [Set.indicator_of_mem hcz', PMF.map_apply]
      refine tsum_congr fun y => ?_
      by_cases heq : z' = liftRData f zeroMem x y
      · subst heq
        have hcy : ¬cond.Holds y.toData := mt (hch y).mpr hcz'
        simp only [↓reduceIte]
        exact (Set.indicator_of_mem hcy _).symm
      · simp only [heq, ↓reduceIte]
    · rw [Set.indicator_of_notMem hcz', eq_comm, tsum_eq_zero_iff]
      intro y
      split_ifs with heq
      · subst heq; exact Set.indicator_of_notMem (fun h => hcz' (mt (hch y).mp h)) _
      · rfl
  · obtain ⟨-, K, hK⟩ := mem_support_loopExitRPMF hp_pos hp_top hinv hp_exit hu_inv hy
    exact (hiter K).1 y hK

private theorem execRCodeDist_lift_bind {m n w : ℕ} {f : Fin m → Fin n} (hf : f.Injective)
    (zeroMem : Bool) (x : RData n) (mem₀ : ℕ → ℕ) {rc₂ : RCode .exact n}
    {μ₁ : PMF (RData m)} {μ₂ : RData m → PMF (RData m)} {T₂ : RData m → ℝ≥0∞}
    (hs1 : ∀ y ∈ μ₁.support, liftOk zeroMem x mem₀ y)
    (h2 : ∀ v ∈ μ₁.support,
      ExecRCodeDist w rc₂ (liftRData f zeroMem x v) ((μ₂ v).map (liftRData f zeroMem x))
        (T₂ v) x.frontier) :
    let g := liftRData f zeroMem x
    let un := unliftRData f zeroMem x mem₀
    (∀ z' ∈ (μ₁.map g).support,
      ExecRCodeDist w rc₂ z' ((μ₂ (un z')).map g) (T₂ (un z')) x.frontier) ∧
    (μ₁.map g).bind (fun z' => (μ₂ (un z')).map g) = (μ₁.bind μ₂).map g ∧
    ∑' z', (μ₁.map g) z' * T₂ (un z') ≤ ∑' v, μ₁ v * T₂ v := by
  have hun {v} (hv : v ∈ μ₁.support) := unlift_liftRData hf zeroMem x mem₀ (hs1 v hv)
  refine ⟨fun z' hz' => ?_, ?_, ?_⟩
  · supp_cases hz' with ⟨v, hv, rfl⟩
    rw [hun hv]
    exact h2 v hv
  · rw [PMF.bind_map, PMF.map_bind]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun v hv => by
      dsimp only [Function.comp_def]; rw [hun hv]
  · rw [Cslib.Probability.PMF.tsum_map_mul]
    exact Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun v hv => by rw [hun hv]

private theorem execRCodeDist_lift_ofCode {m n w L₀ : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) (zeroMem : Bool) (x : RData n) {c : Code .exact m} {u : RData m}
    {μ : PMF (RData m)} {T : ℝ≥0∞}
    (hL₀ : L₀ = if zeroMem then 0 else x.frontier)
    (huf : u.frontier = if zeroMem then 0 else x.frontier)
    (h : ExecRCodeDist w (RCode.ofCode c) u μ T L₀) :
    ExecRCodeDist w (RCode.ofCode (c.rename f)) (liftRData f zeroMem x u)
      (μ.map (liftRData f zeroMem x)) T x.frontier ∧
    ∀ y ∈ μ.support, liftOk zeroMem x u.mem y := by
  have hof {m₀ : ℕ → ℕ} {v : RData m} (hv : liftOk zeroMem x m₀ v) :
      v.frontier = if zeroMem then 0 else x.frontier := by cases zeroMem <;> simp_all [liftOk]
  have htr {m₀ : ℕ → ℕ} {v y : RData m} (hv : liftOk zeroMem x m₀ v)
      (hy : liftOk zeroMem x v.mem y) : liftOk zeroMem x m₀ y := by
    cases zeroMem <;> simp_all [liftOk]
  generalize hc : RCode.ofCode c = rc at h
  induction h generalizing c with
  | of_demonicExec hd =>
    have hld := rDemonicExec_lift_ofCode hf zeroMem x (by cases zeroMem <;> simpa using hL₀)
      (by cases zeroMem <;> simpa using huf) (hc ▸ hd)
    obtain ⟨_, ⟨v, rfl, -, hvf⟩, -⟩ := hld.exists_post_frontier_le
    rw [PMF.pure_map]
    exact ⟨.of_demonicExec (hld.mono le_rfl fun _ ⟨_, rfl, hz, _⟩ => hz), fun y hy => by
      supp_cases hy
      exact hvf⟩
  | @rand _ d s u₁ hfr hfit =>
    match c with
    | .rand d' s' =>
      cases hc
      refine ⟨(ExecRCodeDist.rand le_rfl
        (by simpa [liftRData, Data.extend, hf.extend_apply] using hfit)).congr_dist ?_ le_rfl,
        fun y hy => by supp_cases hy; cases zeroMem <;> simp_all [liftOk]⟩
      have hrs : (liftRData f zeroMem x u₁).regs (f s) = u₁.regs s := hf.extend_apply _ _ s
      rw [hrs, PMF.map_comp]
      exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun k _ => RData.ext (by
        simpa [liftRData] using congrArg Data.regs
          (Data.extend_set hf u₁.toData x.toData d k.val).symm) rfl rfl
    | .skip | .op _ | .seq _ _ | .branch _ _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | mono _ hT ih =>
    obtain ⟨he, hs⟩ := ih hL₀ huf hc
    exact ⟨he.mono hT, hs⟩
  | mono_peak hle hsub ih =>
    exact ih (le_antisymm (hle.trans hL₀.le) (huf ▸ hsub.frontier_le)) huf hc
  | seq _ _ ih₁ ih₂ =>
    match c with
    | .seq c₁ c₂ =>
      cases hc
      obtain ⟨h1, hs1⟩ := ih₁ hL₀ huf rfl
      obtain ⟨h2, hdist, hts⟩ := execRCodeDist_lift_bind hf zeroMem x _ hs1 fun v hv =>
        (ih₂ v hv hL₀ (hof (hs1 v hv)) rfl).1
      exact ⟨(h1.seq h2).congr_dist hdist (add_le_add le_rfl hts), fun y hy => by
        supp_cases hy with ⟨v, hv, hyv⟩
        exact htr (hs1 v hv) ((ih₂ v hv hL₀ (hof (hs1 v hv)) rfl).2 y hyv)⟩
    | .skip | .op _ | .rand _ _ | .branch _ _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | branch_pos hcnd _ ih =>
    match c with
    | .branch cd p q =>
      cases hc
      obtain ⟨h1, hs1⟩ := ih hL₀ huf rfl
      exact ⟨.branch_pos ((cond_holds_liftRData hf zeroMem x _ _).mpr hcnd) h1, hs1⟩
    | .skip | .op _ | .rand _ _ | .seq _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | branch_neg hcnd _ ih =>
    match c with
    | .branch cd p q =>
      cases hc
      obtain ⟨h1, hs1⟩ := ih hL₀ huf rfl
      exact ⟨.branch_neg (mt (cond_holds_liftRData hf zeroMem x _ _).mp hcnd) h1, hs1⟩
    | .skip | .op _ | .rand _ _ | .seq _ _ | .loop _ _ | .loopUntil _ _ => cases hc
  | loop_iter hcnd _ _ ih₁ ih₂ =>
    match c with
    | .loop cd body =>
      cases hc
      obtain ⟨h1, hs1⟩ := ih₁ hL₀ huf rfl
      obtain ⟨h2, hdist, hts⟩ := execRCodeDist_lift_bind hf zeroMem x _ hs1 fun v hv =>
        (ih₂ v hv (c := .loop _ body) hL₀ (hof (hs1 v hv)) rfl).1
      exact ⟨(ExecRCodeDist.loop_iter ((cond_holds_liftRData hf zeroMem x _ _).mpr hcnd) h1
        h2).congr_dist hdist (add_le_add le_rfl hts), fun y hy => by
          supp_cases hy with ⟨v, hv, hyv⟩
          exact htr (hs1 v hv) ((ih₂ v hv (c := .loop _ body) hL₀ (hof (hs1 v hv)) rfl).2 y hyv)⟩
    | .skip | .op _ | .rand _ _ | .seq _ _ | .branch _ _ _ | .loopUntil _ _ => cases hc
  | loopUntil_iter hcnd _ _ ih₁ ih₂ =>
    match c with
    | .loopUntil cd body =>
      cases hc
      obtain ⟨h1, hs1⟩ := ih₁ hL₀ huf rfl
      obtain ⟨h2, hdist, hts⟩ := execRCodeDist_lift_bind hf zeroMem x _ hs1 fun v hv =>
        (ih₂ v hv (c := .loopUntil _ body) hL₀ (hof (hs1 v hv)) rfl).1
      exact ⟨(ExecRCodeDist.loopUntil_iter (mt (cond_holds_liftRData hf zeroMem x _ _).mp hcnd)
        h1 h2).congr_dist hdist (add_le_add le_rfl hts), fun y hy => by
          supp_cases hy with ⟨v, hv, hyv⟩
          exact htr (hs1 v hv)
            ((ih₂ v hv (c := .loopUntil _ body) hL₀ (hof (hs1 v hv)) rfl).2 y hyv)⟩
    | .skip | .op _ | .rand _ _ | .seq _ _ | .branch _ _ _ | .loop _ _ => cases hc
  | loop_geometric _ _ hp_pos hp_top _ hB hinv hp_exit _ hx_inv ih_body =>
    match c with
    | .loop cd body =>
      cases hc
      exact execRCodeDist_lift_loop hf zeroMem x _ hp_pos hp_top hB hinv hp_exit
        (fun z hi hc hz => by
          obtain ⟨hb, hsb⟩ := ih_body z hi hc hL₀ (hof hz) rfl
          exact ⟨hb, fun y hy => htr hz (hsb y hy)⟩) hx_inv (by cases zeroMem <;> simp_all [liftOk])
    | .skip | .op _ | .rand _ _ | .seq _ _ | .branch _ _ _ | .loopUntil _ _ => cases hc

private theorem execRCodeDist_lift_zero {m n w : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) (x : RData n) {c : Code .exact m} {u : RData m} {μ : PMF (RData m)}
    {T : ℝ≥0∞} (h : ExecRCodeDist w (RCode.ofCode c) u μ T 0) :
    ExecRCodeDist w (RCode.ofCode (c.rename f)) (liftRData f true x u)
      (μ.map (liftRData f true x)) T x.frontier ∧
    ∀ y ∈ μ.support, y.frontier = 0 ∧ y.mem = u.mem :=
  execRCodeDist_lift_ofCode hf true x rfl (Nat.eq_zero_of_le_zero h.frontier_le) h

private theorem execRCodeDist_rename_ofCode {m n w L_peak : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) {x : RData n} (hL : x.frontier ≤ L_peak) {c : Code .exact m}
    {μ : PMF (RData m)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w (RCode.ofCode c) (x.comap f) μ T x.frontier) :
    ExecRCodeDist w (RCode.ofCode (c.rename f)) x (μ.map fun u => u.extend f x) T L_peak := by
  obtain ⟨hl, hs⟩ := execRCodeDist_lift_ofCode hf false x rfl rfl h
  have hx0 : liftRData f false x (x.comap f) = x := RData.extend_comap hf x
  rw [hx0] at hl
  exact (hl.mono_peak hL).congr_dist
    (Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => RData.ext rfl rfl (hs y hy).symm)
    le_rfl

/-- Frontier-preserving resizable distributional specification of
`RCode.ofCode (multiRandCode C a d s)` for `2 ≤ w₂` and `1 ≤ a`, valid at any hardware frontier
`x.frontier ≤ L_peak` (including `x.frontier = 2 ^ w₂`). -/
theorem multiRandCode_execRCodeDist {r C a base S w₁ w₂ L_peak : ℕ} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r}
    {x : RData (multiRegs r (3 * oversampleCap C a))} (hL : x.frontier ≤ L_peak)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x.toData) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    ∃ μ, ExecRCodeDist w₂ (RCode.ofCode (multiRandCode C a d s)) x μ
        (multiRandExpectedSteps C a) L_peak ∧
      (∀ z ∈ μ.support, z.frontier = x.frontier ∧ z.mem = x.mem ∧
        ∃ k : Fin (b + 1), MultiRel r D base S w₁ w₂ (src.set d k.val) z.toData) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem z.toData) =
        (ProbComp.unifFin b).eval.map fun k => src.set d k.val := by
  classical
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  have hinj := scratchEmbed_injective r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let b := src.regs s
  obtain ⟨y, hy, hym, hrel_y, hbd_in, hin_val⟩ := multiRand_prepare (L := 0) hw₂ hC s hrel
  let yR : RData (multiRegs r D) := ⟨y.regs, y.mem, x.frontier⟩
  have hprep : ExecRCodeDist w₂ (RCode.ofCode (copyToScratch r D s (osInOff C a) (osInOff_le C a)))
      x (PMF.pure yR) ((D + 1 : ℕ) : ℝ≥0∞) L_peak :=
    .of_demonicExec (.of_execBounded hL (Nat.zero_le _) hy)
  let x0 : RData (oversampleRegs (3 * C) a) := ⟨(y.comap emb).regs, fun _ => 0, 0⟩
  have hx0b : x0.Bounded w₂ :=
    ⟨⟨fun i => hrel_y.tgt_bounded.1 (emb i), fun _ => fits_zero w₂⟩, fits_zero w₂, fun _ _ => rfl⟩
  obtain ⟨μ_os, hmos, hsup_os, hlaw_os⟩ := oversampleCode_execRCodeDist (d := 3 * C) (a := a)
    (L_peak := 0) hw₂ ha hx0b le_rfl hbd_in
  obtain ⟨hmos_lift, -⟩ := execRCodeDist_lift_zero hinj yR hmos
  have hlift_eq : liftRData emb true yR x0 = yR := RData.ext (funext fun j => by
    by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj; exact hinj.extend_apply _ _ i
    · exact Function.extend_apply' _ _ _ hj) rfl rfl
  let toU (u : RData (oversampleRegs (3 * C) a)) : Data (oversampleRegs (3 * C) a) :=
    ⟨u.regs, y.mem⟩
  have hpostU {u} (hu : u ∈ μ_os.support) : OversamplePost (3 * C) a w₂ (y.comap emb) (toU u) := by
    obtain ⟨-, -, hb, -, hin, hob, hle⟩ := hsup_os u hu
    exact ⟨⟨hb.1, hrel_y.tgt_bounded.2⟩, rfl, hin, hob, hle⟩
  let pick (w : RData (multiRegs r D)) : RData (multiRegs r D) :=
    if h : OversamplePost (3 * C) a w₂ (y.comap emb) (w.toData.comap emb) then
      let z := (multiRand_finish (L := 0) d s hrel_y hin_val h).choose
      ⟨z.regs, z.mem, x.frontier⟩
    else w
  have hpick {u} (hu : u ∈ μ_os.support) :
      pick (liftRData emb true yR u) =
        let z := (multiRand_finish (L := 0) d s hrel_y hin_val (hpostU hu)).choose
        ⟨z.regs, z.mem, x.frontier⟩ := by
    have hcm : (liftRData emb true yR u).toData.comap emb = toU u :=
      Data.ext (funext fun i => hinj.extend_apply _ _ i) rfl
    simp only [pick, hcm, hpostU hu, ↓reduceDIte]
  have hmid := (hmos_lift.mono_peak hL).seq_const (μ₂ := fun w => PMF.pure (pick w))
    (T₂ := fun _ => ((osTailLen C a + (D + 1) : ℕ) : ℝ≥0∞))
    (B₂ := ((osTailLen C a + (D + 1) : ℕ) : ℝ≥0∞))
    (fun w hw => by
      supp_cases hw with ⟨u, hu, rfl⟩
      rw [hpick hu]
      exact .of_demonicExec (.of_execBounded hL (Nat.zero_le _)
        (multiRand_finish (L := 0) d s hrel_y hin_val (hpostU hu)).choose_spec.1))
    (fun _ _ => le_rfl)
  rw [hlift_eq] at hmid
  have hfull := (hprep.seq_pure hmid).mono (T' := (multiRandExpectedSteps C a : ℝ≥0∞)) (by
    have hle : D + 1 + (oversampleExpectedSteps (3 * C) a + (osTailLen C a + (D + 1))) =
        multiRandExpectedSteps C a := by
      wram_omega
    exact_mod_cast hle.le)
  refine ⟨_, hfull, fun z hz => ?_, ?_⟩
  · supp_cases hz with ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    rw [hpick hu]
    have hsp := (multiRand_finish (L := 0) d s hrel_y hin_val (hpostU hu)).choose_spec
    exact ⟨rfl, hsp.2.2.1.trans hym, ⟨_, Nat.lt_succ_of_le hsp.2.2.2⟩, hsp.2.1⟩
  · have hlaw' : μ_os.map (fun u => oversampleOutFin (3 * C) a w₂ b u.toData) =
        (ProbComp.unifFin b).eval := by
      dsimp only [b]; rw [← hin_val]; exact hlaw_os
    rw [← hlaw', PMF.map_comp, PMF.map_bind, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    dsimp only [Function.comp_def]
    rw [hpick hu, PMF.pure_map]
    exact congrArg PMF.pure (multiRand_decode_out (L := 0) d s hrel_y hin_val (hpostU hu))

/-! ### Black-box first-try lifting along injective register embeddings -/

private def shiftRenameInstr {B : Basis} {m n : ℕ} (pc : ℕ) (f : Fin m → Fin n) :
    Instr B m → Instr B n
  | .op o => .op (o.rename f)
  | .jump t => .jump (pc + t)
  | .branch c t => .branch (c.rename f) (pc + t)
  | .halt i => .halt (f i)
  | .rand d s => .rand (f d) (f s)

private def instrTargetsLe {B : Basis} {m : ℕ} (hi : ℕ) : Instr B m → Prop
  | .op _ | .rand _ _ => True
  | .jump t | .branch _ t => t ≤ hi
  | .halt _ => False

private theorem shiftRenameInstr_comp {B : Basis} {m n : ℕ} (pc off : ℕ) (f : Fin m → Fin n)
    (ins : Instr B m) :
    shiftRenameInstr pc f (shiftRenameInstr off id ins) = shiftRenameInstr (pc + off) f ins := by
  cases ins with
  | op o => cases o <;> rfl
  | jump t => simp [shiftRenameInstr, Nat.add_assoc]
  | branch c t => cases c <;> simp [shiftRenameInstr, Cond.rename, Nat.add_assoc]
  | halt i => rfl
  | rand d s => rfl

private theorem code_rename_id_local {B : Basis} {m : ℕ} (c : Code B m) : c.rename id = c := by
  induction c with
  | skip => rfl
  | op o => cases o <;> rfl
  | rand _ _ => rfl
  | seq _ _ ih₁ ih₂ => exact congrArg₂ Code.seq ih₁ ih₂
  | branch c _ _ ih₁ ih₂ =>
    have hc : c.rename id = c := by cases c <;> rfl
    have : ∀ (c₁ c₂ : Cond m) (a₁ a₂ b₁ b₂ : Code B m),
        c₁ = c₂ → a₁ = a₂ → b₁ = b₂ → Code.branch c₁ a₁ b₁ = Code.branch c₂ a₂ b₂ := by
      rintro _ _ _ _ _ _ rfl rfl rfl; rfl
    exact this _ _ _ _ _ _ hc ih₁ ih₂
  | loop c _ ih =>
    have hc : c.rename id = c := by cases c <;> rfl
    exact congrArg₂ Code.loop hc ih
  | loopUntil c _ ih =>
    have hc : c.rename id = c := by cases c <;> rfl
    exact congrArg₂ Code.loopUntil hc ih

private theorem instrTargetsLe_shift {B : Basis} {m : ℕ} {off hi₁ hi₂ : ℕ}
    (h : off + hi₁ ≤ hi₂) {ins : Instr B m} (ht : instrTargetsLe hi₁ ins) :
    instrTargetsLe hi₂ (shiftRenameInstr off id ins) := by
  cases ins <;> simp only [shiftRenameInstr, instrTargetsLe] at ht ⊢ <;> omega

private theorem assemble_rename_relocate {B : Basis} {m : ℕ} (c : Code B m) :
    ∀ {n : ℕ} (f : Fin m → Fin n) (pc : ℕ),
      (c.rename f).assemble pc = (c.assemble 0).map (shiftRenameInstr pc f) ∧
        ∀ ins ∈ c.assemble 0, instrTargetsLe c.size ins := by
  have ha_seq : ∀ {k} (a b : Code B k) (p : ℕ),
      (a.seq b).assemble p = a.assemble p ++ b.assemble (p + a.size) := fun _ _ _ => rfl
  have ha_br : ∀ {k} (cd : Cond k) (a b : Code B k) (p : ℕ),
      (Code.branch cd a b).assemble p = Instr.branch cd (p + b.size + 2) ::
        (b.assemble (p + 1) ++ Instr.jump (p + b.size + a.size + 2) ::
          a.assemble (p + b.size + 2)) := fun _ _ _ _ => rfl
  have ha_lp : ∀ {k} (cd : Cond k) (b : Code B k) (p : ℕ),
      (Code.loop cd b).assemble p = Instr.branch cd (p + 2) :: Instr.jump (p + b.size + 3) ::
        (b.assemble (p + 2) ++ [Instr.jump p]) := fun _ _ _ => rfl
  have ha_lu : ∀ {k} (cd : Cond k) (b : Code B k) (p : ℕ),
      (Code.loopUntil cd b).assemble p = Instr.branch cd (p + b.size + 2) ::
        (b.assemble (p + 1) ++ [Instr.jump p]) := fun _ _ _ => rfl
  have hmc {k} (g : Fin m → Fin k) (p q : ℕ) (l : List (Instr B m)) :
      (l.map (shiftRenameInstr q id)).map (shiftRenameInstr p g) =
        l.map (shiftRenameInstr (p + q) g) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => shiftRenameInstr_comp p q g i
  induction c with
  | skip => intro n f pc; simp [Code.rename, Code.assemble, Program.Code.assemble, Program.Code.map]
  | op _ | rand _ _ =>
    intro n f pc
    simp [Code.rename, Code.assemble, Program.Code.assemble, Program.Code.map,
      flatMachine, shiftRenameInstr, instrTargetsLe, GenericOp.rename]
  | seq c₁ c₂ ih₁ ih₂ =>
    intro n f pc
    have h20 : c₂.assemble c₁.size = (c₂.assemble 0).map (shiftRenameInstr c₁.size id) := by
      simpa [code_rename_id_local] using (ih₂ id c₁.size).1
    refine ⟨?_, fun ins hins => ?_⟩
    · rw [show (c₁.seq c₂).rename f = (c₁.rename f).seq (c₂.rename f) from rfl, ha_seq, ha_seq,
        Nat.zero_add, Code.size_rename, (ih₁ f pc).1, (ih₂ f _).1, h20, List.map_append, hmc]
    · rw [ha_seq, Nat.zero_add, h20, List.mem_append, List.mem_map] at hins
      rcases hins with h1 | ⟨_, h2, rfl⟩
      · have h := (ih₁ f 0).2 _ h1
        have hsz : c₁.size ≤ (c₁.seq c₂).size := by simp [Code.size]
        cases ins <;> simp only [instrTargetsLe] at h ⊢ <;> omega
      · exact instrTargetsLe_shift (by simp [Code.size]) ((ih₂ f 0).2 _ h2)
  | branch cd pos neg ihp ihn =>
    intro n f pc
    have hn0 : neg.assemble 1 = (neg.assemble 0).map (shiftRenameInstr 1 id) := by
      simpa [code_rename_id_local] using (ihn id 1).1
    have hp0 : pos.assemble (neg.size + 2) =
        (pos.assemble 0).map (shiftRenameInstr (neg.size + 2) id) := by
      simpa [code_rename_id_local] using (ihp id (neg.size + 2)).1
    refine ⟨?_, fun ins hins => ?_⟩
    · rw [show (Code.branch cd pos neg).rename f =
        Code.branch (cd.rename f) (pos.rename f) (neg.rename f) from rfl, ha_br, ha_br,
        Nat.zero_add, Code.size_rename, Code.size_rename, (ihn f _).1, (ihp f _).1, hn0, hp0,
        List.map_cons, List.map_append, List.map_cons, hmc, hmc]
      simp [shiftRenameInstr, Nat.add_assoc]
    · rw [ha_br, Nat.zero_add, hn0, hp0] at hins
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hins
      rcases hins with rfl | ⟨_, h, rfl⟩ | rfl | ⟨_, h, rfl⟩ <;>
        (first | (simp [instrTargetsLe, Code.size]; done)
               | exact instrTargetsLe_shift (by simp [Code.size]; omega) ((ihn f 0).2 _ h)
               | exact instrTargetsLe_shift (by simp [Code.size]; omega) ((ihp f 0).2 _ h))
  | loop cd body ih =>
    intro n f pc
    have hb0 : body.assemble 2 = (body.assemble 0).map (shiftRenameInstr 2 id) := by
      simpa [code_rename_id_local] using (ih id 2).1
    refine ⟨?_, fun ins hins => ?_⟩
    · rw [show (Code.loop cd body).rename f = Code.loop (cd.rename f) (body.rename f) from rfl,
        ha_lp, ha_lp, Code.size_rename, (ih f _).1, hb0]
      simp [shiftRenameInstr, hmc, Nat.add_assoc]
    · rw [ha_lp, hb0] at hins
      simp only [Nat.zero_add, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | ⟨_, h, rfl⟩ | rfl <;>
        (first | (simp [instrTargetsLe, Code.size]; done)
               | exact instrTargetsLe_shift (by simp [Code.size]; omega) ((ih f 0).2 _ h))
  | loopUntil cd body ih =>
    intro n f pc
    have hb0 : body.assemble 1 = (body.assemble 0).map (shiftRenameInstr 1 id) := by
      simpa [code_rename_id_local] using (ih id 1).1
    refine ⟨?_, fun ins hins => ?_⟩
    · rw [show (Code.loopUntil cd body).rename f =
        Code.loopUntil (cd.rename f) (body.rename f) from rfl, ha_lu, ha_lu,
        Code.size_rename, (ih f _).1, hb0]
      simp [shiftRenameInstr, hmc, Nat.add_assoc]
    · rw [ha_lu, hb0] at hins
      simp only [Nat.zero_add, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hins
      rcases hins with rfl | ⟨_, h, rfl⟩ | rfl <;>
        (first | (simp [instrTargetsLe, Code.size]; done)
               | exact instrTargetsLe_shift (by simp [Code.size]; omega) ((ih f 0).2 _ h))

private theorem evalRand_toOuterMeasure_mono {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (s : State n) {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n) :
    Monotone fun t => (evalRand w p t s).toOuterMeasure E := by
  intro a b hab
  simp_rw [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun cfg => ?_
  by_cases hc : cfg ∈ E
  · obtain ⟨v, d, rfl⟩ := hE hc
    simpa [Set.indicator_of_mem hc] using evalRand_halted_mono w p s v d hab
  · simp [Set.indicator_of_notMem hc]

private theorem runRand_program_le_renamed {B : Basis} {m n w pc t_rem : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) {c : Code B m} (out : Fin m) {p : Program B n}
    (hp : p.Contains pc ((c.rename f).assemble pc)) (x : Data n)
    {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n) :
    let hcfg : RandCfg m → ℝ≥0∞
      | .halted _ u => (evalRand w p t_rem ⟨pc + c.size, u.extend f x⟩).toOuterMeasure E
      | _ => 0
    ∀ k i u, i ≤ c.size →
      ProbComp.expect (runRand w (c.program out) (k + 1) (.running ⟨i, u⟩)) hcfg ≤
        (evalRand w p (k + t_rem) ⟨pc + i, u.extend f x⟩).toOuterMeasure E := by
  intro hcfg k
  obtain ⟨hreloc, htgt⟩ := assemble_rename_relocate c f pc
  induction k with
  | zero =>
    intro i u hi
    have hqhalt : (c.program out)[c.size]? = some (.halt out) := by simp [Code.program]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simp [runRand_succ, stepRand_halt (p := c.program out) (s := ⟨c.size, u⟩) hqhalt, hcfg]
    · have hqi : (c.program out)[i]? = (c.assemble 0)[i]? := by
        simp [Code.program, List.getElem?_append_left, hlt]
      obtain ⟨ins, hins⟩ : ∃ ins, (c.assemble 0)[i]? = some ins :=
        Option.ne_none_iff_exists'.mp (by simp [hlt])
      have ht := htgt ins (List.mem_of_getElem? hins)
      rw [runRand_succ]
      cases ins with
      | halt _ => exact ht.elim
      | op o =>
        cases ho : o.eval w u with
        | none => simp [stepRand_op_fault (s := ⟨i, u⟩) (hqi.trans hins) ho, hcfg]
        | some v => simp [stepRand_op (s := ⟨i, u⟩) (hqi.trans hins) ho, hcfg]
      | jump t => simp [stepRand_jump (s := ⟨i, u⟩) (hqi.trans hins), hcfg]
      | branch cd t => simp [stepRand_branch (s := ⟨i, u⟩) (hqi.trans hins), hcfg]
      | rand d s =>
        by_cases hfit : Fits w (u.regs s)
        · rw [stepRand_rand_of_fits (s := ⟨i, u⟩) (hqi.trans hins) hfit, bind_assoc,
            ProbComp.expect_bind]
          simp [runRand_zero, hcfg]
        · simp [stepRand_rand_of_not_fits (s := ⟨i, u⟩) (hqi.trans hins) hfit, hcfg]
  | succ k ih =>
    intro i u hi
    have hqhalt : (c.program out)[c.size]? = some (.halt out) := by simp [Code.program]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [show k + 1 + 1 = (k + 1) + 1 from rfl, runRand_succ,
        stepRand_halt (p := c.program out) (s := ⟨c.size, u⟩) hqhalt, pure_bind, runRand_halted,
        ProbComp.expect_pure]
      exact evalRand_toOuterMeasure_mono w p _ hE (by omega)
    · have hqi : (c.program out)[i]? = (c.assemble 0)[i]? := by
        simp [Code.program, List.getElem?_append_left, hlt]
      obtain ⟨ins, hins⟩ : ∃ ins, (c.assemble 0)[i]? = some ins :=
        Option.ne_none_iff_exists'.mp (by simp [hlt])
      have hpi : p[pc + i]? = some (shiftRenameInstr pc f ins) := by
        have hlen : i < ((c.rename f).assemble pc).length := by simp [hlt]
        have := hp.getElem? hlen
        simpa [hreloc, hins] using this
      have ht := htgt ins (List.mem_of_getElem? hins)
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, runRand_succ, evalRand,
        show k + 1 + t_rem = (k + t_rem) + 1 from by omega, runRand_succ]
      cases ins with
      | halt _ => exact ht.elim
      | op o =>
        have ho' : (o.rename f).eval w (u.extend f x) = (o.eval w u).map (fun v => v.extend f x) :=
            by
          rw [Op.eval_rename hf, Data.comap_extend hf]
          simp [Data.extend_extend hf]
        cases ho : o.eval w u with
        | none =>
          simp [stepRand_op_fault (s := ⟨i, u⟩) (hqi.trans hins) ho, hcfg]
        | some v =>
          rw [stepRand_op (s := ⟨i, u⟩) (hqi.trans hins) ho, pure_bind,
            stepRand_op (s := ⟨pc + i, u.extend f x⟩) hpi (by rw [ho', ho]; rfl), pure_bind]
          simpa only [evalRand, Nat.add_assoc] using ih (i + 1) v hlt
      | jump t =>
        rw [stepRand_jump (s := ⟨i, u⟩) (hqi.trans hins), pure_bind,
          stepRand_jump (s := ⟨pc + i, u.extend f x⟩) hpi, pure_bind]
        exact ih t u ht
      | branch cd t =>
        have hiff : (cd.rename f).Holds (u.extend f x) ↔ cd.Holds u := by
          rw [Cond.holds_rename, Data.comap_extend hf]
        rw [stepRand_branch (s := ⟨i, u⟩) (hqi.trans hins), pure_bind,
          stepRand_branch (s := ⟨pc + i, u.extend f x⟩) hpi, pure_bind]
        by_cases hc : cd.Holds u
        · simp only [hc, hiff.mpr hc, ↓reduceIte]; exact ih t u ht
        · simp only [hc, mt hiff.mp hc, ↓reduceIte]
          simpa only [evalRand, Nat.add_assoc] using ih (i + 1) u hlt
      | rand d s =>
        have hrs : (u.extend f x).regs (f s) = u.regs s := hf.extend_apply _ _ s
        by_cases hfit : Fits w (u.regs s)
        · rw [stepRand_rand_of_fits (s := ⟨i, u⟩) (hqi.trans hins) hfit,
            stepRand_rand_of_fits (s := ⟨pc + i, u.extend f x⟩) hpi (hrs ▸ hfit), hrs,
            bind_assoc, bind_assoc, ProbComp.expect_bind, ProbComp.eval_bind,
            PMF.toOuterMeasure_bind_apply]
          simp only [pure_bind]
          refine tsum_le_tsum fun j : Fin (u.regs s + 1) => ?_
          have hj := ih (i + 1) (u.set d j.val) hlt
          rw [Data.extend_set hf] at hj
          simpa only [evalRand, ProbComp.expect, Nat.add_assoc] using mul_le_mul_right hj _
        · simp [stepRand_rand_of_not_fits (s := ⟨i, u⟩) (hqi.trans hins) hfit, hcfg]

private theorem oversample_firstTry_tv_le {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    {x₀ : Data (oversampleRegs d a)} (hxb : x₀.Bounded w₂)
    (hin : Bounded (radix w₂) x₀ (oversampleIn d a)) (out0 : Fin (oversampleRegs d a)) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β x₀ (oversampleIn d a)
    let μq := evalRand w₂ ((oversampleCode d a).program out0) (oversampleFirstTrySteps d a + 1)
        ⟨0, x₀⟩
    let good (k : Fin (b + 1)) : Set (RandCfg (oversampleRegs d a)) :=
      {cfg | ∃ v u, cfg = .halted v u ∧ OversamplePost d a w₂ x₀ u ∧
        value β u (oversampleOut d a) = k.val}
    ∑ k : Fin (b + 1), ((ProbComp.unifFin b).eval k - μq.toOuterMeasure (good k)) ≤
      oversampleRejectProb β K (b + 1) := by
  classical
  set β := radix w₂
  set K := oversampleDigits d a
  set b := value β x₀ (oversampleIn d a)
  let q := (oversampleCode d a).program out0
  set μq := evalRand w₂ q (oversampleFirstTrySteps d a + 1) ⟨0, x₀⟩
  let good (k : Fin (b + 1)) : Set (RandCfg (oversampleRegs d a)) :=
    {cfg | ∃ v u, cfg = .halted v u ∧ OversamplePost d a w₂ x₀ u ∧
      value β u (oversampleOut d a) = k.val}
  let ν (k : Fin (b + 1)) := μq.toOuterMeasure (good k)
  let uP (k : Fin (b + 1)) := (ProbComp.unifFin b).eval k
  let Splus : Finset (Fin (b + 1)) := Finset.univ.filter fun k => ν k ≤ uP k
  let ES : Set (RandCfg (oversampleRegs d a)) := ⋃ k ∈ Splus, good k
  have hft := oversampleCode_firstTry_halted_le (p := q) (pc := 0) (t_rem := 1) hw₂ ha
    (Program.Contains.self q).append_left hxb hin (E := ES) fun _ hc => by
      obtain ⟨_, _, v, u, rfl, -⟩ := Set.mem_iUnion₂.mp hc
      exact ⟨v, u, rfl⟩
  have hS_lhs : ∑ k ∈ Splus, uP k ≤ ∑' k : Fin (b + 1), uP k *
      ⨅ (u : Data (oversampleRegs d a))
        (_ : OversamplePost d a w₂ x₀ u ∧ value β u (oversampleOut d a) = k.val),
        (evalRand w₂ q 1 ⟨0 + (oversampleCode d a).size, u⟩).toOuterMeasure ES := by
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun k hk => le_mul_of_one_le_right' (le_iInf₂ fun u hu => ?_)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le)
    have hqh : q[0 + (oversampleCode d a).size]? = some (.halt out0) := by simp [q, Code.program]
    have hh : evalRand w₂ q 1 ⟨0 + (oversampleCode d a).size, u⟩ =
        PMF.pure (.halted (u.regs out0) u) := by
      simp only [evalRand, runRand_succ, stepRand_halt (p := q)
        (s := ⟨0 + (oversampleCode d a).size, u⟩) hqh, pure_bind, runRand_zero, ProbComp.eval_pure]
    have hmem : RandCfg.halted (u.regs out0) u ∈ ES :=
      Set.mem_iUnion₂.mpr ⟨k, hk, u.regs out0, u, rfl, hu⟩
    rw [hh, PMF.toOuterMeasure_pure_apply]
    simp only [hmem, ↓reduceIte, le_refl]
  have hS_rhs : μq.toOuterMeasure ES ≤ ∑ k ∈ Splus, ν k := by
    simp only [ES, ν, PMF.toOuterMeasure_apply]
    rw [← (show ∀ (t : Finset (Fin (b + 1)))
      (F : Fin (b + 1) → RandCfg (oversampleRegs d a) → ℝ≥0∞),
      (∑' cfg, ∑ k ∈ t, F k cfg) = ∑ k ∈ t, ∑' cfg, F k cfg from fun t F => by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, tsum_add, ih])]
    refine tsum_le_tsum fun cfg => ?_
    by_cases hc : ∃ k ∈ Splus, cfg ∈ good k
    · obtain ⟨k, hk, hgk⟩ := hc
      rw [Set.indicator_of_mem (Set.mem_iUnion₂.mpr ⟨k, hk, hgk⟩)]
      exact (le_of_eq (by simp [hgk])).trans (Finset.single_le_sum (fun _ _ => zero_le) hk)
    · simp [hc]
  have hfin : ∑ k ∈ Splus, ν k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top <|
    (Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2).trans
      ((Finset.sum_le_univ_sum_of_nonneg (f := uP) fun _ => zero_le).trans_eq (by
        rw [← tsum_fintype (L := SummationFilter.unconditional _)]
        exact (ProbComp.unifFin b).eval.tsum_coe))
  rw [← ENNReal.add_le_add_iff_left hfin, (Finset.sum_subset (Finset.subset_univ Splus)
    fun k _ hk =>
    tsub_eq_zero_of_le (le_of_not_ge fun h =>
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))).symm,
    ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun k hk => add_tsub_cancel_of_le (Finset.mem_filter.mp hk).2]
  exact hS_lhs.trans (hft.trans (add_le_add hS_rhs le_rfl))

private theorem oversampleCode_rename_firstTry_halted_le {d a w₂ n pc t_rem : ℕ}
    {f : Fin (oversampleRegs d a) → Fin n} (hf : f.Injective)
    {p : Program .exact n} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    (hp : p.Contains pc (((oversampleCode d a).rename f).assemble pc))
    {x : Data n} (hxb : x.Bounded w₂) (hin : Bounded (radix w₂) (x.comap f) (oversampleIn d a))
    {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β (x.comap f) (oversampleIn d a)
    (∑' k : Fin (b + 1), (ProbComp.unifFin b).eval k *
        ⨅ (u : Data (oversampleRegs d a))
          (_ : OversamplePost d a w₂ (x.comap f) u ∧ value β u (oversampleOut d a) = k.val),
          (evalRand w₂ p t_rem ⟨pc + (oversampleCode d a).size, u.extend f x⟩).toOuterMeasure E) ≤
      (evalRand w₂ p (oversampleFirstTrySteps d a + t_rem) ⟨pc, x⟩).toOuterMeasure E +
        oversampleRejectProb β K (b + 1) := by
  classical
  set β := radix w₂
  set x₀ := x.comap f
  set b := value β x₀ (oversampleIn d a)
  let out0 : Fin (oversampleRegs d a) := ⟨0, by
    dsimp [oversampleRegs]
    omega⟩
  let q := (oversampleCode d a).program out0
  set μq := evalRand w₂ q (oversampleFirstTrySteps d a + 1) ⟨0, x₀⟩
  let good (k : Fin (b + 1)) : Set (RandCfg (oversampleRegs d a)) :=
    {cfg | ∃ v u, cfg = .halted v u ∧ OversamplePost d a w₂ x₀ u ∧
      value β u (oversampleOut d a) = k.val}
  let ν (k : Fin (b + 1)) := μq.toOuterMeasure (good k)
  let g (k : Fin (b + 1)) := ⨅ (u : Data (oversampleRegs d a))
    (_ : OversamplePost d a w₂ x₀ u ∧ value β u (oversampleOut d a) = k.val),
    (evalRand w₂ p t_rem ⟨pc + (oversampleCode d a).size, u.extend f x⟩).toOuterMeasure E
  have hdiff_le := oversample_firstTry_tv_le hw₂ ha (data_bounded_comap hxb f) hin out0
  have hrel_run := runRand_program_le_renamed (w := w₂) (t_rem := t_rem) hf out0 hp x hE
    (oversampleFirstTrySteps d a) 0 x₀ (Nat.zero_le _)
  rw [Nat.add_zero, Data.extend_comap hf] at hrel_run
  have hνg : ∑ k : Fin (b + 1), ν k * g k ≤
      (evalRand w₂ p (oversampleFirstTrySteps d a + t_rem) ⟨pc, x⟩).toOuterMeasure E := by
    refine le_trans ?_ hrel_run
    simp_rw [ν, μq, evalRand, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right, ProbComp.expect]
    rw [← (show ∀ (t : Finset (Fin (b + 1)))
      (F : Fin (b + 1) → RandCfg (oversampleRegs d a) → ℝ≥0∞),
      (∑' cfg, ∑ k ∈ t, F k cfg) = ∑ k ∈ t, ∑' cfg, F k cfg from fun t F => by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, tsum_add, ih])]
    refine tsum_le_tsum fun cfg => ?_
    cases cfg with
    | running _ | faulted => simp [good]
    | halted v u =>
      by_cases hex : ∃ k : Fin (b + 1),
          OversamplePost d a w₂ x₀ u ∧ value β u (oversampleOut d a) = k.val
      · obtain ⟨k, hp_u, hv_u⟩ := hex
        rw [Finset.sum_eq_single k (fun k' _ hne => by
          rw [Set.indicator_of_notMem (by
            rintro ⟨_, _, ⟨⟩, -, hv'⟩
            exact hne (Fin.ext (hv'.symm.trans hv_u))), zero_mul])
          (fun hk => absurd (Finset.mem_univ k) hk),
          Set.indicator_of_mem (show RandCfg.halted v u ∈ good k from ⟨v, u, rfl, hp_u, hv_u⟩)]
        have hg_le : g k ≤
            (evalRand w₂ p t_rem ⟨pc + (oversampleCode d a).size, u.extend f x⟩).toOuterMeasure E :=
              by
          dsimp only [g]
          exact iInf₂_le u ⟨hp_u, hv_u⟩
        rw [PMF.toOuterMeasure_apply] at hg_le
        exact mul_le_mul_right hg_le _
      · exact (le_of_eq (Finset.sum_eq_zero fun k _ => by
          rw [Set.indicator_of_notMem (by
            rintro ⟨_, _, ⟨⟩, hp_u, hv_u⟩
            exact hex ⟨k, hp_u, hv_u⟩), zero_mul])).trans zero_le
  have hg1 (k : Fin (b + 1)) : g k ≤ 1 := by
    obtain ⟨μ, -, hsup, hlaw⟩ := oversampleCode_execCodeDist hw₂ ha (data_bounded_comap hxb f) hin
    have hmem : k ∈ (μ.map (oversampleOutFin d a w₂ b)).support := by
      rw [hlaw, ProbComp.support_eval]
      exact ProbComp.mem_support_unifFin b k
    supp_cases hmem with ⟨u, hu, rfl⟩
    have hpo := hsup u hu
    exact (iInf₂_le u ⟨hpo, (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hpo.2.2.2.2)).symm⟩).trans
      (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
  dsimp only [β, b]
  rw [tsum_fintype]
  exact (Finset.sum_le_sum fun k _ =>
    ((mul_le_mul_left le_add_tsub _).trans_eq (add_mul _ _ _)).trans
      (add_le_add le_rfl (mul_le_of_le_one_right' (hg1 k)))).trans
    (by rw [Finset.sum_add_distrib]; exact add_le_add hνg hdiff_le)

private theorem execBounded_rename_evalRand_le {B : Basis} {m n w L T pc t_rem : ℕ}
    {f : Fin m → Fin n} (hf : f.Injective) {c : Code B m} {x y : Data m} {z : Data n}
    (h : ExecBounded w L c x y T) (hxz : z.comap f = x) {p : Program B n}
    (hp : p.Contains pc ((c.rename f).assemble pc)) {E : Set (RandCfg n)}
    (hE : E ⊆ RandCfg.haltedSet n) :
    (evalRand w p t_rem ⟨pc + c.size, y.extend f z⟩).toOuterMeasure E ≤
      (evalRand w p (T + t_rem) ⟨pc, z⟩).toOuterMeasure E := by
  obtain ⟨k, hk, he⟩ := h
  have hr := ((hxz ▸ he.toExec).rename hf).execRand.runRand_assemble hp
    (T := k + t_rem) (fun u hu => by supp_cases hu; omega)
  refine (evalRand_toOuterMeasure_mono w p _ hE (Nat.le_refl t_rem)).trans ?_
  refine le_trans ?_ (evalRand_toOuterMeasure_mono w p ⟨pc, z⟩ hE (Nat.add_le_add_right hk t_rem))
  change _ ≤ (runRand w p (k + t_rem) (.running ⟨pc, z⟩)).eval.toOuterMeasure E
  rw [hr]
  simp [evalRand, Code.size_rename]

private theorem code_rename_comp {k₁ k₂ k₃ : ℕ} (g₁ : Fin k₁ → Fin k₂) (g₂ : Fin k₂ → Fin k₃)
    (c : Code .exact k₁) : (c.rename g₁).rename g₂ = c.rename (g₂ ∘ g₁) := by
  have hcd (cd : Cond k₁) : (cd.rename g₁).rename g₂ = cd.rename (g₂ ∘ g₁) := by cases cd <;> rfl
  induction c with
  | skip | rand _ _ => rfl
  | op o => cases o <;> rfl
  | seq _ _ ih₁ ih₂ => exact congrArg₂ Code.seq ih₁ ih₂
  | branch cd _ _ ih₁ ih₂ =>
    have hbr : ∀ (c₁ c₂ : Cond k₃) (a₁ a₂ b₁ b₂ : Code .exact k₃),
        c₁ = c₂ → a₁ = a₂ → b₁ = b₂ → Code.branch c₁ a₁ b₁ = Code.branch c₂ a₂ b₂ := by
      rintro _ _ _ _ _ _ rfl rfl rfl; rfl
    exact hbr _ _ _ _ _ _ (hcd cd) ih₁ ih₂
  | loop cd _ ih => exact congrArg₂ Code.loop (hcd cd) ih
  | loopUntil cd _ ih => exact congrArg₂ Code.loopUntil (hcd cd) ih

private theorem multiRandCode_rename_firstTry_halted_le {r C a base S w₁ w₂ n pc t_rem : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r} {z : Data n}
    (hzb : z.Bounded w₂) (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (z.comap f))
    {p : Program .exact n} (hp : p.Contains pc (((multiRandCode C a d s).rename f).assemble pc))
    {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    (∑' k : Fin (b + 1), (ProbComp.unifFin b).eval k *
        ⨅ (w : Data n) (_ : w.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ (src.set d k.val) (w.comap f) ∧
            w.mem = z.mem),
          (evalRand w₂ p t_rem ⟨pc + (multiRandCode C a d s).size, w⟩).toOuterMeasure E) ≤
      (evalRand w₂ p (multiRandFirstTrySteps C a + t_rem) ⟨pc, z⟩).toOuterMeasure E +
        oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (b + 1) := by
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let f' := f ∘ emb
  have hf' : f'.Injective := hf.comp (scratchEmbed_injective r D _ (osRegs_le C a))
  obtain ⟨y, hy, hym, hrel_y, hbd_in, hin_val⟩ := multiRand_prepare (L := 0) hw₂ hC s hrel
  let z₁ := y.extend f z
  have hz₁b : z₁.Bounded w₂ := data_bounded_extend hf (execBounded_bounded hy hrel.tgt_bounded) hzb
  have hz₁c : z₁.comap f = y := Data.comap_extend hf y z
  have hrc : ((oversampleCode (3 * C) a).rename emb).rename f =
      (oversampleCode (3 * C) a).rename f' := code_rename_comp emb f _
  have hp_unfold : p.Contains pc ((Code.seq
      ((copyToScratch r D s (osInOff C a) (osInOff_le C a)).rename f)
      (Code.seq ((oversampleCode (3 * C) a).rename f')
        ((Code.seq (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a))
          (copyFromScratch r D (osOutOff C a) (osOut_le C a) d)).rename f))).assemble pc) := by
    rw [← hrc]; exact hp
  have hp2 := hp_unfold.append_right
  have hlen1 := Code.length_assemble ((copyToScratch r D s (osInOff C a) (osInOff_le C a)).rename f)
      pc
  simp only [Code.assemble] at hlen1
  rw [hlen1] at hp2
  have hp3 := hp2.append_right
  have hlen2 := Code.length_assemble ((oversampleCode (3 * C) a).rename f')
    (pc + ((copyToScratch r D s (osInOff C a) (osInOff_le C a)).rename f).size)
  simp only [Code.assemble] at hlen2
  rw [hlen2] at hp3
  set t_suf := osTailLen C a + (D + 1)
  have h1 := execBounded_rename_evalRand_le hf hy rfl hp_unfold.append_left hE
    (t_rem := oversampleFirstTrySteps (3 * C) a + (t_suf + t_rem))
  have hcm_z : z₁.comap f' = y.comap emb :=
    Data.ext (funext fun i => congrFun (congrArg Data.regs hz₁c) (emb i)) rfl
  have h2 := oversampleCode_rename_firstTry_halted_le hf' hw₂ ha hp2.append_left hz₁b
    (hcm_z.symm ▸ hbd_in) hE (t_rem := t_suf + t_rem)
  have hhin : value (radix w₂) (z₁.comap f') (oversampleIn (3 * C) a) = src.regs s :=
    hcm_z.symm ▸ hin_val
  dsimp only at h2
  rw [hhin] at h2
  have hsz : pc + (multiRandCode C a d s).size =
      pc + (copyToScratch r D s (osInOff C a) (osInOff_le C a)).size +
        (oversampleCode (3 * C) a).size +
        (Code.seq (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a))
          (copyFromScratch r D (osOutOff C a) (osOut_le C a) d)).size := by
    have hs : ∀ {k} (a b : Code .exact k), (a.seq b).size = a.size + b.size := fun _ _ => rfl
    have : (multiRandCode C a d s).size =
        (copyToScratch r D s (osInOff C a) (osInOff_le C a)).size +
          ((oversampleCode (3 * C) a).size +
            (Code.seq (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a))
              (copyFromScratch r D (osOutOff C a) (osOut_le C a) d)).size) := by
      unfold multiRandCode
      rw [hs, hs, Code.size_rename]
    dsimp only [D] at this ⊢
    omega
  have h3 : (∑' k : Fin (src.regs s + 1), (ProbComp.unifFin (src.regs s)).eval k *
      ⨅ (w : Data n) (_ : w.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ (src.set d k.val) (w.comap f) ∧
          w.mem = z.mem),
        (evalRand w₂ p t_rem ⟨pc + (multiRandCode C a d s).size, w⟩).toOuterMeasure E) ≤
      (∑' k : Fin (src.regs s + 1), (ProbComp.unifFin (src.regs s)).eval k *
        ⨅ (u : Data (oversampleRegs (3 * C) a))
          (_ : OversamplePost (3 * C) a w₂ (z₁.comap f') u ∧
            value (radix w₂) u (oversampleOut (3 * C) a) = k.val),
          (evalRand w₂ p (t_suf + t_rem)
            ⟨pc + ((copyToScratch r D s (osInOff C a) (osInOff_le C a)).rename f).size +
              (oversampleCode (3 * C) a).size, u.extend f' z₁⟩).toOuterMeasure E) := by
    refine tsum_le_tsum fun k => mul_le_mul_right (le_iInf₂ fun u ⟨hpu, hvu⟩ => ?_) _
    have hpu' : OversamplePost (3 * C) a w₂ (y.comap emb) u := hcm_z ▸ hpu
    obtain ⟨w₀, hw₀, hrel_w₀, hwm₀, -⟩ := multiRand_finish (L := 0) d s hrel_y hin_val hpu'
    have hcm : (u.extend f' z₁).comap f = u.extend emb y := by
      refine Data.ext (funext fun i => ?_) rfl
      · by_cases hi : ∃ j, emb j = i
        · obtain ⟨j, rfl⟩ := hi
          have h1e := hf'.extend_apply u.regs z₁.regs j
          have h2e := (scratchEmbed_injective r D _ (osRegs_le C a)).extend_apply u.regs y.regs j
          exact h1e.trans h2e.symm
        · have hi' : ¬∃ j, f' j = f i := fun ⟨j, hj⟩ => hi ⟨j, hf hj⟩
          simp only [Data.comap, Data.extend, Function.comp, Function.extend_apply' _ _ _ hi,
            Function.extend_apply' _ _ _ hi']
          exact hf.extend_apply y.regs z.regs i
    have hstep := execBounded_rename_evalRand_le hf hw₀ hcm hp3 hE (t_rem := t_rem)
    have hwb : (w₀.extend f (u.extend f' z₁)).Bounded w₂ :=
      data_bounded_extend hf (execBounded_bounded hw₀ (multiRel_extend_scratch' (osRegs_le C a)
        hrel_y hpu'.1 hpu'.2.1).tgt_bounded) (data_bounded_extend hf' hpu'.1 hz₁b)
    have hwr : MultiRel r D base S w₁ w₂ (src.set d k.val)
        ((w₀.extend f (u.extend f' z₁)).comap f) := by
      rw [Data.comap_extend hf, ← hvu]
      exact hrel_w₀
    exact (iInf₂_le _ ⟨hwb, hwr, hwm₀.trans hym⟩).trans (by
      simpa only [hsz, Code.size_rename] using hstep)
  have ht_eq : D + 1 + (oversampleFirstTrySteps (3 * C) a + (t_suf + t_rem)) =
      multiRandFirstTrySteps C a + t_rem := by
    wram_omega
  rw [Code.size_rename] at h2 h3
  rw [ht_eq] at h1
  exact h3.trans (h2.trans (add_le_add h1 le_rfl))

/-! ## Section 3: Trace scaling and dyadic worst-case lifting -/

private inductive HasTrace {α : Type} : ProbComp α → α → ℕ → Prop where
  | pure (a : α) : HasTrace (pure a) a 0
  | step {b : ℕ} {cont : Fin (b + 1) → ProbComp α} (k : Fin (b + 1)) {a : α} {q : ℕ} :
      HasTrace (cont k) a q → HasTrace (.liftBind b cont) a (q + 1)

private theorem HasTrace.mem_support {α : Type} {m : ProbComp α} {a : α} {q : ℕ}
    (h : HasTrace m a q) : a ∈ m.support := by
  induction h with
  | pure a => rfl
  | step k _ ih =>
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨k, ProbComp.mem_support_unifFin _ k, ih⟩

private theorem exists_hasTrace_of_mem_support {α : Type} {m : ProbComp α} {a : α}
    (ha : a ∈ m.support) : ∃ q, HasTrace m a q := by
  induction m using OracleComp.induction with
  | pure b =>
    have := OracleComp.eq_of_mem_supportWith_pure ha
    subst this
    exact ⟨0, .pure _⟩
  | query_bind b cont ih =>
    obtain ⟨k, -, hk⟩ := OracleComp.mem_supportWith_bind_iff.mp ha
    obtain ⟨q, hq⟩ := ih k hk
    exact ⟨q + 1, .step k hq⟩

private theorem isQueryBounded_iff_hasTrace {α : Type} {m : ProbComp α} {R : ℕ} :
    m.IsQueryBounded R ↔ ∀ a q, HasTrace m a q → q ≤ R := by
  induction m using OracleComp.induction generalizing R with
  | pure a =>
    refine ⟨fun _ b q h => ?_, fun _ => .pure a R⟩
    cases h
    exact Nat.zero_le R
  | query_bind b cont ih =>
    constructor
    · intro hb a q h
      cases h with
      | step k hk =>
        obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
        have := (ih k).mp (hcont k) a _ hk
        omega
    · intro h
      have h1 : 1 ≤ R := by
        obtain ⟨a, ha⟩ := ProbComp.support_nonempty (cont ⟨0, Nat.succ_pos b⟩)
        obtain ⟨q, hq⟩ := exists_hasTrace_of_mem_support ha
        have := h a (q + 1) (.step ⟨0, Nat.succ_pos b⟩ hq)
        omega
      rw [show R = (R - 1) + 1 by omega]
      exact .liftBind b cont (R - 1) fun k => (ih k).mpr fun a q hq => by
        have := h a (q + 1) (.step k hq)
        omega

private theorem hasTrace_bind_iff {α β : Type} {m : ProbComp α} {k : α → ProbComp β}
    {c : β} {q : ℕ} :
    HasTrace (m >>= k) c q ↔ ∃ a q₁ q₂, HasTrace m a q₁ ∧ HasTrace (k a) c q₂ ∧ q = q₁ + q₂ := by
  induction m using OracleComp.induction generalizing q with
  | pure a =>
    simp only [pure_bind]
    constructor
    · intro hc
      exact ⟨a, 0, q, .pure a, hc, (Nat.zero_add q).symm⟩
    · rintro ⟨a', q₁, q₂, h1, h2, rfl⟩
      cases h1
      simpa using h2
  | query_bind b cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, bind_assoc]
    constructor
    · intro h
      cases h with
      | step j hj =>
        obtain ⟨a, q₁, q₂, h1, h2, rfl⟩ := (ih j).mp hj
        exact ⟨a, q₁ + 1, q₂, .step j h1, h2, by omega⟩
    · rintro ⟨a, q₁, q₂, h1, h2, rfl⟩
      cases h1 with
      | @step _ _ j _ q₁' hj =>
        rw [show q₁' + 1 + q₂ = (q₁' + q₂) + 1 by omega]
        exact .step j ((ih j).mpr ⟨a, q₁', q₂, hj, h2, rfl⟩)

private theorem hasTrace_map_iff {α β : Type} {f : α → β} {m : ProbComp α} {b : β} {q : ℕ} :
    HasTrace (f <$> m) b q ↔ ∃ a, HasTrace m a q ∧ f a = b := by
  rw [← bind_pure_comp, hasTrace_bind_iff]
  constructor
  · rintro ⟨a, q₁, q₂, h1, h2, rfl⟩
    cases h2
    exact ⟨a, h1, rfl⟩
  · rintro ⟨a, h1, rfl⟩
    exact ⟨a, q, 0, h1, .pure _, rfl⟩

private def decodeSingleData (r base S w₁ w₂ : ℕ) (tailMem : ℕ → ℕ)
    (tgt : Data (singleRegs r)) : Data r :=
  ⟨fun i => tgt.regs (singleReg r i),
    fun a => if a < S then readWord base w₁ w₂ tgt.mem a else tailMem a⟩

private theorem traceSim_seq {n r w L F K extra : ℕ} {Rel : Data r → Data n → Prop}
    {dec : Data n → Data r} {c₁ c₂ : Code .exact n} {x : Data n}
    {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    {m₁' : ProbComp (Data n × ℕ)} {m₂' : Data n → ProbComp (Data n × ℕ)}
    (hdec : ∀ s u, Rel s u → dec u = s)
    (_h₁' : ExecRandBounded w L c₁ x m₁')
    (h₁t : ∀ z' q', HasTrace m₁' z' q' →
      ∃ z q, HasTrace m₁ z q ∧ Rel z.1 z'.1 ∧ z'.2 ≤ F * z.2 ∧ q' ≤ K * q)
    (h₁d : (Prod.fst <$> m₁').eval.map dec = (Prod.fst <$> m₁).eval)
    (h₂' : ∀ u, (∃ z ∈ m₁.support, Rel z.1 u) → ExecRandBounded w L c₂ u (m₂' u))
    (h₂t : ∀ u, ∀ z₁ ∈ m₁.support, Rel z₁.1 u → ∀ z' q', HasTrace (m₂' u) z' q' →
      ∃ z q, HasTrace (m₂ z₁.1) z q ∧ Rel z.1 z'.1 ∧ z'.2 ≤ F * z.2 ∧ q' ≤ K * q)
    (h₂d : ∀ u, ∀ z₁ ∈ m₁.support, Rel z₁.1 u →
      (Prod.fst <$> m₂' u).eval.map dec = (Prod.fst <$> m₂ z₁.1).eval)
    (hex : extra ≤ F * extra) :
    let m := do let z₁ ← m₁; let z₂ ← m₂ z₁.1; pure (z₂.1, z₁.2 + z₂.2 + extra)
    let m' := do let z₁ ← m₁'; let z₂ ← m₂' z₁.1; pure (z₂.1, z₁.2 + z₂.2 + extra)
    (∀ z' ∈ m₁'.support, ExecRandBounded w L c₂ z'.1 (m₂' z'.1)) ∧
    (∀ (z' : Data n × ℕ) (q' : ℕ), HasTrace m' z' q' →
      ∃ (z : Data r × ℕ) (q : ℕ), HasTrace m z q ∧ Rel z.1 z'.1 ∧ z'.2 ≤ F * z.2 ∧ q' ≤ K * q) ∧
    (Prod.fst <$> m').eval.map dec = (Prod.fst <$> m).eval := by
  have hsup₁ (z₁') (hz₁' : z₁' ∈ m₁'.support) : ∃ z₁ ∈ m₁.support, Rel z₁.1 z₁'.1 := by
    obtain ⟨q₁', hq₁'⟩ := exists_hasTrace_of_mem_support hz₁'
    obtain ⟨z₁, _, hz₁, hr₁, -⟩ := h₁t z₁' q₁' hq₁'
    exact ⟨z₁, hz₁.mem_support, hr₁⟩
  refine ⟨fun z₁' hz₁' => h₂' z₁'.1 (hsup₁ z₁' hz₁'), fun z' q' htr => ?_, ?_⟩
  · obtain ⟨z₁', q₁', q₂', htr₁, hrest, rfl⟩ := hasTrace_bind_iff.mp htr
    obtain ⟨z₂', q₂, q₃, htr₂, hpure, rfl⟩ := hasTrace_bind_iff.mp hrest
    cases hpure
    obtain ⟨z₁, r₁, hr₁t, hrel₁, hs₁, hq₁⟩ := h₁t z₁' q₁' htr₁
    obtain ⟨z₂, r₂, hr₂t, hrel₂, hs₂, hq₂⟩ := h₂t z₁'.1 z₁ hr₁t.mem_support hrel₁ z₂' q₂ htr₂
    refine ⟨(z₂.1, z₁.2 + z₂.2 + extra), r₁ + r₂,
      hasTrace_bind_iff.mpr ⟨z₁, r₁, r₂, hr₁t,
        hasTrace_bind_iff.mpr ⟨z₂, r₂, 0, hr₂t, .pure _, rfl⟩, rfl⟩, hrel₂, ?_, ?_⟩
    · change z₁'.2 + z₂'.2 + extra ≤ F * (z₁.2 + z₂.2 + extra); nlinarith
    · nlinarith
  · simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    have hl : m₁'.eval.bind (fun z₁' => (m₂' z₁'.1).eval.bind fun z₂' => PMF.pure (dec z₂'.1)) =
        ((Prod.fst <$> m₁').eval.map dec).bind fun s => (Prod.fst <$> m₂ s).eval := by
      simp only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z₁' hz₁' => ?_
      obtain ⟨z₁, hz₁, hrel₁⟩ := hsup₁ z₁' (ProbComp.support_eval _ ▸ hz₁')
      have hd := h₂d z₁'.1 z₁ hz₁ hrel₁
      rw [hdec _ _ hrel₁]
      simpa only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def] using hd
    rw [hl, h₁d]
    simp only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem traceSim_seq_expect {n r F extra : ℕ} {Rel : Data r → Data n → Prop}
    {dec : Data n → Data r} {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    {m₁' : ProbComp (Data n × ℕ)} {m₂' : Data n → ProbComp (Data n × ℕ)}
    (hdec : ∀ s u, Rel s u → dec u = s)
    (hsup₁ : ∀ z₁' ∈ m₁'.support, ∃ z₁ ∈ m₁.support, Rel z₁.1 z₁'.1)
    (h₁d : (Prod.fst <$> m₁').eval.map dec = (Prod.fst <$> m₁).eval)
    (h₁e : ProbComp.expect m₁' (fun z => (z.2 : ℝ≥0∞)) ≤
      F * ProbComp.expect m₁ (fun z => (z.2 : ℝ≥0∞)))
    (h₂e : ∀ u, ∀ z₁ ∈ m₁.support, Rel z₁.1 u →
      ProbComp.expect (m₂' u) (fun z => (z.2 : ℝ≥0∞)) ≤
        F * ProbComp.expect (m₂ z₁.1) (fun z => (z.2 : ℝ≥0∞)))
    (hex : extra ≤ F * extra) :
    ProbComp.expect (do let z₁ ← m₁'; let z₂ ← m₂' z₁.1; pure (z₂.1, z₁.2 + z₂.2 + extra))
      (fun z => (z.2 : ℝ≥0∞)) ≤
    F * ProbComp.expect (do let z₁ ← m₁; let z₂ ← m₂ z₁.1; pure (z₂.1, z₁.2 + z₂.2 + extra))
      (fun z => (z.2 : ℝ≥0∞)) := by
  let g (s : Data r) : ℝ≥0∞ := ProbComp.expect (m₂ s) fun z₂ => (z₂.2 : ℝ≥0∞)
  have hstep : ProbComp.expect m₁' (fun z₁' => ProbComp.expect (m₂' z₁'.1) fun z₂' =>
      (z₂'.2 : ℝ≥0∞)) ≤ (F : ℝ≥0∞) * ProbComp.expect m₁ (fun z₁ => g z₁.1) := by
    refine (ProbComp.expect_mono_on_support (g := fun z₁' => (F : ℝ≥0∞) * g (dec z₁'.1))
      fun z₁' hz₁' => ?_).trans ?_
    · obtain ⟨z₁, hz₁, hrel₁⟩ := hsup₁ z₁' hz₁'
      rw [hdec _ _ hrel₁]
      exact h₂e z₁'.1 z₁ hz₁ hrel₁
    · refine le_of_eq ?_
      rw [show ProbComp.expect m₁' (fun z₁' => (F : ℝ≥0∞) * g (dec z₁'.1)) =
          (F : ℝ≥0∞) * ProbComp.expect m₁' (fun z₁' => g (dec z₁'.1)) from by
          simp only [ProbComp.expect, ← ENNReal.tsum_mul_left]; congr 1; ext z; ring]
      congr 1
      calc ProbComp.expect m₁' (fun z₁' => g (dec z₁'.1))
          = ProbComp.expect (Prod.fst <$> m₁') (fun u => g (dec u)) :=
            (ProbComp.expect_map Prod.fst m₁' (fun u => g (dec u))).symm
        _ = ∑' s, ((Prod.fst <$> m₁').eval.map dec) s * g s :=
            (Cslib.Probability.PMF.tsum_map_mul (Prod.fst <$> m₁').eval dec g).symm
        _ = ∑' s, (Prod.fst <$> m₁).eval s * g s := by rw [h₁d]
        _ = ProbComp.expect (Prod.fst <$> m₁) g := rfl
        _ = ProbComp.expect m₁ (fun z₁ => g z₁.1) := ProbComp.expect_map Prod.fst m₁ g
  have hex' : (extra : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (extra : ℝ≥0∞) := by exact_mod_cast hex
  simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
    ProbComp.expect_const, add_assoc]
  calc ProbComp.expect m₁' (fun z => (z.2 : ℝ≥0∞)) +
        (ProbComp.expect m₁' (fun z₁' => ProbComp.expect (m₂' z₁'.1) fun z₂' => (z₂'.2 : ℝ≥0∞)) +
          extra)
      ≤ F * ProbComp.expect m₁ (fun z => (z.2 : ℝ≥0∞)) +
        (F * ProbComp.expect m₁ (fun z₁ => g z₁.1) + F * extra) :=
        add_le_add h₁e (add_le_add hstep hex')
    _ = F * (ProbComp.expect m₁ (fun z => (z.2 : ℝ≥0∞)) +
        (ProbComp.expect m₁ (fun z₁ => g z₁.1) + extra)) := by ring

private theorem singleExec_bind {isExact : Bool} {r base S w₁ w₂ extra : ℕ}
    {tailMem : ℕ → ℕ} {c₁ c₂ : Code (wordBasis isExact) r} {src : Data r}
    {tgt : Data (singleRegs r)} {m₁ : ProbComp (Data r × ℕ) × ProbComp (Data (singleRegs r) × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)}
    (L : ℕ) (htail : ∀ a, S ≤ a → src.mem a = tailMem a) (h₁ : ExecRandBounded w₁ S c₁ src m₁.1)
    (hm₁' : ExecRandBounded w₂ L (compileCodeSingleWithRand isExact (singleRandCode r) c₁) tgt m₁.2)
    (ht₁ : ∀ z' q', HasTrace m₁.2 z' q' → ∃ z q, HasTrace m₁.1 z q ∧
      (SingleRel r base S w₁ w₂ z.1 z'.1 ∧ (∀ a, S ≤ a → z.1.mem a = tailMem a) ∧
        ∀ a < base, z'.1.mem a = tgt.mem a) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q)
    (hd₁ : (Prod.fst <$> m₁.2).eval.map (decodeSingleData r base S w₁ w₂ tailMem) =
      (Prod.fst <$> m₁.1).eval)
    (he₁ : ProbComp.expect m₁.2 (fun z => (z.2 : ℝ≥0∞)) ≤
      singleStepFactor * ProbComp.expect m₁.1 (fun z => (z.2 : ℝ≥0∞)))
    (hextra : extra ≤ singleStepFactor * extra)
    (ih₂ : ∀ z₁ ∈ m₁.1.support, (∀ a, S ≤ a → z₁.1.mem a = tailMem a) →
      ∀ u, SingleRel r base S w₁ w₂ z₁.1 u →
        ∃ m₂', ExecRandBounded w₂ L (compileCodeSingleWithRand isExact (singleRandCode r) c₂) u
          m₂' ∧
          (∀ z' q', HasTrace m₂' z' q' → ∃ z q, HasTrace (m₂ z₁.1) z q ∧
            (SingleRel r base S w₁ w₂ z.1 z'.1 ∧ (∀ a, S ≤ a → z.1.mem a = tailMem a) ∧
              ∀ a < base, z'.1.mem a = u.mem a) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q) ∧
          (Prod.fst <$> m₂').eval.map (decodeSingleData r base S w₁ w₂ tailMem) =
            (Prod.fst <$> m₂ z₁.1).eval ∧
          ProbComp.expect m₂' (fun z => (z.2 : ℝ≥0∞)) ≤
            singleStepFactor * ProbComp.expect (m₂ z₁.1) (fun z => (z.2 : ℝ≥0∞))) :
    let dec := decodeSingleData r base S w₁ w₂ tailMem
    let RelS (s : Data r) (u : Data (singleRegs r)) :=
      SingleRel r base S w₁ w₂ s u ∧ (∀ a, S ≤ a → s.mem a = tailMem a) ∧
        ∀ a < base, u.mem a = tgt.mem a
    ∃ pick : Data (singleRegs r) → ProbComp (Data (singleRegs r) × ℕ),
      (∀ z' ∈ m₁.2.support,
        ExecRandBounded w₂ L (compileCodeSingleWithRand isExact (singleRandCode r) c₂) z'.1
          (pick z'.1)) ∧
      (∀ z' q', HasTrace (do let z₁ ← m₁.2; let z₂ ← pick z₁.1; pure (z₂.1, z₁.2 + z₂.2 + extra)) z'
        q' →
        ∃ z q, HasTrace (do let z₁ ← m₁.1; let z₂ ← m₂ z₁.1; pure (z₂.1, z₁.2 + z₂.2 + extra)) z q ∧
          RelS z.1 z'.1 ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q) ∧
      (Prod.fst <$> (m₁.2 >>= fun z₁ => pick z₁.1 >>= fun z₂ =>
        pure (z₂.1, z₁.2 + z₂.2 + extra))).eval.map dec =
        (Prod.fst <$> (do let z₁ ← m₁.1; let z₂ ← m₂ z₁.1; pure (z₂.1, z₁.2 + z₂.2 + extra))).eval ∧
      ProbComp.expect (do let z₁ ← m₁.2; let z₂ ← pick z₁.1; pure (z₂.1, z₁.2 + z₂.2 + extra))
          (fun z => (z.2 : ℝ≥0∞)) ≤
        singleStepFactor * ProbComp.expect
          (do let z₁ ← m₁.1; let z₂ ← m₂ z₁.1; pure (z₂.1, z₁.2 + z₂.2 + extra))
          (fun z => (z.2 : ℝ≥0∞)) := by
  classical
  set dec := decodeSingleData r base S w₁ w₂ tailMem
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.1.support) (a : ℕ) (ha : S ≤ a) :=
    (execRandBounded_mem_tail h₁ z₁ hz₁ a ha).trans (htail a ha)
  let pick (u : Data (singleRegs r)) : ProbComp (Data (singleRegs r) × ℕ) :=
    if h : ∃ z₁ ∈ m₁.1.support, SingleRel r base S w₁ w₂ z₁.1 u then
      (ih₂ h.choose h.choose_spec.1 (tailOf _ h.choose_spec.1) u h.choose_spec.2).choose
    else pure (u, 0)
  have hsp (u : Data (singleRegs r)) (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.1.support)
      (hru : SingleRel r base S w₁ w₂ z₁.1 u) (hmu : ∀ a < base, u.mem a = tgt.mem a) :
      ExecRandBounded w₂ L (compileCodeSingleWithRand isExact (singleRandCode r) c₂) u (pick u) ∧
      (∀ z' q', HasTrace (pick u) z' q' → ∃ z q, HasTrace (m₂ z₁.1) z q ∧
        (SingleRel r base S w₁ w₂ z.1 z'.1 ∧ (∀ a, S ≤ a → z.1.mem a = tailMem a) ∧
          ∀ a < base, z'.1.mem a = tgt.mem a) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q) ∧
      (Prod.fst <$> pick u).eval.map dec = (Prod.fst <$> m₂ z₁.1).eval ∧
      ProbComp.expect (pick u) (fun z => (z.2 : ℝ≥0∞)) ≤
        singleStepFactor * ProbComp.expect (m₂ z₁.1) (fun z => (z.2 : ℝ≥0∞)) := by
    have hex : ∃ z ∈ m₁.1.support, SingleRel r base S w₁ w₂ z.1 u := ⟨z₁, hz₁, hru⟩
    have heq : hex.choose.1 = z₁.1 :=
      (decodeSingle_eq hex.choose_spec.2 (tailOf _ hex.choose_spec.1)).symm.trans
        (decodeSingle_eq hru (tailOf _ hz₁))
    have hs := (ih₂ hex.choose hex.choose_spec.1 (tailOf _ hex.choose_spec.1) u
      hex.choose_spec.2).choose_spec
    exact ⟨(by simp only [pick, hex, ↓reduceDIte]; exact hs.1 :
        ExecRandBounded w₂ L _ u (pick u)),
      fun z' q' htr => by
        simp only [pick, hex, ↓reduceDIte] at htr
        obtain ⟨z, q, hzt, hzr, hzs, hzq⟩ := hs.2.1 z' q' htr
        exact ⟨z, q, heq ▸ hzt, ⟨hzr.1, hzr.2.1, fun a ha => (hzr.2.2 a ha).trans (hmu a ha)⟩,
          hzs, hzq⟩,
      by simp only [pick, hex, ↓reduceDIte]; rw [← heq]; exact hs.2.2.1,
      by simp only [pick, hex, ↓reduceDIte]; rw [← heq]; exact hs.2.2.2⟩
  let RelS (s : Data r) (u : Data (singleRegs r)) :=
    SingleRel r base S w₁ w₂ s u ∧ (∀ a, S ≤ a → s.mem a = tailMem a) ∧
      ∀ a < base, u.mem a = tgt.mem a
  obtain ⟨hc₂, hts, hds⟩ := traceSim_seq (extra := extra) (F := singleStepFactor) (K := 1)
    (Rel := RelS) (dec := dec) (fun _ _ hr => decodeSingle_eq hr.1 hr.2.1)
    hm₁' (by simpa using ht₁) hd₁ (fun u ⟨z₁, hz₁, hru⟩ => (hsp u z₁ hz₁ hru.1 hru.2.2).1)
    (fun u z₁ hz₁ hru => by simpa using (hsp u z₁ hz₁ hru.1 hru.2.2).2.1)
    (fun u z₁ hz₁ hru => (hsp u z₁ hz₁ hru.1 hru.2.2).2.2.1) hextra
  have hes := traceSim_seq_expect (extra := extra) (F := singleStepFactor) (Rel := RelS)
    (dec := dec) (fun _ _ hr => decodeSingle_eq hr.1 hr.2.1) (fun z₁' hz₁' => by
      obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz₁'
      obtain ⟨z₁, _, hzt, hzr, -⟩ := ht₁ z₁' q' hq'
      exact ⟨z₁, hzt.mem_support, hzr⟩) hd₁ he₁
    (fun u z₁ hz₁ hru => (hsp u z₁ hz₁ hru.1 hru.2.2).2.2.2) hextra
  exact ⟨pick, hc₂, by simpa using hts, hds, hes⟩

private theorem single_execRandBounded {isExact : Bool} {r base S w₁ w₂ : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {tailMem : ℕ → ℕ} {c : Code (wordBasis isExact) r} {src : Data r}
    {tgt : Data (singleRegs r)} {m : ProbComp (Data r × ℕ)}
    (htail : ∀ a, S ≤ a → src.mem a = tailMem a) (hrel : SingleRel r base S w₁ w₂ src tgt)
    (h : ExecRandBounded w₁ S c src m) :
    let L := base + packedWords S w₁ w₂
    let Rel (s : Data r) (u : Data (singleRegs r)) : Prop :=
      SingleRel r base S w₁ w₂ s u ∧ (∀ a, S ≤ a → s.mem a = tailMem a) ∧
        ∀ a < base, u.mem a = tgt.mem a
    ∃ m', ExecRandBounded w₂ L (compileCodeSingleWithRand isExact (singleRandCode r) c) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' →
        ∃ z q, HasTrace m z q ∧ Rel z.1 z'.1 ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q) ∧
      (Prod.fst <$> m').eval.map (decodeSingleData r base S w₁ w₂ tailMem) =
        (Prod.fst <$> m).eval ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) := by
  set L := base + packedWords S w₁ w₂
  have hcd {x : Data r} {u : Data (singleRegs r)} (hr : SingleRel r base S w₁ w₂ x u)
      (cd : Cond r) : (cd.rename (singleReg r)).Holds u ↔ cd.Holds x := by
    cases cd <;> simp only [Cond.rename, Cond.Holds, hr.reg_eq]
  induction h generalizing tgt with
  | skip =>
    refine ⟨pure (tgt, 0), by simpa [compileCodeSingleWithRand_skip] using ExecRandBounded.skip,
      fun z' q' htr => by
        cases htr
        exact ⟨(_, 0), 0, .pure _, ⟨hrel, htail, fun _ _ => rfl⟩, by omega, le_rfl⟩,
      by simp [decodeSingle_eq hrel htail, decodeSingleData], by simp⟩
  | @op o x₀ y₀ hb ho =>
    obtain ⟨y, ⟨ny, hny, hey⟩, hry, hmy⟩ := compileOpSingle_execBounded hw₂ hle hfit hrel hb ho
    have hst : ∀ a, S ≤ a → y₀.mem a = tailMem a := fun a ha =>
      (execRandBounded_mem_tail (.op hb ho) (y₀, 1) rfl a ha).trans (htail a ha)
    refine ⟨pure (y, ny), by simpa only [compileCodeSingleWithRand_op] using
      ExecRandBounded.of_execBoundedExact hey, fun z' q' htr => by
        cases htr
        exact ⟨(y₀, 1), 0, .pure _, ⟨hry, hst, hmy⟩, by omega, le_rfl⟩,
      by simp [decodeSingle_eq hry hst, decodeSingleData], by
        simpa only [ProbComp.expect_pure, Nat.cast_one, mul_one] using Nat.cast_le.mpr hny⟩
  | @rand d s x hwf =>
    have hre := hrel.reg_eq s
    refine ⟨_, by simpa only [compileCodeSingleWithRand_rand, singleRandCode] using
      ExecRandBounded.rand (L := L) (dst := singleReg r d) (hre ▸ hwf.mono hle),
      fun z' q' htr => ?_, ?_, by
        simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_one, ProbComp.expect_const,
          mul_one]
        exact_mod_cast (by decide : 1 ≤ singleStepFactor)⟩
    · obtain ⟨k, _, _, hk, hp, rfl⟩ := hasTrace_bind_iff.mp htr
      cases hp
      cases hk with
      | step j hj =>
        cases hj
        let j' : Fin (x.regs s + 1) := ⟨k.val, hre ▸ k.isLt⟩
        exact ⟨(x.set d j'.val, 1), 1,
          hasTrace_bind_iff.mpr ⟨j', 1, 0, .step j' (.pure j'), .pure _, rfl⟩,
          ⟨singleRel_set hle hrel d (hwf.of_le (Nat.le_of_lt_succ j'.isLt)), htail, fun _ _ => rfl⟩,
          by dsimp [singleStepFactor]; omega, le_rfl⟩
    · generalize hrv : tgt.regs (singleReg r s) = b₂ at hre ⊢
      subst hre
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map]
      exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k _ => congrArg PMF.pure
        (decodeSingle_eq (singleRel_set hle hrel d (hwf.of_le (Nat.le_of_lt_succ k.isLt))) htail)
  | @seq c₁ c₂ _ m₁ m₂ h₁ _ ih₁ ih₂ =>
    obtain ⟨m₁', hm₁', ht₁, hd₁, he₁⟩ := ih₁ htail hrel
    obtain ⟨pick, hc₂, hts, hds, hes⟩ := singleExec_bind (c₂ := c₂) (m₁ := (m₁, m₁')) (extra := 0)
      L htail h₁ hm₁' ht₁ hd₁ he₁ (by omega) fun z₁ hz₁ ht' u hu => ih₂ z₁ hz₁ ht' hu
    exact ⟨_, by rw [compileCodeSingleWithRand_seq]; exact ExecRandBounded.seq hm₁' hc₂,
      by simpa using hts, by simpa using hds, by simpa using hes⟩
  | @branch_pos _ _ _ _ _ hc _ ih | @branch_neg _ _ _ _ _ hc _ ih =>
    obtain ⟨m', hm', ht, hd, he⟩ := ih htail hrel
    first
      | refine ⟨_, by simpa [compileCodeSingleWithRand_branch] using
          hm'.branch_pos ((hcd hrel _).mpr hc), ?_, by simpa [Functor.map_map] using hd, ?_⟩
      | refine ⟨_, by simpa [compileCodeSingleWithRand_branch] using
          hm'.branch_neg (mt (hcd hrel _).mp hc), ?_, by simpa [Functor.map_map] using hd, ?_⟩
    · intro z' q' htr
      obtain ⟨z₀', htr₀, rfl⟩ := hasTrace_map_iff.mp htr
      obtain ⟨z₀, q, htz, hzr, hzs, hzq⟩ := ht z₀' q' htr₀
      exact ⟨(_, _), q, hasTrace_map_iff.mpr ⟨z₀, htz, rfl⟩, hzr,
        by dsimp [singleStepFactor] at hzs ⊢; omega, hzq⟩
    · simp only [ProbComp.expect_map, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        ProbComp.expect_add, ProbComp.expect_const, mul_add]
      exact add_le_add he (by norm_num [singleStepFactor])
  | @loop_exit _ _ _ hc | @loopUntil_exit _ _ _ hc =>
    first
      | refine ⟨pure (tgt, 2), by simpa [compileCodeSingleWithRand_loop] using
          ExecRandBounded.loop_exit (mt (hcd hrel _).mp hc), ?_, ?_, ?_⟩
      | refine ⟨pure (tgt, 1), by simpa [compileCodeSingleWithRand_loopUntil] using
          ExecRandBounded.loopUntil_exit ((hcd hrel _).mpr hc), ?_, ?_, ?_⟩
    · intro _ _ htr
      cases htr
      exact ⟨_, 0, .pure _, ⟨hrel, htail, fun _ _ => rfl⟩, by norm_num [singleStepFactor], le_rfl⟩
    · simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      exact congrArg PMF.pure (decodeSingle_eq hrel htail)
    · simp only [ProbComp.expect_pure, Nat.cast_one, Nat.cast_ofNat]
      norm_num [singleStepFactor]
  | @loop_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂ =>
    obtain ⟨m₁', hm₁', ht₁, hd₁, he₁⟩ := ih₁ htail hrel
    obtain ⟨pick, hc₂, hts, hds, hes⟩ := singleExec_bind (c₂ := .loop cond body) (m₁ := (m₁, m₁'))
      (extra := 2) L htail h₁ hm₁' ht₁ hd₁ he₁ (by decide) fun z₁ hz₁ ht' u hu => ih₂ z₁ hz₁ ht' hu
    exact ⟨_, by
      rw [compileCodeSingleWithRand_loop]
      exact hm₁'.loop_iter ((hcd hrel _).mpr hc) fun z' hz' => by
        rw [← compileCodeSingleWithRand_loop]
        exact hc₂ z' hz', hts, hds, hes⟩
  | @loopUntil_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂ =>
    obtain ⟨m₁', hm₁', ht₁, hd₁, he₁⟩ := ih₁ htail hrel
    obtain ⟨pick, hc₂, hts, hds, hes⟩ := singleExec_bind (c₂ := .loopUntil cond body)
      (m₁ := (m₁, m₁')) (extra := 2) L htail h₁ hm₁' ht₁ hd₁ he₁ (by decide)
      fun z₁ hz₁ ht' u hu => ih₂ z₁ hz₁ ht' hu
    exact ⟨_, by
      rw [compileCodeSingleWithRand_loopUntil]
      exact hm₁'.loopUntil_iter (mt (hcd hrel _).mp hc) fun z' hz' => by
        rw [← compileCodeSingleWithRand_loopUntil]
        exact hc₂ z' hz', hts, hds, hes⟩

private theorem queriesSatisfy_bind_inv {α β : Type} {P : ℕ → Prop} {m : ProbComp α}
    {k : α → ProbComp β} (h : OracleComp.QueriesSatisfy P (m >>= k)) :
    OracleComp.QueriesSatisfy P m ∧ ∀ a ∈ m.support, OracleComp.QueriesSatisfy P (k a) := by
  induction m using OracleComp.induction with
  | pure a =>
    exact ⟨.pure a, fun b hb => (OracleComp.eq_of_mem_supportWith_pure hb).symm ▸ h⟩
  | query_bind b cont ih =>
    have h' : OracleComp.QueriesSatisfy P (PFunctor.FreeM.liftBind b fun j => cont j >>= k) := h
    obtain ⟨hpb, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h'
    refine ⟨OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hpb, fun j => (ih j (hcont j)).1⟩,
        fun a ha => ?_⟩
    obtain ⟨j, -, hj⟩ := OracleComp.mem_supportWith_bind_iff.mp ha
    exact (ih j (hcont j)).2 a hj

private theorem queriesSatisfy_map_inv {α β : Type} {P : ℕ → Prop} {f : α → β} {m : ProbComp α}
    (h : OracleComp.QueriesSatisfy P (f <$> m)) : OracleComp.QueriesSatisfy P m :=
  (queriesSatisfy_bind_inv (bind_pure_comp f m ▸ h)).1

private def MultiLoopSynced (r d : ℕ) (cond : Cond r) (src : Data r) (u : Data (multiRegs r d)) :
    Prop :=
  u.regs (multiOneReg r d) = 1 ∧ (u.regs (multiCondReg r d) = 1 ↔ cond.Holds src)

private def multiLoopCode {isExact : Bool} {r : ℕ} (C a : ℕ) (isUntil : Bool) (cond : Cond r)
    (body : Code (wordBasis isExact) r) : Code .exact (multiRegs r (3 * oversampleCap C a)) :=
  let cap := oversampleCap C a
  let D := 3 * cap
  let guard : Cond (multiRegs r D) := .eq (multiCondReg r D) (multiOneReg r D)
  let step := Code.seq (compileCodeMultiWithRand isExact cap (multiRandCode C a) body)
    (compileCondMulti r D cond)
  if isUntil then .loopUntil guard step else .loop guard step

private theorem multi_two_pow_prepend_cond {r d base S w₁ w₂ L F K : ℕ} {tailMem : ℕ → ℕ}
    {cond : Cond r} {body : Code .exact (multiRegs r d)} {src : Data r}
    {tgt : Data (multiRegs r d)} {m : ProbComp (Data r × ℕ)} (hw₂ : 2 ≤ w₂)
    (hpos : ∀ z ∈ m.support, 1 ≤ z.2)
    (hrel : MultiRel r d base S w₁ w₂ src tgt)
    (hinner : ∀ yc, MultiRel r d base S w₁ w₂ src yc → MultiLoopSynced r d cond src yc →
      ∃ m', ExecRandBounded w₂ L body yc m' ∧
        (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧
          MultiRel r d base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
          (∀ j < base, z'.1.mem j = yc.mem j) ∧ z'.2 + (6 * d + 5) ≤ F * z.2 ∧ q' ≤ K * q) ∧
        (Prod.fst <$> m').eval.map (decodeMultiData r d base S w₁ w₂ tailMem) =
          (Prod.fst <$> m).eval) :
    ∃ m', ExecRandBounded w₂ L (.seq (compileCondMulti r d cond) body) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧
        MultiRel r d base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, z'.1.mem j = tgt.mem j) ∧ z'.2 ≤ F * z.2 ∧ q' ≤ K * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r d base S w₁ w₂ tailMem) =
        (Prod.fst <$> m).eval := by
  obtain ⟨yc, ⟨nc, hnc, hec⟩, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := L) (by omega) cond hrel
  obtain ⟨m', hm', ht, hd⟩ := hinner yc hryc ⟨hone, hcond⟩
  have hseq := ExecRandBounded.seq (ExecRandBounded.of_execBoundedExact hec) (m₂ := fun _ => m')
      fun u hu => by
    supp_cases hu
    exact hm'
  refine ⟨_, hseq, fun z' q' htr => ?_, ?_⟩
  · obtain ⟨_, q₁, q₂, h1, hrest, rfl⟩ := hasTrace_bind_iff.mp htr
    obtain ⟨z₀', q₂', q₃, h2, h3, rfl⟩ := hasTrace_bind_iff.mp hrest
    cases h1
    cases h3
    obtain ⟨z, q, htz, hzr, hztail, hzm, hzs, hzq⟩ := ht z₀' q₂' h2
    have _ := hpos z htz.mem_support
    exact ⟨z, q, htz, hzr, hztail, fun j hj => (hzm j hj).trans (congrFun hmyc j), by omega, by
        omega⟩
  · simpa [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind] using hd

private theorem multiTwoPow_branch {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {mb : ProbComp (Data r × ℕ)}
    (hc : if takePos then cond.Holds x else ¬cond.Holds x)
      (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (ih : ∀ yc, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x yc →
      ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
          (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
            (if takePos then pos else neg)) yc m' ∧
        (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace mb z q ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
          (∀ k, S ≤ k → z.1.mem k = tailMem k) ∧ (∀ k < base, z'.1.mem k = yc.mem k) ∧
          z'.2 ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
          q' ≤ oversampleDigits (3 * C) a * q) ∧
        (Prod.fst <$> m').eval.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem)
          =
          (Prod.fst <$> mb).eval) :
    let step := if takePos then 1 else 2
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          (.branch cond pos neg)) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace ((fun z => (z.1, z.2 + step)) <$> mb) z q ∧
        MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
        (∀ k, S ≤ k → z.1.mem k = tailMem k) ∧ (∀ k < base, z'.1.mem k = tgt.mem k) ∧
        z'.2 ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
        q' ≤ oversampleDigits (3 * C) a * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) =
        (Prod.fst <$> ((fun z => (z.1, z.2 + step)) <$> mb)).eval := by
  let D := 3 * oversampleCap C a
  have hFcond : 6 * D + 7 ≤ randMultiFirstTryFactor C a maxBits :=
    randMultiFirstTryFactor_ge_cond C a maxBits
  obtain ⟨yc, ⟨nc, hnc, hec⟩, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hrel
  obtain ⟨m', hm', ht, hd⟩ := ih yc hryc
  let step : ℕ := if takePos then 1 else 2
  have hbr : ExecRandBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        (.branch cond pos neg)) tgt
      (pure (yc, nc) >>= fun z₁ => ((fun z => (z.1, z.2 + step)) <$> m') >>= fun z₂ =>
        pure (z₂.1, z₁.2 + z₂.2)) := by
    rw [compileCodeMultiWithRand_branch]
    refine ExecRandBounded.seq (m₂ := fun _ => (fun z => (z.1, z.2 + step)) <$> m')
      (ExecRandBounded.of_execBoundedExact hec) fun _ hu => ?_
    supp_cases hu
    cases takePos with
    | true =>
      dsimp only [↓reduceIte, step] at hc hm' ⊢
      exact hm'.branch_pos (cond := .eq (multiCondReg r D) (multiOneReg r D))
        (neg := compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) neg)
        (by change yc.regs _ = yc.regs _; exact (hcond.mpr hc).trans hone.symm)
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceIte, step] at hc hm' ⊢
      exact hm'.branch_neg (cond := .eq (multiCondReg r D) (multiOneReg r D))
        (pos := compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) pos)
        (by change yc.regs _ ≠ yc.regs _; exact fun he => mt hcond.mp hc (he.trans hone))
  refine ⟨_, hbr, fun _ _ htr => ?_, by
    simpa only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def] using hd⟩
  obtain ⟨_, _, _, h1, hrest, rfl⟩ := hasTrace_bind_iff.mp htr
  obtain ⟨_, q₂', _, h2, h3, rfl⟩ := hasTrace_bind_iff.mp hrest
  obtain ⟨w', htw', rfl⟩ := hasTrace_map_iff.mp h2
  cases h1
  cases h3
  obtain ⟨z, q, htz, h2r, h3t, h4m, h5s, h6q⟩ := ht w' q₂' htw'
  have hs : 1 ≤ step ∧ step ≤ 2 := by cases takePos <;> decide
  exact ⟨(z.1, z.2 + step), q, hasTrace_map_iff.mpr ⟨z, htz, rfl⟩, h2r, h3t,
    fun j hj => (h4m j hj).trans (congrFun hmyc j),
    by
      have : nc + step ≤ randMultiFirstTryFactor C a maxBits * step := by
        dsimp only [D] at hnc hFcond
        nlinarith
      dsimp only
      nlinarith,
    by omega⟩

private theorem multiTwoPow_loopExit {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then cond.Holds x else ¬cond.Holds x)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt) :
    let D := 3 * oversampleCap C a
    let k : ℕ := if isU then 1 else 2
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂) (multiLoopCode C a isU cond body) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace (pure (x, k)) z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, z'.1.mem j = tgt.mem j) ∧
        z'.2 + (6 * D + 5) ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
        q' ≤ oversampleDigits (3 * C) a * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r D base S w₁ w₂ tailMem) = PMF.pure x := by
  have hFcond := randMultiFirstTryFactor_ge_cond C a maxBits
  obtain ⟨hone, hcond⟩ := hsy
  cases isU with
  | false =>
    exact ⟨pure (tgt, 2), ExecRandBounded.loop_exit (fun he => mt hcond.mp hc (he.trans hone)),
      fun _ _ htr => by
        cases htr
        exact ⟨(x, 2), 0, .pure _, hrel, htail, fun _ _ => rfl, by nlinarith, by omega⟩,
      by simp [decodeMulti_eq hrel htail]⟩
  | true =>
    exact ⟨pure (tgt, 1), ExecRandBounded.loopUntil_exit ((hcond.mpr hc).trans hone.symm),
      fun _ _ htr => by
        cases htr
        exact ⟨(x, 1), 0, .pure _, hrel, htail, fun _ _ => rfl, by nlinarith, by omega⟩,
      by simp [decodeMulti_eq hrel htail]⟩

private theorem multiTwoPow_bodyCond {isExact : Bool} {C a r base S w₁ w₂ F K : ℕ}
    (hw₂ : 2 ≤ w₂) (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ}
    {x : Data r} {m₁ : ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (h₁ : ExecRandBounded w₁ S body x m₁) {tgt : Data (multiRegs r (3 * oversampleCap C a))}
    {mb' : ProbComp (Data (multiRegs r (3 * oversampleCap C a)) × ℕ)}
    (hmb' : ExecRandBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body) tgt mb')
    (htb' : ∀ z' q', HasTrace mb' z' q' → ∃ z q, HasTrace m₁ z q ∧
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
      (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧ (∀ j < base, z'.1.mem j = tgt.mem j) ∧
      z'.2 ≤ F * z.2 ∧ q' ≤ K * q)
    (hdb' : (Prod.fst <$> mb').eval.map (decodeMultiData r
      (3 * oversampleCap C a) base S w₁ w₂ tailMem) =
      (Prod.fst <$> m₁).eval) :
    let D := 3 * oversampleCap C a
    ∃ mbc, ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (.seq (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
          (compileCondMulti r D cond)) tgt mbc ∧
      (∀ u qu, HasTrace mbc u qu → ∃ z₁ q₁, HasTrace m₁ z₁ q₁ ∧
        MultiRel r D base S w₁ w₂ z₁.1 u.1 ∧ MultiLoopSynced r D cond z₁.1 u.1 ∧
        (∀ j, S ≤ j → z₁.1.mem j = tailMem j) ∧ (∀ j < base, u.1.mem j = tgt.mem j) ∧
        u.2 ≤ F * z₁.2 + (6 * D + 5) ∧ qu ≤ K * q₁) ∧
      (Prod.fst <$> mbc).eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> m₁).eval := by
  classical
  let D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.support) (j : ℕ) (hj : S ≤ j) :=
    (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)
  let addC (u : Data (multiRegs r D)) : ProbComp (Data (multiRegs r D) × ℕ) :=
    if h : ∃ z₁ ∈ m₁.support, MultiRel r D base S w₁ w₂ z₁.1 u then
      let hcc := compileCondMulti_execBounded (L := L) (by omega) cond h.choose_spec.2
      pure (hcc.choose, hcc.choose_spec.1.choose)
    else pure (u, 0)
  refine ⟨do let z₁ ← mb'; let z₂ ← addC z₁.1; pure (z₂.1, z₁.2 + z₂.2),
    ExecRandBounded.seq hmb' (m₂ := addC) fun u hu => by
      obtain ⟨qb, hqb⟩ := exists_hasTrace_of_mem_support hu
      obtain ⟨z₁, _, hz₁, hru, -⟩ := htb' u qb hqb
      have hex : ∃ z ∈ m₁.support, MultiRel r D base S w₁ w₂ z.1 u.1 := ⟨z₁, hz₁.mem_support, hru⟩
      simp only [addC, hex, ↓reduceDIte]
      exact ExecRandBounded.of_execBoundedExact
        (compileCondMulti_execBounded (L := L)
          (by omega) cond hex.choose_spec.2).choose_spec.1.choose_spec.2,
    fun u qu htu => by
      obtain ⟨ub, q₁, _, hub, hrest, rfl⟩ := hasTrace_bind_iff.mp htu
      obtain ⟨_, _, _, huc, hp, rfl⟩ := hasTrace_bind_iff.mp hrest
      cases hp
      obtain ⟨z₁, r₁, hr₁, hru, hzt, hzm, hzs, hrq⟩ := htb' ub q₁ hub
      have hex : ∃ z ∈ m₁.support, MultiRel r D base S w₁ w₂ z.1 ub.1 := ⟨z₁, hr₁.mem_support, hru⟩
      have heq₁ : hex.choose.1 = z₁.1 :=
        (decodeMulti_eq hex.choose_spec.2 (tailOf _ hex.choose_spec.1)).symm.trans
          (decodeMulti_eq hru hzt)
      simp only [addC, hex, ↓reduceDIte] at huc
      cases huc
      have hcs := (compileCondMulti_execBounded (L := L)
          (by omega) cond hex.choose_spec.2).choose_spec
      exact ⟨z₁, r₁, hr₁, heq₁ ▸ hcs.2.1, ⟨hcs.2.2.2.1, by simpa only [heq₁] using hcs.2.2.2.2⟩,
          hzt,
        fun j hj => (congrFun hcs.2.2.1 j).trans (hzm j hj),
        by have := hcs.1.choose_spec.1; omega, by omega⟩, ?_⟩
  rw [← hdb']
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ub hub => ?_
  obtain ⟨qb, hqb⟩ := exists_hasTrace_of_mem_support (ProbComp.support_eval _ ▸ hub)
  obtain ⟨z₁, _, hz₁, hru, hzt, -⟩ := htb' ub qb hqb
  have hex : ∃ z ∈ m₁.support, MultiRel r D base S w₁ w₂ z.1 ub.1 := ⟨z₁, hz₁.mem_support, hru⟩
  have heq₁ : hex.choose.1 = z₁.1 :=
    (decodeMulti_eq hex.choose_spec.2 (tailOf _ hex.choose_spec.1)).symm.trans
      (decodeMulti_eq hru hzt)
  have hcs := (compileCondMulti_execBounded (L := L) (by omega) cond hex.choose_spec.2).choose_spec
  simp only [addC, hex, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_bind, Function.comp_apply]
  exact congrArg PMF.pure (((decodeMulti_eq hcs.2.1 (by simpa [heq₁] using hzt)).trans heq₁).trans
    (decodeMulti_eq hru hzt).symm)

private theorem multiTwoPow_loopIter {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then ¬cond.Holds x else cond.Holds x) (h₁ : ExecRandBounded w₁ S body x m₁)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (_ : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt)
    (ihb : ∃ mb', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body) tgt mb' ∧
      (∀ z' q', HasTrace mb' z' q' → ∃ z q, HasTrace m₁ z q ∧
        MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
        (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧ (∀ j < base, z'.1.mem j = tgt.mem j) ∧
        z'.2 ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
        q' ≤ oversampleDigits (3 * C) a * q) ∧
      (Prod.fst <$> mb').eval.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) =
        (Prod.fst <$> m₁).eval)
    (ihl : ∀ z₁ ∈ m₁.support, ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 u →
      MultiLoopSynced r (3 * oversampleCap C a) cond z₁.1 u →
      ∃ m₂', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (multiLoopCode C a isU cond body) u m₂' ∧
        (∀ z' q', HasTrace m₂' z' q' → ∃ z q, HasTrace (m₂ z₁.1) z q ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
          (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧ (∀ j < base, z'.1.mem j = u.mem j) ∧
          z'.2 + (6 * (3 * oversampleCap C a) + 5) ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
          q' ≤ oversampleDigits (3 * C) a * q) ∧
        (Prod.fst <$> m₂').eval.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem)
          =
          (Prod.fst <$> m₂ z₁.1).eval) :
    let D := 3 * oversampleCap C a
    let mL := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2)
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂) (multiLoopCode C a isU cond body) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace mL z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, z'.1.mem j = tgt.mem j) ∧
        z'.2 + (6 * D + 5) ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
        q' ≤ oversampleDigits (3 * C) a * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> mL).eval := by
  classical
  let D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  set F := randMultiFirstTryFactor C a maxBits
  set K := oversampleDigits (3 * C) a
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  have hFcond : 6 * D + 7 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.support) (j : ℕ) (hj : S ≤ j) :=
    (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)
  obtain ⟨mb', hmb', htb', hdb'⟩ := ihb
  obtain ⟨mbc, hmbc, hstep_sup, hbc_map⟩ :=
      multiTwoPow_bodyCond hw₂ cond body htail h₁ hmb' htb' hdb'
  let pick (u : Data (multiRegs r D)) : ProbComp (Data (multiRegs r D) × ℕ) :=
    if h : ∃ z₁ ∈ m₁.support, MultiRel r D base S w₁ w₂ z₁.1 u ∧
      MultiLoopSynced r D cond z₁.1 u then
      (ihl h.choose h.choose_spec.1 u h.choose_spec.2.1 h.choose_spec.2.2).choose
    else pure (u, 0)
  have hpk (u : Data (multiRegs r D)) {z₁ : Data r × ℕ} (hz₁ : z₁ ∈ m₁.support)
      (hru : MultiRel r D base S w₁ w₂ z₁.1 u) (hsy' : MultiLoopSynced r D cond z₁.1 u) :
      ExecRandBounded w₂ L (multiLoopCode C a isU cond body) u (pick u) ∧
      (∀ v q₂', HasTrace (pick u) v q₂' → ∃ z q, HasTrace (m₂ z₁.1) z q ∧
        MultiRel r D base S w₁ w₂ z.1 v.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, v.1.mem j = u.mem j) ∧ v.2 + (6 * D + 5) ≤ F * z.2 ∧ q₂' ≤ K * q) ∧
      (Prod.fst <$> pick u).eval.map dec = (Prod.fst <$> m₂ z₁.1).eval := by
    have hex : ∃ z ∈ m₁.support, MultiRel r D base S w₁ w₂ z.1 u ∧
        MultiLoopSynced r D cond z.1 u := ⟨z₁, hz₁, hru, hsy'⟩
    have heq₁ : hex.choose.1 = z₁.1 :=
      (decodeMulti_eq hex.choose_spec.2.1 (tailOf _ hex.choose_spec.1)).symm.trans
        (decodeMulti_eq hru (tailOf _ hz₁))
    have hs := (ihl hex.choose hex.choose_spec.1 u hex.choose_spec.2.1
        hex.choose_spec.2.2).choose_spec
    exact ⟨by simp only [pick, hex, ↓reduceDIte]; exact hs.1,
      fun v q₂' hv => by
        simp only [pick, hex, ↓reduceDIte] at hv
        exact heq₁ ▸ hs.2.1 v q₂' hv,
      by simp only [pick, hex, ↓reduceDIte]; exact heq₁ ▸ hs.2.2⟩
  have hcont : ∀ u ∈ mbc.support,
      ExecRandBounded w₂ L (multiLoopCode C a isU cond body) u.1 (pick u.1) := fun u hu => by
    obtain ⟨qu, hqu⟩ := exists_hasTrace_of_mem_support hu
    obtain ⟨z₁, _, hz₁, hru, hsy', -⟩ := hstep_sup u qu hqu
    exact (hpk u.1 hz₁.mem_support hru hsy').1
  refine ⟨do let z₁ ← mbc; let z₂ ← pick z₁.1; pure (z₂.1, z₁.2 + z₂.2 + 2), by
      cases isU with
      | false =>
        simp only [multiLoopCode, Bool.false_eq_true, ↓reduceIte] at hc hcont ⊢
        exact ExecRandBounded.loop_iter (m₂ := pick)
          (by change tgt.regs _ = _; exact (hsy.2.mpr hc).trans hsy.1.symm) hmbc hcont
      | true =>
        simp only [multiLoopCode, ↓reduceIte] at hc hcont ⊢
        exact ExecRandBounded.loopUntil_iter (m₂ := pick)
          (by change tgt.regs _ ≠ _; exact fun he => mt hsy.2.mp hc (he.trans hsy.1)) hmbc hcont,
    fun z' q' htr => ?_, ?_⟩
  · obtain ⟨u, q₁, _, hu, hrest, rfl⟩ := hasTrace_bind_iff.mp htr
    obtain ⟨v, q₂', _, hv, hp, rfl⟩ := hasTrace_bind_iff.mp hrest
    cases hp
    obtain ⟨z₁, r₁, hr₁, hru, hsy', _, hzm, hzs, hrq⟩ := hstep_sup u q₁ hu
    obtain ⟨z₂, r₂, hr₂, hrv, hzt₂, hzm₂, hzs₂, hrq₂⟩ :=
      (hpk u.1 hr₁.mem_support hru hsy').2.1 v q₂' hv
    exact ⟨(z₂.1, z₁.2 + z₂.2 + 2), r₁ + r₂, hasTrace_bind_iff.mpr
      ⟨z₁, r₁, r₂, hr₁, hasTrace_bind_iff.mpr ⟨z₂, r₂, 0, hr₂, .pure _, rfl⟩, rfl⟩,
      hrv, hzt₂, fun j hj => (hzm₂ j hj).trans (hzm j hj),
      by
        have hFcond : 6 * D + 7 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
        dsimp only [D] at *
        nlinarith,
      by nlinarith⟩
  · simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun u => (Prod.fst <$> m₂ (dec u.1)).eval)
      fun u hu => by
        obtain ⟨qu, hqu⟩ := exists_hasTrace_of_mem_support (ProbComp.support_eval _ ▸ hu)
        obtain ⟨z₁, _, hz₁, hru, hsy', hzt, -⟩ := hstep_sup u qu hqu
        have h := (hpk u.1 hz₁.mem_support hru hsy').2.2
        rw [show z₁.1 = dec u.1 from (decodeMulti_eq hru hzt).symm] at h
        simpa only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
          dec, D] using h]
    simpa [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
      congrArg (fun ν => ν.bind fun s => (Prod.fst <$> m₂ s).eval) hbc_map

private theorem multiTwoPow_seq {isExact : Bool} {C a r base S w₁ w₂ F K : ℕ}
    {tailMem : ℕ → ℕ} {c₁ c₂ : Code (wordBasis isExact) r} {x : Data r}
    {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k) (h₁ : ExecRandBounded w₁ S c₁ x m₁)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    {m₁' : ProbComp (Data (multiRegs r (3 * oversampleCap C a)) × ℕ)}
    (hm₁' : ExecRandBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₁) tgt m₁')
    (ht₁ : ∀ z' q', HasTrace m₁' z' q' → ∃ z q, HasTrace m₁ z q ∧
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
      (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧ (∀ j < base, z'.1.mem j = tgt.mem j) ∧
      z'.2 + 0 ≤ F * z.2 ∧ q' ≤ K * q)
    (hd₁ : (Prod.fst <$> m₁').eval.map (decodeMultiData r
      (3 * oversampleCap C a) base S w₁ w₂ tailMem) =
      (Prod.fst <$> m₁).eval)
    (ih₂ : ∀ z₁ ∈ m₁.support, ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 u →
      ∃ m₂', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
          (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u m₂' ∧
        (∀ z' q', HasTrace m₂' z' q' → ∃ z q, HasTrace (m₂ z₁.1) z q ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
          (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧ (∀ j < base, z'.1.mem j = u.mem j) ∧
          z'.2 + 0 ≤ F * z.2 ∧ q' ≤ K * q) ∧
        (Prod.fst <$> m₂').eval.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem)
          =
          (Prod.fst <$> m₂ z₁.1).eval) :
    let D := 3 * oversampleCap C a
    let m := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2)
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) (.seq c₁ c₂)) tgt
          m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, z'.1.mem j = tgt.mem j) ∧ z'.2 + 0 ≤ F * z.2 ∧ q' ≤ K * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> m).eval := by
  classical
  let D := 3 * oversampleCap C a
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.support) (j : ℕ) (hj : S ≤ j) :=
    (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)
  let pick (u : Data (multiRegs r D)) : ProbComp (Data (multiRegs r D) × ℕ) :=
    if h : ∃ z₁ ∈ m₁.support, MultiRel r D base S w₁ w₂ z₁.1 u then
      (ih₂ h.choose h.choose_spec.1 u h.choose_spec.2).choose
    else pure (u, 0)
  have hsp u z₁ (hz₁ : z₁ ∈ m₁.support) (hru : MultiRel r D base S w₁ w₂ z₁.1 u)
      (hmu : ∀ j < base, u.mem j = tgt.mem j) :
      ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u (pick u) ∧
      (∀ z' q', HasTrace (pick u) z' q' → ∃ z q, HasTrace (m₂ z₁.1) z q ∧
        (MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
          ∀ j < base, z'.1.mem j = tgt.mem j) ∧ z'.2 ≤ F * z.2 ∧ q' ≤ K * q) ∧
      (Prod.fst <$> pick u).eval.map dec = (Prod.fst <$> m₂ z₁.1).eval := by
    have hex : ∃ z ∈ m₁.support, MultiRel r D base S w₁ w₂ z.1 u := ⟨z₁, hz₁, hru⟩
    have heq : hex.choose.1 = z₁.1 := (decodeMulti_eq hex.choose_spec.2
      (tailOf _ hex.choose_spec.1)).symm.trans (decodeMulti_eq hru (tailOf _ hz₁))
    have hs := (ih₂ hex.choose hex.choose_spec.1 u hex.choose_spec.2).choose_spec
    exact ⟨by simp only [pick, hex, ↓reduceDIte]; exact hs.1,
      fun z' q' htr => by
        simp only [pick, hex, ↓reduceDIte] at htr
        obtain ⟨z, q, h1, h2, h3, h4, h5, h6⟩ := hs.2.1 z' q' htr
        exact ⟨z, q, heq ▸ h1, ⟨h2, h3, fun j hj => (h4 j hj).trans (hmu j hj)⟩, by omega, h6⟩,
      by simp only [pick, hex, ↓reduceDIte]; rw [← heq]; exact hs.2.2⟩
  obtain ⟨hc₂, hts, hds⟩ := traceSim_seq (extra := 0) (F := F) (K := K)
    (Rel := fun s u => MultiRel r D base S w₁ w₂ s u ∧ (∀ j, S ≤ j → s.mem j = tailMem j) ∧
      ∀ j < base, u.mem j = tgt.mem j) (dec := dec) (fun _ _ hr => decodeMulti_eq hr.1 hr.2.1)
    hm₁' (fun z' q' htr => let ⟨z, q, h1, h2, h3, h4, h5, h6⟩ := ht₁ z' q' htr
      ⟨z, q, h1, ⟨h2, h3, h4⟩, by omega, h6⟩) hd₁
    (fun u ⟨z₁, hz₁, hru⟩ => (hsp u z₁ hz₁ hru.1 hru.2.2).1)
    (fun u z₁ hz₁ hru => (hsp u z₁ hz₁ hru.1 hru.2.2).2.1)
    (fun u z₁ hz₁ hru => (hsp u z₁ hz₁ hru.1 hru.2.2).2.2) (by omega)
  exact ⟨_, by rw [compileCodeMultiWithRand_seq]; exact ExecRandBounded.seq hm₁' hc₂,
    fun z' q' htr => let ⟨z, q, h1, h2, h3, h4⟩ := hts z' q' htr
      ⟨z, q, by simpa using h1, h2.1, h2.2.1, h2.2.2, by simpa using h3, h4⟩, by simpa using hds⟩

private theorem multiTwoPow_rand {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (d s : Fin r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    {tgt : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hpow : OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t)
      (ProbComp.unifFin (x.regs s) >>= fun k => pure (x.set d k.val, 1))) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let L := base + packedWords S w₁ w₂
    let m : ProbComp (Data r × ℕ) :=
      ProbComp.unifFin (x.regs s) >>= fun k => pure (x.set d k.val, 1)
    ∃ m', ExecRandBounded w₂ L
        (compileCodeMultiWithRand isExact cap (multiRandCode C a) (.rand d s)) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ k, S ≤ k → z.1.mem k = tailMem k) ∧
        (∀ k < base, z'.1.mem k = tgt.mem k) ∧
        z'.2 + 0 ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
        q' ≤ oversampleDigits (3 * C) a * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> m).eval := by
  let D := 3 * oversampleCap C a
  have hFrand : multiRandFirstTrySteps C a ≤ randMultiFirstTryFactor C a maxBits := le_max_right _ _
  obtain ⟨t, ht⟩ : ∃ t, x.regs s + 1 = 2 ^ t :=
    (OracleComp.QueriesSatisfy.liftBind_iff.mp (queriesSatisfy_bind_inv hpow).1).1
  obtain ⟨m', hm', hqm', hsup', hlaw'⟩ :=
    multiRandCode_execRandBounded_two_pow (L := base + packedWords S w₁ w₂) hw₂ hC d s hrel ht
  refine ⟨m', by simpa only [compileCodeMultiWithRand_rand] using hm', fun z' q' htr => ?_, ?_⟩
  · obtain ⟨hst, hmm, k, hrelk⟩ := hsup' z' htr.mem_support
    exact ⟨(x.set d k.val, 1), 1,
      hasTrace_bind_iff.mpr ⟨k, 1, 0, .step k (.pure k), .pure _, rfl⟩,
      hrelk, htail, fun j _ => congrFun hmm j, by omega,
      (isQueryBounded_iff_hasTrace.mp hqm' z' q' htr).trans (by omega)⟩
  · rw [Cslib.Probability.PMF.map_congr_on_support _ _ (decodeMultiData r D base S w₁ w₂ x.mem)
      fun u hu => by
        supp_cases hu with ⟨z', hz', rfl⟩
        obtain ⟨-, -, k, hrelk⟩ := hsup' z' (ProbComp.support_eval _ ▸ hz')
        exact (decodeMulti_eq hrelk htail).trans (decodeMulti_eq hrelk fun _ _ => rfl).symm, hlaw']
    simp [ProbComp.eval_map, PMF.map]

private theorem multi_execRandBounded_two_pow_core {isExact : Bool}
    {C a r base S w₁ w₂ maxBits : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) {tailMem : ℕ → ℕ}
    {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits) {src : Data r}
    {m : ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → src.mem k = tailMem k)
    (h : ExecRandBounded w₁ S c src m)
    (hpow : OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t) m) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let L := base + packedWords S w₁ w₂
    let F := randMultiFirstTryFactor C a maxBits
    let K := oversampleDigits (3 * C) a
    let post (baseMem : ℕ → ℕ) (slack : ℕ) (m' : ProbComp (Data (multiRegs r D) × ℕ)) : Prop :=
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ k, S ≤ k → z.1.mem k = tailMem k) ∧
        (∀ k < base, z'.1.mem k = baseMem k) ∧ z'.2 + slack ≤ F * z.2 ∧ q' ≤ K * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> m).eval
    (∀ tgt, MultiRel r D base S w₁ w₂ src tgt →
      ∃ m', ExecRandBounded w₂ L (compileCodeMultiWithRand isExact cap (multiRandCode C a) c) tgt
        m' ∧
        post tgt.mem 0 m') ∧
    (∀ isUntil cond body, c = (if isUntil then .loopUntil cond body else .loop cond body) →
      ∀ tgt, MultiRel r D base S w₁ w₂ src tgt → MultiLoopSynced r D cond src tgt →
        ∃ m', ExecRandBounded w₂ L (multiLoopCode C a isUntil cond body) tgt m' ∧
          post tgt.mem (6 * D + 5) m') := by
  classical
  let cap := oversampleCap C a
  let D := 3 * cap
  set L := base + packedWords S w₁ w₂
  set F := randMultiFirstTryFactor C a maxBits
  set K := oversampleDigits (3 * C) a
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  induction h with
  | @skip x =>
    refine ⟨fun tgt hrel => ⟨pure (tgt, 0),
      by simpa only [compileCodeMultiWithRand_skip] using ExecRandBounded.skip,
      fun _ _ htr => by
        cases htr
        exact ⟨(x, 0), 0, .pure _, hrel, htail, fun _ _ => rfl, by omega, by omega⟩,
      by simp [decodeMulti_eq hrel htail]⟩, fun u _ _ hc => by cases u <;> cases hc⟩
  | @op o x y hb ho =>
    refine ⟨fun tgt hrel => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨yt, ⟨ny, hny, hey⟩, hry, hmy⟩ :=
      compileOpMulti_execBounded hw₂ (cap_mul_le hC) hfit hbits hrel hb ho
    have hst : ∀ k, S ≤ k → y.mem k = tailMem k := fun k hk =>
      (execRandBounded_mem_tail (.op hb ho) (y, 1) rfl k hk).trans (htail k hk)
    exact ⟨pure (yt, ny), by simpa only [compileCodeMultiWithRand_op] using
      ExecRandBounded.of_execBoundedExact hey, fun _ _ htr => by
        cases htr
        exact ⟨(y, 1), 0, .pure _, hry, hst, hmy, by nlinarith, by omega⟩,
      by simp [decodeMulti_eq hry hst]⟩
  | @rand d s x _ =>
    exact ⟨fun tgt hrel => multiTwoPow_rand hw₂ hC d s htail hrel hpow,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @seq _ _ _ _ _ h₁ _ ih₁ ih₂ =>
    refine ⟨fun tgt hrel => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨hp₁, hp₂⟩ := queriesSatisfy_bind_inv hpow
    obtain ⟨m₁', hm₁', ht₁, hd₁⟩ := (ih₁ (le_trans (le_max_left _ _) hbits) htail hp₁).1 tgt hrel
    exact multiTwoPow_seq htail h₁ tgt hm₁' ht₁ hd₁ fun z₁ hz₁ =>
      (ih₂ z₁ hz₁ (le_trans (le_max_right _ _) hbits)
        (fun j hj => (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj))
        (queriesSatisfy_bind_inv (hp₂ _ hz₁)).1).1
  | @branch_pos cond pos neg _ _ hc _ ih =>
    exact ⟨fun tgt hrel => multiTwoPow_branch hw₂ true cond pos neg hc tgt hrel fun yc hryc =>
      (ih (le_trans (le_max_left _ _) hbits) htail (queriesSatisfy_map_inv hpow)).1 yc hryc,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @branch_neg cond pos neg _ _ hc _ ih =>
    exact ⟨fun tgt hrel => multiTwoPow_branch hw₂ false cond pos neg hc tgt hrel fun yc hryc =>
      (ih (le_trans (le_max_right _ _) hbits) htail (queriesSatisfy_map_inv hpow)).1 yc hryc,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @loop_exit cond body _ hc =>
    have hi := multiTwoPow_loopExit (C := C) (a := a) (w₁ := w₁) (maxBits := maxBits) (w₂ := w₂)
      (base := base) (S := S) false cond body htail hc
    exact ⟨fun tgt hrel => by
      rw [compileCodeMultiWithRand_loop]
      exact multi_two_pow_prepend_cond hw₂ (fun z hz => by supp_cases hz; omega) hrel hi, by
      rintro ⟨⟩ _ _ heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hi
      · cases heq⟩
  | @loopUntil_exit cond body _ hc =>
    have hi := multiTwoPow_loopExit (C := C) (a := a) (w₁ := w₁) (maxBits := maxBits) (w₂ := w₂)
      (base := base) (S := S) true cond body htail hc
    exact ⟨fun tgt hrel => by
      rw [compileCodeMultiWithRand_loopUntil]
      exact multi_two_pow_prepend_cond hw₂ (fun z hz => by supp_cases hz; omega) hrel hi, by
      rintro ⟨⟩ _ _ heq
      · cases heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hi⟩
  | @loop_iter cond body _ _ _ hc h₁ _ ih₁ ih₂ =>
    obtain ⟨hp₁, hp₂⟩ := queriesSatisfy_bind_inv hpow
    have hi tgt hrel hsy := multiTwoPow_loopIter hw₂ false cond body htail hc h₁ tgt hrel hsy
      ((ih₁ hbits htail hp₁).1 tgt hrel) fun z₁ hz₁ u hru hsy' =>
        (ih₂ z₁ hz₁ hbits (fun j hj => (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj))
          (queriesSatisfy_bind_inv (hp₂ _ hz₁)).1).2 false cond body rfl u hru hsy'
    exact ⟨fun tgt hrel => by
      rw [compileCodeMultiWithRand_loop]
      exact multi_two_pow_prepend_cond hw₂
        (fun z hz => by supp_cases hz with ⟨_, _, _, _, rfl⟩; omega) hrel hi, by
      rintro ⟨⟩ _ _ heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hi
      · cases heq⟩
  | @loopUntil_iter cond body _ _ _ hc h₁ _ ih₁ ih₂ =>
    obtain ⟨hp₁, hp₂⟩ := queriesSatisfy_bind_inv hpow
    have hi tgt hrel hsy := multiTwoPow_loopIter hw₂ true cond body htail hc h₁ tgt hrel hsy
      ((ih₁ hbits htail hp₁).1 tgt hrel) fun z₁ hz₁ u hru hsy' =>
        (ih₂ z₁ hz₁ hbits (fun j hj => (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj))
          (queriesSatisfy_bind_inv (hp₂ _ hz₁)).1).2 true cond body rfl u hru hsy'
    exact ⟨fun tgt hrel => by
      rw [compileCodeMultiWithRand_loopUntil]
      exact multi_two_pow_prepend_cond hw₂
        (fun z hz => by supp_cases hz with ⟨_, _, _, _, rfl⟩; omega) hrel hi, by
      rintro ⟨⟩ _ _ heq
      · cases heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hi⟩

private theorem bidir_exactWidth_step {r C a base S w₁ w₂ : ℕ} {src : Data r}
    {tgt : Data (randBidirRegs r C a)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r))) :
    let D := 3 * oversampleCap C a
    let wSlot := Fin.castAdd r (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩)
    let t₁ := tgt.set wSlot w₂
    t₁.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ src (t₁.comap (Fin.castAdd r)) ∧
      t₁.regs wSlot = w₂ ∧ t₁.regs (Fin.castAdd r (multiWidthReg r D)) = w₁ ∧
      t₁.mem = tgt.mem := by
  set D := 3 * oversampleCap C a
  set wSlot := Fin.castAdd r (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩)
  set t₁ := tgt.set wSlot w₂
  have ht₁b : t₁.Bounded w₂ := htb.set (fits_self w₂)
  have hrel₁ : MultiRel r D base S w₁ w₂ src (t₁.comap (Fin.castAdd r)) :=
    multiRel_frame_ge hrel (data_bounded_comap ht₁b _) (fun k hk =>
      Function.update_of_ne (fun h => by
        have := congrArg Fin.val h
        dsimp [wSlot, multiScratch] at this
        omega) _ _) rfl
  exact ⟨ht₁b, hrel₁, by simp, hrel₁.width_eq, rfl⟩

private theorem single_bidir_pack_step {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {c : Code (wordBasis isExact) r} {src : Data r}
    {m : ProbComp (Data r × ℕ)} {u : Data (randBidirRegs r C a)}
    {ms : ProbComp (Data (singleRegs r) × ℕ)} {baseMem : ℕ → ℕ}
    (h : ExecRandBounded w₁ S c src m) (hub : u.Bounded w₂) (hum : ∀ j < base, u.mem j = baseMem j)
    (hms : ExecRandBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeSingleWithRand isExact (singleRandCode r) c)
        (u.comap (bidirSingleMap r (oversampleCap C a))) ms)
    (hts : ∀ z' q', HasTrace ms z' q' → ∃ z q, HasTrace m z q ∧
      (SingleRel r base S w₁ w₂ z.1 z'.1 ∧ (∀ addr, S ≤ addr → z.1.mem addr = src.mem addr) ∧
        ∀ addr < base, z'.1.mem addr = u.mem addr) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q)
    (hds : (Prod.fst <$> ms).eval.map (decodeSingleData r base S w₁ w₂ src.mem) =
      (Prod.fst <$> m).eval) :
    let cap := oversampleCap C a
    let D := 3 * cap
    ∃ packFn : Data (singleRegs r) × ℕ → Data (randBidirRegs r C a) × ℕ,
      ∃ packOne : Data (randBidirRegs r C a) → ProbComp (Data (randBidirRegs r C a) × ℕ),
        (∀ v ∈ ((hms.rename (bidirSingleMap_injective r cap)) |> fun _ =>
          ((fun z => (z.1.extend (bidirSingleMap r cap) u, z.2)) <$> ms).support),
          ExecRandBounded w₂ (base + packedWords S w₁ w₂) (packAllRegsCode r D) v.1 (packOne v.1)) ∧
        (∀ z' : Data (singleRegs r) × ℕ,
          (packOne (z'.1.extend (bidirSingleMap r cap) u) >>= fun w₂ => pure (w₂.1, z'.2 + w₂.2)) =
            pure (packFn z')) ∧
        (∀ z' q', HasTrace ms z' q' → ∃ z q, HasTrace m z q ∧ (packFn z').1.Bounded w₂ ∧
          MultiRel r D base S w₁ w₂ z.1 ((packFn z').1.comap (Fin.castAdd r)) ∧
          (∀ j, S ≤ j → z.1.mem j = src.mem j) ∧ (∀ j < base, (packFn z').1.mem j = baseMem j) ∧
          (packFn z').2 ≤ z'.2 + r * (3 * D + 8) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q) ∧
        (Prod.fst <$> (packFn <$> ms)).eval.map (fun y => decodeMultiData r D base S w₁ w₂ src.mem
          (y.comap (Fin.castAdd r))) = (Prod.fst <$> m).eval := by
  classical
  let cap := oversampleCap C a
  let D := 3 * cap
  have hinj := bidirSingleMap_injective r cap
  let packOk (v : Data (randBidirRegs r C a)) : Prop :=
    ∃ z ∈ m.support, v.Bounded w₂ ∧ SingleRel r base S w₁ w₂ z.1 (v.comap (bidirSingleMap r cap))
  let packOne (v : Data (randBidirRegs r C a)) : ProbComp (Data (randBidirRegs r C a) × ℕ) :=
    if hp : packOk v then
      let pk := packAllRegsCode_exec hw₂ (cap_mul_le hC) hp.choose_spec.2.1 hp.choose_spec.2.2
      pure (pk.choose, pk.choose_spec.1.choose)
    else pure (v, 0)
  let packFn (z' : Data (singleRegs r) × ℕ) : Data (randBidirRegs r C a) × ℕ :=
    let v := z'.1.extend (bidirSingleMap r cap) u
    if hp : packOk v then
      let pk := packAllRegsCode_exec hw₂ (cap_mul_le hC) hp.choose_spec.2.1 hp.choose_spec.2.2
      (pk.choose, z'.2 + pk.choose_spec.1.choose)
    else (v, z'.2 + 0)
  have hpk z' q' (hq' : HasTrace ms z' q') :
      ∃ z q, HasTrace m z q ∧ ∃ hex : packOk (z'.1.extend (bidirSingleMap r cap) u),
        hex.choose.1 = z.1 ∧ (∀ j, S ≤ j → z.1.mem j = src.mem j) ∧
        (∀ j < base, z'.1.mem j = u.mem j) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q := by
    obtain ⟨z, q, hzt, ⟨hrs, hst, hsm⟩, hzs, hzq⟩ := hts z' q' hq'
    let v := z'.1.extend (bidirSingleMap r cap) u
    have hex : packOk v := ⟨z, hzt.mem_support, data_bounded_extend hinj hrs.tgt_bounded hub, by
      simpa [v, Data.comap_extend hinj] using hrs⟩
    have heq : hex.choose.1 = z.1 :=
      (decodeSingle_eq hex.choose_spec.2.2
        (execRandBounded_mem_tail h _ hex.choose_spec.1)).symm.trans
        (by simpa [v, Data.comap_extend hinj] using decodeSingle_eq hrs hst)
    exact ⟨z, q, hzt, hex, heq, hst, hsm, hzs, hzq⟩
  refine ⟨packFn, packOne, fun v hv => ?_,
    fun z' => by dsimp only [packOne, packFn, cap]; split_ifs <;> simp,
    fun z' q' hq' => ?_, ?_⟩
  · supp_cases hv with ⟨z', hz', rfl⟩
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
    obtain ⟨_, _, _, hex, -⟩ := hpk z' q' hq'
    have pk := (packAllRegsCode_exec hw₂ (cap_mul_le hC) hex.choose_spec.2.1
      hex.choose_spec.2.2).choose_spec
    change ExecRandBounded w₂ _ _ _ (packOne (z'.1.extend (bidirSingleMap r cap) u))
    rw [show packOne (z'.1.extend (bidirSingleMap r cap) u) = pure _ from by
      dsimp only [packOne]; split_ifs; rfl]
    exact ExecRandBounded.of_execBoundedExact
      (.of_exec_regOnly (packAllRegsCode_isRegOnlyCode r D) pk.1.choose_spec.2)
  · obtain ⟨z, q, hzt, hex, heq, hst, hsm, hzs, hzq⟩ := hpk z' q' hq'
    have pk := (packAllRegsCode_exec hw₂ (cap_mul_le hC) hex.choose_spec.2.1
      hex.choose_spec.2.2).choose_spec
    simp only [packFn, hex, ↓reduceDIte]
    exact ⟨z, q, hzt, pk.2.1, heq ▸ pk.2.2.2, hst,
      fun j hj => (congrFun pk.2.2.1 j).trans ((hsm j hj).trans (hum j hj)),
      Nat.add_le_add_left pk.1.choose_spec.1 _, hzs, hzq⟩
  · rw [← hds]
    simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun z' hz' => ?_
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support (ProbComp.support_eval _ ▸ hz')
    obtain ⟨_, _, _, hex, -⟩ := hpk z' q' hq'
    have pk := (packAllRegsCode_exec hw₂ (cap_mul_le hC) hex.choose_spec.2.1
      hex.choose_spec.2.2).choose_spec
    simp only [packFn, hex, ↓reduceDIte]
    have hhex : SingleRel r base S w₁ w₂ hex.choose.1 z'.1 := by
      simpa only [Data.comap_extend hinj] using hex.choose_spec.2.2
    exact (decodeMulti_eq pk.2.2.2 (execRandBounded_mem_tail h _ hex.choose_spec.1)).trans
      (decodeSingle_eq hhex (execRandBounded_mem_tail h _ hex.choose_spec.1)).symm

private theorem single_bidir_execRandBounded {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    ∃ m', ExecRandBounded w₂ L (compileCodeRand isExact C a c) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧ z'.1.Bounded w₂ ∧
        MultiRel r D base S w₁ w₂ z.1 (z'.1.comap (Fin.castAdd r)) ∧
        (∀ addr, S ≤ addr → z.1.mem addr = src.mem addr) ∧
        (∀ addr < base, z'.1.mem addr = tgt.mem addr) ∧
        z'.2 ≤ singleStepFactor * z.2 + randBidirOverhead r C a ∧ q' ≤ q) ∧
      (Prod.fst <$> m').eval.map (fun y => decodeMultiData r D base S w₁ w₂ src.mem
          (y.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) +
          randBidirOverhead r C a := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set L := base + packedWords S w₁ w₂
  set wSlot := Fin.castAdd r (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩)
  set t₁ := tgt.set wSlot w₂
  obtain ⟨ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step htb hrel
  have h1 : ExecBoundedExact (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt t₁ 1 :=
    .of_exec_regOnly trivial (.op (by
      simp [Op.exactWidth, Op.eval, StandardOp.evalExact, Data.put, fits_self, t₁]))
  obtain ⟨u, ⟨nu, hnu, heu⟩, hub, hum, hru⟩ := unpackAllRegsCode_exec hw₂ hle ht₁b hrel₁
  obtain ⟨ms, hms, hts, hds, hes⟩ :=
    single_execRandBounded (by omega) hle hfit (fun _ _ => rfl) hru h
  obtain ⟨packFn, packOne, hpo, hpeq, hptr, hpds⟩ :=
    single_bidir_pack_step hw₂ hC h hub (fun j _ => congrFun hum j) hms hts hds
  have hps := ExecRandBounded.seq (hms.rename (bidirSingleMap_injective r cap)) hpo
  have hbody := ExecRandBounded.seq (m₂ := fun _ => _)
      (ExecRandBounded.of_execBoundedExact (.of_exec_regOnly
    (unpackAllRegsCode_isRegOnlyCode r D) heu)) fun _ hw => by supp_cases hw; exact hps
  have hfull := ExecRandBounded.seq (m₂ := fun _ => _) (ExecRandBounded.of_execBoundedExact h1)
      fun _ hw => by
    supp_cases hw
    exact ExecRandBounded.branch_neg
      (cond := Cond.lt wSlot (Fin.castAdd r (multiWidthReg r D)))
      (pos := (compileCodeMultiWithRand isExact cap (multiRandCode C a) c).rename (Fin.castAdd r))
      (by change ¬(t₁.regs wSlot < t₁.regs _); rw [hwSlot, hw₁eq]; omega) hbody
  let stepFn z' := ((packFn z').1, 1 + (nu + (packFn z').2 + 2))
  have hinner : (do
      let w₁ ← (fun z => (z.1.extend (bidirSingleMap r cap) u, z.2)) <$> ms
      let w₂ ← packOne w₁.1
      pure (w₂.1, w₁.2 + w₂.2)) = packFn <$> ms := by
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr hpeq
  have hm_eq : (do
      let z₁ ← pure (t₁, 1)
      let z₂ ← (fun z => (z.1, z.2 + 2)) <$> (do
        let z₁' ← pure (u, nu)
        let z₂' ← (do
          let w₁ ← (fun z => (z.1.extend (bidirSingleMap r cap) u, z.2)) <$> ms
          let w₂ ← packOne w₁.1
          pure (w₂.1, w₁.2 + w₂.2))
        pure (z₂'.1, z₁'.2 + z₂'.2))
      pure (z₂.1, z₁.2 + z₂.2)) = stepFn <$> ms := by
    rw [hinner]
    simp only [pure_bind, ← bind_pure_comp, bind_assoc, stepFn]
  have hov_le {k np : ℕ} (hnp : np ≤ k + r * (3 * D + 8)) :
      1 + (nu + np + 2) ≤ k + randBidirOverhead r C a := by
    have hsum : 1 + (r * (10 * D + 17) + (r * (3 * D + 8) + 2)) = randBidirOverhead r C a := by
      dsimp only [randBidirOverhead, D, cap]
      ring
    change nu ≤ r * (10 * D + 17) at hnu
    omega
  unfold compileCodeRand
  rw [compileCodeWithRand_def]
  rw [hm_eq] at hfull
  refine ⟨stepFn <$> ms, hfull, fun _ q' htr => ?_, ?_, ?_⟩
  · obtain ⟨z', hz', rfl⟩ := hasTrace_map_iff.mp htr
    obtain ⟨z, q, hzt, hpb, hpr, hst, hpm, hps', hzs, hzq⟩ := hptr z' q' hz'
    exact ⟨z, q, hzt, hpb, hpr, hst, hpm, (hov_le hps').trans (Nat.add_le_add_right hzs _), hzq⟩
  · simpa only [Functor.map_map, Function.comp_def, stepFn] using hpds
  · rw [ProbComp.expect_map]
    refine (ProbComp.expect_mono_on_support (g := fun z' =>
      (z'.2 : ℝ≥0∞) + randBidirOverhead r C a) fun z' hz' => by
        obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
        obtain ⟨_, _, _, _, _, _, _, hps', -⟩ := hptr z' q' hq'
        exact_mod_cast hov_le hps').trans
      (by rw [ProbComp.expect_add, ProbComp.expect_const]; exact add_le_add hes le_rfl)

/-- Zero-retry worst-case bidirectional simulation for full `ExecRandBounded` derivations (including
`Code.loopUntil`) whenever every executed source `rand` has dyadic range `b + 1 = 2 ^ t`. Valid for
every oversampling exponent `a : ℕ` (including `a = 0`). -/
theorem compileCodeRand_execRandBounded_two_pow {isExact : Bool} {C a r base S w₁ w₂ T R : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m)
    (hpow : OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t) m)
    (hT : ∀ z ∈ m.support, z.2 ≤ T) (hR : m.IsQueryBounded R) :
    let D := 3 * oversampleCap C a
    let T_tgt := if w₁ ≤ w₂ then singleStepFactor * T + randBidirOverhead r C a
      else randMultiFirstTryFactor C a (maxConstBits c) * T + 2
    let R_tgt := if w₁ ≤ w₂ then R else oversampleDigits (3 * C) a * R
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂) (compileCodeRand isExact C a c) tgt m' ∧
      m'.IsQueryBounded R_tgt ∧
      (∀ z ∈ m'.support, z.2 ≤ T_tgt ∧ z.1.Bounded w₂ ∧
        (∀ addr < base, z.1.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.1.comap (Fin.castAdd r)))
          (z.1.comap (Fin.castAdd r))) ∧
      (Prod.fst <$> m').eval.map (fun y => decodeMultiData r D base S w₁ w₂ src.mem
          (y.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval := by
  set D := 3 * oversampleCap C a
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    obtain ⟨m', hm', htr, hd, -⟩ := single_bidir_execRandBounded hw₂ hle hC hfit htb hrel h
    refine ⟨m', hm', isQueryBounded_iff_hasTrace.mpr fun z' q' hq' => ?_, fun z' hz' => ?_, hd⟩
    · obtain ⟨z, q, hzt, -, -, -, -, -, hzq⟩ := htr z' q' hq'
      exact hzq.trans (isQueryBounded_iff_hasTrace.mp hR z q hzt)
    · obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
      obtain ⟨z, _, hzt, hzb, hzr, hztail, hzm, hzs, -⟩ := htr z' q' hq'
      have := hT z hzt.mem_support
      have hdk := decodeMulti_eq hzr hztail
      refine ⟨by nlinarith, hzb, hzm, hdk.symm ▸ hzr⟩
  · simp only [hle, ↓reduceIte]
    set L := base + packedWords S w₁ w₂
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩)
    set t₁ := tgt.set wSlot w₂
    obtain ⟨ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step htb hrel
    have h1 : ExecBoundedExact (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt t₁ 1 :=
      .of_exec_regOnly trivial (.op (by simp [Op.exactWidth, Op.eval, StandardOp.evalExact,
        Data.put, fits_self, t₁]))
    obtain ⟨mm, hmm, htm, hdm⟩ :=
      (multi_execRandBounded_two_pow_core hw₂ hC hfit le_rfl (fun _ _ => rfl) h hpow).1 _ hrel₁
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    have hfull := ExecRandBounded.seq (ExecRandBounded.of_execBoundedExact h1) (m₂ := fun _ => _)
        fun _ hw => by
      supp_cases hw
      have hlt : t₁.regs wSlot < t₁.regs (Fin.castAdd r (multiWidthReg r D)) := by
        rw [hwSlot, hw₁eq]; dsimp only [D] at *; omega
      exact (hmm.rename hinj).branch_pos (cond := .lt wSlot (Fin.castAdd r (multiWidthReg r D)))
        (neg := Code.seq (unpackAllRegsCode r D)
          (Code.seq ((compileCodeSingleWithRand isExact (singleRandCode r) c).rename
            (bidirSingleMap r (oversampleCap C a)))
            (packAllRegsCode r D))) hlt
    unfold compileCodeRand
    rw [compileCodeWithRand_def]
    refine ⟨_, hfull, isQueryBounded_iff_hasTrace.mpr fun z' q' htr => ?_, fun z' hz' => ?_, ?_⟩
    · obtain ⟨_, _, _, h1t, hr1, rfl⟩ := hasTrace_bind_iff.mp htr
      obtain ⟨_, _, _, hm1, hp, rfl⟩ := hasTrace_bind_iff.mp hr1
      obtain ⟨_, hm2, rfl⟩ := hasTrace_map_iff.mp hm1
      obtain ⟨z₀', hz₀', rfl⟩ := hasTrace_map_iff.mp hm2
      cases h1t
      cases hp
      obtain ⟨z, q, htz, -, -, -, -, hzq⟩ := htm z₀' _ hz₀'
      simpa using hzq.trans (Nat.mul_le_mul_left _ (isQueryBounded_iff_hasTrace.mp hR z q htz))
    · supp_cases hz' with ⟨_, ⟨_, ⟨z₀', hz₀', rfl⟩, rfl⟩, rfl⟩
      obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz₀'
      obtain ⟨z, _, htz, hzr, hzt, hzm, hzs, -⟩ := htm z₀' q' hq'
      have hzt' := hT z htz.mem_support
      have hmul := le_trans hzs (Nat.mul_le_mul_left _ hzt')
      refine ⟨Nat.add_le_add_right hmul 2 |>.trans_eq' (by dsimp only; omega),
        data_bounded_extend hinj hzr.tgt_bounded ht₁b, hzm, ?_⟩
      rw [Data.comap_extend hinj, decodeMulti_eq hzr hzt]
      exact hzr
    · rw [← hdm]
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.bind_map, PMF.pure_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
      exact Cslib.Probability.PMF.map_congr_on_support mm.eval
        (fun z₀' => decodeMultiData r D base S w₁ w₂ src.mem
          ((z₀'.1.extend (Fin.castAdd r) t₁).comap (Fin.castAdd r)))
        (fun z₀' => decodeMultiData r D base S w₁ w₂ src.mem z₀'.1) fun z₀' _ =>
        congrArg (decodeMultiData r D base S w₁ w₂ src.mem) (Data.comap_extend hinj z₀'.1 t₁)

/-- Zero-extra-argument dyadic worst-case simulation (`a = 0`). -/
theorem compileCodeRandPow2_execRandBounded {isExact : Bool} {C r base S w₁ w₂ T R : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C 0)}
    {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C 0) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m)
    (hpow : OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t) m)
    (hT : ∀ z ∈ m.support, z.2 ≤ T) (hR : m.IsQueryBounded R) :
    let D := 3 * oversampleCap C 0
    let T_tgt := if w₁ ≤ w₂ then singleStepFactor * T + randBidirOverhead r C 0
      else randMultiFirstTryFactor C 0 (maxConstBits c) * T + 2
    let R_tgt := if w₁ ≤ w₂ then R else 3 * C * R
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂) (compileCodeRandPow2 isExact C c) tgt m' ∧
      m'.IsQueryBounded R_tgt ∧
      (∀ z ∈ m'.support, z.2 ≤ T_tgt ∧ z.1.Bounded w₂ ∧
        (∀ addr < base, z.1.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.1.comap (Fin.castAdd r)))
          (z.1.comap (Fin.castAdd r))) ∧
      (Prod.fst <$> m').eval.map (fun y => decodeMultiData r D base S w₁ w₂ src.mem
          (y.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval :=
  compileCodeRand_execRandBounded_two_pow hw₂ hC hfit htb hrel h hpow hT hR

/-! ## Section 4: Fixed-memory distributional and flat-program lifting -/

private structure MultiDistSys (r C a base S w₁ w₂ : ℕ) (allowUntil : Bool) where
  State : Type
  toData : State → Data (multiRegs r (3 * oversampleCap C a))
  inv : State → Prop
  Judge : Code .exact (multiRegs r (3 * oversampleCap C a)) → State → PMF State → ℝ≥0∞ → Prop
  of_exec : ∀ {c x y T}, inv x → ExecBounded w₂ (base + packedWords S w₁ w₂) c (toData x) y T →
    ∃ x', inv x' ∧ toData x' = y ∧ Judge c x (PMF.pure x') T
  of_rand : ∀ {d s src x}, inv x →
    MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (toData x) →
    ∃ μ, Judge (multiRandCode C a d s) x μ (multiRandExpectedSteps C a) ∧
      (∀ z ∈ μ.support, inv z ∧ (toData z).mem = (toData x).mem ∧
        ∃ k : Fin (src.regs s + 1),
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ (src.set d k.val) (toData z)) ∧
      μ.map (fun z => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem (toData z)) =
        (ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val
  mono : ∀ {c x μ T T'}, Judge c x μ T → T ≤ T' → Judge c x μ T'
  seq : ∀ {c₁ c₂ x} {μ₁ : PMF State} {μ₂ : State → PMF State} {T₁ : ℝ≥0∞} {T₂ : State → ℝ≥0∞},
    Judge c₁ x μ₁ T₁ → (∀ y ∈ μ₁.support, Judge c₂ y (μ₂ y) (T₂ y)) →
    Judge (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y)
  branch_pos : ∀ {cd pos neg x μ T}, cd.Holds (toData x) → Judge pos x μ T →
    Judge (.branch cd pos neg) x μ (T + 1)
  branch_neg : ∀ {cd pos neg x μ T}, ¬cd.Holds (toData x) → Judge neg x μ T →
    Judge (.branch cd pos neg) x μ (T + 2)
  loop_exit : ∀ {cd body x}, inv x → ¬cd.Holds (toData x) →
    Judge (.loop cd body) x (PMF.pure x) 2
  loop_iter : ∀ {cd body x} {μ₁ : PMF State} {μ₂ : State → PMF State} {T₁ : ℝ≥0∞}
    {T₂ : State → ℝ≥0∞}, cd.Holds (toData x) → Judge body x μ₁ T₁ →
    (∀ y ∈ μ₁.support, Judge (.loop cd body) y (μ₂ y) (T₂ y)) →
    Judge (.loop cd body) x (μ₁.bind μ₂) (T₁ + 2 + ∑' y, μ₁ y * T₂ y)
  loopUntil_exit : allowUntil = true → ∀ {cd body x}, inv x → cd.Holds (toData x) →
    Judge (.loopUntil cd body) x (PMF.pure x) 1
  loopUntil_iter : allowUntil = true → ∀ {cd body x} {μ₁ : PMF State} {μ₂ : State → PMF State}
    {T₁ : ℝ≥0∞} {T₂ : State → ℝ≥0∞}, ¬cd.Holds (toData x) → Judge body x μ₁ T₁ →
    (∀ y ∈ μ₁.support, Judge (.loopUntil cd body) y (μ₂ y) (T₂ y)) →
    Judge (.loopUntil cd body) x (μ₁.bind μ₂) (T₁ + 2 + ∑' y, μ₁ y * T₂ y)

private theorem multiDist_branch {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU) (hw₂ : 2 ≤ w₂)
    (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ}
    {x : Data r} {mb : ProbComp (Data r × ℕ)}
    (hc : if takePos then cond.Holds x else ¬cond.Holds x) (tgt : sys.State) (hi : sys.inv tgt)
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData tgt))
    (ih : ∀ yc, sys.inv yc → MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData yc) →
      ∃ μ, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
            (if takePos then pos else neg)) yc μ
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect mb fun z => (z.2 : ℝ≥0∞)) ∧
        (∀ z ∈ μ.support, sys.inv z ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂
            (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
            (sys.toData z) ∧
          ∀ j < base, (sys.toData z).mem j = (sys.toData yc).mem j) ∧
        μ.map (fun u => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
          (sys.toData u)) = (Prod.fst <$> mb).eval) :
    let D := 3 * oversampleCap C a
    let step : ℕ := if takePos then 1 else 2
    ∃ μ, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          (.branch cond pos neg)) tgt μ
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) *
          ProbComp.expect ((fun z => (z.1, z.2 + step)) <$> mb) fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧
        MultiRel r D base S w₁ w₂ (decodeMultiData r D base S w₁ w₂ tailMem (sys.toData z))
          (sys.toData z) ∧ ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map (fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)) =
        (Prod.fst <$> ((fun z => (z.1, z.2 + step)) <$> mb)).eval := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  obtain ⟨yc0, hyc0, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  obtain ⟨yc, hyci, hycd, hjc⟩ := sys.of_exec hi hyc0
  obtain ⟨μ, hμ, hsup, hmap⟩ := ih yc hyci (hycd ▸ hryc)
  let step : ℕ := if takePos then 1 else 2
  have hbr : sys.Judge (.branch (.eq (multiCondReg r D) (multiOneReg r D))
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) pos)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) neg)) yc μ
      ((F : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) + step) := by
    cases takePos with
    | true =>
      simp only [↓reduceIte, step, Nat.cast_one] at hc hμ ⊢
      exact sys.branch_pos (cd := .eq (multiCondReg r D) (multiOneReg r D))
        (by change (sys.toData yc).regs _ = _; rw [hycd, hone, hcond.mpr hc]) hμ
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, step, Nat.cast_ofNat] at hc hμ ⊢
      exact sys.branch_neg (cd := .eq (multiCondReg r D) (multiOneReg r D))
        (by change (sys.toData yc).regs _ ≠ _; rw [hycd, hone]; exact mt hcond.mp hc) hμ
  have hj := sys.seq (μ₂ := fun _ => μ)
    (T₂ := fun _ => (F : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) + step) hjc
    fun z hz => by supp_cases hz; exact hbr
  refine ⟨(PMF.pure yc).bind fun _ => μ, ?_, fun z hz => ?_, by simpa [Functor.map_map] using hmap⟩
  · rw [compileCodeMultiWithRand_branch]
    refine sys.mono hj ?_
    have hsle : (sC : ℝ≥0∞) + step ≤ (F : ℝ≥0∞) * step := by
      have : 1 ≤ step ∧ step ≤ 2 := by cases takePos <;> decide
      exact_mod_cast (show sC + step ≤ F * step by nlinarith)
    rw [Cslib.Probability.PMF.tsum_pure_mul, ProbComp.expect_map,
      show (fun z : Data r × ℕ => (((z.1, z.2 + step).2 : ℕ) : ℝ≥0∞)) = fun z => (z.2 : ℝ≥0∞) + step
        from funext fun z => Nat.cast_add z.2 step,
      ProbComp.expect_add, ProbComp.expect_const, mul_add]
    exact (show (sC : ℝ≥0∞) + ((F : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) + step) =
      (F : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) + ((sC : ℝ≥0∞) + step) by
        ac_rfl).trans_le
      ((add_le_add le_rfl hsle).trans_eq (mul_add _ _ _).symm)
  · simp only [PMF.pure_bind] at hz
    exact ⟨(hsup z hz).1, (hsup z hz).2.1, fun j hj =>
        (hsup z hz).2.2 j hj |>.trans (hycd ▸ congrFun hmyc j)⟩

private theorem multiDist_loopPre {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ}
    {x : Data r} {m : ProbComp (Data r × ℕ)} (hmin : ∀ z ∈ m.support, 1 ≤ z.2)
    (hin : ∀ yc, sys.inv yc → MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData yc) →
      MultiLoopSynced r (3 * oversampleCap C a) cond x (sys.toData yc) →
      ∃ μ, sys.Judge (multiLoopCode C a isU cond body) yc μ
          (ProbComp.expect m fun z => ((randMultiStepFactor C a maxBits * z.2 -
            (6 * (3 * oversampleCap C a) + 5) : ℕ) : ℝ≥0∞)) ∧
        (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
          (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
          (sys.toData z) ∧ ∀ j < base, (sys.toData z).mem j = (sys.toData yc).mem j) ∧
        μ.map (fun u => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
          (sys.toData u)) = (Prod.fst <$> m).eval)
    (tgt : sys.State) (hi : sys.inv tgt)
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData tgt)) :
    let D := 3 * oversampleCap C a
    ∃ μ, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          (if isU then .loopUntil cond body else .loop cond body)) tgt μ
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r D base S w₁ w₂
        (decodeMultiData r D base S w₁ w₂ tailMem (sys.toData z)) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map (fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)) =
        (Prod.fst <$> m).eval := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  obtain ⟨yc0, hyc0, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  obtain ⟨yc, hyci, hycd, hjc⟩ := sys.of_exec hi hyc0
  obtain ⟨μ, hμ, hsup, hmap⟩ := hin yc hyci (hycd ▸ hryc) (hycd ▸ ⟨hone, hcond⟩)
  have hcode : compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      .seq (compileCondMulti r D cond) (multiLoopCode C a isU cond body) := by
    cases isU <;> simp [compileCodeMultiWithRand_loop, compileCodeMultiWithRand_loopUntil,
      multiLoopCode, D]
  rw [hcode]
  refine ⟨(PMF.pure yc).bind fun _ => μ, sys.mono (sys.seq
    (T₂ := fun _ => ProbComp.expect m fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)) hjc
    fun z hz => by supp_cases hz; exact hμ) ?_, fun z hz => by
      simp only [PMF.pure_bind] at hz
      exact ⟨(hsup z hz).1, (hsup z hz).2.1, fun j hj =>
          (hsup z hz).2.2 j hj |>.trans (hycd ▸ congrFun hmyc j)⟩,
    by simpa using hmap⟩
  rw [Cslib.Probability.PMF.tsum_pure_mul, ← ProbComp.expect_const _ (sC : ℝ≥0∞),
    ← ProbComp.expect_add]
  simp only [ProbComp.expect]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ m.support
  · rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    have hfg := randMultiStepFactor_ge_cond C a maxBits
    have hm : F * 1 ≤ F * z.2 := Nat.mul_le_mul_left F (hmin z hz)
    exact_mod_cast (show sC + (F * z.2 - sC) ≤ F * z.2 by omega)
  · simp [(PMF.apply_eq_zero_iff _ _).mpr (ProbComp.support_eval _ ▸ hz)]

private theorem multiDist_bodyCond {isExact : Bool} {C a r base S w₁ w₂ : ℕ} {allowU : Bool}
    (sys : MultiDistSys r C a base S w₁ w₂ allowU) (hw₂ : 2 ≤ w₂) (cond : Cond r)
    {tailMem : ℕ → ℕ} {body : Code (wordBasis isExact) r} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
    {T₁ : ℝ≥0∞} (h₁ : ExecRandBounded w₁ S body x m₁) (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    {tgt : sys.State} {μb : PMF sys.State}
    (hμb : sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
      tgt μb T₁)
    (hsb : ∀ z ∈ μb.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
      (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
        (sys.toData z) ∧
      ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j)
    (hmb : μb.map (fun u => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
      (sys.toData u)) = (Prod.fst <$> m₁).eval) :
    let D := 3 * oversampleCap C a
    let dec u := decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
    ∃ μbc, sys.Judge (.seq (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          body) (compileCondMulti r D cond)) tgt μbc (T₁ + (6 * D + 5 : ℕ)) ∧
      (∀ u ∈ μbc.support, sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u) ∧
        MultiLoopSynced r D cond (dec u) (sys.toData u) ∧
        ∀ j < base, (sys.toData u).mem j = (sys.toData tgt).mem j) ∧
      μbc.map dec = (Prod.fst <$> m₁).eval := by
  classical
  let D := 3 * oversampleCap C a
  set dec : sys.State → Data r := fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
  let stepC (u : sys.State) : PMF sys.State :=
    if hp : sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u) then
      let hc0 := compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hp.2
      PMF.pure (sys.of_exec hp.1 hc0.choose_spec.1).choose
    else PMF.pure u
  have tail_dec {u} (hu : u ∈ μb.support) (k : ℕ) (hk : S ≤ k) : (dec u).mem k = tailMem k := by
    have hdm : dec u ∈ (Prod.fst <$> m₁).eval.support := by
      rw [← hmb, PMF.support_map]
      exact ⟨u, hu, rfl⟩
    rw [ProbComp.eval_map, PMF.support_map, Set.mem_image, ProbComp.support_eval] at hdm
    obtain ⟨z₁, hz₁, hz₁eq⟩ := hdm
    exact hz₁eq ▸ (execRandBounded_mem_tail h₁ z₁ hz₁ k hk).trans (htail k hk)
  have hsc_sp u (hu : u ∈ μb.support) :
      let hc0 := (compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond
          (hsb u hu).2.1).choose_spec
      let u' := (sys.of_exec (hsb u hu).1 hc0.1).choose
      (sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u)) ∧
      sys.Judge (compileCondMulti r D cond) u (stepC u) (6 * D + 5 : ℕ) ∧
      sys.inv u' ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u') ∧
      MultiLoopSynced r D cond (dec u) (sys.toData u') ∧
      ∀ j < base, (sys.toData u').mem j = (sys.toData tgt).mem j := by
    have hex : sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u) :=
        ⟨(hsb u hu).1, (hsb u hu).2.1⟩
    have hc0 := (compileCondMulti_execBounded (L := base + packedWords S w₁ w₂)
        (by omega) cond hex.2).choose_spec
    have hox := (sys.of_exec hex.1 hc0.1).choose_spec
    have hsc_eq : stepC u = PMF.pure (sys.of_exec hex.1 hc0.1).choose := by
      dsimp only [stepC]
      split_ifs
      rfl
    exact ⟨hex, hsc_eq ▸ hox.2.2, hox.1, hox.2.1.symm ▸ hc0.2.1,
      hox.2.1.symm ▸ ⟨hc0.2.2.2.1, hc0.2.2.2.2⟩,
      fun j hj => hox.2.1.symm ▸ (congrFun hc0.2.2.1 j).trans ((hsb u hu).2.2 j hj)⟩
  refine ⟨μb.bind stepC, sys.mono (sys.seq hμb (T₂ := fun _ => (6 * D + 5 : ℕ)) fun u hu =>
      (hsc_sp u hu).2.1)
    (by rw [ENNReal.tsum_mul_right, μb.tsum_coe, one_mul]), fun u hu => ?_, ?_⟩
  · simp only [PMF.support_bind, Set.mem_iUnion, exists_prop] at hu
    obtain ⟨v, hv, huv⟩ := hu
    obtain ⟨hex, -, hi', hr', hs', hm'⟩ := hsc_sp v hv
    have hsc_eq : stepC v = PMF.pure (sys.of_exec hex.1 (compileCondMulti_execBounded
        (L := base + packedWords S w₁ w₂) (by omega) cond hex.2).choose_spec.1).choose := by
      dsimp only [stepC]
      split_ifs
      rfl
    rw [hsc_eq] at huv
    simp only [PMF.support_pure, Set.mem_singleton_iff] at huv
    have hdeq : dec u = dec v := by
      rw [huv]
      exact decodeMulti_eq hr' (tail_dec hv)
    rw [← huv] at hi' hr' hs' hm'
    rw [← hdeq] at hr' hs'
    exact ⟨hi', hr', hs', hm'⟩
  · rw [← hmb, PMF.map_bind]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => by
      obtain ⟨hex, -, -, hrc, -⟩ := hsc_sp u hu
      dsimp only [Function.comp_def]
      have hsc_eq : stepC u = PMF.pure (sys.of_exec hex.1 (compileCondMulti_execBounded
          (L := base + packedWords S w₁ w₂) (by omega) cond hex.2).choose_spec.1).choose := by
        dsimp only [stepC]
        split_ifs
        rfl
      rw [hsc_eq, PMF.pure_map]
      exact congrArg PMF.pure (decodeMulti_eq hrc (tail_dec hu))

private theorem multiDist_loopIter {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (haU : isU = true → allowU = true) (cond : Cond r)
      (body : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then ¬cond.Holds x else cond.Holds x) (h₁ : ExecRandBounded w₁ S body x m₁)
    (tgt : sys.State) (_ : sys.inv tgt)
    (_ : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData tgt))
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x (sys.toData tgt))
    (ihb : ∃ μb, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a)
      (multiRandCode C a) body)
        tgt μb ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect m₁ fun z =>
          (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ μb.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
        (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
          (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μb.map (fun u => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
        (sys.toData u)) =
        (Prod.fst <$> m₁).eval)
    (ihl : ∀ z₁ ∈ m₁.support, ∀ u, sys.inv u →
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 (sys.toData u) →
      MultiLoopSynced r (3 * oversampleCap C a) cond z₁.1 (sys.toData u) →
      ∃ μ₂, sys.Judge (multiLoopCode C a isU cond body) u μ₂
          (ProbComp.expect (m₂ z₁.1) fun z => ((randMultiStepFactor C a maxBits * z.2 -
            (6 * (3 * oversampleCap C a) + 5) : ℕ) : ℝ≥0∞)) ∧
        (∀ z ∈ μ₂.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
          (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
            (sys.toData z) ∧
          ∀ j < base, (sys.toData z).mem j = (sys.toData u).mem j) ∧
        μ₂.map (fun w => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
          (sys.toData w)) =
          (Prod.fst <$> m₂ z₁.1).eval) :
    let D := 3 * oversampleCap C a
    let mL := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2)
    ∃ μ, sys.Judge (multiLoopCode C a isU cond body) tgt μ
        (ProbComp.expect mL fun z => ((randMultiStepFactor C a maxBits *
          z.2 - (6 * D + 5) : ℕ) : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r D base S w₁ w₂
        (decodeMultiData r D base S w₁ w₂ tailMem (sys.toData z)) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map (fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)) =
        (Prod.fst <$> mL).eval := by
  classical
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  set dec : sys.State → Data r := fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
  obtain ⟨μb, hμb, hsb, hmb⟩ := ihb
  obtain ⟨μbc, hμbc, hbc_sup, hbc_map⟩ := multiDist_bodyCond sys hw₂ cond h₁ htail hμb hsb hmb
  let pick (u : sys.State) : PMF sys.State :=
    if hp : ∃ z₁ ∈ m₁.support, sys.inv u ∧ MultiRel r D base S w₁ w₂ z₁.1 (sys.toData u) ∧
        MultiLoopSynced r D cond z₁.1 (sys.toData u) then
      (ihl hp.choose hp.choose_spec.1 u hp.choose_spec.2.1 hp.choose_spec.2.2.1
        hp.choose_spec.2.2.2).choose
    else PMF.pure u
  have hp_sp u (hu : u ∈ μbc.support) :
      sys.Judge (multiLoopCode C a isU cond body) u (pick u)
        (ProbComp.expect (m₂ (dec u)) fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)) ∧
      (∀ z ∈ (pick u).support, sys.inv z ∧ MultiRel r D base S w₁ w₂ (dec z) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      (pick u).map dec = (Prod.fst <$> m₂ (dec u)).eval := by
    obtain ⟨hi', hr', hs', hm'⟩ := hbc_sup u hu
    have hdm : dec u ∈ (Prod.fst <$> m₁).eval.support := by
      rw [← hbc_map, PMF.support_map]
      exact ⟨u, hu, rfl⟩
    rw [ProbComp.eval_map, PMF.support_map, Set.mem_image, ProbComp.support_eval] at hdm
    obtain ⟨z₁, hz₁, hz₁eq⟩ := hdm
    have hex : ∃ z ∈ m₁.support, sys.inv u ∧ MultiRel r D base S w₁ w₂ z.1 (sys.toData u) ∧
        MultiLoopSynced r D cond z.1 (sys.toData u) := ⟨z₁, hz₁, hi', hz₁eq ▸ hr', hz₁eq ▸ hs'⟩
    have hce : hex.choose.1 = dec u := (decodeMulti_eq hex.choose_spec.2.2.1 fun k hk =>
      (execRandBounded_mem_tail h₁ _ hex.choose_spec.1 k hk).trans (htail k hk)).symm
    have hsp := (ihl hex.choose hex.choose_spec.1 u hex.choose_spec.2.1 hex.choose_spec.2.2.1
      hex.choose_spec.2.2.2).choose_spec
    exact ⟨by
        simp only [pick, hex, ↓reduceDIte]
        exact hce ▸ hsp.1,
      fun z hz => by
        simp only [pick, hex, ↓reduceDIte] at hz
        exact ⟨(hsp.2.1 z hz).1, (hsp.2.1 z hz).2.1,
          fun j hj => (hsp.2.1 z hz).2.2 j hj |>.trans (hm' j hj)⟩,
      by
        simp only [pick, hex, ↓reduceDIte]
        exact hsp.2.2.trans (congrArg (fun d => (Prod.fst <$> m₂ d).eval) hce)⟩
  have hcost : ((F : ℝ≥0∞) * ProbComp.expect m₁ (fun z => (z.2 : ℝ≥0∞)) + sC) + 2 +
      ∑' u, μbc u * ProbComp.expect (m₂ (dec u)) (fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)) ≤
      ProbComp.expect (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2))
        fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞) := by
    rw [← Cslib.Probability.PMF.tsum_map_mul μbc dec
        (fun s => ProbComp.expect (m₂ s) fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)),
      hbc_map, ProbComp.expect_bind]
    simp_rw [ProbComp.expect_bind, ProbComp.expect_pure]
    simp only [ProbComp.expect]
    rw [← ENNReal.tsum_mul_left, add_assoc (∑' i : Data r × ℕ, _),
      ← ProbComp.expect_const m₁ ((sC : ℝ≥0∞) + 2)]
    simp only [ProbComp.expect]
    rw [← tsum_add, ProbComp.eval_map, Cslib.Probability.PMF.tsum_map_mul m₁.eval Prod.fst,
      ← tsum_add]
    refine tsum_le_tsum fun z₁ => ?_
    rw [mul_left_comm (F : ℝ≥0∞), ← mul_add, ← mul_add,
      ← ProbComp.expect_const (m₂ z₁.1) ((F : ℝ≥0∞) * (z₁.2 : ℝ≥0∞) + ((sC : ℝ≥0∞) + 2))]
    simp only [ProbComp.expect, ← tsum_add]
    refine mul_le_mul_right (tsum_le_tsum fun z₂ => by
      rw [← mul_add]
      have hfg := randMultiStepFactor_ge_cond C a maxBits
      have hmul : F * (z₁.2 + z₂.2 + 2) = F * z₁.2 + F * 2 + F * z₂.2 := by ring
      exact mul_le_mul_right (by exact_mod_cast (show F * z₁.2 + (sC + 2) + (F * z₂.2 - sC) ≤
        F * (z₁.2 + z₂.2 + 2) - sC by dsimp only [F, sC] at hmul ⊢; omega)) _) _
  have hmap : (μbc.bind pick).map dec = (Prod.fst <$> (do
      let z₁ ← m₁; let z₂ ← m₂ z₁.1; pure (z₂.1, z₁.2 + z₂.2 + 2))).eval := by
    rw [PMF.map_bind, Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu =>
      (hp_sp u hu).2.2]
    have hb := congrArg (fun ν => ν.bind fun s => (Prod.fst <$> m₂ s).eval) hbc_map
    rw [PMF.bind_map] at hb
    simpa [ProbComp.eval_map, ProbComp.eval_bind, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def] using hb
  refine ⟨μbc.bind pick, sys.mono ?_ hcost, fun z hz => by
    supp_cases hz with ⟨u, hu, hzu⟩; exact (hp_sp u hu).2.1 z hzu, hmap⟩
  cases isU with
  | false =>
    exact sys.loop_iter
      (by change (sys.toData tgt).regs _ = _; exact (hsy.2.mpr hc).trans hsy.1.symm)
      hμbc (fun u hu => (hp_sp u hu).1)
  | true =>
    exact sys.loopUntil_iter (haU rfl)
      (by change (sys.toData tgt).regs _ ≠ _; exact fun he => mt hsy.2.mp hc (he.trans hsy.1))
      hμbc (fun u hu => (hp_sp u hu).1)

private theorem multiDist_seq {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ} {allowU : Bool}
    (sys : MultiDistSys r C a base S w₁ w₂ allowU) {tailMem : ℕ → ℕ}
    {c₁ c₂ : Code (wordBasis isExact) r} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)} (h₁ : ExecRandBounded w₁ S c₁ x m₁)
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k) (tgt : sys.State) {μ₁ : PMF sys.State}
    (hμ₁ : sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₁)
      tgt μ₁ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect m₁ fun z => (z.2 : ℝ≥0∞)))
    (hs₁ : ∀ z ∈ μ₁.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
      (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
        (sys.toData z) ∧
      ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j)
    (hm₁ : μ₁.map (fun u => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
      (sys.toData u)) =
      (Prod.fst <$> m₁).eval)
    (ih₂ : ∀ z₁ ∈ m₁.support, ∀ u, sys.inv u →
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 (sys.toData u) →
      ∃ μ₂, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂)
        u μ₂
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect (m₂ z₁.1) fun z =>
            (z.2 : ℝ≥0∞)) ∧
        (∀ z ∈ μ₂.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
          (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
            (sys.toData z) ∧
          ∀ j < base, (sys.toData z).mem j = (sys.toData u).mem j) ∧
        μ₂.map (fun w => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
          (sys.toData w)) =
          (Prod.fst <$> m₂ z₁.1).eval) :
    let D := 3 * oversampleCap C a
    let m := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2)
    ∃ μ, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
      (.seq c₁ c₂))
        tgt μ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r D base S w₁ w₂
        (decodeMultiData r D base S w₁ w₂ tailMem (sys.toData z)) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map (fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)) =
        (Prod.fst <$> m).eval := by
  classical
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set dec : sys.State → Data r := fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
  let tailOf z₁ (hz₁ : z₁ ∈ m₁.support) j hj :=
      (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)
  let pick (u : sys.State) : PMF sys.State :=
    if hp : ∃ z₁ ∈ m₁.support, sys.inv u ∧ MultiRel r D base S w₁ w₂ z₁.1 (sys.toData u) then
      (ih₂ hp.choose hp.choose_spec.1 u hp.choose_spec.2.1 hp.choose_spec.2.2).choose
    else PMF.pure u
  have hsp u (hu : u ∈ μ₁.support) :
      sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u
        (pick u)
        ((F : ℝ≥0∞) * ProbComp.expect (m₂ (dec u)) fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ (pick u).support, sys.inv z ∧ MultiRel r D base S w₁ w₂ (dec z) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData u).mem j) ∧
      (pick u).map dec = (Prod.fst <$> m₂ (dec u)).eval := by
    have hdm : dec u ∈ (Prod.fst <$> m₁).eval.support := by
      rw [← hm₁, PMF.support_map]
      exact ⟨u, hu, rfl⟩
    rw [ProbComp.eval_map, PMF.support_map, Set.mem_image, ProbComp.support_eval] at hdm
    obtain ⟨z₁, hz₁, hz₁eq⟩ := hdm
    have hex : ∃ z ∈ m₁.support, sys.inv u ∧ MultiRel r D base S w₁ w₂ z.1 (sys.toData u) :=
      ⟨z₁, hz₁, (hs₁ u hu).1, hz₁eq ▸ (hs₁ u hu).2.1⟩
    have hce : hex.choose.1 = dec u := (decodeMulti_eq hex.choose_spec.2.2
        (tailOf _ hex.choose_spec.1)).symm
    have hs := (ih₂ hex.choose hex.choose_spec.1 u hex.choose_spec.2.1
        hex.choose_spec.2.2).choose_spec
    exact ⟨by simp only [pick, hex, ↓reduceDIte, ← hce]; exact hs.1,
      by simp only [pick, hex, ↓reduceDIte]; exact hs.2.1,
      by simp only [pick, hex, ↓reduceDIte, ← hce]; exact hs.2.2⟩
  have hseq := sys.seq hμ₁ (T₂ := fun u => (F : ℝ≥0∞) * ProbComp.expect (m₂ (dec u)) fun z =>
      (z.2 : ℝ≥0∞))
    fun u hu => (hsp u hu).1
  rw [← compileCodeMultiWithRand_seq] at hseq
  refine ⟨μ₁.bind pick, sys.mono hseq ?_, fun z hz => by
    supp_cases hz with ⟨u, hu, hzu⟩
    exact ⟨((hsp u hu).2.1 z hzu).1, ((hsp u hu).2.1 z hzu).2.1,
      fun j hj => ((hsp u hu).2.1 z hzu).2.2 j hj |>.trans ((hs₁ u hu).2.2 j hj)⟩, by
    rw [PMF.map_bind, Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => (hsp u hu).2.2,
      show (μ₁.bind fun u => (Prod.fst <$> m₂ (dec u)).eval) =
        (μ₁.map dec).bind (fun d => (Prod.fst <$> m₂ d).eval) from
          (PMF.bind_map μ₁ dec (fun d => (Prod.fst <$> m₂ d).eval)).symm, hm₁]
    simp [ProbComp.eval_map, ProbComp.eval_bind, PMF.map]⟩
  simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
    ProbComp.expect_const, mul_add]
  refine add_le_add le_rfl (by
    rw [show (∑' u, μ₁ u * ((F : ℝ≥0∞) * ProbComp.expect (m₂ (dec u)) fun z => (z.2 : ℝ≥0∞))) =
        (F : ℝ≥0∞) * ∑' u, μ₁ u * ProbComp.expect (m₂ (dec u)) fun z => (z.2 : ℝ≥0∞) by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ => by ac_rfl,
      ← Cslib.Probability.PMF.tsum_map_mul μ₁ dec
        (fun s => ProbComp.expect (m₂ s) fun z => (z.2 : ℝ≥0∞)),
      hm₁, ProbComp.eval_map, Cslib.Probability.PMF.tsum_map_mul]
    exact le_rfl)

private theorem multiDist_loopExit {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU)
    (isU : Bool) (hU : isU = true → allowU = true)
    (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then cond.Holds x else ¬cond.Holds x) (tgt : sys.State) (hi : sys.inv tgt)
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData tgt))
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x (sys.toData tgt)) :
    let D := 3 * oversampleCap C a
    let F := randMultiStepFactor C a maxBits
    let sC := 6 * D + 5
    let dec u := decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
    let k : ℕ := if isU then 1 else 2
    ∃ μ, sys.Judge (multiLoopCode C a isU cond body) tgt μ
        (ProbComp.expect (pure (x, k)) fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r D base S w₁ w₂ (dec z) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map dec = PMF.pure x := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  refine ⟨PMF.pure tgt, ?_, fun z hz => by
      supp_cases hz
      refine ⟨hi, ?_, fun _ _ => rfl⟩
      dsimp only
      rwa [decodeMulti_eq hr htail],
    by simp [decodeMulti_eq hr htail]⟩
  cases isU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact sys.mono (sys.loop_exit hi fun he => by
        change (sys.toData tgt).regs _ = (sys.toData tgt).regs _ at he
        exact mt hsy.2.mp hc (he.trans hsy.1))
      (by
        simp only [ProbComp.expect_pure]
        exact_mod_cast (show 2 ≤ F * 2 - sC by omega))
  | true =>
    simp only [↓reduceIte] at hc ⊢
    exact sys.mono (sys.loopUntil_exit (hU rfl) hi (by
        change (sys.toData tgt).regs _ = (sys.toData tgt).regs _
        exact (hsy.2.mpr hc).trans hsy.1.symm))
      (by
        simp only [ProbComp.expect_pure]
        exact_mod_cast (show 1 ≤ F * 1 - sC by omega))

private theorem multiDist_rand {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU)
    (d s : Fin r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k) {tgt : sys.State} (hi : sys.inv tgt)
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData tgt)) :
    let D := 3 * oversampleCap C a
    let m : ProbComp (Data r × ℕ) :=
      ProbComp.unifFin (x.regs s) >>= fun k => pure (x.set d k.val, 1)
    let dec u := decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
    ∃ μ, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        (.rand d s)) tgt μ
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r D base S w₁ w₂ (dec z) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map dec = (Prod.fst <$> m).eval := by
  let D := 3 * oversampleCap C a
  have hFrand : multiRandExpectedSteps C a ≤ randMultiStepFactor C a maxBits := le_max_right _ _
  obtain ⟨μ, hμ, hsup, hmap⟩ := sys.of_rand hi hr
  refine ⟨μ, ?_, fun z hz => ?_, ?_⟩
  · rw [compileCodeMultiWithRand_rand]
    refine sys.mono hμ ?_
    simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_one, ProbComp.expect_const,
      mul_one]
    exact Nat.cast_le.mpr hFrand
  · obtain ⟨hzi, hzm, k, hrelk⟩ := hsup z hz
    refine ⟨hzi, ?_, fun j _ => congrFun hzm j⟩
    dsimp only
    rwa [decodeMulti_eq hrelk htail]
  · rw [Cslib.Probability.PMF.map_congr_on_support _ _
      (fun z => decodeMultiData r D base S w₁ w₂ x.mem (sys.toData z)) fun z hz => by
        obtain ⟨-, -, k, hrelk⟩ := hsup z hz
        exact (decodeMulti_eq hrelk htail).trans (decodeMulti_eq hrelk fun _ _ => rfl).symm, hmap]
    simp [ProbComp.eval_map, PMF.map]

private theorem multiDist_sim_core {isExact : Bool} {r C a base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {tailMem : ℕ → ℕ} {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits)
    (hallow : allowU = false → IsLoopUntilFree c) {src : Data r} {m : ProbComp (Data r × ℕ)}
    (htail : ∀ k, S ≤ k → src.mem k = tailMem k) (h : ExecRandBounded w₁ S c src m) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiStepFactor C a maxBits
    let dec (u : sys.State) : Data r := decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
    let ok (baseMem : ℕ → ℕ) (u : sys.State) : Prop :=
      sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u) ∧
        ∀ j < base, (sys.toData u).mem j = baseMem j
    (∀ tgt, sys.inv tgt → MultiRel r D base S w₁ w₂ src (sys.toData tgt) →
      ∃ μ, sys.Judge (compileCodeMultiWithRand isExact cap (multiRandCode C a) c) tgt μ
          ((F : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
        (∀ z ∈ μ.support, ok (sys.toData tgt).mem z) ∧ μ.map dec = (Prod.fst <$> m).eval) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ tgt, sys.inv tgt → MultiRel r D base S w₁ w₂ src (sys.toData tgt) →
        MultiLoopSynced r D cond src (sys.toData tgt) →
        ∃ μ, sys.Judge (multiLoopCode C a isU cond body) tgt μ
            (ProbComp.expect m (fun z => ((F * z.2 - (6 * D + 5) : ℕ) : ℝ≥0∞))) ∧
          (∀ z ∈ μ.support, ok (sys.toData tgt).mem z) ∧ μ.map dec = (Prod.fst <$> m).eval) := by
  classical
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  set dec : sys.State → Data r := fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  induction h with
  | @skip x =>
    refine ⟨fun tgt hi hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨t', hi', hd', hj⟩ := sys.of_exec hi (⟨0, le_rfl, .skip⟩ : ExecBounded w₂ _ .skip _ _ 0)
    exact ⟨PMF.pure t', sys.mono (by rw [compileCodeMultiWithRand_skip]; exact hj) (by simp),
      fun z hz => by
        supp_cases hz
        exact ⟨hi', by simpa [dec, hd', decodeMulti_eq hr htail] using hr,
          fun _ _ => congrFun (congrArg Data.mem hd') _⟩, by simp [hd', decodeMulti_eq hr htail]⟩
  | @op o _ y hb ho =>
    refine ⟨fun tgt hi hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨yt, hyt, hry, hmy⟩ := compileOpMulti_execBounded hw₂ (cap_mul_le hC) hfit hbits hr hb ho
    obtain ⟨t', hi', hd', hj⟩ := sys.of_exec hi hyt
    have hst : ∀ k, S ≤ k → y.mem k = tailMem k := fun k hk =>
      (execRandBounded_mem_tail (.op hb ho) (y, 1) rfl k hk).trans (htail k hk)
    exact ⟨PMF.pure t', by
      rw [compileCodeMultiWithRand_op]
      exact sys.mono hj (by
        simpa only [ProbComp.expect_pure, Nat.cast_one, mul_one] using Nat.cast_le.mpr hFop),
      fun z hz => by
        supp_cases hz
        exact ⟨hi', by simpa [dec, hd', decodeMulti_eq hry hst] using hry, fun j hj =>
            hd' ▸ hmy j hj⟩,
      by simp [hd', decodeMulti_eq hry hst]⟩
  | @rand d s x _ =>
    exact ⟨fun tgt hi hr => multiDist_rand sys d s htail hi hr,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @seq _ _ _ _ _ h₁ _ ih₁ ih₂ =>
    refine ⟨fun tgt hi hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨μ₁, hμ₁, hs₁, hm₁⟩ :=
      (ih₁ (le_trans (le_max_left _ _) hbits) (fun hf => (hallow hf).1) htail).1 tgt hi hr
    exact multiDist_seq sys h₁ htail tgt hμ₁ hs₁ hm₁ fun z₁ hz₁ =>
      (ih₂ z₁ hz₁ (le_trans (le_max_right _ _) hbits) (fun hf => (hallow hf).2)
        fun j hj => (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)).1
  | @branch_pos cond pos neg _ _ hc _ ih =>
    exact ⟨fun tgt hi hr => multiDist_branch sys hw₂ true cond pos neg hc tgt hi hr
      (ih (le_trans (le_max_left _ _) hbits) (fun hf => (hallow hf).1) htail).1,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @branch_neg cond pos neg _ _ hc _ ih =>
    exact ⟨fun tgt hi hr => multiDist_branch sys hw₂ false cond pos neg hc tgt hi hr
      (ih (le_trans (le_max_right _ _) hbits) (fun hf => (hallow hf).2) htail).1,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @loop_exit cond body x hc =>
    have hin := multiDist_loopExit (maxBits := maxBits) sys false (by simp) cond body htail hc
    exact ⟨multiDist_loopPre sys hw₂ false cond body (fun _ hz => by
      simp_all) hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩
  | @loopUntil_exit cond body x hc =>
    have haU : allowU = true := Bool.eq_true_of_not_eq_false hallow
    have hin := multiDist_loopExit (maxBits := maxBits) sys true (fun _ => haU) cond body htail hc
    exact ⟨multiDist_loopPre sys hw₂ true cond body (fun _ hz => by
      simp_all) hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩
  | @loop_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂ =>
    have hin tgt hi hr hsy :=
      multiDist_loopIter sys hw₂ false (by simp) cond body htail hc h₁ tgt hi hr hsy
        ((ih₁ hbits hallow htail).1 tgt hi hr) fun z₁ hz₁ =>
          (ih₂ z₁ hz₁ hbits hallow fun k hk =>
            (execRandBounded_mem_tail h₁ _ hz₁ k hk).trans (htail k hk)).2 false cond body rfl
    exact ⟨multiDist_loopPre sys hw₂ false cond body (fun _ hz => by
      supp_cases hz with ⟨_, _, _, _, rfl⟩
      omega) hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩
  | @loopUntil_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂ =>
    have haU : allowU = true := Bool.eq_true_of_not_eq_false hallow
    have hin tgt hi hr hsy :=
      multiDist_loopIter sys hw₂ true (fun _ => haU) cond body htail hc h₁ tgt hi hr hsy
        ((ih₁ hbits (fun hf => (hallow hf).elim) htail).1 tgt hi hr) fun z₁ hz₁ =>
          (ih₂ z₁ hz₁ hbits hallow fun k hk =>
            (execRandBounded_mem_tail h₁ _ hz₁ k hk).trans (htail k hk)).2 true cond body rfl
    exact ⟨multiDist_loopPre sys hw₂ true cond body (fun _ hz => by
      supp_cases hz with ⟨_, _, _, _, rfl⟩
      omega) hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩

private def codeDistSys (r C a base S w₁ w₂ : ℕ) (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) :
    MultiDistSys r C a base S w₁ w₂ false where
  State := Data (multiRegs r (3 * oversampleCap C a))
  toData := id
  inv _ := True
  Judge := ExecCodeDist w₂
  of_exec _ h := ⟨_, trivial, rfl, .of_execWithin
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.toExec⟩⟩
  of_rand _ hr :=
    let ⟨μ, hμ, hs, hm⟩ := multiRandCode_execCodeDist hw₂ ha hC _ _ hr
    ⟨μ, hμ, fun z hz => ⟨trivial, hs z hz⟩, hm⟩
  mono := ExecCodeDist.mono
  seq := ExecCodeDist.seq
  branch_pos := ExecCodeDist.branch_pos
  branch_neg := ExecCodeDist.branch_neg
  loop_exit _ := ExecCodeDist.loop_exit
  loop_iter := ExecCodeDist.loop_iter
  loopUntil_exit h := by cases h
  loopUntil_iter h := by cases h

private def rCodeDistSys (r C a base S w₁ w₂ : ℕ) (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) :
    MultiDistSys r C a base S w₁ w₂ true where
  State := RData (multiRegs r (3 * oversampleCap C a))
  toData := RData.toData
  inv x := x.frontier = base + packedWords S w₁ w₂
  Judge c x μ T := ExecRCodeDist w₂ (RCode.ofCode c) x μ T (base + packedWords S w₁ w₂)
  of_exec hfr h := by
    refine ⟨⟨_, _, base + packedWords S w₁ w₂⟩, rfl, rfl, ?_⟩
    have hd := ExecRCodeDist.of_demonicExec (RDemonicExec.of_execBounded hfr.le hfr.ge h)
    rwa [hfr] at hd
  of_rand hfr hr :=
    let ⟨μ, hμ, hs, hm⟩ := multiRandCode_execRCodeDist hw₂ ha hC _ _ hfr.le hr
    ⟨μ, hμ, fun z hz => ⟨(hs z hz).1.trans hfr, (hs z hz).2⟩, hm⟩
  mono := ExecRCodeDist.mono
  seq := ExecRCodeDist.seq
  branch_pos := ExecRCodeDist.branch_pos
  branch_neg := ExecRCodeDist.branch_neg
  loop_exit := fun {cd body x} hfr hnc => ExecRCodeDist.loop_exit hfr.le hnc
  loop_iter := ExecRCodeDist.loop_iter
  loopUntil_exit := fun _ {cd body x} hfr hc => ExecRCodeDist.loopUntil_exit hfr.le hc
  loopUntil_iter _ := ExecRCodeDist.loopUntil_iter

private theorem ofCode_size {B : Basis} {n : ℕ} (c : Code B n) : (RCode.ofCode c).size = c.size :=
    by
  induction c <;> simp_all [RCode.ofCode, RCode.size, Code.size]

private def instrToRInstr {B : Basis} {n : ℕ} : Instr B n → RInstr B n
  | .op o => .op o
  | .jump t => .jump t
  | .branch c t => .branch c t
  | .halt i => .halt i
  | .rand d s => .rand d s

private theorem ofCode_assemble {B : Basis} {n : ℕ} (c : Code B n) (pc : ℕ) :
    (RCode.ofCode c).assemble pc = (c.assemble pc).map instrToRInstr := by
  induction c generalizing pc with
  | skip | op _ | rand _ _ => rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    simp [RCode.ofCode, RCode.assemble, Code.assemble, Cslib.Program.Code.assemble, ofCode_size,
      ih₁, ih₂]
  | branch cond pos neg ihp ihn =>
    simp [RCode.ofCode, RCode.assemble, Code.assemble, Cslib.Program.Code.assemble, flatMachine,
      instrToRInstr, ofCode_size, ihp, ihn]
  | loop cd body ih | loopUntil cd body ih =>
    simp [RCode.ofCode, RCode.assemble, Code.assemble, Cslib.Program.Code.assemble, flatMachine,
      instrToRInstr, ofCode_size, ih, Nat.add_assoc]

private def liftRCfg {n : ℕ} (L : ℕ) : RandCfg n → RCfg n
  | .running s => .running ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩
  | .halted v d => .halted v ⟨d.regs, d.mem, L⟩
  | .faulted => .faulted

private theorem runRandResizable_ofCode {B : Basis} {n w L : ℕ} (c : Code B n) (out : Fin n)
    (adv : RAdv n) :
    ∀ t s, DemonicSafeWithin w L t ((RCode.ofCode c).program out)
      ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩ →
      runRandResizable w adv ((RCode.ofCode c).program out) t
          (.running ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) =
        liftRCfg L <$> runRand w (c.program out) t (.running s) := by
  have hprog : (RCode.ofCode c).program out = (c.program out).map instrToRInstr := by
    simp [RCode.program, Code.program, ofCode_assemble, instrToRInstr]
  intro t
  induction t generalizing adv with
  | zero => intro s _; simp [liftRCfg]
  | succ t ih =>
    intro s hsafe
    have hpc : ((RCode.ofCode c).program out)[s.pc]? = (c.program out)[s.pc]?.map instrToRInstr :=
        by
      rw [hprog, List.getElem?_map]
    rw [runRandResizable_succ, runRand_succ]
    cases hpi : (c.program out)[s.pc]? with
    | none =>
      exfalso
      refine (hsafe adv 1 (Nat.succ_le_succ (Nat.zero_le _)) .faulted ?_).ne_faulted rfl
      simp [evalRandDemonic, runRandResizable_succ, stepRandResizable, hpc, hpi]
    | some ins =>
      have hpi' : ((RCode.ofCode c).program out)[s.pc]? = some (instrToRInstr ins) := by
        simp [hpc, hpi]
      cases ins with
      | op o =>
        cases ho : evalResizable w o ⟨s.data.regs, s.data.mem, L⟩ with
        | none =>
          exfalso
          refine (hsafe adv 1 (Nat.succ_le_succ (Nat.zero_le _)) .faulted ?_).ne_faulted rfl
          simp [evalRandDemonic, runRandResizable_succ, stepRandResizable, instrToRInstr, hpi', ho]
        | some y =>
          have hfr : y.frontier = L ∧ o.eval w s.data = some y.toData := by
            cases o with
            | const _ _ | copy _ _ | load _ _ | store _ _ =>
              simp only [evalResizable, Op.eval, RData.put, Data.put] at ho ⊢
              try split_ifs at ho
              cases ho
              exact ⟨rfl, by simp [RData.toData, RData.set, Data.set, Data.write, *]⟩
            | alu g d args =>
              simp only [evalResizable, Op.eval, RData.put, Data.put, Option.bind_eq_bind] at ho ⊢
              cases hi : B.interp w g (s.data.regs ∘ args) with
              | none => simp [hi] at ho
              | some v =>
                simp only [hi, Option.bind_some] at ho ⊢
                split_ifs at ho
                cases ho
                exact ⟨rfl, by simp [RData.toData, RData.set, Data.set, *]⟩
          rw [stepRandResizable_op (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi' ho,
            stepRand_op (s := s) hpi hfr.2, pure_bind, pure_bind]
          have hy_eq : (⟨y.regs, y.mem, L⟩ : RData n) = y := RData.ext rfl rfl hfr.1.symm
          rw [← hy_eq]
          exact ih (adv.shift 1) ⟨s.pc + 1, y.toData⟩ fun adv' k hk cfg hcfg =>
            hsafe (adv'.prepend (adv 0)) (k + 1) (Nat.succ_le_succ hk) cfg (by
              rw [evalRandDemonic, runRandResizable_succ, RAdv.prepend_zero,
                stepRandResizable_op (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi' ho,
                pure_bind, RAdv.shift_one_prepend, ← hy_eq]
              exact hcfg)
      | jump dst | branch _ dst =>
        have ⟨pc', h1, h2⟩ : ∃ pc',
            stepRandResizable w (adv 0) ((RCode.ofCode c).program out)
              (.running ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) =
              pure (.running ⟨pc', ⟨s.data.regs, s.data.mem, L⟩⟩) ∧
            stepRand w (c.program out) (.running s) = pure (.running ⟨pc', s.data⟩) := by
          dsimp only [instrToRInstr] at hpi'
          first
            | exact ⟨_, stepRandResizable_jump (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi',
                stepRand_jump (s := s) hpi⟩
            | exact ⟨_, stepRandResizable_branch (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi',
                stepRand_branch (s := s) hpi⟩
        rw [h1, h2, pure_bind, pure_bind]
        refine ih (adv.shift 1) ⟨pc', s.data⟩ fun adv' k hk cfg hcfg =>
          hsafe (adv'.prepend (adv 0)) (k + 1) (Nat.succ_le_succ hk) cfg ?_
        rw [evalRandDemonic, runRandResizable_succ, RAdv.prepend_zero, h1, pure_bind,
          RAdv.shift_one_prepend]
        exact hcfg
      | halt i =>
        rw [stepRandResizable_halt (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi',
          stepRand_halt (s := s) hpi, pure_bind, pure_bind,
          runRandResizable_halted, runRand_halted, map_pure]
        rfl
      | rand d rsrc =>
        by_cases hfit : Fits w (s.data.regs rsrc)
        · rw [stepRandResizable_rand_of_fits (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi' hfit,
            stepRand_rand_of_fits (s := s) hpi hfit, bind_assoc,
            bind_assoc, ← bind_pure_comp, bind_assoc]
          congr 1
          funext j
          simp only [pure_bind, RData.set, Data.set, bind_pure_comp]
          exact ih (adv.shift 1) ⟨s.pc + 1, s.data.set d j.val⟩ fun adv' k hk cfg hcfg =>
            hsafe (adv'.prepend (adv 0)) (k + 1) (Nat.succ_le_succ hk) cfg (by
              simp only [evalRandDemonic, runRandResizable_succ,
                stepRandResizable_rand_of_fits
                  (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi' hfit,
                bind_assoc, pure_bind, ProbComp.eval_bind,
                PMF.mem_support_bind_iff]
              exact ⟨j, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ j, hcfg⟩)
        · exfalso
          refine (hsafe adv 1 (Nat.succ_le_succ (Nat.zero_le _)) .faulted ?_).ne_faulted rfl
          simp [evalRandDemonic, runRandResizable_succ, stepRandResizable, instrToRInstr, hpi',
            hfit]

/-- Full-`Code` (including `Code.loopUntil`) zero-bias distributional lifting into `ExecRCodeDist`
on `RCode.ofCode (compileCodeRand isExact C a c)` at constant packed frontier
`base + packedWords S w₁ w₂` (requiring only `base + packedWords S w₁ w₂ ≤ 2 ^ w₂`). -/
theorem compileCodeRand_execRCodeDist {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2
    ∃ μ, ExecRCodeDist w₂ (RCode.ofCode (compileCodeRand isExact C a c))
        ⟨tgt.regs, tgt.mem, L⟩ μ T_tgt L ∧
      (∀ z ∈ μ.support, z.frontier = L ∧ z.toData.Bounded w₂ ∧
        (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.toData.comap (Fin.castAdd r)))
          (z.toData.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.toData.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval := by
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    obtain ⟨m', hm', htr, hd, hexp⟩ := single_bidir_execRandBounded hw₂ hle hC hfit htb hrel h
    refine ⟨_, (ExecRCodeDist.of_execRandBounded
        (x := ⟨tgt.regs, tgt.mem, L⟩) le_rfl le_rfl hm').mono
      hexp, fun z hz => ?_, by
        rw [← hd, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
        congr 1⟩
    supp_cases hz with ⟨z', hz', rfl⟩
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support (ProbComp.support_eval _ ▸ hz')
    obtain ⟨u, _, _, hzb, hur, hut, hum, -⟩ := htr z' q' hq'
    have hdk := decodeMulti_eq hur hut
    exact ⟨rfl, hzb, hum, hdk.symm ▸ hur⟩
  · simp only [hle, ↓reduceIte]
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩)
    set t₁ : RData (randBidirRegs r C a) := ⟨(tgt.set wSlot w₂).regs, tgt.mem, L⟩
    obtain ⟨ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step htb hrel
    have h1 : ExecRCodeDist (B := .exact) w₂ (.op (.exactWidth wSlot)) ⟨tgt.regs, tgt.mem, L⟩
        (PMF.pure t₁) 1 L := by
      simpa only [Nat.cast_one] using ExecRCodeDist.of_demonicExec
        (RDemonicExec.op (B := .exact) (o := .exactWidth wSlot) (x := ⟨tgt.regs, tgt.mem, L⟩)
          (y := t₁) le_rfl (RData.put_of_fits (fits_self w₂)) rfl)
    obtain ⟨μm, hμm, hsm, hmm⟩ := (multiDist_sim_core (rCodeDistSys r C a base S w₁ w₂ hw₂ ha hC)
      hw₂ hC hfit le_rfl (fun h => by cases h) (fun _ _ => rfl) h).1
        (t₁.comap (Fin.castAdd r)) rfl hrel₁
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    have hren := execRCodeDist_rename_ofCode hinj le_rfl hμm
    have hfull : ExecRCodeDist w₂ (RCode.ofCode (compileCodeRand isExact C a c))
        ⟨tgt.regs, tgt.mem, L⟩ (μm.map fun u => u.extend (Fin.castAdd r) t₁)
        (randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2)
        L := by
      unfold compileCodeRand
      rw [compileCodeWithRand_def]
      refine (h1.seq_pure (.branch_pos
        (by change t₁.regs wSlot < t₁.regs _; dsimp only [t₁]; rw [hwSlot, hw₁eq]; omega)
        hren)).mono (le_of_eq ?_)
      rw [← one_add_one_eq_two]
      ac_rfl
    refine ⟨_, hfull, fun z hz => ?_, ?_⟩
    · supp_cases hz with ⟨u, hu, rfl⟩
      obtain ⟨huf, hur, hum⟩ := hsm u hu
      refine ⟨huf, data_bounded_extend hinj hur.tgt_bounded ht₁b, hum, ?_⟩
      rwa [show (u.extend (Fin.castAdd r) t₁).toData.comap (Fin.castAdd r) = u.toData from
        Data.comap_extend hinj _ _]
    · rw [← hmm, PMF.map_comp]
      exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun u _ => by
        dsimp only [Function.comp_apply]
        rw [show (u.extend (Fin.castAdd r) t₁).toData.comap (Fin.castAdd r) = u.toData from
          Data.comap_extend hinj _ _]
        rfl

private theorem evalRand_fiber_le_of_lifted {C a r base S w₁ w₂ : ℕ}
    {src : Data r} {tgt : Data (randBidirRegs r C a)} {out : Fin (randBidirRegs r C a)}
    {p : Program .exact (randBidirRegs r C a)} {pR : RProgram .exact (randBidirRegs r C a)}
    {adv0 : RAdv (randBidirRegs r C a)} {μ : PMF (RData (randBidirRegs r C a))}
    {μ_src : PMF (Data r)}
    (hsup : ∀ z ∈ μ.support, z.frontier = base + packedWords S w₁ w₂ ∧ z.toData.Bounded w₂ ∧
      (∀ addr < base, z.mem addr = tgt.mem addr) ∧
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂
        (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem
          (z.toData.comap (Fin.castAdd r)))
        (z.toData.comap (Fin.castAdd r)))
    (hmap : μ.map (fun z => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem
      (z.toData.comap (Fin.castAdd r))) = μ_src)
    (hhalted : ∀ z, μ z ≤ ⨆ t,
      evalRandDemonic w₂ adv0 pR t ⟨0, ⟨tgt.regs, tgt.mem, base + packedWords S w₁ w₂⟩⟩
        (.halted (z.regs out) z))
    (heval : ∀ t, evalRandDemonic w₂ adv0 pR t
        ⟨0, ⟨tgt.regs, tgt.mem, base + packedWords S w₁ w₂⟩⟩ =
      (evalRand w₂ p t ⟨0, tgt⟩).map (liftRCfg (base + packedWords S w₁ w₂)))
    (y : Data r) :
    μ_src y ≤ ⨆ t : ℕ, (evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure
      (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y) := by
  classical
  set L := base + packedWords S w₁ w₂
  let tgtR : RData (randBidirRegs r C a) := ⟨tgt.regs, tgt.mem, L⟩
  set dec : RData (randBidirRegs r C a) → Data r := fun z =>
    decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem (z.toData.comap (Fin.castAdd r))
  rw [← hmap, PMF.map_apply]
  have hpt (z : RData (randBidirRegs r C a)) : (if y = dec z then μ z else 0) ≤
      ⨆ t, if z ∈ μ.support ∧ y = dec z then
        evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩ (.halted (z.regs out) z) else 0 := by
    split_ifs with h1 h2
    · exact hhalted z
    · simp [(PMF.apply_eq_zero_iff _ _).mpr fun hm => h2 ⟨hm, h1⟩]
    · exact zero_le
    · exact zero_le
  refine (tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_iSup_of_monotone fun z _ _ hab => by
    split_ifs
    · exact evalRandDemonic_halted_mono w₂ adv0 pR ⟨0, tgtR⟩ (z.regs out) z hab
    · exact le_rfl]
  refine iSup_le fun t => le_iSup_of_le t ?_
  have hset : (∑' z : RData (randBidirRegs r C a),
      if z ∈ μ.support ∧ y = dec z then evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩
        (.halted (z.regs out) z) else 0) ≤
      (evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩).toOuterMeasure
        (liftRCfg L '' bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y) := by
    rw [PMF.toOuterMeasure_apply]
    let emb (z : RData (randBidirRegs r C a)) : RCfg (randBidirRegs r C a) :=
      .halted (z.regs out) z
    refine (tsum_comp_le_tsum_of_injective (f := emb) (fun _ _ h => by injection h) _).trans'
      (tsum_le_tsum fun z => ?_)
    split_ifs with hz
    · obtain ⟨hzf, -, hzm, hzr⟩ := hsup z hz.1
      rw [Set.indicator_of_mem (show emb z ∈ liftRCfg L ''
        bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y from
        ⟨.halted (z.regs out) z.toData, ⟨z.regs out, z.toData, rfl, hz.2 ▸ hzr,
          hz.2 ▸ fun addr ha => by simp [dec, decodeMultiData, Nat.not_lt.mpr ha], hzm⟩, by
            rcases z with ⟨zr, zm, zf⟩
            dsimp only at hzf
            subst hzf
            rfl⟩)]
    · exact zero_le
  rw [heval t, PMF.toOuterMeasure_map_apply] at hset
  rw [heval t]
  refine hset.trans ((evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure.mono fun cfg ⟨cfg', hc', heq⟩ => ?_)
  have : cfg' = cfg := by
    rcases cfg with ⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩⟩ | _ <;>
      rcases cfg' with ⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩⟩ | _ <;> simp_all [liftRCfg]
  exact this ▸ hc'

/-- Flat-program expected-time, `expectedRandCalls`, strict packed-memory safety, almost-sure
halting, and exact zero-bias halting-distribution theorem for full `Code` (including
`Code.loopUntil`). -/
theorem compileCodeRand_program {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let L := base + packedWords S w₁ w₂
    let p := (compileCodeRand isExact C a c).program out
    let T_tgt : ℝ≥0∞ := (if w₁ ≤ w₂ then
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2)
      + 1
    RandFaultFree w₂ p ⟨0, tgt⟩ ∧
    AlmostSurelyHalts w₂ p ⟨0, tgt⟩ ∧
    RDemonicFaultFree w₂ ((RCode.ofCode (compileCodeRand isExact C a c)).program out)
      ⟨0, ⟨tgt.regs, tgt.mem, L⟩⟩ ∧
    PeakFrontierLe w₂ L ((RCode.ofCode (compileCodeRand isExact C a c)).program out)
      ⟨0, ⟨tgt.regs, tgt.mem, L⟩⟩ ∧
    expectedTime w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    expectedRandCalls w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    ∀ y : Data r,
      (⨆ t : ℕ, (evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure
        (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y)) =
        (Prod.fst <$> m).eval y := by
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  let c' := compileCodeRand isExact C a c
  let p := c'.program out
  let pR := (RCode.ofCode c').program out
  let tgtR : RData (randBidirRegs r C a) := ⟨tgt.regs, tgt.mem, L⟩
  obtain ⟨μ, hμ, hsup, hmap⟩ := compileCodeRand_execRCodeDist hw₂ ha hC hfit htb hrel h
  have hprog := hμ.toExecRProgramDist out
  let adv0 : RAdv (randBidirRegs r C a) := fun _ _ _ => 0
  have hsafe (t : ℕ) : DemonicSafeWithin w₂ L t pR ⟨0, tgtR⟩ := fun adv k _ cfg hcfg => by
    cases cfg with
    | faulted => exact (PMF.mem_support_iff _ _).mp hcfg (hprog.faultFree adv k)
    | running u | halted _ u => exact hprog.peakFrontierLe adv k _ hcfg
  have heval (t : ℕ) : evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩ =
      (evalRand w₂ p t ⟨0, tgt⟩).map (liftRCfg L) := by
    simp only [evalRandDemonic, evalRand]
    rw [runRandResizable_ofCode c' out adv0 t ⟨0, tgt⟩ (hsafe t), ProbComp.eval_map]
  have hff : RandFaultFree w₂ p ⟨0, tgt⟩ := fun t hmem => by
    rw [← support_evalRand] at hmem
    have hf : liftRCfg L .faulted ∈ (evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩).support := by
      rw [heval t, PMF.support_map, Set.mem_image]
      exact ⟨.faulted, hmem, rfl⟩
    exact (PMF.mem_support_iff _ _).mp hf (hprog.faultFree adv0 t)
  have hexp : expectedTime w₂ p ⟨0, tgt⟩ ≤
      (if w₁ ≤ w₂ then singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) +
          randBidirOverhead r C a
        else randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) +
          2) + 1 := by
    refine le_trans (le_of_eq ?_) ((le_iSup (fun adv => expectedStepsFromAdv w₂ adv pR
      (.running ⟨0, tgtR⟩)) adv0).trans hprog.expectedTime_le)
    refine tsum_congr fun t => ?_
    change (evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure {cfg | ∃ u, cfg = .running u} =
      (evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩).toOuterMeasure (RCfg.runningSet _)
    rw [heval t, PMF.toOuterMeasure_map_apply]
    congr 1
    ext cfg
    cases cfg <;> simp [liftRCfg, RCfg.runningSet]
  have hfib_le := evalRand_fiber_le_of_lifted hsup hmap (hprog.halted_le adv0) heval
  have hdisj : Pairwise fun y₁ y₂ => Disjoint
      (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y₁)
      (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y₂) := fun y₁ y₂ hne =>
    Set.disjoint_left.mpr <| by
      rintro cfg ⟨v₁, d₁, hc₁, hr₁, ht₁, _⟩ ⟨v₂, d₂, hc₂, hr₂, ht₂, _⟩
      subst hc₁
      injection hc₂ with _ hd
      subst hd
      exact hne ((decodeMulti_eq hr₁ ht₁).symm.trans (decodeMulti_eq hr₂ ht₂))
  obtain ⟨hash, heq_fib⟩ := iSup_disjoint_fiber_eq (Prod.fst <$> m).eval
    (fun t => evalRand w₂ p t ⟨0, tgt⟩) (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem)
    (RandCfg.haltedSet _)
    (fun y => evalRand_toOuterMeasure_mono w₂ p _ fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩)
    (fun y _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) hdisj hfib_le
  exact ⟨hff, ⟨hff, hash⟩, hprog.faultFree, hprog.peakFrontierLe, hexp,
    (expectedRandCalls_le_expectedTime w₂ p ⟨0, tgt⟩).trans hexp, heq_fib⟩

/-- Compositional `ExecCodeDist` lifting for `IsLoopUntilFree` structured programs (`ExecCodeDist`
has no `loopUntil` iteration constructor; see `compileCodeRand_execRCodeDist` and
`compileCodeRand_program` for full `Code`). -/
theorem compileCodeRand_execCodeDist {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} (hlf : IsLoopUntilFree c) {src : Data r}
    {tgt : Data (randBidirRegs r C a)} {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let D := 3 * oversampleCap C a
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2
    ∃ μ, ExecCodeDist w₂ (compileCodeRand isExact C a c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧ (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
          (z.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval := by
  set D := 3 * oversampleCap C a
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    obtain ⟨m', hm', htr, hd, hexp⟩ := single_bidir_execRandBounded hw₂ hle hC hfit htb hrel h
    refine ⟨_, (ExecCodeDist.of_execRand hm'.toExecRand).mono hexp, fun z hz => ?_, hd⟩
    rw [ProbComp.eval_map, PMF.support_map, Set.mem_image, ProbComp.support_eval] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
    obtain ⟨u, _, _, hzb, hur, hut, hum, -⟩ := htr z' q' hq'
    exact ⟨hzb, hum, by rwa [decodeMulti_eq hur hut]⟩
  · simp only [hle, ↓reduceIte]
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩)
    set t₁ := tgt.set wSlot w₂
    obtain ⟨ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step htb hrel
    have h1 : ExecCodeDist (B := .exact) w₂ (.op (.exactWidth wSlot)) tgt (PMF.pure t₁) 1 :=
      .op (by simp [Op.exactWidth, Op.eval, StandardOp.evalExact, Data.put, fits_self, t₁])
    obtain ⟨μm, hμm, hsm, hmm⟩ := (multiDist_sim_core (codeDistSys r C a base S w₁ w₂ hw₂ ha hC)
      hw₂ hC hfit le_rfl (fun _ => hlf) (fun _ _ => rfl) h).1
        (t₁.comap (Fin.castAdd r)) trivial hrel₁
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    unfold compileCodeRand
    rw [compileCodeWithRand_def]
    refine ⟨μm.map fun u => u.extend (Fin.castAdd r) t₁, (h1.seq_pure (.branch_pos
      (by change t₁.regs wSlot < t₁.regs _; rw [hwSlot, hw₁eq]; omega) (hμm.rename hinj))).mono
      (le_of_eq (by rw [← one_add_one_eq_two]; ac_rfl)), fun z hz => ?_, ?_⟩
    · supp_cases hz with ⟨u, hu, rfl⟩
      obtain ⟨-, hur, hum⟩ := hsm u hu
      have hur' : MultiRel r D base S w₁ w₂ (decodeMultiData r D base S w₁ w₂ src.mem u) u := hur
      rw [← Data.comap_extend hinj u t₁] at hur'
      exact ⟨data_bounded_extend hinj hur.tgt_bounded ht₁b, hum, hur'⟩
    · rw [← hmm, PMF.map_comp]
      exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun u _ => by
        change decodeMultiData r D base S w₁ w₂ src.mem
          ((Data.extend (Fin.castAdd r) u t₁).comap (Fin.castAdd r)) =
          decodeMultiData r D base S w₁ w₂ src.mem u
        have hc : (Data.extend (Fin.castAdd r) u t₁).comap (Fin.castAdd r) = u :=
          Data.comap_extend hinj u t₁
        exact congrArg _ hc

/-- Zero-extra-argument fixed-memory distributional front door (`a = 1`). -/
theorem compileCodeRandExpected_execRCodeDist {isExact : Bool} {C r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C 1)}
    {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C 1) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let D := 3 * oversampleCap C 1
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + randBidirOverhead r C 1
      else randMultiStepFactor C 1 (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2
    ∃ μ, ExecRCodeDist w₂ (RCode.ofCode (compileCodeRandExpected isExact C c))
        ⟨tgt.regs, tgt.mem, L⟩ μ T_tgt L ∧
      (∀ z ∈ μ.support, z.frontier = L ∧ z.toData.Bounded w₂ ∧
        (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.toData.comap (Fin.castAdd r)))
          (z.toData.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.toData.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval :=
  compileCodeRand_execRCodeDist hw₂ le_rfl hC hfit htb hrel h

/-- Zero-extra-argument fixed-memory flat-program front door (`a = 1`). -/
theorem compileCodeRandExpected_program {isExact : Bool} {C r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C 1)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C 1)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C 1) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let L := base + packedWords S w₁ w₂
    let p := (compileCodeRandExpected isExact C c).program out
    let T_tgt : ℝ≥0∞ := (if w₁ ≤ w₂ then
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + randBidirOverhead r C 1
      else randMultiStepFactor C 1 (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2)
      + 1
    RandFaultFree w₂ p ⟨0, tgt⟩ ∧
    AlmostSurelyHalts w₂ p ⟨0, tgt⟩ ∧
    RDemonicFaultFree w₂ ((RCode.ofCode (compileCodeRandExpected isExact C c)).program out)
      ⟨0, ⟨tgt.regs, tgt.mem, L⟩⟩ ∧
    PeakFrontierLe w₂ L ((RCode.ofCode (compileCodeRandExpected isExact C c)).program out)
      ⟨0, ⟨tgt.regs, tgt.mem, L⟩⟩ ∧
    expectedTime w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    expectedRandCalls w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    ∀ y : Data r,
      (⨆ t : ℕ, (evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure
        (bidirHaltedFiber r C 1 base S w₁ w₂ src.mem tgt.mem y)) =
        (Prod.fst <$> m).eval y :=
  compileCodeRand_program hw₂ le_rfl hC hfit out htb hrel h

/-! ## Section 5: Deterministic-clock first-try probability deficit bounds -/

private noncomputable def maxRejectProb (C a w₁ w₂ : ℕ) : ℝ≥0∞ :=
  Finset.univ.sup' ⟨⟨0, Nat.two_pow_pos w₁⟩, Finset.mem_univ _⟩ fun b : Fin (2 ^ w₁) =>
    oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (b.val + 1)

private theorem maxRejectProb_lt_two_pow {C a w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    maxRejectProb C a w₁ w₂ < 1 / ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞) := by
  refine (Finset.sup'_lt_iff _).mpr fun b _ =>
    oversampleRejectProb_lt_two_pow hw₂ (lt_of_lt_of_le b.isLt (width_le_radix_three_mul hw₂ hC))

private theorem evalRand_le_of_step {B : Basis} {n w t : ℕ} {p : Program B n} {s s' : State n}
    (hstep : stepRand w p (.running s) = pure (.running s')) {E : Set (RandCfg n)} :
    (evalRand w p t s').toOuterMeasure E ≤ (evalRand w p (t + 1) s).toOuterMeasure E := by
  simp [evalRand, runRand_succ, hstep]

private noncomputable def expectedQueries {α : Type} (m : ProbComp α) : ℝ≥0∞ :=
  OracleComp.expectedCost ProbComp.unifOracle (fun _ => 1) m

private theorem multiFirstTry_loopPre {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {x₀ : Data r} {m : ProbComp (Data r × ℕ)} (hmin : ∀ z ∈ m.support, 1 ≤ z.2)
    (hin : ∀ x pc t_tot, x.Bounded w₂ → MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x₀
      (x.comap f) →
      MultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f) →
      p.Contains pc (((multiLoopCode C a isU cond body).rename f).assemble pc) →
      (∀ z ∈ m.support, randMultiFirstTryFactor C a maxBits *
        z.2 - (6 * (3 * oversampleCap C a) + 5) ≤ t_tot) →
      (∑' z, m.eval z * ⨅ (u : Data n) (_ : u.Bounded w₂ ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 (u.comap f) ∧ ∀ j < base,
            u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - (randMultiFirstTryFactor C a maxBits * z.2 -
            (6 * (3 * oversampleCap C a) + 5)))
              ⟨pc + (multiLoopCode C a isU cond body).size, u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E + maxRejectProb C a w₁ w₂ *
          expectedQueries m) :
    ∀ x pc t_tot, x.Bounded w₂ → MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x₀ (x.comap f) →
      p.Contains pc (((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        (if isU then .loopUntil cond body else .loop cond body)).rename f).assemble pc) →
      (∀ z ∈ m.support, randMultiFirstTryFactor C a maxBits * z.2 ≤ t_tot) →
      (∑' z, m.eval z * ⨅ (u : Data n) (_ : u.Bounded w₂ ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 (u.comap f) ∧ ∀ j < base,
            u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - randMultiFirstTryFactor C a maxBits * z.2)
            ⟨pc + (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
              (if isU then .loopUntil cond body else .loop cond body)).size, u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E + maxRejectProb C a w₁ w₂ *
          expectedQueries m := by
  intro x pc t_tot hxb hr hp ht
  let cap := oversampleCap C a
  let D := 3 * cap
  let F := randMultiFirstTryFactor C a maxBits
  let sC := 6 * D + 5
  have hFs : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  obtain ⟨yc, hyc, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  have hc_eq : compileCodeMultiWithRand isExact cap (multiRandCode C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      (compileCondMulti r D cond).seq (multiLoopCode C a isU cond body) := by
    cases isU
    · exact compileCodeMultiWithRand_loop ..
    · exact compileCodeMultiWithRand_loopUntil ..
  have hp' : p.Contains pc ((Code.seq ((compileCondMulti r D cond).rename f)
      ((multiLoopCode C a isU cond body).rename f)).assemble pc) := by rwa [hc_eq] at hp
  have hp2 := hp'.append_right
  rw [Program.Code.length_assemble, Code.rename, Program.Code.size_map] at hp2
  obtain ⟨z₀, hz₀⟩ := ProbComp.support_nonempty m
  have ht_ge : sC ≤ t_tot := by
    have h1 : F * z₀.2 ≤ t_tot := ht z₀ hz₀
    have hfg := randMultiFirstTryFactor_ge_cond C a maxBits
    exact (by dsimp only [sC, D]; omega : sC ≤ 6 * (3 * oversampleCap C a) + 7).trans
      (hfg.trans ((Nat.le_mul_of_pos_right F (hmin z₀ hz₀)).trans h1))
  have hc1 := execBounded_rename_evalRand_le hf hyc rfl hp'.append_left hE (t_rem := t_tot - sC)
  have hsy : MultiLoopSynced r D cond x₀ ((yc.extend f x).comap f) := by
    rw [Data.comap_extend hf]; exact ⟨hone, hcond⟩
  have hi := hin (yc.extend f x) (pc + (compileCondMulti r D cond).size) (t_tot - sC)
    (data_bounded_extend hf hryc.tgt_bounded hxb) (by rwa [Data.comap_extend hf]) hsy hp2
    fun z hz => by have h1 : F * z.2 ≤ t_tot := ht z hz; change F * z.2 - sC ≤ t_tot - sC; omega
  have hsz : pc + (compileCondMulti r D cond).size + (multiLoopCode C a isU cond body).size =
      pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a)
        (if isU then .loopUntil cond body else .loop cond body)).size := by
    rw [hc_eq]; exact Nat.add_assoc pc _ _
  refine (Cslib.Probability.PMF.tsum_mul_mono_support m.eval fun z hz =>
    le_iInf₂ fun u ⟨hub, hur, hum⟩ => iInf₂_le_of_le u
      ⟨hub, hur, fun j hj => (hum j hj).trans (congrFun hmyc j)⟩ (by
        have h1 : F * z.2 ≤ t_tot := ht z (ProbComp.support_eval m ▸ hz)
        have h2 : F * 1 ≤ F * z.2 := Nat.mul_le_mul_left F (hmin z (ProbComp.support_eval m ▸ hz))
        rw [hsz]
        exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
          change t_tot - F * z.2 ≤ t_tot - sC - (F * z.2 - sC); omega))).trans
    (hi.trans (add_le_add (hc1.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
      change sC + (t_tot - sC) ≤ t_tot; omega))) le_rfl))

private theorem multiFirstTry_loopExit {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n}
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {x₀ : Data r}
    (hc : if isU then cond.Holds x₀ else ¬cond.Holds x₀) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiFirstTryFactor C a maxBits
    let sC := 6 * D + 5
    let k : ℕ := if isU then 1 else 2
    ∀ x pc t_tot, x.Bounded w₂ → MultiRel r D base S w₁ w₂ x₀ (x.comap f) →
      MultiLoopSynced r D cond x₀ (x.comap f) →
      p.Contains pc (((multiLoopCode C a isU cond body).rename f).assemble pc) →
      (∀ z ∈ (pure (x₀, k) : ProbComp (Data r × ℕ)).support, F * z.2 - sC ≤ t_tot) →
      (∑' z, (pure (x₀, k) : ProbComp (Data r × ℕ)).eval z * ⨅ (u : Data n)
          (_ : u.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ z.1 (u.comap f) ∧
            ∀ j < base, u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - (F * z.2 - sC)) ⟨pc + (multiLoopCode C a isU cond body).size,
            u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E +
          maxRejectProb C a w₁ w₂ * expectedQueries (pure (x₀, k)) := by
  intro cap D F sC k x pc t_tot hxb hr ⟨hone, hcond⟩ hp ht
  have hFs : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  have htb : F * k - sC ≤ t_tot := ht (x₀, k) rfl
  simp only [ProbComp.eval_pure, Cslib.Probability.PMF.tsum_pure_mul]
  cases isU
  · dsimp only [multiLoopCode, Bool.false_eq_true, ↓reduceIte] at hp
    have hng : ¬(Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D))).Holds x :=
      fun h => mt hcond.mp hc (h.trans hone)
    dsimp only [D, cap] at hng
    have hs1 := stepRand_branch (w := w₂) (s := ⟨pc, x⟩) hp.head
    simp only [hng, ↓reduceIte] at hs1
    have hs2 := stepRand_jump (w := w₂) (s := ⟨pc + 1, x⟩) hp.cons_tail.head
    rw [show pc + (Program.Code.map (GenericOp.rename f) (Cond.rename f)
      ((compileCodeMultiWithRand isExact cap (multiRandCode C a) body).seq
        (compileCondMulti r D cond))).size + 3 = pc + (multiLoopCode C a false cond body).size by
      rw [Program.Code.size_map]; rfl] at hs2
    have e2 : (evalRand w₂ p (t_tot - (F * 2 - sC))
        ⟨pc + (multiLoopCode C a false cond body).size, x⟩).toOuterMeasure E ≤
        (evalRand w₂ p (t_tot - (F * 2 - sC) + 1) ⟨pc + 1, x⟩).toOuterMeasure E :=
      evalRand_le_of_step hs2
    have e1 : (evalRand w₂ p (t_tot - (F * 2 - sC) + 1) ⟨pc + 1, x⟩).toOuterMeasure E ≤
        (evalRand w₂ p (t_tot - (F * 2 - sC) + 1 + 1) ⟨pc, x⟩).toOuterMeasure E :=
      evalRand_le_of_step hs1
    exact ((iInf₂_le x ⟨hxb, hr, fun _ _ => rfl⟩).trans
      (e2.trans (e1.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
        have htb' : F * 2 - sC ≤ t_tot := htb; omega))))).trans le_self_add
  · dsimp only [multiLoopCode, ↓reduceIte] at hp
    have hok : (Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D))).Holds x :=
      (hcond.mpr hc).trans hone.symm
    dsimp only [D, cap] at hok
    have hs1 := stepRand_branch (w := w₂) (s := ⟨pc, x⟩) hp.head
    simp only [hok, ↓reduceIte] at hs1
    rw [show pc + (Program.Code.map (GenericOp.rename f) (Cond.rename f)
      ((compileCodeMultiWithRand isExact cap (multiRandCode C a) body).seq
        (compileCondMulti r D cond))).size + 2 = pc + (multiLoopCode C a true cond body).size by
      rw [Program.Code.size_map]; rfl] at hs1
    have e1 : (evalRand w₂ p (t_tot - (F * 1 - sC))
        ⟨pc + (multiLoopCode C a true cond body).size, x⟩).toOuterMeasure E ≤
        (evalRand w₂ p (t_tot - (F * 1 - sC) + 1) ⟨pc, x⟩).toOuterMeasure E :=
      evalRand_le_of_step hs1
    exact ((iInf₂_le x ⟨hxb, hr, fun _ _ => rfl⟩).trans
      (e1.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
        have htb' : F * 1 - sC ≤ t_tot := htb; omega)))).trans le_self_add

private theorem multiFirstTry_loopIter_step {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {x : Data n} {pc t_tot : ℕ} {z₁ : Data r × ℕ} {m₂ : ProbComp (Data r × ℕ)}
    (hiter : RandLoopIteration w₂ p pc x (((compileCodeMultiWithRand isExact (oversampleCap C a)
      (multiRandCode C a) body).seq (compileCondMulti r (3 * oversampleCap C a) cond)).rename f))
    (hp : p.Contains pc (((multiLoopCode C a isU cond body).rename f).assemble pc))
    (hmem : ∀ z₂ ∈ m₂.support, randMultiFirstTryFactor C a maxBits * z₁.2 +
      randMultiFirstTryFactor C a maxBits * z₂.2 + randMultiFirstTryFactor C a maxBits * 2 -
      (6 * (3 * oversampleCap C a) + 5) ≤ t_tot)
    (ht₁ : randMultiFirstTryFactor C a maxBits * z₁.2 + (6 * (3 * oversampleCap C a) + 5) + 2 ≤
      t_tot)
    (htail : ∀ u' pc' t', u'.Bounded w₂ →
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 (u'.comap f) →
      MultiLoopSynced r (3 * oversampleCap C a) cond z₁.1 (u'.comap f) →
      p.Contains pc' (((multiLoopCode C a isU cond body).rename f).assemble pc') →
      (∀ z ∈ m₂.support, randMultiFirstTryFactor C a maxBits * z.2 -
        (6 * (3 * oversampleCap C a) + 5) ≤ t') →
      (∑' z, m₂.eval z * ⨅ (v : Data n) (_ : v.Bounded w₂ ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 (v.comap f) ∧
          ∀ j < base, v.mem j = u'.mem j),
          (evalRand w₂ p (t' - (randMultiFirstTryFactor C a maxBits * z.2 -
            (6 * (3 * oversampleCap C a) + 5)))
            ⟨pc' + (multiLoopCode C a isU cond body).size, v⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t' ⟨pc', u'⟩).toOuterMeasure E +
          maxRejectProb C a w₁ w₂ * expectedQueries m₂) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiFirstTryFactor C a maxBits
    let sC := 6 * D + 5
    let RelM (mem₀ : ℕ → ℕ) (s : Data r) (u : Data n) : Prop :=
      u.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ s (u.comap f) ∧ ∀ j < base, u.mem j = mem₀ j
    (∑' z₂, m₂.eval z₂ * ⨅ (v : Data n) (_ : RelM x.mem z₂.1 v),
        (evalRand w₂ p (t_tot - (F * (z₁.2 + z₂.2 + 2) - sC))
          ⟨pc + (multiLoopCode C a isU cond body).size, v⟩).toOuterMeasure E) ≤
      (⨅ (u : Data n) (_ : RelM x.mem z₁.1 u),
        (evalRand w₂ p (t_tot - 1 - F * z₁.2) ⟨hiter.start +
          (compileCodeMultiWithRand isExact cap (multiRandCode C a) body).size,
          u⟩).toOuterMeasure E) + maxRejectProb C a w₁ w₂ * expectedQueries m₂ := by
  intro cap D F sC RelM
  dsimp only [F, sC, D, cap] at hmem ht₁ ⊢
  have hp_c := hiter.contains.append_right
  rw [Program.Code.length_assemble, Program.Code.size_map] at hp_c
  have hFs : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  rw [ENNReal.iInf_add]
  refine le_iInf fun u => ?_
  by_cases hu : RelM x.mem z₁.1 u
  · rw [iInf_pos hu]
    obtain ⟨hub, hur, hum⟩ := hu
    obtain ⟨yc, hyc, hryc, hmyc, hone', hcond'⟩ :=
      compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hur
    have t_rem_ok : ∀ z₂ ∈ m₂.support, F * z₂.2 - sC ≤ t_tot - 1 - F * z₁.2 - sC - 1 :=
      fun z₂ hz₂ => by
        have := hmem z₂ hz₂
        dsimp only [F, sC, D, cap] at this hFs ht₁ ⊢
        omega
    have h2' := htail (yc.extend f u) pc (t_tot - 1 - F * z₁.2 - sC - 1)
      (data_bounded_extend hf hryc.tgt_bounded hub) (by rwa [Data.comap_extend hf])
      (by
        rw [Data.comap_extend hf]
        exact ⟨hone', hcond'⟩) hp t_rem_ok
    have hbk := evalRand_le_of_step (E := E) (t := t_tot - 1 - F * z₁.2 - sC - 1)
      (hiter.back (yc.extend f u))
    have hcc := execBounded_rename_evalRand_le hf hyc rfl hp_c hE
      (t_rem := t_tot - 1 - F * z₁.2 - sC - 1 + 1)
    have hlen_bk : hiter.start + ((Code.seq (compileCodeMultiWithRand isExact cap
        (multiRandCode C a) body) (compileCondMulti r D cond)).rename f).size =
        hiter.start + (compileCodeMultiWithRand isExact cap (multiRandCode C a) body).size +
          (compileCondMulti r D cond).size := by
      rw [Code.size_rename]
      exact (Nat.add_assoc ..).symm
    have hmon : (∑' z₂, m₂.eval z₂ * ⨅ (v : Data n) (_ : RelM x.mem z₂.1 v),
          (evalRand w₂ p (t_tot - (F * (z₁.2 + z₂.2 + 2) - sC))
            ⟨pc + (multiLoopCode C a isU cond body).size, v⟩).toOuterMeasure E) ≤
        ∑' z₂, m₂.eval z₂ * ⨅ (v : Data n) (_ : RelM (yc.extend f u).mem z₂.1 v),
          (evalRand w₂ p (t_tot - 1 - F * z₁.2 - sC - 1 - (F * z₂.2 - sC))
            ⟨pc + (multiLoopCode C a isU cond body).size, v⟩).toOuterMeasure E :=
      Cslib.Probability.PMF.tsum_mul_mono_support m₂.eval fun z₂ hz₂ =>
        le_iInf₂ fun v ⟨hvb, hvr, hvm⟩ => iInf₂_le_of_le v
          ⟨hvb, hvr, fun j hj => (hvm j hj).trans ((congrFun hmyc j).trans (hum j hj))⟩
          (evalRand_toOuterMeasure_mono w₂ p _ hE (by
            have := hmem z₂ (ProbComp.support_eval _ ▸ hz₂)
            have hmul : F * (z₁.2 + z₂.2 + 2) = F * z₁.2 + F * z₂.2 + F * 2 := by ring
            omega))
    exact hmon.trans (h2'.trans (add_le_add ((hbk.trans_eq (by rw [hlen_bk])).trans
      (hcc.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
        dsimp only [F, sC, D, cap] at hFs ht₁ ⊢
        omega)))) le_rfl))
  · rw [show (⨅ (_ : RelM x.mem z₁.1 u), _) = (⊤ : ℝ≥0∞) from by simp [hu], top_add]
    exact le_top

private theorem multiFirstTry_loopIter {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {x₀ : Data r} {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    (hc : if isU then ¬cond.Holds x₀ else cond.Holds x₀)
    (hbody : ∀ x pc t_tot, x.Bounded w₂ →
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x₀ (x.comap f) →
      p.Contains pc (((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        body).rename f).assemble pc) →
      (∀ z ∈ m₁.support, randMultiFirstTryFactor C a maxBits * z.2 ≤ t_tot) →
      (∑' z, m₁.eval z * ⨅ (u : Data n) (_ : u.Bounded w₂ ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 (u.comap f) ∧
          ∀ j < base, u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - randMultiFirstTryFactor C a maxBits * z.2)
            ⟨pc + (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
              body).size, u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E + maxRejectProb C a w₁ w₂ *
          expectedQueries m₁)
    (htail : ∀ z₁ ∈ m₁.support, ∀ x pc t_tot, x.Bounded w₂ →
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 (x.comap f) →
      MultiLoopSynced r (3 * oversampleCap C a) cond z₁.1 (x.comap f) →
      p.Contains pc (((multiLoopCode C a isU cond body).rename f).assemble pc) →
      (∀ z ∈ (m₂ z₁.1).support, randMultiFirstTryFactor C a maxBits * z.2 -
        (6 * (3 * oversampleCap C a) + 5) ≤ t_tot) →
      (∑' z, (m₂ z₁.1).eval z * ⨅ (u : Data n) (_ : u.Bounded w₂ ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 (u.comap f) ∧
          ∀ j < base, u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - (randMultiFirstTryFactor C a maxBits * z.2 -
            (6 * (3 * oversampleCap C a) + 5)))
            ⟨pc + (multiLoopCode C a isU cond body).size, u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E +
          maxRejectProb C a w₁ w₂ * expectedQueries (m₂ z₁.1)) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiFirstTryFactor C a maxBits
    let sC := 6 * D + 5
    let mL : ProbComp (Data r × ℕ) :=
      m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2)
    ∀ x pc t_tot, x.Bounded w₂ → MultiRel r D base S w₁ w₂ x₀ (x.comap f) →
      MultiLoopSynced r D cond x₀ (x.comap f) →
      p.Contains pc (((multiLoopCode C a isU cond body).rename f).assemble pc) →
      (∀ z ∈ mL.support, F * z.2 - sC ≤ t_tot) →
      (∑' z, mL.eval z * ⨅ (u : Data n) (_ : u.Bounded w₂ ∧
          MultiRel r D base S w₁ w₂ z.1 (u.comap f) ∧ ∀ j < base, u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - (F * z.2 - sC)) ⟨pc + (multiLoopCode C a isU cond body).size,
            u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E +
          maxRejectProb C a w₁ w₂ * expectedQueries mL := by
  intro cap D F sC mL x pc t_tot hxb hr ⟨hone, hcond⟩ hp ht
  let q := maxRejectProb C a w₁ w₂
  let RelM (mem₀ : ℕ → ℕ) (s : Data r) (u : Data n) : Prop :=
    u.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ s (u.comap f) ∧ ∀ j < base, u.mem j = mem₀ j
  have hFs : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  have hiter : RandLoopIteration w₂ p pc x (((compileCodeMultiWithRand isExact cap
      (multiRandCode C a) body).seq (compileCondMulti r D cond)).rename f) := by
    cases isU
    · have hp' := hp
      dsimp only [multiLoopCode, Bool.false_eq_true, ↓reduceIte] at hp'
      exact RandLoopIteration.ofLoop
        (cond := Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D)))
        ((hcond.mpr hc).trans hone.symm) hp'
    · have hp' := hp
      dsimp only [multiLoopCode, ↓reduceIte] at hp'
      exact RandLoopIteration.ofLoopUntil
        (cond := Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D)))
        (fun h => mt hcond.mp hc (h.trans hone)) hp'
  have hmem_mL {z₁ z₂ : Data r × ℕ} (hz₁ : z₁ ∈ m₁.support) (hz₂ : z₂ ∈ (m₂ z₁.1).support) :
      F * z₁.2 + F * z₂.2 + F * 2 - sC ≤ t_tot := by
    have h1' : F * (z₁.2 + z₂.2 + 2) - sC ≤ t_tot := ht (z₂.1, z₁.2 + z₂.2 + 2)
      (OracleComp.mem_supportWith_bind_iff.mpr
        ⟨z₁, hz₁, OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂, hz₂, rfl⟩⟩)
    rwa [show F * (z₁.2 + z₂.2 + 2) = F * z₁.2 + F * z₂.2 + F * 2 by ring] at h1'
  have ht₁ : ∀ z₁ ∈ m₁.support, F * z₁.2 + sC + 2 ≤ t_tot := fun z₁ hz₁ => by
    obtain ⟨z₂, hz₂⟩ := ProbComp.support_nonempty (m₂ z₁.1)
    have := hmem_mL hz₁ hz₂
    omega
  have h1' := hbody x hiter.start (t_tot - 1) hxb hr hiter.contains.append_left
    fun z₁ hz₁ => by
      have := ht₁ z₁ hz₁
      change F * z₁.2 ≤ t_tot - 1
      omega
  have hent := evalRand_le_of_step (E := E) (t := t_tot - 1) hiter.enter
  obtain ⟨z₁₀, hz₁₀⟩ := ProbComp.support_nonempty m₁
  have ht_pos : 1 ≤ t_tot := by
    have := ht₁ z₁₀ hz₁₀
    omega
  simp only [mL, ProbComp.eval_bind, ProbComp.eval_pure, Cslib.Probability.PMF.tsum_bind_mul,
    Cslib.Probability.PMF.tsum_pure_mul]
  refine (Cslib.Probability.PMF.tsum_mul_mono_support m₁.eval fun z₁ hz₁ =>
    multiFirstTry_loopIter_step hf hw₂ hE isU cond body hiter hp
      (fun z₂ hz₂ => hmem_mL (ProbComp.support_eval _ ▸ hz₁) hz₂)
      (ht₁ z₁ (ProbComp.support_eval _ ▸ hz₁))
      (htail z₁ (ProbComp.support_eval _ ▸ hz₁))).trans ?_
  dsimp only
  change (∑' z₁, m₁.eval z₁ * (_ + q * expectedQueries (m₂ z₁.1))) ≤ _
  simp_rw [mul_add, tsum_add]
  simp_rw [show ∀ z₁, m₁.eval z₁ * (q * expectedQueries (m₂ z₁.1)) =
    q * (m₁.eval z₁ * expectedQueries (m₂ z₁.1)) from fun _ => by ac_rfl]
  rw [ENNReal.tsum_mul_left]
  refine (add_le_add (h1'.trans (add_le_add (hent.trans_eq (by rw [Nat.sub_add_cancel ht_pos]))
    le_rfl)) le_rfl).trans_eq ?_
  rw [add_assoc, ← mul_add]
  congr 2
  simp only [expectedQueries, OracleComp.expectedCost_bind, OracleComp.expectedCost_pure,
    mul_zero, tsum_zero, add_zero]
  rfl

private theorem multiFirstTry_branch_step {isExact : Bool} {C a r w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r) {x₀ : Data r}
    {yc : Data (multiRegs r (3 * oversampleCap C a))} {x : Data n} {pc t_tot : ℕ}
    {mb : ProbComp (Data r × ℕ)} (hc : if takePos then cond.Holds x₀ else ¬cond.Holds x₀)
    (hone : yc.regs (multiOneReg r (3 * oversampleCap C a)) = 1)
    (hcond : yc.regs (multiCondReg r (3 * oversampleCap C a)) = 1 ↔ cond.Holds x₀)
    (hpbr : p.Contains (pc + Program.Code.size ((compileCondMulti r (3 * oversampleCap C a)
      cond).rename f)) ((Code.rename f (.branch (.eq (multiCondReg r (3 * oversampleCap C a))
      (multiOneReg r (3 * oversampleCap C a)))
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) pos)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) neg))).assemble
      (pc + Program.Code.size ((compileCondMulti r (3 * oversampleCap C a) cond).rename f))))
    (ht_z : ∀ z ∈ mb.support, randMultiFirstTryFactor C a maxBits * z.2 +
      randMultiFirstTryFactor C a maxBits * (if takePos then 1 else 2) ≤ t_tot) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiFirstTryFactor C a maxBits
    let sC := 6 * D + 5
    let step := if takePos then 1 else 2
    let cPos := compileCodeMultiWithRand isExact cap (multiRandCode C a) pos
    let cNeg := compileCodeMultiWithRand isExact cap (multiRandCode C a) neg
    let cond' := (compileCondMulti r D cond).rename f
    let x₁ := yc.extend f x
    ∃ pc_b, p.Contains pc_b (((if takePos then cPos else cNeg).rename f).assemble pc_b) ∧
      (evalRand w₂ p (t_tot - sC - 1) ⟨pc_b, x₁⟩).toOuterMeasure E ≤
        (evalRand w₂ p (t_tot - sC) ⟨pc + cond'.size, x₁⟩).toOuterMeasure E ∧
      ∀ z ∈ mb.support, ∀ u, (evalRand w₂ p (t_tot - F * (z.2 + step))
        ⟨pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a)
          (.branch cond pos neg)).size,
          u⟩).toOuterMeasure E ≤
        (evalRand w₂ p (t_tot - sC - 1 - F * z.2)
          ⟨pc_b + (if takePos then cPos else cNeg).size, u⟩).toOuterMeasure E := by
  intro cap D F sC step cPos cNeg cond' x₁
  have hcsz : cond'.size = (compileCondMulti r D cond).size := Code.size_rename ..
  have hnsz : (cNeg.rename f).size = cNeg.size := Code.size_rename ..
  obtain ⟨z₀, hz₀⟩ := ProbComp.support_nonempty mb
  have hsz_tot : (compileCodeMultiWithRand isExact cap (multiRandCode C a)
      (.branch cond pos neg)).size = cond'.size + cNeg.size + cPos.size + 2 := by
    rw [hcsz, compileCodeMultiWithRand_branch]
    have h1 : ∀ a b : Code .exact (multiRegs r D), (a.seq b).size = a.size + b.size := fun _ _ =>
        rfl
    have h2 : ∀ cd (a b : Code .exact (multiRegs r D)),
      (Code.branch cd a b).size = b.size + a.size + 2 := fun _ _ _ => rfl
    rw [h1, h2]
    ac_rfl
  have hr_ext i : x₁.regs (f i) = yc.regs i :=
    congrFun (congrArg Data.regs (Data.comap_extend hf yc x)) i
  have hstep_b := stepRand_branch (w := w₂) (s := ⟨pc + cond'.size, x₁⟩) hpbr.head
  have hts0 := ht_z z₀ hz₀
  have hsf : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  cases takePos with
  | true =>
    simp only [↓reduceIte, step] at hc hts0 ⊢
    have hh : (Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D))).Holds x₁ := by
      change x₁.regs (f _) = x₁.regs (f _)
      rw [hr_ext, hr_ext, hone, hcond.mpr hc]
    simp only [D] at hh
    rw [ite_eq_left_iff.mpr fun h => absurd hh h] at hstep_b
    simp only [Program.Code.size_map] at hstep_b
    have hbr1 : (evalRand w₂ p (t_tot - sC - 1)
          ⟨pc + cond'.size + cNeg.size + 2, x₁⟩).toOuterMeasure E ≤
        (evalRand w₂ p (t_tot - sC - 1 + 1) ⟨pc + cond'.size, x₁⟩).toOuterMeasure E :=
      evalRand_le_of_step (E := E) hstep_b
    refine ⟨pc + cond'.size + cNeg.size + 2, ?_,
      hbr1.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
        change t_tot - sC - 1 + 1 ≤ t_tot - sC
        omega)), fun z hz u => ?_⟩
    · have h := hpbr.cons_tail.append_right.cons_tail
      rw [Program.Code.length_assemble] at h
      convert h using 1
      · rw [Program.Code.size_map]
        change _ = pc + cond'.size + 1 + cNeg.size + 1
        omega
      · rw [Program.Code.size_map]
        exact congrArg _ (by change _ = pc + cond'.size + cNeg.size + 2; omega)
    · have hz' := ht_z z hz
      simp only [↓reduceIte] at hz'
      have hmul : F * (z.2 + 1) = F * z.2 + F := by ring
      have hpc : pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a)
          (.branch cond pos neg)).size = pc + cond'.size + cNeg.size + 2 + cPos.size := by
        rw [hsz_tot]
        omega
      rw [hpc]
      exact evalRand_toOuterMeasure_mono w₂ p _ hE (by change t_tot - F * (z.2 + 1) ≤ _; omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, step] at hc hts0 ⊢
    have hh : ¬(Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D))).Holds x₁ := by
      change x₁.regs (f _) ≠ x₁.regs (f _)
      rw [hr_ext, hr_ext, hone]
      exact mt hcond.mp hc
    simp only [D] at hh
    rw [ite_eq_right_iff.mpr fun h => absurd h hh] at hstep_b
    have hbr1 : (evalRand w₂ p (t_tot - sC - 1) ⟨pc + cond'.size + 1, x₁⟩).toOuterMeasure E ≤
        (evalRand w₂ p (t_tot - sC - 1 + 1) ⟨pc + cond'.size, x₁⟩).toOuterMeasure E :=
      evalRand_le_of_step (E := E) hstep_b
    refine ⟨pc + cond'.size + 1, hpbr.cons_tail.append_left,
      hbr1.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
        have : F ≤ F * 2 := by omega
        change t_tot - sC - 1 + 1 ≤ t_tot - sC
        omega)), fun z hz u => ?_⟩
    have hj := hpbr.cons_tail.append_right.head
    rw [Program.Code.length_assemble] at hj
    have hst := stepRand_jump (w := w₂)
      (s := ⟨pc + cond'.size + 1 + (cNeg.rename f).size, u⟩) hj
    rw [Program.Code.size_map, Program.Code.size_map] at hst
    have hpc : pc + cond'.size + cNeg.size + cPos.size + 2 =
        pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a)
          (.branch cond pos neg)).size := by
      rw [hsz_tot]
      omega
    rw [hpc, hnsz] at hst
    have hj1 : (evalRand w₂ p (t_tot - F * (z.2 + 2))
          ⟨pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a)
            (.branch cond pos neg)).size, u⟩).toOuterMeasure E ≤
        (evalRand w₂ p (t_tot - F * (z.2 + 2) + 1)
          ⟨pc + cond'.size + 1 + cNeg.size, u⟩).toOuterMeasure E :=
      evalRand_le_of_step (E := E) hst
    have hz' := ht_z z hz
    simp only [Bool.false_eq_true, ↓reduceIte] at hz'
    have hmul : F * (z.2 + 2) = F * z.2 + F * 2 := by ring
    exact hj1.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
      dsimp only [F, sC, D, cap] at hsf hz' hmul ⊢
      omega))

private theorem multiFirstTry_branch {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r) {x₀ : Data r}
    {mb : ProbComp (Data r × ℕ)} (hc : if takePos then cond.Holds x₀ else ¬cond.Holds x₀)
    (ih : ∀ x pc t_tot, x.Bounded w₂ →
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x₀ (x.comap f) →
      p.Contains pc (((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        (if takePos then pos else neg)).rename f).assemble pc) →
      (∀ z ∈ mb.support, randMultiFirstTryFactor C a maxBits * z.2 ≤ t_tot) →
      (∑' z, mb.eval z * ⨅ (u : Data n) (_ : u.Bounded w₂ ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 (u.comap f) ∧
          ∀ j < base, u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - randMultiFirstTryFactor C a maxBits * z.2)
            ⟨pc + (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
              (if takePos then pos else neg)).size, u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E + maxRejectProb C a w₁ w₂ *
          expectedQueries mb) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiFirstTryFactor C a maxBits
    let step := if takePos then 1 else 2
    ∀ x pc t_tot, x.Bounded w₂ → MultiRel r D base S w₁ w₂ x₀ (x.comap f) →
      p.Contains pc (((compileCodeMultiWithRand isExact cap (multiRandCode C a)
        (.branch cond pos neg)).rename f).assemble pc) →
      (∀ z ∈ ((fun z => (z.1, z.2 + step)) <$> mb).support, F * z.2 ≤ t_tot) →
      (∑' z, ((fun z => (z.1, z.2 + step)) <$> mb).eval z * ⨅ (u : Data n) (_ : u.Bounded w₂ ∧
          MultiRel r D base S w₁ w₂ z.1 (u.comap f) ∧ ∀ j < base, u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - F * z.2) ⟨pc + (compileCodeMultiWithRand isExact cap
            (multiRandCode C a) (.branch cond pos neg)).size, u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E +
          maxRejectProb C a w₁ w₂ * expectedQueries ((fun z => (z.1, z.2 + step)) <$> mb) := by
  intro cap D F step x pc t_tot hxb hr hp ht
  set sC := 6 * D + 5
  have hFs : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  obtain ⟨yc, hyc, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  let x₁ := yc.extend f x
  have hx₁b : x₁.Bounded w₂ := data_bounded_extend hf hryc.tgt_bounded hxb
  have hx₁r : MultiRel r D base S w₁ w₂ x₀ (x₁.comap f) := by rwa [Data.comap_extend hf]
  let cPos := compileCodeMultiWithRand isExact cap (multiRandCode C a) pos
  let cNeg := compileCodeMultiWithRand isExact cap (multiRandCode C a) neg
  let cond' := (compileCondMulti r D cond).rename f
  have hp' : p.Contains pc ((Code.seq cond' (Code.rename f (.branch (.eq (multiCondReg r D)
      (multiOneReg r D)) cPos cNeg))).assemble pc) := by rwa [compileCodeMultiWithRand_branch] at hp
  have hpbr := hp'.append_right
  rw [Program.Code.length_assemble] at hpbr
  have hcsz : cond'.size = (compileCondMulti r D cond).size := Code.size_rename ..
  have hc1 := execBounded_rename_evalRand_le hf hyc rfl hp'.append_left hE (t_rem := t_tot - sC)
  have ht_z (z : Data r × ℕ) (hz : z ∈ mb.support) : F * z.2 + F * step ≤ t_tot := by
    have h1 : F * (z.2 + step) ≤ t_tot :=
      ht (z.1, z.2 + step) (OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩)
    rwa [show F * (z.2 + step) = F * z.2 + F * step by ring] at h1
  obtain ⟨z₀, hz₀⟩ := ProbComp.support_nonempty mb
  obtain ⟨pc_b, hpb, hbr_le, hend_le⟩ :=
    multiFirstTry_branch_step (w₂ := w₂) (x := x)
      hf hE takePos cond pos neg hc hone hcond hpbr ht_z
  have hsf : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  have hst1 : F ≤ F * step := Nat.le_mul_of_pos_right F (by cases takePos <;> decide)
  have hbr_eq : (if takePos then cPos else cNeg) =
      compileCodeMultiWithRand isExact cap (multiRandCode C a) (if takePos then pos else neg) := by
    cases takePos <;> rfl
  have hpb' : p.Contains pc_b (((compileCodeMultiWithRand isExact cap (multiRandCode C a)
      (if takePos then pos else neg)).rename f).assemble pc_b) := hbr_eq ▸ hpb
  have hib := ih x₁ pc_b (t_tot - sC - 1) hx₁b hx₁r hpb' fun z hz => by
    have := ht_z z hz
    change F * z.2 ≤ t_tot - sC - 1
    omega
  simp only [ProbComp.eval_map, Cslib.Probability.PMF.tsum_map_mul, expectedQueries,
    OracleComp.expectedCost_map]
  refine (Cslib.Probability.PMF.tsum_mul_mono_support mb.eval fun z hz =>
    le_iInf₂ fun u ⟨hub, hur, hum⟩ => iInf₂_le_of_le u
      ⟨hub, hur, fun j hj => (hum j hj).trans (congrFun hmyc j)⟩
      (hbr_eq ▸ hend_le z (ProbComp.support_eval mb ▸ hz) u)).trans
    (hib.trans (add_le_add (hbr_le.trans (by
      rw [hcsz]
      have := ht_z z₀ hz₀
      exact hc1.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
        change sC + (t_tot - sC) ≤ t_tot
        omega)))) le_rfl))

private theorem multiFirstTry_seq {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} {p : Program .exact n}
    {E : Set (RandCfg n)} (c₁ c₂ : Code (wordBasis isExact) r) {x₀ : Data r}
    {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    (ih₁ : ∀ x pc t_tot, x.Bounded w₂ →
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x₀ (x.comap f) →
      p.Contains pc (((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        c₁).rename f).assemble pc) →
      (∀ z ∈ m₁.support, randMultiFirstTryFactor C a maxBits * z.2 ≤ t_tot) →
      (∑' z, m₁.eval z * ⨅ (u : Data n) (_ : u.Bounded w₂ ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 (u.comap f) ∧
          ∀ j < base, u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - randMultiFirstTryFactor C a maxBits * z.2)
            ⟨pc + (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
              c₁).size, u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E + maxRejectProb C a w₁ w₂ *
          expectedQueries m₁)
    (ih₂ : ∀ z₁ ∈ m₁.support, ∀ u pc t_tot, u.Bounded w₂ →
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 (u.comap f) →
      p.Contains pc (((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        c₂).rename f).assemble pc) →
      (∀ z₂ ∈ (m₂ z₁.1).support, randMultiFirstTryFactor C a maxBits * z₂.2 ≤ t_tot) →
      (∑' z₂, (m₂ z₁.1).eval z₂ * ⨅ (v : Data n) (_ : v.Bounded w₂ ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₂.1 (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j),
          (evalRand w₂ p (t_tot - randMultiFirstTryFactor C a maxBits * z₂.2)
            ⟨pc + (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
              c₂).size, v⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, u⟩).toOuterMeasure E +
          maxRejectProb C a w₁ w₂ * expectedQueries (m₂ z₁.1)) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiFirstTryFactor C a maxBits
    let m := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2)
    ∀ x pc t_tot, x.Bounded w₂ → MultiRel r D base S w₁ w₂ x₀ (x.comap f) →
      p.Contains pc (((compileCodeMultiWithRand isExact cap (multiRandCode C a)
        (.seq c₁ c₂)).rename f).assemble pc) →
      (∀ z ∈ m.support, F * z.2 ≤ t_tot) →
      (∑' z, m.eval z * ⨅ (u : Data n) (_ : u.Bounded w₂ ∧
          MultiRel r D base S w₁ w₂ z.1 (u.comap f) ∧ ∀ j < base, u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - F * z.2) ⟨pc + (compileCodeMultiWithRand isExact cap
            (multiRandCode C a) (.seq c₁ c₂)).size, u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E + maxRejectProb C a w₁ w₂ *
          expectedQueries m := by
  intro cap D F m x pc t_tot hxb hr hp ht
  set q := maxRejectProb C a w₁ w₂
  have hp' : p.Contains pc ((Code.seq
      ((compileCodeMultiWithRand isExact cap (multiRandCode C a) c₁).rename f)
      ((compileCodeMultiWithRand isExact cap (multiRandCode C a) c₂).rename f)).assemble pc) := by
    rwa [compileCodeMultiWithRand_seq, Code.rename] at hp
  have hp₂ := hp'.append_right
  rw [Program.Code.length_assemble] at hp₂
  have ht₁ : ∀ z₁ ∈ m₁.support, F * z₁.2 ≤ t_tot := fun z₁ hz₁ => by
    obtain ⟨z₂, hz₂⟩ := ProbComp.support_nonempty (m₂ z₁.1)
    have := ht (z₂.1, z₁.2 + z₂.2) (OracleComp.mem_supportWith_bind_iff.mpr
      ⟨z₁, hz₁, OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂, hz₂, rfl⟩⟩)
    nlinarith
  have hstep₂ z₁ (hz₁ : z₁ ∈ m₁.support) :
      (∑' z₂, (m₂ z₁.1).eval z₂ * ⨅ (v : Data n) (_ : v.Bounded w₂ ∧
          MultiRel r D base S w₁ w₂ z₂.1 (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j),
          (evalRand w₂ p (t_tot - F * (z₁.2 + z₂.2)) ⟨pc + (compileCodeMultiWithRand isExact cap
            (multiRandCode C a) (.seq c₁ c₂)).size, v⟩).toOuterMeasure E) ≤
        (⨅ (u : Data n) (_ : u.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ z₁.1 (u.comap f) ∧
            ∀ j < base, u.mem j = x.mem j),
          (evalRand w₂ p (t_tot - F * z₁.2) ⟨pc + (compileCodeMultiWithRand isExact cap
            (multiRandCode C a) c₁).size, u⟩).toOuterMeasure E) + q * expectedQueries (m₂ z₁.1) :=
              by
    rw [ENNReal.iInf_add]
    refine le_iInf fun u => ?_
    by_cases hu : u.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ z₁.1 (u.comap f) ∧
        ∀ j < base, u.mem j = x.mem j
    · rw [iInf_pos hu]
      have h2' := ih₂ z₁ hz₁ u _ (t_tot - F * z₁.2) hu.1 hu.2.1 hp₂ fun z₂ hz₂ => by
        have h1 := ht (z₂.1, z₁.2 + z₂.2) (OracleComp.mem_supportWith_bind_iff.mpr
          ⟨z₁, hz₁, OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂, hz₂, rfl⟩⟩)
        dsimp only at h1
        have := Nat.mul_add F z₁.2 z₂.2
        change F * z₂.2 ≤ t_tot - F * z₁.2
        omega
      simp only [Code.size_rename] at h2'
      refine (tsum_le_tsum fun z₂ => mul_le_mul_right (le_iInf₂ fun v hv =>
        iInf₂_le_of_le v (hv.imp_right fun h => ⟨h.1, fun j hj => (h.2 j hj).trans (hu.2.2 j hj)⟩)
          (le_of_eq (by
            have hpc_eq : pc + (compileCodeMultiWithRand isExact (oversampleCap C a)
                  (multiRandCode C a) c₁).size +
                (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂).size =
                pc + (compileCodeMultiWithRand isExact (oversampleCap C a)
                  (multiRandCode C a) (c₁.seq c₂)).size := by
              rw [compileCodeMultiWithRand_seq]
              exact Nat.add_assoc pc _ _
            rw [hpc_eq, Nat.mul_add, ← Nat.sub_sub]))) _).trans h2'
    · rw [show (⨅ (_ : _), _) = (⊤ : ℝ≥0∞) from by simp [hu], top_add]
      exact le_top
  simp only [m, ProbComp.eval_bind, ProbComp.eval_pure, Cslib.Probability.PMF.tsum_bind_mul,
    Cslib.Probability.PMF.tsum_pure_mul]
  refine (Cslib.Probability.PMF.tsum_mul_mono_support m₁.eval fun z₁ hz₁ =>
    hstep₂ z₁ (ProbComp.support_eval _ ▸ hz₁)).trans ?_
  simp_rw [mul_add, tsum_add, show ∀ z₁, m₁.eval z₁ * (q * expectedQueries (m₂ z₁.1)) =
    q * (m₁.eval z₁ * expectedQueries (m₂ z₁.1)) from fun _ => by ac_rfl, ENNReal.tsum_mul_left]
  refine (add_le_add (ih₁ x pc t_tot hxb hr hp'.append_left ht₁) le_rfl).trans_eq ?_
  rw [add_assoc, ← mul_add]
  congr 2
  simp only [expectedQueries, OracleComp.expectedCost_bind, OracleComp.expectedCost_pure,
    mul_zero, tsum_zero, add_zero]
  rfl

private theorem multiFirstTry_rand {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) {p : Program .exact n} {E : Set (RandCfg n)}
    (hE : E ⊆ RandCfg.haltedSet n) (d s : Fin r) {x₀ : Data r} (hwf : Fits w₁ (x₀.regs s))
    (x : Data n) (pc t_tot : ℕ) (hxb : x.Bounded w₂)
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x₀ (x.comap f))
    (hp : p.Contains pc (((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
      (.rand d s)).rename f).assemble pc))
    (ht : ∀ z ∈ (ProbComp.unifFin (x₀.regs s) >>= fun k => pure (x₀.set d k.val, 1)).support,
      randMultiFirstTryFactor C a maxBits * z.2 ≤ t_tot) :
    let m : ProbComp (Data r × ℕ) :=
      ProbComp.unifFin (x₀.regs s) >>= fun k => pure (x₀.set d k.val, 1)
    (∑' z, m.eval z * ⨅ (u : Data n) (_ : u.Bounded w₂ ∧
        MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 (u.comap f) ∧
        ∀ j < base, u.mem j = x.mem j),
        (evalRand w₂ p (t_tot - randMultiFirstTryFactor C a maxBits * z.2)
          ⟨pc + (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
            (.rand d s)).size, u⟩).toOuterMeasure E) ≤
      (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E +
        maxRejectProb C a w₁ w₂ * expectedQueries m := by
  intro m
  set F := randMultiFirstTryFactor C a maxBits
  have hFrand : multiRandFirstTrySteps C a ≤ F := Nat.le_max_right _ _
  have hp' : p.Contains pc (((multiRandCode C a d s).rename f).assemble pc) := by
    rwa [compileCodeMultiWithRand_rand] at hp
  have hft := multiRandCode_rename_firstTry_halted_le (r := r) (C := C) (a := a) (base := base)
    (S := S) (w₁ := w₁) (w₂ := w₂) (t_rem := t_tot - F) hf hw₂ ha hC d s hxb hr hp' hE
  have hF_le : F ≤ t_tot := by
    have h1 := ht (x₀.set d 0, 1) (OracleComp.mem_supportWith_bind_iff.mpr
      ⟨⟨0, Nat.succ_pos _⟩, ProbComp.mem_support_unifFin _ _, rfl⟩)
    simpa only [mul_one] using h1
  have hmono := evalRand_toOuterMeasure_mono w₂ p ⟨pc, x⟩ hE
    ((Nat.add_le_add_right hFrand _).trans_eq (Nat.add_sub_cancel' hF_le))
  have hqle : oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (x₀.regs s + 1) ≤
      maxRejectProb C a w₁ w₂ := by
    dsimp only [maxRejectProb]
    exact Finset.le_sup' (f := fun b : Fin (2 ^ w₁) =>
      oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (b.val + 1))
      (Finset.mem_univ ⟨x₀.regs s, hwf⟩)
  have hqeq : expectedQueries m = 1 := by simp [m, expectedQueries, ProbComp.unifFin]
  simp only [m, ProbComp.eval_bind, ProbComp.eval_pure, Cslib.Probability.PMF.tsum_bind_mul,
    Cslib.Probability.PMF.tsum_pure_mul, compileCodeMultiWithRand_rand, hqeq, mul_one]
  refine (tsum_le_tsum fun k => mul_le_mul_right (le_iInf₂ fun w ⟨hwb, hwr, hwm⟩ =>
    iInf₂_le w ⟨hwb, hwr, fun j _ => congrFun hwm j⟩) _).trans (hft.trans (add_le_add hmono hqle))

private theorem multi_firstTry_core {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits)
    {src : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w₁ S c src m) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiFirstTryFactor C a maxBits
    let sC := 6 * D + 5
    let q := maxRejectProb C a w₁ w₂
    let Rel (mem₀ : ℕ → ℕ) (s : Data r) (u : Data n) : Prop :=
      u.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ s (u.comap f) ∧ ∀ j < base, u.mem j = mem₀ j
    (∀ x pc t_tot, x.Bounded w₂ → MultiRel r D base S w₁ w₂ src (x.comap f) →
      p.Contains pc (((compileCodeMultiWithRand isExact cap (multiRandCode C a) c).rename
        f).assemble pc) →
      (∀ z ∈ m.support, F * z.2 ≤ t_tot) →
      (∑' z, m.eval z * ⨅ (u : Data n) (_ : Rel x.mem z.1 u),
          (evalRand w₂ p (t_tot - F * z.2) ⟨pc + (compileCodeMultiWithRand isExact cap
            (multiRandCode C a) c).size, u⟩).toOuterMeasure E) ≤
        (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E + q * expectedQueries m) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ x pc t_tot, x.Bounded w₂ → MultiRel r D base S w₁ w₂ src (x.comap f) →
        MultiLoopSynced r D cond src (x.comap f) →
        p.Contains pc (((multiLoopCode C a isU cond body).rename f).assemble pc) →
        (∀ z ∈ m.support, F * z.2 - sC ≤ t_tot) →
        (∑' z, m.eval z * ⨅ (u : Data n) (_ : Rel x.mem z.1 u),
            (evalRand w₂ p (t_tot - (F * z.2 - sC)) ⟨pc + (multiLoopCode C a isU cond body).size,
              u⟩).toOuterMeasure E) ≤
          (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E + q * expectedQueries m) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set L := base + packedWords S w₁ w₂
  set F := randMultiFirstTryFactor C a maxBits
  set sC := 6 * D + 5
  set q := maxRejectProb C a w₁ w₂
  have hFcond : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  have hFrand : multiRandFirstTrySteps C a ≤ F := le_max_right _ _
  induction h with
  | @skip x₀ =>
    refine ⟨fun x pc t_tot hxb hr _ _ => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    simp only [ProbComp.eval_pure, Cslib.Probability.PMF.tsum_pure_mul, Nat.mul_zero, Nat.sub_zero,
      compileCodeMultiWithRand_skip, Code.size, Cslib.Program.Code.size, Nat.add_zero]
    exact (iInf₂_le x ⟨hxb, hr, fun _ _ => rfl⟩).trans le_self_add
  | @op o x₀ y₀ hb ho =>
    refine ⟨fun x pc t_tot hxb hr hp ht => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨yt, hyt, hry, hmy⟩ := compileOpMulti_execBounded hw₂ (cap_mul_le hC) hfit hbits hr hb ho
    have htb : F ≤ t_tot := by simpa using ht (y₀, 1) rfl
    have hstep := execBounded_rename_evalRand_le hf hyt rfl
      (by simpa [compileCodeMultiWithRand_op] using hp) hE (t_rem := t_tot - F)
    have hmono := evalRand_toOuterMeasure_mono w₂ p ⟨pc, x⟩ hE
      (show multiStepFactor cap maxBits + (t_tot - F) ≤ t_tot by omega)
    simp only [ProbComp.eval_pure, Cslib.Probability.PMF.tsum_pure_mul, Nat.mul_one,
      compileCodeMultiWithRand_op]
    exact ((iInf₂_le (yt.extend f x) ⟨data_bounded_extend hf hry.tgt_bounded hxb, by
      simpa [Data.comap_extend hf] using hry, hmy⟩).trans (hstep.trans hmono)).trans le_self_add
  | @rand d s x₀ hwf =>
    exact ⟨multiFirstTry_rand hf hw₂ ha hC hE d s hwf, fun u _ _ hc => by cases u <;> cases hc⟩
  | @seq c₁ c₂ _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨multiFirstTry_seq c₁ c₂ (ih₁ (le_trans (le_max_left _ _) hbits)).1
      fun z₁ hz₁ => (ih₂ z₁ hz₁ (le_trans (le_max_right _ _) hbits)).1,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @branch_pos cond pos neg _ _ hc _ ih =>
    exact ⟨multiFirstTry_branch hf hw₂ hE true cond pos neg hc
        (ih (le_trans (le_max_left _ _) hbits)).1,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @branch_neg cond pos neg _ _ hc _ ih =>
    exact ⟨multiFirstTry_branch hf hw₂ hE false cond pos neg hc
        (ih (le_trans (le_max_right _ _) hbits)).1,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @loop_exit cond body x₀ hc =>
    have hi := multiFirstTry_loopExit (C := C) (a := a) (maxBits := maxBits) (f := f) (p := p)
      (w₁ := w₁) (w₂ := w₂) (base := base) (S := S) hE false cond body hc
    exact ⟨multiFirstTry_loopPre hf hw₂ hE false cond body (fun z hz => by
        supp_cases hz
        omega) hi, by
      rintro ⟨⟩ cond' body' heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hi
      · cases heq⟩
  | @loopUntil_exit cond body x₀ hc =>
    have hi := multiFirstTry_loopExit (C := C) (a := a) (maxBits := maxBits) (f := f) (p := p)
      (w₁ := w₁) (w₂ := w₂) (base := base) (S := S) hE true cond body hc
    exact ⟨multiFirstTry_loopPre hf hw₂ hE true cond body (fun z hz => by
        supp_cases hz
        omega) hi, by
      rintro ⟨⟩ cond' body' heq
      · cases heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hi⟩
  | @loop_iter cond body x₀ m₁ m₂ hc _ _ ih₁ ih₂ =>
    have hi := multiFirstTry_loopIter hf hw₂ hE false cond body hc (ih₁ hbits).1
      fun z₁ hz₁ => (ih₂ z₁ hz₁ hbits).2 false cond body rfl
    exact ⟨multiFirstTry_loopPre hf hw₂ hE false cond body (fun z hz => by
        supp_cases hz with ⟨_, _, _, _, rfl⟩
        omega) hi, by
      rintro ⟨⟩ cond' body' heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hi
      · cases heq⟩
  | @loopUntil_iter cond body x₀ m₁ m₂ hc _ _ ih₁ ih₂ =>
    have hi := multiFirstTry_loopIter hf hw₂ hE true cond body hc (ih₁ hbits).1
      fun z₁ hz₁ => (ih₂ z₁ hz₁ hbits).2 true cond body rfl
    exact ⟨multiFirstTry_loopPre hf hw₂ hE true cond body (fun z hz => by
        supp_cases hz with ⟨_, _, _, _, rfl⟩
        omega) hi, by
      rintro ⟨⟩ cond' body' heq
      · cases heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hi⟩

private theorem compileCodeRand_firstTry_grow {isExact : Bool} {C a r base S w₁ w₂ T : ℕ}
    (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) (hT : ∀ z ∈ m.support, z.2 ≤ T) (E : Set (Data r)) :
    (Prod.fst <$> m).eval.toOuterMeasure E ≤
      (evalRand w₂ ((compileCodeRand isExact C a c).program out)
        (singleStepFactor * T + randBidirOverhead r C a + 1) ⟨0, tgt⟩).toOuterMeasure
        {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y} := by
  classical
  set Ef : Set (RandCfg (randBidirRegs r C a)) :=
    {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y}
  obtain ⟨m', hm', htr, hd, -⟩ := single_bidir_execRandBounded hw₂ hle hC hfit htb hrel h
  have hr := hm'.toExecRand.runRand_program out
    (T := singleStepFactor * T + randBidirOverhead r C a + 1) fun z' hz' => by
      obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
      obtain ⟨z, _, hzt, -, -, -, -, hzs, -⟩ := htr z' q' hq'
      have := hT z hzt.mem_support
      nlinarith
  rw [← hd, ProbComp.eval_map, PMF.map_comp, PMF.toOuterMeasure_map_apply,
    evalRand, hr, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  simp_rw [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun z' => ?_
  by_cases hz' : m'.eval z' = 0
  · simp only [Set.indicator, hz', ite_self, le_refl]
  · by_cases hmem : z' ∈ ((fun y => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂
        src.mem (y.comap (Fin.castAdd r))) ∘ Prod.fst) ⁻¹' E
    · have hz's : z' ∈ m'.support := ProbComp.support_eval _ ▸ (PMF.mem_support_iff _ _).mpr hz'
      obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz's
      obtain ⟨z, _, _, -, hzr, hztail, hzm, -⟩ := htr z' q' hq'
      have hmem' : z' ∈ (fun z : Data (randBidirRegs r C a) × ℕ =>
          RandCfg.halted (z.1.regs out) z.1) ⁻¹' Ef :=
        ⟨z.1, decodeMulti_eq hzr hztail ▸ hmem, z'.1.regs out, z'.1, rfl, hzr, hztail, hzm⟩
      simp only [Set.indicator, hmem, hmem', ↓reduceIte, le_refl]
    · simp only [Set.indicator, hmem, ↓reduceIte, zero_le]

private theorem compileCodeRand_firstTry_halt_lhs {isExact : Bool} {C a r base S w₁ w₂ T F pcE : ℕ}
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt t₁ : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a))
    (hm_eq : t₁.mem = tgt.mem) (hsz : pcE = (compileCodeRand isExact C a c).size)
    (h : ExecRandBounded w₁ S c src m) (hT : ∀ z ∈ m.support, z.2 ≤ T) (E : Set (Data r)) :
    let Ef : Set (RandCfg (randBidirRegs r C a)) :=
      {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y}
    (Prod.fst <$> m).eval.toOuterMeasure E ≤
      ∑' z, m.eval z * ⨅ (u : Data (randBidirRegs r C a))
        (_ : u.Bounded w₂ ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 (u.comap (Fin.castAdd r)) ∧
          ∀ j < base, u.mem j = t₁.mem j),
        (evalRand w₂ ((compileCodeRand isExact C a c).program out) (F * T + 1 - F * z.2)
          ⟨pcE, u⟩).toOuterMeasure Ef := by
  classical
  set c' := compileCodeRand isExact C a c
  set p := c'.program out
  set Ef : Set (RandCfg (randBidirRegs r C a)) :=
    {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y}
  have hEf : Ef ⊆ RandCfg.haltedSet _ := fun _ ⟨_, _, v, d, hcfg, _⟩ => ⟨v, d, hcfg⟩
  rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun z => ?_
  by_cases hzs : z ∈ m.support
  · by_cases hze : z.1 ∈ E
    · rw [Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' E from hze)]
      refine le_mul_of_one_le_right' (le_iInf₂ fun u ⟨_, hur, hum⟩ => ?_)
      have hhalt_at : p[c'.size]? = some (.halt out) := by simp [p, Code.program]
      have hhalt : evalRand w₂ p 1 ⟨c'.size, u⟩ = PMF.pure (.halted (u.regs out) u) := by
        simp [evalRand, runRand_succ, stepRand_halt (s := ⟨c'.size, u⟩) hhalt_at]
      have hmem : RandCfg.halted (u.regs out) u ∈ Ef :=
        ⟨z.1, hze, u.regs out, u, rfl, hur, execRandBounded_mem_tail h z hzs,
          fun j hj => (hum j hj).trans (congrFun hm_eq j)⟩
      have hone : (1 : ℝ≥0∞) = (evalRand w₂ p 1 ⟨pcE, u⟩).toOuterMeasure Ef := by
        rw [hsz, hhalt, PMF.toOuterMeasure_pure_apply]
        simp [hmem]
      refine (le_of_eq hone).trans
        (evalRand_toOuterMeasure_mono w₂ p _ hEf (Nat.le_sub_of_add_le (by
          have := Nat.mul_le_mul_left F (hT z hzs)
          omega)))
    · simp [Set.indicator_of_notMem (show z ∉ Prod.fst ⁻¹' E from hze)]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr (ProbComp.support_eval m ▸ hzs)]

private theorem compileCodeRand_firstTry_aux {isExact : Bool} {C a r base S w₁ w₂ T R : ℕ}
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) (hT : ∀ z ∈ m.support, z.2 ≤ T) (hR : m.IsQueryBounded R)
    (E : Set (Data r)) :
    let T_ft := if w₁ ≤ w₂ then singleStepFactor * T + randBidirOverhead r C a
      else randMultiFirstTryFactor C a (maxConstBits c) * T + 2
    (Prod.fst <$> m).eval.toOuterMeasure E ≤
      (evalRand w₂ ((compileCodeRand isExact C a c).program out) (T_ft + 1) ⟨0, tgt⟩).toOuterMeasure
        {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y} +
      if w₁ ≤ w₂ then 0 else (R : ℝ≥0∞) * maxRejectProb C a w₁ w₂ := by
  classical
  set D := 3 * oversampleCap C a
  set c' := compileCodeRand isExact C a c
  set p := c'.program out
  set Ef : Set (RandCfg (randBidirRegs r C a)) :=
    {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y}
  have hEf : Ef ⊆ RandCfg.haltedSet _ := fun _ ⟨_, _, v, d, hcfg, _⟩ => ⟨v, d, hcfg⟩
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte, add_zero]
    exact compileCodeRand_firstTry_grow hw₂ hle hC hfit out htb hrel h hT E
  · simp only [hle, ↓reduceIte]
    set F := randMultiFirstTryFactor C a (maxConstBits c)
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩)
    set t₁ := tgt.set wSlot w₂
    obtain ⟨ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step htb hrel
    let negBr := (unpackAllRegsCode r D).seq
      (((compileCodeSingleWithRand isExact (singleRandCode r) c).rename
        (bidirSingleMap r (oversampleCap C a))).seq (packAllRegsCode r D))
    have hc_eq : c' = Code.seq (.op (.exactWidth wSlot))
        (.branch (.lt wSlot (Fin.castAdd r (multiWidthReg r D)))
          ((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c).rename
            (Fin.castAdd r)) negBr) := by
      unfold c' compileCodeRand
      exact compileCodeWithRand_def ..
    have hp_unfold : p.Contains 0 ((Code.seq (.op (.exactWidth wSlot))
        (.branch (.lt wSlot (Fin.castAdd r (multiWidthReg r D)))
          ((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c).rename
            (Fin.castAdd r)) negBr)).assemble 0) :=
      hc_eq ▸ (Program.Contains.self p).append_left
    have hpbr := hp_unfold.append_right
    rw [Program.Code.length_assemble] at hpbr
    have hpm : p.Contains (2 + (negBr.size + 1))
        (((compileCodeMultiWithRand isExact (oversampleCap C a)
          (multiRandCode C a) c).rename (Fin.castAdd r)).assemble (2 + (negBr.size + 1))) := by
      have h := hpbr.cons_tail.append_right.cons_tail
      rw [Program.Code.length_assemble] at h
      have heq : 0 + Program.Code.size (Code.op (Op.exactWidth wSlot)) + 1 + negBr.size + 1 =
          2 + (negBr.size + 1) := by
        change 0 + 1 + 1 + negBr.size + 1 = _
        omega
      have heq2 : 0 + Program.Code.size (Code.op (Op.exactWidth wSlot)) + negBr.size + 2 =
          2 + (negBr.size + 1) := by
        change 0 + 1 + negBr.size + 2 = _
        omega
      convert h using 1
      · exact heq.symm
      · exact congrArg _ heq2.symm
    have hm_ft := (multi_firstTry_core (Fin.castAdd_injective (multiRegs r D) r) hw₂ ha hC hfit
      hEf le_rfl h).1 t₁ _ (F * T + 1) ht₁b hrel₁ hpm fun z hz =>
        (Nat.mul_le_mul_left F (hT z hz)).trans (Nat.le_succ _)
    have hsz : 2 + (negBr.size + 1) +
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c).size =
          c'.size := by
      rw [hc_eq]
      change _ = 1 + (negBr.size + ((compileCodeMultiWithRand isExact (oversampleCap C a)
        (multiRandCode C a) c).rename (Fin.castAdd r)).size + 2)
      rw [Code.size_rename]
      omega
    have hlhs := compileCodeRand_firstTry_halt_lhs (base := base) (w₂ := w₂) (F := F)
      (tgt := tgt) (t₁ := t₁) out rfl hsz h hT E
    have hstep0 : stepRand w₂ p (.running ⟨0, tgt⟩) = pure (RandCfg.running ⟨1, t₁⟩) :=
      stepRand_op (w := w₂) (s := ⟨0, tgt⟩) (x := t₁) hp_unfold.head (by
        simp [Op.exactWidth, Op.eval, StandardOp.evalExact, Data.put, fits_self, t₁])
    have hs1 := evalRand_le_of_step (E := Ef) (t := F * T + 2) hstep0
    have hs2 : (evalRand w₂ p (F * T + 1) ⟨2 + (negBr.size + 1), t₁⟩).toOuterMeasure Ef ≤
        (evalRand w₂ p (F * T + 2) ⟨1, t₁⟩).toOuterMeasure Ef := by
      have hc : (Cond.lt wSlot (Fin.castAdd r (multiWidthReg r D))).Holds t₁ := by
        change t₁.regs wSlot < t₁.regs _; rw [hwSlot, hw₁eq]; omega
      have hst := stepRand_branch (w := w₂) (s := ⟨1, t₁⟩) hpbr.head
      simp only [hc, ↓reduceIte] at hst
      exact evalRand_le_of_step (E := Ef) (by
        change stepRand w₂ p (.running ⟨1, t₁⟩) =
          pure (RandCfg.running ⟨0 + 1 + negBr.size + 2, t₁⟩) at hst
        simpa only [show 0 + 1 + negBr.size + 2 = 2 + (negBr.size + 1) by omega] using hst)
    have hqR : expectedQueries m ≤ R := by
      simpa [expectedQueries] using OracleComp.expectedCost_le_of_isCostBounded ProbComp.unifOracle
        hR
    exact hlhs.trans (hm_ft.trans (add_le_add (hs2.trans hs1)
      ((mul_le_mul_right hqR (maxRejectProb C a w₁ w₂)).trans_eq (mul_comm _ _))))

/-- Parameterized deterministic-clock first-try probability bound on
`(compileCodeRand isExact C a c).program out` for full `ExecRandBounded` derivations (`1 ≤ a`,
`w₁ ≤ C * w₂`): the probability deficit on any source event `E` is `0` when `w₁ ≤ w₂` and at most
`R / 2 ^ (a * w₂)` when `w₂ < w₁`. -/
theorem compileCodeRand_firstTry_halted_le {isExact : Bool} {C a r base S w₁ w₂ T R : ℕ}
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) (hT : ∀ z ∈ m.support, z.2 ≤ T) (hR : m.IsQueryBounded R)
    (E : Set (Data r)) :
    let T_ft := if w₁ ≤ w₂ then singleStepFactor * T + randBidirOverhead r C a
      else randMultiFirstTryFactor C a (maxConstBits c) * T + 2
    (Prod.fst <$> m).eval.toOuterMeasure E ≤
      (evalRand w₂ ((compileCodeRand isExact C a c).program out) (T_ft + 1) ⟨0, tgt⟩).toOuterMeasure
        {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y} +
      if w₁ ≤ w₂ then 0 else (R : ℝ≥0∞) / ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞) := by
  refine (compileCodeRand_firstTry_aux hw₂ ha hC hfit out htb hrel h hT hR E).trans
    (add_le_add le_rfl ?_)
  split_ifs
  · exact le_rfl
  · rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_right (maxRejectProb_lt_two_pow hw₂ hC).le _

/-- Strict first-try bound against any modulus `M ≤ 2 ^ w₂` on the shrinking path (`w₂ < w₁`) when
`1 ≤ R`. -/
theorem compileCodeRand_firstTry_halted_lt {isExact : Bool} {C a r base S w₁ w₂ T R M : ℕ}
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) (hgt : w₂ < w₁) (hRpos : 1 ≤ R)
    (hM : M ≤ 2 ^ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) (hT : ∀ z ∈ m.support, z.2 ≤ T) (hR : m.IsQueryBounded R)
    (E : Set (Data r)) :
    let T_ft := randMultiFirstTryFactor C a (maxConstBits c) * T + 2
    (Prod.fst <$> m).eval.toOuterMeasure E <
      (evalRand w₂ ((compileCodeRand isExact C a c).program out) (T_ft + 1) ⟨0, tgt⟩).toOuterMeasure
        {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y} +
      (R : ℝ≥0∞) / (M : ℝ≥0∞) ^ a := by
  have hle := compileCodeRand_firstTry_aux hw₂ ha hC hfit out htb hrel h hT hR E
  have hnot : ¬w₁ ≤ w₂ := not_le.mpr hgt
  simp only [hnot, ↓reduceIte] at hle
  have hpow : (M : ℝ≥0∞) ^ a ≤ ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞) := by
    rw [mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hM a
  have hq : maxRejectProb C a w₁ w₂ < 1 / (M : ℝ≥0∞) ^ a :=
    (maxRejectProb_lt_two_pow hw₂ hC).trans_le (ENNReal.div_le_div_left hpow 1)
  have hlt : (R : ℝ≥0∞) * maxRejectProb C a w₁ w₂ < (R : ℝ≥0∞) / (M : ℝ≥0∞) ^ a := by
    rw [div_eq_mul_inv, ← one_div]
    exact ENNReal.mul_lt_mul_right (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top R) hq
  exact lt_of_le_of_lt hle (ENNReal.add_lt_add_left
    (ne_top_of_le_ne_top ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)) hlt)

/-! ## Section 6: Adaptive-adversary resizable lifting (`compileRCodeRand`) -/

private noncomputable def haltedReachSet {B : Basis} {n : ℕ} (w : ℕ) (p : RProgram B n)
    (E : Set (RCfg n)) (pc : ℕ) (y : RData n) : ℝ≥0∞ :=
  ⨅ adv : RAdv n, ⨆ t : ℕ, (evalRandDemonic w adv p t ⟨pc, y⟩).toOuterMeasure E

private theorem evalRandDemonic_toOuterMeasure_mono {B : Basis} {n : ℕ} (w : ℕ) (adv : RAdv n)
    (p : RProgram B n) (s : RState n) {E : Set (RCfg n)} (hE : E ⊆ RCfg.haltedSet n) :
    Monotone fun t => (evalRandDemonic w adv p t s).toOuterMeasure E := by
  intro a b hab
  simp_rw [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun cfg => ?_
  by_cases hc : cfg ∈ E
  · obtain ⟨v, d, rfl⟩ := hE hc
    simpa [Set.indicator_of_mem hc] using evalRandDemonic_halted_mono w adv p s v d hab
  · simp [Set.indicator_of_notMem hc]

private theorem haltedReachSet_le_of_pure {B : Basis} {n w : ℕ} {p : RProgram B n}
    {E : Set (RCfg n)} {s : RState n} {s' : (RState n → ℕ → ℕ) → RState n}
    (hstep : ∀ f, stepRandResizable w f p (.running s) = pure (.running (s' f))) :
    (⨅ f, haltedReachSet w p E (s' f).pc (s' f).data) ≤ haltedReachSet w p E s.pc s.data :=
  le_iInf fun adv => (iInf_le _ (adv 0)).trans ((iInf_le _ (adv.shift 1)).trans
    (iSup_le fun t => le_iSup_of_le (t + 1) (by
      simp [evalRandDemonic, runRandResizable_succ, hstep (adv 0)])))

private theorem haltedReachSet_le_of_const {B : Basis} {n w : ℕ} {p : RProgram B n}
    {E : Set (RCfg n)} {s s₁ : RState n}
    (hstep : ∀ f, stepRandResizable w f p (.running s) = pure (.running s₁)) :
    haltedReachSet w p E s₁.pc s₁.data ≤ haltedReachSet w p E s.pc s.data :=
  (le_iInf fun _ => le_rfl).trans (haltedReachSet_le_of_pure hstep)

private theorem haltedReachSet_le_of_rand {B : Basis} {n w pc : ℕ} {p : RProgram B n}
    {E : Set (RCfg n)} (hE : E ⊆ RCfg.haltedSet n) {x : RData n} {dst src : Fin n}
    (hp : p[pc]? = some (.rand dst src)) (hfit : Fits w (x.regs src)) :
    (∑' k : Fin (x.regs src + 1), (ProbComp.unifFin (x.regs src)).eval k *
        haltedReachSet w p E (pc + 1) (x.set dst k.val)) ≤
      haltedReachSet w p E pc x := by
  refine le_iInf fun adv => ?_
  calc _ ≤ ∑' k, (ProbComp.unifFin (x.regs src)).eval k *
        ⨆ t, (evalRandDemonic w (adv.shift 1) p t ⟨pc + 1, x.set dst k.val⟩).toOuterMeasure E :=
        tsum_le_tsum fun k => mul_le_mul_right (iInf_le _ (adv.shift 1)) _
    _ = ⨆ t, ∑' k, (ProbComp.unifFin (x.regs src)).eval k *
        (evalRandDemonic w (adv.shift 1) p t ⟨pc + 1, x.set dst k.val⟩).toOuterMeasure E := by
        simp_rw [ENNReal.mul_iSup]
        exact ENNReal.tsum_iSup_of_monotone fun k _ _ hab =>
          mul_le_mul_right (evalRandDemonic_toOuterMeasure_mono w _ _ _ hE hab) _
    _ = ⨆ t, (evalRandDemonic w adv p (t + 1) ⟨pc, x⟩).toOuterMeasure E :=
        iSup_congr fun t => by
          simp [evalRandDemonic, runRandResizable_succ,
            stepRandResizable_rand_of_fits (s := ⟨pc, x⟩) hp hfit,
            ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply]
    _ ≤ _ := iSup_le fun t => le_iSup (fun k =>
      (evalRandDemonic w adv p k ⟨pc, x⟩).toOuterMeasure E)
        (t + 1)

private theorem rDemonicExec_le_haltedReachSet {B : Basis} {n w L_peak k pc : ℕ} {c : RCode B n}
    {x : RData n} {P : RData n → Prop} (h : RDemonicExec w L_peak c x k P) {p : RProgram B n}
    (hp : p.Contains pc (c.assemble pc)) {E : Set (RCfg n)} (hE : E ⊆ RCfg.haltedSet n) :
    (⨅ (y : RData n) (_ : P y), haltedReachSet w p E (pc + c.size) y) ≤
      haltedReachSet w p E pc x := by
  induction h generalizing pc with
  | skip _ hx => exact iInf₂_le _ hx
  | @op o x₀ y₀ _ _ he hp_y =>
    exact (iInf₂_le _ hp_y).trans
      (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := ⟨pc + 1, y₀⟩) fun _ =>
        stepRandResizable_op (s := ⟨pc, x₀⟩) hp.head he)
  | @grow d x₀ P _ hfit hp_y =>
    let nextS := fun (f : RState n → ℕ → ℕ) =>
      RState.mk (pc + 1) ⟨Function.update x₀.regs d x₀.frontier,
        advGrowMem w (f ⟨pc, x₀⟩) x₀.frontier 1 x₀.mem, x₀.frontier + 1⟩
    have hst : ∀ f, stepRandResizable w f p (.running ⟨pc, x₀⟩) = pure (.running (nextS f)) :=
      fun f => stepRandResizable_grow_of_fits (w := w) (advStep := f) (s := ⟨pc, x₀⟩) hp.head hfit
    exact le_trans (le_iInf fun f => iInf₂_le (α := ℝ≥0∞) (nextS f).data
        (hp_y _ (demonicGrow_advGrowMem w (f ⟨pc, x₀⟩) _ _ _)))
      (haltedReachSet_le_of_pure (s := ⟨pc, x₀⟩) (s' := nextS) hst)
  | @shrink x₀ P _ hk hp_y =>
    let nextS : RState n := ⟨pc + 1, ⟨x₀.regs, clear x₀.mem (x₀.frontier - 1) 1, x₀.frontier - 1⟩⟩
    exact le_trans (iInf₂_le _ hp_y) (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := nextS)
      fun _ => stepRandResizable_shrink_of_pos (s := ⟨pc, x₀⟩) hp.head hk)
  | rand _ hfit hp_y =>
    exact ((ProbComp.expect_const (ProbComp.unifFin _) _).symm.trans_le
      (tsum_le_tsum fun j => mul_le_mul_right (iInf₂_le _ (hp_y j.val j.is_le)) _)).trans
      (haltedReachSet_le_of_rand hE hp.head hfit)
  | seq _ _ ih₁ ih₂ =>
    exact (le_iInf₂ fun y hy => by
      simpa [RCode.size, Nat.add_assoc] using ih₂ y hy hp.seq_right).trans (ih₁ hp.append_left)
  | @branch_pos cond pos neg x₀ _ _ hc _ ih =>
    have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
    rw [RCode.size, hpc]
    exact le_trans (ih hp.branch_pos)
      (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := ⟨pc + neg.size + 2, x₀⟩) fun _ =>
        stepRandResizable_branch_pos (s := ⟨pc, x₀⟩) hp.branch_head hc)
  | @branch_neg cond pos neg x₀ _ _ hc _ ih =>
    have hsz : pc + (RCode.branch cond pos neg).size = pc + neg.size + pos.size + 2 := by
      rw [RCode.size]; omega
    refine (le_iInf₂ fun y hy => le_trans (iInf₂_le y hy) (by
      rw [hsz]
      exact haltedReachSet_le_of_const (s := ⟨pc + 1 + neg.size, y⟩)
        (s₁ := ⟨pc + neg.size + pos.size + 2, y⟩) fun _ =>
          stepRandResizable_jump (s := ⟨pc + 1 + neg.size, y⟩) hp.branch_jump)).trans
      (le_trans (ih hp.branch_neg) (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := ⟨pc + 1, x₀⟩)
        fun _ => stepRandResizable_branch_neg (s := ⟨pc, x₀⟩) hp.branch_head hc))
  | @loop_exit cond body x₀ P₀ _ hc hp_y =>
    have hsz : pc + (RCode.loop cond body).size = pc + body.size + 3 := by rw [RCode.size]; omega
    exact le_trans (iInf₂_le _ hp_y) (le_trans (by
      rw [hsz]
      exact haltedReachSet_le_of_const (s := ⟨pc + 1, x₀⟩) (s₁ := ⟨pc + body.size + 3, x₀⟩)
        fun _ => stepRandResizable_jump (s := ⟨pc + 1, x₀⟩) hp.loop_exit)
      (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := ⟨pc + 1, x₀⟩) fun _ =>
        stepRandResizable_branch_neg (s := ⟨pc, x₀⟩) hp.head hc))
  | @loopUntil_exit cond body x₀ P₀ _ hc hp_y =>
    exact le_trans (iInf₂_le _ hp_y) (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩)
      (s₁ := ⟨pc + body.size + 2, x₀⟩) fun _ =>
        stepRandResizable_branch_pos (s := ⟨pc, x₀⟩) hp.head hc)
  | @loop_iter cond body x₀ T₁ T₂ Q₀ P₀ hc _ _ ihb ihl
  | @loopUntil_iter cond body x₀ T₁ T₂ Q₀ P₀ hc _ _ ihb ihl =>
    obtain ⟨j, hstep, hbody, hback⟩ := hp.loop_iteration (w := w) (by constructor; exact hc)
    exact (le_iInf₂ fun y hy => le_trans (ihl y hy hp)
      (haltedReachSet_le_of_const (s := ⟨j + body.size, y⟩) (s₁ := ⟨pc, y⟩) fun _ =>
        stepRandResizable_jump (s := ⟨j + body.size, y⟩) hback)).trans
      (le_trans (ihb hbody) (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := ⟨j, x₀⟩) hstep))
  | mono _ _ hPQ ih =>
    exact (le_iInf₂ fun y hy => iInf₂_le y (hPQ y hy)).trans (ih hp)

private def RSim {r n : ℕ} (w₂ L' : ℕ) (Rel : RData r → RData n → Prop) (c' : RCode .exact n)
    (x : RData n) (μ : PMF (RData r)) (T' : ℝ≥0∞) : Prop :=
  ∀ {p : RProgram .exact n} {pc : ℕ}, p.Contains pc (c'.assemble pc) →
    (∀ T_hor, (∀ y ∈ μ.support, ∀ u, Rel y u → DemonicSafeWithin w₂ L' T_hor p ⟨pc + c'.size, u⟩) →
      DemonicSafeWithin w₂ L' T_hor p ⟨pc, x⟩) ∧
    (∀ N, supExpectedStepsWithin w₂ p N (.running ⟨pc, x⟩) ≤
      T' + ∑' y, μ y * ⨆ (u : RData n) (_ : Rel y u),
        supExpectedStepsWithin w₂ p N (.running ⟨pc + c'.size, u⟩)) ∧
    (∀ E : Set (RCfg n), E ⊆ RCfg.haltedSet n →
      (∑' y, μ y * ⨅ (u : RData n) (_ : Rel y u), haltedReachSet w₂ p E (pc + c'.size) u) ≤
        haltedReachSet w₂ p E pc x)

private def RSimPred {r n : ℕ} (w₂ L' : ℕ) (Rel : RData r → RData n → Prop) (c' : RCode .exact n)
    (x : RData n) (P : RData r → Prop) (T' : ℝ≥0∞) : Prop :=
  ∀ {p : RProgram .exact n} {pc : ℕ}, p.Contains pc (c'.assemble pc) →
    (∀ T_hor, (∀ y, P y → ∀ u, Rel y u → DemonicSafeWithin w₂ L' T_hor p ⟨pc + c'.size, u⟩) →
      DemonicSafeWithin w₂ L' T_hor p ⟨pc, x⟩) ∧
    (∀ N, supExpectedStepsWithin w₂ p N (.running ⟨pc, x⟩) ≤
      T' + ⨆ (y : RData r) (_ : P y) (u : RData n) (_ : Rel y u),
        supExpectedStepsWithin w₂ p N (.running ⟨pc + c'.size, u⟩)) ∧
    (∀ E : Set (RCfg n), E ⊆ RCfg.haltedSet n →
      (⨅ (y : RData r) (_ : P y) (u : RData n) (_ : Rel y u),
          haltedReachSet w₂ p E (pc + c'.size) u) ≤
        haltedReachSet w₂ p E pc x)

private theorem rSim_mono {r n w₂ L' : ℕ} {Rel₁ Rel₂ : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {μ : PMF (RData r)} {T₁ T₂ : ℝ≥0∞}
    (h : RSim w₂ L' Rel₁ c' x μ T₁) (hT : T₁ ≤ T₂)
      (hR : ∀ y ∈ μ.support, ∀ u, Rel₁ y u → Rel₂ y u) :
    RSim w₂ L' Rel₂ c' x μ T₂ := fun hp => by
  obtain ⟨hs, he, hh⟩ := h hp
  refine ⟨fun T_hor hc => hs T_hor fun y hy u hu => hc y hy u (hR y hy u hu),
    fun N => (he N).trans (add_le_add hT (Cslib.Probability.PMF.tsum_mul_mono_support μ fun y hy =>
      iSup₂_le fun u hu => le_iSup₂_of_le u (hR y hy u hu) le_rfl)),
    fun E hE => (Cslib.Probability.PMF.tsum_mul_mono_support μ fun y hy =>
      le_iInf₂ fun u hu => iInf₂_le u (hR y hy u hu)).trans (hh E hE)⟩

private theorem rSim_of_demonic {r n w₂ L' k : ℕ} {Rel : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {y : RData r}
    (h : RDemonicExec w₂ L' c' x k fun u => Rel y u) :
    RSim w₂ L' Rel c' x (PMF.pure y) k := fun hp =>
  ⟨fun T_hor hc => h.demonicSafeWithin_assemble hp (hc y (by simp)),
   fun N => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using
     h.supExpectedStepsWithin_assemble hp,
   fun E hE => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using
     rDemonicExec_le_haltedReachSet h hp hE⟩

private theorem rSimPred_of_demonic {r n w₂ L' k : ℕ} {Rel : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {P : RData r → Prop}
    (h : RDemonicExec w₂ L' c' x k fun u => ∃ y, P y ∧ Rel y u) :
    RSimPred w₂ L' Rel c' x P k := fun hp =>
  ⟨fun _ hc => h.demonicSafeWithin_assemble hp fun u ⟨y, hy, hru⟩ => hc y hy u hru,
   fun _ => (h.supExpectedStepsWithin_assemble hp).trans (add_le_add le_rfl
     (iSup₂_le fun u ⟨y, hy, hru⟩ => le_iSup₂_of_le y hy (le_iSup₂_of_le u hru le_rfl))),
   fun _ hE => (le_iInf₂ fun u ⟨y, hy, hru⟩ => iInf₂_le_of_le y hy (iInf₂_le u hru)).trans
     (rDemonicExec_le_haltedReachSet h hp hE)⟩

private theorem rSimPred_to_rSim_pure {r n w₂ L' : ℕ} {Rel : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {y : RData r} {T' : ℝ≥0∞}
    (h : RSimPred w₂ L' Rel c' x (· = y) T') : RSim w₂ L' Rel c' x (PMF.pure y) T' :=
      fun {p pc} hp => by
  obtain ⟨hs, he, hh⟩ := h hp
  exact ⟨fun T_hor hc => hs T_hor fun z hz => by subst hz; exact hc z (by simp),
    fun N => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using he N,
    fun E hE => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using hh E hE⟩

private theorem rSim_to_rSimPred {r n w₂ L' : ℕ} {Rel : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {μ : PMF (RData r)} {P : RData r → Prop} {T' : ℝ≥0∞}
    (h : RSim w₂ L' Rel c' x μ T') (hP : ∀ y ∈ μ.support, P y) :
    RSimPred w₂ L' Rel c' x P T' := fun {p pc} hp => by
  obtain ⟨hs, he, hh⟩ := h hp
  refine ⟨fun T_hor hc => hs T_hor fun y hy => hc y (hP y hy),
    fun N => (he N).trans (add_le_add le_rfl <|
      (Cslib.Probability.PMF.tsum_mul_mono_support μ
        (g := fun _ => ⨆ y, ⨆ (_ : P y), ⨆ u, ⨆ (_ : Rel y u),
          supExpectedStepsWithin w₂ p N (.running ⟨pc + c'.size, u⟩))
        fun y hy => le_iSup₂_of_le y (hP y hy) le_rfl).trans_eq
        (by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul])),
    fun E hE =>
      have hconst : (⨅ y, ⨅ (_ : P y), ⨅ u, ⨅ (_ : Rel y u),
          haltedReachSet w₂ p E (pc + c'.size) u) =
        ∑' (_ : RData r), μ _ * (⨅ y, ⨅ (_ : P y), ⨅ u, ⨅ (_ : Rel y u),
          haltedReachSet w₂ p E (pc + c'.size) u) := by
        rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
      hconst.le.trans <| (Cslib.Probability.PMF.tsum_mul_mono_support μ
        fun y hy => iInf₂_le_of_le y (hP y hy) le_rfl).trans (hh E hE)⟩

private theorem rSim_seq {r n w₂ L' : ℕ} {Rel₁ Rel₂ : RData r → RData n → Prop}
    {c₁ c₂ : RCode .exact n} {x : RData n} {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)}
    {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞}
    (h₁ : RSim w₂ L' Rel₁ c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ∀ u, Rel₁ y u → RSim w₂ L' Rel₂ c₂ u (μ₂ y) (T₂ y)) :
    RSim w₂ L' Rel₂ (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) := fun {p pc} hp => by
  obtain ⟨hs₁, he₁, hh₁⟩ := h₁ hp.append_left
  refine ⟨fun T_hor hc => hs₁ T_hor fun y hy u hu =>
      (h₂ y hy u hu hp.seq_right).1 T_hor fun z hz v hv => by
      simpa [RCode.size, Nat.add_assoc] using hc z (mem_supp_bind (a := y) hy hz) v hv,
    fun N => (he₁ N).trans <| (add_le_add le_rfl <|
      (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => iSup₂_le fun u hu =>
        (h₂ y hy u hu hp.seq_right).2.1 N).trans_eq <| by
          simp_rw [mul_add, tsum_add, RCode.size, Nat.add_assoc,
            ← Cslib.Probability.PMF.tsum_bind_mul]).trans_eq
      (add_assoc _ _ _).symm,
    fun E hE => by
      rw [Cslib.Probability.PMF.tsum_bind_mul]
      exact (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => le_iInf₂ fun u hu => by
        simpa [RCode.size, Nat.add_assoc] using (h₂ y hy u hu hp.seq_right).2.2 E hE).trans
        (hh₁ E hE)⟩

private theorem rSim_branch_pos {r n w₂ L' : ℕ} {Rel : RData r → RData n → Prop}
    {cond : Cond n} {pos neg : RCode .exact n} {x : RData n} {μ : PMF (RData r)} {T' : ℝ≥0∞}
    (hfr : x.frontier ≤ L') (hc : cond.Holds x.toData) (h : RSim w₂ L' Rel pos x μ T') :
    RSim w₂ L' Rel (.branch cond pos neg) x μ (T' + 1) := fun {p pc} hp => by
  obtain ⟨hs, he, hh⟩ := h hp.branch_pos
  have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
  have hst := fun advStep =>
    stepRandResizable_branch_pos (w := w₂) (advStep := advStep) (s := ⟨pc, x⟩) hp.branch_head hc
  refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hst fun _ _ _ =>
      hs _ fun y hy u hu => by rw [← hpc, ← RCode.size]; exact (hct y hy u hu).anti (by omega),
    fun N => by
      rw [RCode.size, hpc]
      exact ((supExpectedStepsWithin_le_of_const hst).trans (add_le_add le_rfl (he N))).trans_eq
        (by ac_rfl),
    fun E hE => by
      rw [RCode.size, hpc]
      exact le_trans (hh E hE)
        (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨pc + neg.size + 2, x⟩) hst)⟩

private theorem rSim_branch_neg {r n w₂ L' : ℕ} {Rel : RData r → RData n → Prop}
    {cond : Cond n} {pos neg : RCode .exact n} {x : RData n} {μ : PMF (RData r)} {T' : ℝ≥0∞}
    (hfr : x.frontier ≤ L') (hc : ¬cond.Holds x.toData) (h : RSim w₂ L' Rel neg x μ T') :
    RSim w₂ L' Rel (.branch cond pos neg) x μ (T' + 2) := fun {p pc} hp => by
  obtain ⟨hs, he, hh⟩ := h hp.branch_neg
  have hst := fun advStep =>
    stepRandResizable_branch_neg (w := w₂) (advStep := advStep) (s := ⟨pc, x⟩) hp.branch_head hc
  have hjp_step := fun u advStep =>
    stepRandResizable_jump (w := w₂) (advStep := advStep)
      (s := ⟨pc + 1 + neg.size, u⟩) hp.branch_jump
  have hsz : pc + (RCode.branch cond pos neg).size = pc + neg.size + pos.size + 2 := by
    rw [RCode.size]; omega
  refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hst fun _ _ _ =>
      hs _ fun y hy u hu => demonicSafeWithin_of_pure (hct y hy u hu).frontier_le
        (hjp_step u) fun _ _ _ => by rw [← hsz]; exact (hct y hy u hu).anti (by omega),
    fun N => by
      have hjp : (∑' y, μ y * ⨆ u, ⨆ (_ : Rel y u), supExpectedStepsWithin w₂ p N
          (.running ⟨pc + 1 + neg.size, u⟩)) ≤ 1 + ∑' y, μ y * ⨆ u, ⨆ (_ : Rel y u),
          supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.branch cond pos neg).size, u⟩) :=
        (tsum_le_tsum fun y => mul_le_mul_right (iSup₂_le fun u hu =>
          (supExpectedStepsWithin_le_of_const (hjp_step u)).trans
            (add_le_add le_rfl (by
              exact le_iSup₂_of_le (α := ℝ≥0∞) u hu (by dsimp only; rw [← hsz])))) _).trans_eq
          (by simp_rw [mul_add, tsum_add, mul_one, μ.tsum_coe])
      exact ((supExpectedStepsWithin_le_of_const hst).trans (add_le_add le_rfl ((he N).trans
        (add_le_add le_rfl hjp)))).trans_eq (by rw [← one_add_one_eq_two]; ac_rfl),
    fun E hE => (tsum_le_tsum fun y => mul_le_mul_right (le_iInf₂ fun u hu =>
      le_trans (iInf₂_le u hu) (by
        rw [hsz]
        exact haltedReachSet_le_of_const (s := ⟨pc + 1 + neg.size, u⟩)
          (s₁ := ⟨pc + neg.size + pos.size + 2, u⟩) (hjp_step u))) _).trans
      (le_trans (hh E hE) (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨pc + 1, x⟩) hst))⟩

private theorem rSim_loop_enter {r n w₂ L' : ℕ} {Rel₁ Rel₂ : RData r → RData n → Prop}
    {loop body : RCode .exact n} {x : RData n} {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)}
    {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} (hfr : x.frontier ≤ L') (hent : loop.Enters x body)
    (hfr₁ : ∀ y ∈ μ₁.support, ∀ u, Rel₁ y u → u.frontier ≤ L')
    (hb : RSim w₂ L' Rel₁ body x μ₁ T₁)
    (hl : ∀ y ∈ μ₁.support, ∀ u, Rel₁ y u → RSim w₂ L' Rel₂ loop u (μ₂ y) (T₂ y)) :
    RSim w₂ L' Rel₂ loop x (μ₁.bind μ₂) (T₁ + 2 + ∑' y, μ₁ y * T₂ y) := fun {p pc} hp => by
  obtain ⟨k, hstep, hbody, hback⟩ := hp.loop_iteration (w := w₂) hent
  obtain ⟨hsb, heb, hhb⟩ := hb hbody
  have hbk := fun u advStep =>
    stepRandResizable_jump (w := w₂) (advStep := advStep) (s := ⟨k + body.size, u⟩) hback
  refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hstep fun _ _ _ =>
      hsb _ fun y hy u hu => demonicSafeWithin_of_pure (hfr₁ y hy u hu)
        (hbk u) fun _ _ _ =>
          (hl y hy u hu hp).1 _ fun z hz v hv =>
            (hct z (mem_supp_bind (a := y) hy hz) v hv).anti (by omega),
    fun N => by
      have htail : (∑' y, μ₁ y * ⨆ u, ⨆ (_ : Rel₁ y u), supExpectedStepsWithin w₂ p N
          (.running ⟨k + body.size, u⟩)) ≤ 1 + (∑' y, μ₁ y * T₂ y) +
          ∑' y, (μ₁.bind μ₂) y * ⨆ u, ⨆ (_ : Rel₂ y u),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + loop.size, u⟩) :=
        (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => iSup₂_le fun u hu =>
          (supExpectedStepsWithin_le_of_const (hbk u)).trans
            (add_le_add le_rfl ((hl y hy u hu hp).2.1 N))).trans_eq (by
              simp_rw [mul_add, tsum_add, mul_one, μ₁.tsum_coe,
                ← Cslib.Probability.PMF.tsum_bind_mul, add_assoc])
      exact ((supExpectedStepsWithin_le_of_const hstep).trans (add_le_add le_rfl
        ((heb N).trans (add_le_add le_rfl htail)))).trans_eq (by rw [← one_add_one_eq_two]; ac_rfl),
    fun E hE => by
      rw [Cslib.Probability.PMF.tsum_bind_mul]
      exact (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => le_iInf₂ fun u hu =>
        le_trans ((hl y hy u hu hp).2.2 E hE)
          (haltedReachSet_le_of_const (s := ⟨k + body.size, u⟩) (s₁ := ⟨pc, u⟩) (hbk u))).trans
        (le_trans (hhb E hE) (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨k, x⟩) hstep))⟩

private theorem rSim_loop_geometric_expect {r n w₂ L' pc : ℕ} {p : RProgram .exact n}
    {Rel RelS : RData r → RData n → Prop} {cond : Cond r} {cond' : Cond n} {body' : RCode .exact n}
    {I Q : RData r → Prop} {μ_body : RData r → PMF (RData r)} {B_tgt p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hsub : ∀ z u, RelS z u → Rel z u ∧ u.frontier ≤ L' ∧
      (cond'.Holds u.toData ↔ cond.Holds z.toData))
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, RLoopStateInv cond I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hbody : ∀ z, I z → cond.Holds z.toData → ∀ u, RelS z u →
      RSim w₂ L' RelS body' u (μ_body z) B_tgt)
    (hp : p.Contains pc ((RCode.loop cond' body').assemble pc)) (N : ℕ) :
    ∀ k ≤ N, ∀ z u, RLoopStateInv cond I Q z → RelS z u →
      supExpectedStepsWithin w₂ p k (.running ⟨pc, u⟩) ≤
        (if cond.Holds z.toData then (B_tgt + 2) / p_exit else 0) + 2 +
          ∑' y, loopExitRPMF cond μ_body z y * ⨆ (v : RData n) (_ : Rel y v),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.loop cond' body').size, v⟩) := by
  have hsucc_const {m : ℕ} {s t : RState n}
      (hs : ∀ f, stepRandResizable w₂ f p (.running s) = pure (.running t)) :
      supExpectedStepsWithin w₂ p (m + 1) (.running s) ≤
        1 + supExpectedStepsWithin w₂ p m (.running t) :=
    iSup_le fun adv => by
      rw [expectedStepsWithinAdv_running_succ, hs, ProbComp.expect_pure]
      exact add_le_add le_rfl (le_iSup (fun a => expectedStepsWithinAdv w₂ a p m (.running t))
        (adv.shift 1))
  set M := (B_tgt + 2) / p_exit
  set K := fun y => ⨆ (v : RData n) (_ : Rel y v),
    supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.loop cond' body').size, v⟩)
  intro k
  induction k with
  | zero => simp
  | succ k ihk =>
    intro hk z u hzi hzu
    obtain ⟨hrel, _, hiff⟩ := hsub z u hzu
    rcases hzi with ⟨hc, hi⟩ | ⟨hc, _⟩
    · simp only [hc, ↓reduceIte]
      have h1 := hsucc_const (m := k) (s := ⟨pc, u⟩) fun _ =>
        stepRandResizable_branch_pos (s := ⟨pc, u⟩) hp.head (hiff.mpr hc)
      have hb := (hbody z hi hc u hzu hp.loop_body).2.1 k
      have hrest : (∑' y, μ_body z y * ⨆ v, ⨆ (_ : RelS y v), supExpectedStepsWithin w₂ p k
          (.running ⟨pc + 2 + body'.size, v⟩)) ≤ 1 +
          ((∑' y, μ_body z y * if cond.Holds y.toData then M else 0) + 2 +
            ∑' y, loopExitRPMF cond μ_body z y * K y) :=
        (Cslib.Probability.PMF.tsum_mul_mono_support (μ_body z) fun y hy =>
          iSup₂_le fun v hv => (supExpectedStepsWithin_le_of_const fun _ =>
            stepRandResizable_jump (s := ⟨pc + 2 + body'.size, v⟩) hp.loop_back).trans
              (add_le_add le_rfl
              (ihk (Nat.le_of_succ_le hk) y v (hinv z hi hc y hy) hv))).trans_eq (by
            rw [loopExitRPMF_of_holds hp_pos hp_top hinv hp_exit hi hc,
              Cslib.Probability.PMF.tsum_bind_mul]
            simp_rw [mul_add, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
              mul_one,
              ENNReal.tsum_mul_right, (μ_body z).tsum_coe, one_mul]
            rfl)
      have hdrift := pmf_rdata_step_drift_bound (μ_body z) cond (C := B_tgt + 2)
        hp_pos hp_top (hp_exit z hi hc)
      calc supExpectedStepsWithin w₂ p (k + 1) (.running ⟨pc, u⟩)
          ≤ 1 + (B_tgt + (1 + ((∑' y, μ_body z y * if cond.Holds y.toData then M else 0) + 2 +
              ∑' y, loopExitRPMF cond μ_body z y * K y))) :=
            h1.trans (add_le_add le_rfl (hb.trans (add_le_add le_rfl hrest)))
        _ = (B_tgt + 2 + ∑' y, μ_body z y * if cond.Holds y.toData then M else 0) + 2 +
              ∑' y, loopExitRPMF cond μ_body z y * K y := by rw [← one_add_one_eq_two]; ac_rfl
        _ ≤ M + 2 + ∑' y, loopExitRPMF cond μ_body z y * K y :=
            add_le_add (add_le_add hdrift le_rfl) le_rfl
    · simp only [hc, ↓reduceIte, zero_add, loopExitRPMF_of_not_holds hc,
        Cslib.Probability.PMF.tsum_pure_mul]
      refine ((hsucc_const (m := k) (s := ⟨pc, u⟩) fun _ =>
          stepRandResizable_branch_neg (s := ⟨pc, u⟩)
        hp.head (mt hiff.mp hc)).trans (add_le_add le_rfl
          (supExpectedStepsWithin_le_of_const fun _ =>
          stepRandResizable_jump (s := ⟨pc + 1, u⟩) hp.loop_exit))).trans ?_
      rw [← add_assoc, one_add_one_eq_two]
      exact add_le_add le_rfl (le_iSup₂_of_le u hrel (by
        simpa [RCode.size, Nat.add_assoc] using
          supExpectedStepsWithin_mono w₂ p _ (Nat.le_of_succ_le hk)))

private theorem rSim_loop_geometric {r n w₂ L' : ℕ} {Rel RelS : RData r → RData n → Prop}
    {cond : Cond r} {cond' : Cond n} {body' : RCode .exact n} {I Q : RData r → Prop}
    {μ_body : RData r → PMF (RData r)} {B_tgt p_exit : ℝ≥0∞} {src : RData r} {x : RData n}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hsub : ∀ z u, RelS z u → Rel z u ∧ u.frontier ≤ L' ∧
      (cond'.Holds u.toData ↔ cond.Holds z.toData))
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, RLoopStateInv cond I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hbody : ∀ z, I z → cond.Holds z.toData → ∀ u, RelS z u →
      RSim w₂ L' RelS body' u (μ_body z) B_tgt)
    (hsrc : RLoopStateInv cond I Q src) (hx : RelS src x) :
    RSim w₂ L' Rel (.loop cond' body') x (loopExitRPMF cond μ_body src)
      ((B_tgt + 2) / p_exit + 2) := fun {p pc} hp => by
  refine ⟨fun T_hor hct => ?_,
    fun N => (rSim_loop_geometric_expect hp_pos hp_top hsub hinv hp_exit hbody hp N N le_rfl
      src x hsrc hx).trans (add_le_add (add_le_add (by split_ifs <;> simp) le_rfl) le_rfl),
    fun E hE => ?_⟩
  · have hmain : ∀ k ≤ T_hor, ∀ z u, RLoopStateInv cond I Q z → RelS z u →
        (∀ y ∈ (loopExitRPMF cond μ_body z).support, ∀ v, Rel y v →
          DemonicSafeWithin w₂ L' T_hor p ⟨pc + (RCode.loop cond' body').size, v⟩) →
        DemonicSafeWithin w₂ L' k p ⟨pc, u⟩ := fun k => by
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro hk z u hzi hzu hcz
        obtain ⟨hrel, hfr, hiff⟩ := hsub z u hzu
        rcases hzi with ⟨hc, hi⟩ | ⟨hc, _⟩
        · refine demonicSafeWithin_of_pure hfr
            (fun _ => stepRandResizable_branch_pos hp.head (hiff.mpr hc)) fun _ k₁ hk₁ =>
            (hbody z hi hc u hzu hp.loop_body).1 k₁ fun y hy v hv =>
              demonicSafeWithin_of_pure (hsub y v hv).2.1
                (fun _ => stepRandResizable_jump hp.loop_back) fun _ k₂ hk₂ =>
                ihk k₂ (by omega) (by omega) y v (hinv z hi hc y hy) hv fun w hw =>
                  hcz w (by rw [loopExitRPMF_of_holds hp_pos hp_top hinv hp_exit hi hc]
                            exact mem_supp_bind (a := y) hy hw)
        · refine demonicSafeWithin_of_pure hfr
            (fun _ => stepRandResizable_branch_neg hp.head (mt hiff.mp hc)) fun _ _ _ =>
            demonicSafeWithin_of_pure hfr
              (fun _ => stepRandResizable_jump hp.loop_exit) fun _ _ _ => by
              simpa [RCode.size, Nat.add_assoc] using
                (hcz z (by simp [loopExitRPMF_of_not_holds hc]) u hrel).anti (by omega)
    exact hmain T_hor le_rfl src x hsrc hx hct
  · set H_e := fun y => ⨅ (v : RData n) (_ : Rel y v),
      haltedReachSet w₂ p E (pc + (RCode.loop cond' body').size) v
    set H_l := fun y => ⨅ (v : RData n) (_ : RelS y v), haltedReachSet w₂ p E pc v
    have hiter : ∀ K z, RLoopStateInv cond I Q z → (∑' y, loopIterRPMF cond μ_body K z y * H_l y) ≤
        H_l z := by
      intro K
      induction K with
      | zero => simp [loopIterRPMF]
      | succ K ihK =>
        intro z hzi
        rcases hzi with ⟨hc, hi⟩ | ⟨hc, _⟩
        · rw [loopIterRPMF_succ, loopStepRPMF_of_holds hc, Cslib.Probability.PMF.tsum_bind_mul]
          exact (Cslib.Probability.PMF.tsum_mul_mono_support (μ_body z) fun y hy =>
            ihK y (hinv z hi hc y hy)).trans (le_iInf₂ fun u hzu =>
              (tsum_le_tsum fun y => mul_le_mul_right (le_iInf₂ fun v hv =>
                le_trans (iInf₂_le v hv)
                  (haltedReachSet_le_of_const (s := ⟨pc + 2 + body'.size, v⟩) (s₁ := ⟨pc, v⟩)
                    fun _ => stepRandResizable_jump
                      (s := ⟨pc + 2 + body'.size, v⟩) hp.loop_back)) _).trans
                (le_trans ((hbody z hi hc u hzu hp.loop_body).2.2 E hE)
                  (haltedReachSet_le_of_const (s := ⟨pc, u⟩) (s₁ := ⟨pc + 2, u⟩) fun _ =>
                    stepRandResizable_branch_pos (s := ⟨pc, u⟩) hp.head
                      ((hsub z u hzu).2.2.mpr hc))))
        · rw [loopIterRPMF_of_not_holds hc, Cslib.Probability.PMF.tsum_pure_mul]
    simp_rw [loopExitRPMF_apply_of_hasSum (hasSum_loopExitRDensity hp_pos hp_top hinv hp_exit hsrc),
      ENNReal.iSup_mul]
    have hswap : (∑' y, ⨆ K, (Set.indicator {z | ¬cond.Holds z.toData}
          (loopIterRPMF cond μ_body K src) y) * H_e y) =
        ⨆ K, ∑' y, (Set.indicator {z | ¬cond.Holds z.toData}
          (loopIterRPMF cond μ_body K src) y) * H_e y :=
      ENNReal.tsum_iSup_of_monotone fun y _ _ hK =>
        mul_le_mul_of_nonneg_right (loopIterRPMF_indicator_mono cond μ_body src y hK) zero_le
    refine (hswap.trans_le (iSup_le fun K => (tsum_le_tsum fun y => ?_).trans
      (hiter K src hsrc))).trans (iInf₂_le x hx)
    by_cases hcy : ¬cond.Holds y.toData
    · rw [Set.indicator_of_mem hcy]
      have hexit_sz : pc + (RCode.loop cond' body').size = pc + body'.size + 3 := by
        rw [RCode.size]; omega
      have hstep1 (u : RData n) : haltedReachSet w₂ p E (pc + (RCode.loop cond' body').size) u ≤
          haltedReachSet w₂ p E (pc + 1) u := by
        rw [hexit_sz]
        exact haltedReachSet_le_of_const (s := ⟨pc + 1, u⟩) (s₁ := ⟨pc + body'.size + 3, u⟩)
          fun _ => stepRandResizable_jump (s := ⟨pc + 1, u⟩) hp.loop_exit
      exact mul_le_mul_right (le_iInf₂ fun u hzu =>
        (iInf₂_le u (hsub y u hzu).1).trans ((hstep1 u).trans
          (haltedReachSet_le_of_const (s := ⟨pc, u⟩) (s₁ := ⟨pc + 1, u⟩) fun _ =>
            stepRandResizable_branch_neg (s := ⟨pc, u⟩) hp.head (mt (hsub y u hzu).2.2.mp hcy)))) _
    · rw [Set.indicator_of_notMem (show y ∉ {z : RData r | ¬cond.Holds z.toData} from hcy),
        zero_mul]
      exact zero_le

private theorem rSim_rand_step {m n w₂ L' : ℕ} {Rel : RData m → RData n → Prop}
    {d s : Fin m} {d' s' : Fin n} {u : RData m} {x : RData n} {T : ℝ≥0∞}
    (hfr : x.frontier ≤ L') (hreg : x.regs s' = u.regs s) (hfit : Fits w₂ (x.regs s'))
    (hT : 1 ≤ T) (hset : ∀ k : Fin (u.regs s + 1), Rel (u.set d k.val) (x.set d' k.val)) :
    RSim w₂ L' Rel (.rand d' s') x
      ((ProbComp.unifFin (u.regs s)).eval.map fun t => u.set d t.val) T := fun {p pc} hp => by
  have huc : ∀ {a b : ℕ} (hab : a = b) (j : Fin (a + 1)),
      (ProbComp.unifFin b).eval (finCongr (congrArg Nat.succ hab) j) =
        (ProbComp.unifFin a).eval j := by
    rintro a _ rfl j; rfl
  refine ⟨fun T_hor hct => demonicSafeWithin_of_rand hfr hp.head hfit fun j _ _ => by
      let k : Fin (u.regs s + 1) := ⟨j.val, hreg ▸ j.isLt⟩
      have hmem : u.set d k.val ∈
          ((ProbComp.unifFin (u.regs s)).eval.map fun t => u.set d t.val).support := by
        rw [PMF.support_map, Set.mem_image]
        exact ⟨k, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ k, rfl⟩
      exact (hct (u.set d k.val) hmem _ (hset k)).anti (by omega),
    fun N => iSup_le fun adv => (expectedStepsWithinAdv_running_le w₂ adv p N ⟨pc, x⟩).trans (by
      rw [stepRandResizable_rand_of_fits hp.head hfit, ProbComp.expect_bind,
        Cslib.Probability.PMF.tsum_map_mul, ← Equiv.tsum_eq (finCongr (congrArg Nat.succ hreg))]
      refine add_le_add hT (tsum_le_tsum fun j => ?_)
      dsimp only
      rw [huc hreg j, ProbComp.expect_pure]
      exact mul_le_mul_right (le_iSup₂ (f := fun v (_ : Rel (u.set d j.val) v) =>
        supExpectedStepsWithin w₂ p N (.running ⟨pc + 1, v⟩))
        (x.set d' j.val) (hset ⟨j.val, hreg ▸ j.isLt⟩)) _),
    fun E hE => by
      rw [Cslib.Probability.PMF.tsum_map_mul, ← Equiv.tsum_eq (finCongr (congrArg Nat.succ hreg))]
      refine (tsum_le_tsum fun j => ?_).trans (haltedReachSet_le_of_rand hE hp.head hfit)
      rw [huc hreg j]
      exact mul_le_mul_right (iInf₂_le (x.set d' j.val) (hset ⟨j.val, hreg ▸ j.isLt⟩)) _⟩

private theorem rSim_of_execRCodeDist_rename {m n w₂ L_peak L_outer : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) {c : RCode .exact m} {x₀ : RData n} {u : RData m} {μ : PMF (RData m)}
      {T' : ℝ≥0∞}
    (hL : L_peak ≤ L_outer) (h : ExecRCodeDist w₂ c u μ T' L_peak) :
    RSim w₂ L_outer (fun y v => v = y.extend f x₀) (c.rename f) (u.extend f x₀) μ T' := by
  have hcond_ext (cd : Cond m) (y : RData m) :
      (cd.rename f).Holds (y.extend f x₀).toData ↔ cd.Holds y.toData := by
    have hr (i : Fin m) : (y.extend f x₀).toData.regs (f i) = y.toData.regs i :=
      RData.extend_regs_apply hf y x₀ i
    cases cd <;> simp only [Cond.rename, Cond.Holds, hr]
  revert hL
  induction h with
  | @of_demonicExec L_pk k c₁ u₁ y₁ hd =>
    intro hL
    have hd' : RDemonicExec w₂ L_outer c₁ ((u₁.extend f x₀).comap f) k (· = y₁) := by
      rw [RData.comap_extend hf]
      exact hd.mono_peak hL
    exact fun {p pc} hp => rSim_of_demonic (Rel := fun y v => v = y.extend f x₀) (y := y₁)
      ((hd'.rename hf).mono le_rfl <| by
        rintro v ⟨z, hz, hv⟩
        subst hz
        simpa [RData.extend_extend hf] using hv) hp
  | @rand _ d s u₁ hfr hfit =>
    intro hL
    have hreg : (u₁.extend f x₀).regs (f s) = u₁.regs s := RData.extend_regs_apply hf u₁ x₀ s
    rw [RCode.rename]
    exact fun {p pc} hp => rSim_rand_step (d := d) (s := s) (d' := f d) (s' := f s)
      (Rel := fun y v => v = y.extend f x₀) (hfr.trans hL) hreg (hreg ▸ hfit)
      le_rfl (fun k => (RData.extend_set hf u₁ x₀ d k.val).symm) hp
  | mono _ hT ih =>
    intro hL p pc hp
    exact rSim_mono (ih hL) hT (fun _ _ _ h => h) hp
  | mono_peak h12 _ ih =>
    intro hL p pc hp
    exact ih (h12.trans hL) hp
  | seq _ _ ih₁ ih₂ =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    exact rSim_seq (ih₁ hL) (fun y hy v hv => by subst hv; exact ih₂ y hy hL) hp
  | @branch_pos _ cond pos neg _ _ _ hc hb ih =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    exact rSim_branch_pos (cond := cond.rename f) (neg := neg.rename f)
      (hb.frontier_le.trans hL) ((hcond_ext _ _).mpr hc) (ih hL) hp
  | @branch_neg _ cond pos neg _ _ _ hc hb ih =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    exact rSim_branch_neg (cond := cond.rename f) (pos := pos.rename f)
      (hb.frontier_le.trans hL) (mt (hcond_ext _ _).mp hc) (ih hL) hp
  | loop_iter hc hb hl ihb ihl =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    exact rSim_loop_enter (Rel₁ := fun y v => v = y.extend f x₀)
      (hb.frontier_le.trans hL) (.loop ((hcond_ext _ _).mpr hc))
      (fun y hy v hv => by subst hv; exact (hl y hy).frontier_le.trans hL) (ihb hL)
      (fun y hy v hv => by subst hv; exact ihl y hy hL) hp
  | loopUntil_iter hc hb hl ihb ihl =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    exact rSim_loop_enter (Rel₁ := fun y v => v = y.extend f x₀)
      (hb.frontier_le.trans hL) (.loopUntil (mt (hcond_ext _ _).mp hc))
      (fun y hy v hv => by subst hv; exact (hl y hy).frontier_le.trans hL) (ihb hL)
      (fun y hy v hv => by subst hv; exact ihl y hy hL) hp
  | @loop_geometric L_pk cond body I Q μ_body T_body B_body p_exit x₁ hp_pos hp_top hb hB hinv
      hp_exit hfr hx ihb =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    refine rSim_loop_geometric hp_pos hp_top
      (RelS := fun y v => v = y.extend f x₀ ∧ y.frontier ≤ L_pk)
      (fun z v ⟨hv, hzf⟩ => ⟨hv, by rw [hv]; exact hzf.trans hL, by rw [hv]; exact hcond_ext _ _⟩)
      hinv hp_exit
      (fun z hi hc v ⟨hv, _⟩ => by
        subst hv
        exact rSim_mono (ihb z hi hc hL) (hB z hi hc) fun y hy w hw =>
          ⟨hw, (hb z hi hc).post_frontier_le y hy⟩)
      hx ⟨rfl, hx.elim (fun ⟨hc, hi⟩ => (hb _ hi hc).frontier_le) (fun ⟨hc, hq⟩ => hfr _ hc hq)⟩ hp

private theorem rSim_of_execRCodeDist_rename_exact {m n w₂ L_peak : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) {c : RCode .exact m} {x : RData n} {μ : PMF (RData m)} {T' : ℝ≥0∞}
    (h : ExecRCodeDist w₂ c (x.comap f) μ T' L_peak) :
    RSim w₂ L_peak (fun y v => v = y.extend f x) (c.rename f) x μ T' := by
  have h1 : RSim w₂ L_peak (fun y v => v = y.extend f x) (c.rename f)
      ((x.comap f).extend f x) μ T' :=
    rSim_of_execRCodeDist_rename hf (x₀ := x) le_rfl h
  rwa [RData.extend_comap hf] at h1

private def RMultiLoopSynced (r d : ℕ) (cond : Cond r) (src : RData r)
    (u : RData (rMultiRegs r d)) :
    Prop :=
  MultiLoopSynced r d cond src.toData (u.toData.comap (Fin.castAdd 1))

private theorem rMulti_cond_rSim {r d base w₁ w₂ Lp n : ℕ} {f : Fin (rMultiRegs r d) → Fin n}
    (hf : f.Injective) (hw₂ : 2 ≤ w₂) (cond : Cond r) {src : RData r} {x : RData n}
    (htb : x.Bounded w₂) (hfr : x.frontier ≤ Lp)
    (hrel : RMultiRel r d base w₁ w₂ src (x.comap f)) :
    RSim w₂ Lp (fun y v => y = src ∧ v.Bounded w₂ ∧ RMultiRel r d base w₁ w₂ src (v.comap f) ∧
        RMultiLoopSynced r d cond src (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j)
      (((RCode.ofCode (compileCondMulti r d cond)).rename (Fin.castAdd 1)).rename f) x
      (PMF.pure src) (6 * d + 5 : ℕ) := by
  obtain ⟨yc, hyc, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords src.frontier w₁ w₂) (by omega) cond
      hrel.data_rel
  let u0 : RData (multiRegs r d) := ⟨yc.regs, yc.mem, x.frontier⟩
  let u1 : RData (rMultiRegs r d) := u0.extend (Fin.castAdd 1) (x.comap f)
  have hd0 : RDemonicExec w₂ Lp (RCode.ofCode (compileCondMulti r d cond))
      ((x.comap f).comap (Fin.castAdd 1)) (6 * d + 5) (· = u0) :=
    .of_execBounded hfr hrel.frontier_eq.ge hyc
  have hrm1 : RMultiRel r d base w₁ w₂ src u1 := by
    have hb1 : u1.Bounded w₂ := ⟨⟨fun j => by
      by_cases hj : j.val < multiRegs r d
      · have : j = Fin.castAdd 1 ⟨j.val, hj⟩ := Fin.ext rfl
        change Fits w₂ (u1.regs j)
        rw [this, RData.extend_regs_apply (Fin.castAdd_injective _ _)]
        exact hryc.tgt_bounded.1 _
      · change Fits w₂ (u1.regs j)
        rw [RData.extend_regs_of_forall_ne _ _ _ fun k he => by
          have := congrArg Fin.val he; simp at this; omega]
        exact htb.1.1 _, fun a => by change Fits w₂ (yc.mem a); rw [hmyc]; exact htb.1.2 a⟩,
      htb.2.1, fun a ha => by change yc.mem a = 0; rw [hmyc]; exact htb.2.2 a ha⟩
    refine ⟨hrel.src_bounded, hb1, ?_, hrel.frontier_eq, ?_⟩
    · have hcm : u1.toData.comap (Fin.castAdd 1) = yc :=
        Data.comap_extend (Fin.castAdd_injective _ _) _ _
      rwa [hcm]
    · rw [RData.extend_regs_of_forall_ne _ _ _ fun k he => by
        have := congrArg Fin.val he; simp [rMultiSizeReg] at this; omega]
      exact hrel.size_eq
  have hstep : RSim w₂ Lp (fun y v => y = src ∧ v.Bounded w₂ ∧
      RMultiRel r d base w₁ w₂ src (v.comap f) ∧ RMultiLoopSynced r d cond src (v.comap f) ∧
      ∀ j < base, v.mem j = x.mem j)
      (((RCode.ofCode (compileCondMulti r d cond)).rename (Fin.castAdd 1)).rename f) x
      (PMF.pure src) ((6 * d + 5 : ℕ) : ℝ≥0∞) :=
    rSim_of_demonic (((hd0.rename_eq (Fin.castAdd_injective _ _)).rename_eq hf).mono le_rfl <| by
      rintro v hv
      subst hv
      refine ⟨rfl, hrm1.tgt_bounded.extend hf htb, by rwa [RData.comap_extend hf], ?_,
        fun j _ => congrFun hmyc j⟩
      have hcm : (u1.extend f x).comap f = u1 := RData.comap_extend hf u1 x
      rw [RMultiLoopSynced, MultiLoopSynced, hcm]
      have hcm1 : u1.toData.comap (Fin.castAdd 1) = yc :=
        Data.comap_extend (Fin.castAdd_injective _ _) u0.toData (x.comap f).toData
      rw [hcm1]
      exact ⟨hone, hcond⟩)
  exact fun {p pc} hp => by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hstep hp

private theorem rMulti_rand_rSim {r C a base w₁ w₂ Lp n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : RData r} {x : RData n}
    (htb : x.Bounded w₂) (hfr : x.frontier ≤ Lp)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src (x.comap f)) :
    let D := 3 * oversampleCap C a
    RSim w₂ Lp (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      (((RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)).rename f) x
      ((ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val)
      (multiRandExpectedSteps C a) := by
  let D := 3 * oversampleCap C a
  have hf1 : (f ∘ Fin.castAdd 1).Injective := hf.comp (Fin.castAdd_injective _ _)
  obtain ⟨μm, hμm, hsm, hmm⟩ := multiRandCode_execRCodeDist (L_peak := Lp)
    (x := (x.comap f).comap (Fin.castAdd 1)) hw₂ ha hC d s hfr hrel.data_rel
  have heq_x : (x.comap f).comap (Fin.castAdd 1) = x.comap (f ∘ Fin.castAdd 1) := rfl
  have hsim : RSim w₂ Lp (fun y v => v = y.extend (f ∘ Fin.castAdd 1) x)
      ((RCode.ofCode (multiRandCode C a d s)).rename (f ∘ Fin.castAdd 1)) x μm
      (multiRandExpectedSteps C a) :=
    rSim_of_execRCodeDist_rename_exact hf1 (heq_x ▸ hμm)
  have hcode : ((RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)).rename f =
      (RCode.ofCode (multiRandCode C a d s)).rename (f ∘ Fin.castAdd 1) := by
    have hop (o : Op .exact (multiRegs r D)) : (o.rename (Fin.castAdd 1)).rename f =
        o.rename (f ∘ Fin.castAdd 1) := by cases o <;> rfl
    have hcd (cd : Cond (multiRegs r D)) : (cd.rename (Fin.castAdd 1)).rename f =
        cd.rename (f ∘ Fin.castAdd 1) := by cases cd <;> rfl
    induction (RCode.ofCode (multiRandCode C a d s)) <;> simp_all [RCode.rename]
  rw [hcode]
  dsimp only
  intro p pc hp
  obtain ⟨hs, he, hh⟩ := hsim hp
  have hrel_u (u : RData (multiRegs r D)) (hu : u ∈ μm.support) :
      let v := u.extend (f ∘ Fin.castAdd 1) x
      let k := (hsm u hu).2.2.choose
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ (src.set d k.val) (v.comap f) ∧
        (∀ j < base, v.mem j = x.mem j) ∧
        decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData = (src.set d k.val).toData :=
          by
    obtain ⟨huf, hum, hex⟩ := hsm u hu
    have hk := hex.choose_spec
    have hsb : (src.set d hex.choose.val).Bounded w₁ :=
      hrel.src_bounded.set ((hrel.src_bounded.1.1 s).of_le (Nat.le_of_lt_succ hex.choose.isLt))
    have hub : u.Bounded w₂ := ⟨hk.tgt_bounded, huf ▸ htb.2.1, fun a ha =>
        hum ▸ htb.2.2 a (huf ▸ ha)⟩
    have hvb : (u.extend (f ∘ Fin.castAdd 1) x).Bounded w₂ := hub.extend hf1 htb
    have hdm : ((u.extend (f ∘ Fin.castAdd 1) x).comap f).toData.comap (Fin.castAdd 1) = u.toData :=
      Data.ext (funext fun i => RData.extend_regs_apply hf1 u x i) rfl
    have hsz : (u.extend (f ∘ Fin.castAdd 1) x).regs (f (rMultiSizeReg r D)) = src.frontier := by
      rw [RData.extend_regs_of_forall_ne _ _ _ fun j heq => by
        have h := congrArg Fin.val (hf heq)
        simp only [rMultiSizeReg, Fin.val_castAdd, Fin.val_last] at h
        exact absurd h (Nat.ne_of_lt j.isLt)]
      exact hrel.size_eq
    have hk' : MultiRel r D base src.frontier w₁ w₂ (src.set d hex.choose.val).toData
        (((u.extend (f ∘ Fin.castAdd 1) x).comap f).toData.comap (Fin.castAdd 1)) := by rwa [hdm]
    exact ⟨hvb, ⟨hsb, hvb.comap f, hk', huf.trans hrel.frontier_eq, hsz⟩,
      fun j _ => congrFun hum j, decodeMulti_eq hk fun _ _ => rfl⟩
  let toR (d' : Data r) : RData r := ⟨d'.regs, d'.mem, src.frontier⟩
  have hmapR : μm.map (fun u => toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData))
      =
      (ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val := by
    have hcomp : μm.map (fun u => toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem
        u.toData)) =
        (μm.map (fun u => decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData)).map toR :=
          by
      simp only [PMF.map_comp, Function.comp_def]
    rw [hcomp]
    change (μm.map (fun z => decodeMultiData r (3 * oversampleCap C a) base src.frontier w₁ w₂
      src.toData.mem z.toData)).map toR = _
    rw [hmm, PMF.map_comp]
    rfl
  refine ⟨fun T_hor hct => hs T_hor fun u hu _ hxeq => by
      subst hxeq
      obtain ⟨hvb, hvr, hvm, -⟩ := hrel_u u hu
      have hmem : src.set d (hsm u hu).2.2.choose.val ∈
          ((ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val).support := by
        rw [PMF.support_map, Set.mem_image]
        exact ⟨_, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ _, rfl⟩
      exact hct _ hmem _ ⟨hvb, hvr, hvm⟩,
    fun N => (he N).trans (add_le_add le_rfl <| by
      rw [← hmapR, Cslib.Probability.PMF.tsum_map_mul]
      exact Cslib.Probability.PMF.tsum_mul_mono_support μm fun u hu => iSup₂_le fun _ hxeq => by
        subst hxeq
        obtain ⟨hvb, hvr, hvm, hdeq⟩ := hrel_u u hu
        have hteq : toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData) =
            src.set d (hsm u hu).2.2.choose.val :=
          RData.ext (congrArg Data.regs hdeq) (congrArg Data.mem hdeq) rfl
        rw [hteq]
        exact le_iSup₂_of_le (u.extend (f ∘ Fin.castAdd 1) x) ⟨hvb, hvr, hvm⟩ le_rfl),
    fun E hE => (le_trans (le_of_eq (by rw [← hmapR, Cslib.Probability.PMF.tsum_map_mul])) <|
      Cslib.Probability.PMF.tsum_mul_mono_support μm fun u hu => le_iInf₂ fun _ hxeq => by
        subst hxeq
        obtain ⟨hvb, hvr, hvm, hdeq⟩ := hrel_u u hu
        have hteq : toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData) =
            src.set d (hsm u hu).2.2.choose.val :=
          RData.ext (congrArg Data.regs hdeq) (congrArg Data.mem hdeq) rfl
        rw [hteq]
        exact iInf₂_le_of_le (u.extend (f ∘ Fin.castAdd 1) x) ⟨hvb, hvr, hvm⟩ le_rfl).trans
            (hh E hE)⟩

private def rMultiRand {r : ℕ} (C a : ℕ) (d s : Fin r) : RCode .exact
    (rMultiRegs r (3 * oversampleCap C a)) :=
  (RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)

private def rMultiLoopCode {isExact : Bool} {r : ℕ} (C a : ℕ) (isUntil : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) : RCode .exact (rMultiRegs r (3 * oversampleCap C a)) :=
  let cap := oversampleCap C a
  let D := 3 * cap
  let guard : Cond (rMultiRegs r D) := .eq (Fin.castAdd 1 (multiCondReg r D))
      (Fin.castAdd 1 (multiOneReg r D))
  let step := RCode.seq (compileRCodeMultiWithRand isExact cap (rMultiRand C a) body)
    ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
  if isUntil then .loopUntil guard step else .loop guard step

private theorem rSimPred_branch_helper {r n w₂ L' base : ℕ} {Rel : RData r → RData n → Prop}
    {mem₀ : ℕ → ℕ} {cond : Cond n} {pos neg : RCode .exact n} {u : RData n} {P : RData r → Prop}
    {T' : ℝ≥0∞} (isPos : Bool) (hfr : u.frontier ≤ L')
    (hc : if isPos then cond.Holds u.toData else ¬cond.Holds u.toData)
    (h : RSimPred w₂ L' (fun y v => Rel y v ∧ ∀ j < base, v.mem j = u.mem j)
      (if isPos then pos else neg) u P T')
    (hum : ∀ j < base, u.mem j = mem₀ j) :
    RSimPred w₂ L' (fun y v => Rel y v ∧ ∀ j < base, v.mem j = mem₀ j)
      (.branch cond pos neg) u P (T' + if isPos then 1 else 2) := fun {p pc} hp => by
  let hrel_trans (y : RData r) (v : RData n) (hvr : Rel y v) (hvm : ∀ j < base, v.mem j = u.mem j) :
      Rel y v ∧ ∀ j < base, v.mem j = mem₀ j :=
    ⟨hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩
  cases isPos with
  | true =>
    simp only [↓reduceIte] at hc h ⊢
    obtain ⟨hs, he, hh⟩ := h hp.branch_pos
    have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
    have hst := fun advStep =>
      stepRandResizable_branch_pos (w := w₂) (advStep := advStep) (s := ⟨pc, u⟩) hp.branch_head hc
    refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hst fun _ _ _ =>
        hs _ fun y hy v ⟨hvr, hvm⟩ => by
          rw [← hpc, ← RCode.size]
          exact (hct y hy v (hrel_trans y v hvr hvm)).anti (by omega),
      fun N => by
        rw [RCode.size, hpc]
        have hlift : (⨆ y, ⨆ (_ : P y), ⨆ v, ⨆ (_ : Rel y v ∧ ∀ j < base, v.mem j = u.mem j),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + neg.size + 2 + pos.size, v⟩)) ≤
          ⨆ y, ⨆ (_ : P y), ⨆ v, ⨆ (_ : Rel y v ∧ ∀ j < base, v.mem j = mem₀ j),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + neg.size + 2 + pos.size, v⟩) :=
          iSup₂_le fun y hy => iSup₂_le fun v ⟨hvr, hvm⟩ =>
            le_iSup₂_of_le y hy (le_iSup₂_of_le v (hrel_trans y v hvr hvm) le_rfl)
        exact ((supExpectedStepsWithin_le_of_const hst).trans
          (add_le_add le_rfl ((he N).trans (add_le_add le_rfl hlift)))).trans_eq (by ac_rfl),
      fun E hE => by
        rw [RCode.size, hpc]
        have hlift : (⨅ y, ⨅ (_ : P y), ⨅ v, ⨅ (_ : Rel y v ∧ ∀ j < base, v.mem j = mem₀ j),
            haltedReachSet w₂ p E (pc + neg.size + 2 + pos.size) v) ≤
          ⨅ y, ⨅ (_ : P y), ⨅ v, ⨅ (_ : Rel y v ∧ ∀ j < base, v.mem j = u.mem j),
            haltedReachSet w₂ p E (pc + neg.size + 2 + pos.size) v :=
          le_iInf₂ fun y hy => le_iInf₂ fun v ⟨hvr, hvm⟩ =>
            iInf₂_le_of_le y hy (iInf₂_le v (hrel_trans y v hvr hvm))
        exact le_trans (hlift.trans (hh E hE))
          (haltedReachSet_le_of_const (s := ⟨pc, u⟩) (s₁ := ⟨pc + neg.size + 2, u⟩) hst)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc h ⊢
    obtain ⟨hs, he, hh⟩ := h hp.branch_neg
    have hst := fun advStep =>
      stepRandResizable_branch_neg (w := w₂) (advStep := advStep) (s := ⟨pc, u⟩) hp.branch_head hc
    have hjp := fun v advStep =>
      stepRandResizable_jump (w := w₂) (advStep := advStep)
        (s := ⟨pc + 1 + neg.size, v⟩) hp.branch_jump
    have hsz : pc + (RCode.branch cond pos neg).size = pc + neg.size + pos.size + 2 := by
      rw [RCode.size]; omega
    refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hst fun _ _ _ =>
        hs _ fun y hy v ⟨hvr, hvm⟩ => demonicSafeWithin_of_pure
          (hct y hy v (hrel_trans y v hvr hvm)).frontier_le
          (hjp v) fun _ _ _ => by
            rw [← hsz]
            exact (hct y hy v (hrel_trans y v hvr hvm)).anti (by omega),
      fun N => by
        have hlift : (⨆ y, ⨆ (_ : P y), ⨆ v, ⨆ (_ : Rel y v ∧ ∀ j < base, v.mem j = u.mem j),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + 1 + neg.size, v⟩)) ≤
          1 + ⨆ y, ⨆ (_ : P y), ⨆ v, ⨆ (_ : Rel y v ∧ ∀ j < base, v.mem j = mem₀ j),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.branch cond pos neg).size, v⟩) :=
          iSup₂_le fun y hy => iSup₂_le fun v ⟨hvr, hvm⟩ =>
            (supExpectedStepsWithin_le_of_const (hjp v)).trans (add_le_add le_rfl (by
              rw [hsz]
              exact le_iSup₂_of_le y hy (le_iSup₂_of_le v (hrel_trans y v hvr hvm) le_rfl)))
        exact ((supExpectedStepsWithin_le_of_const hst).trans
          (add_le_add le_rfl ((he N).trans (add_le_add le_rfl hlift)))).trans_eq
          (by rw [← one_add_one_eq_two]; ac_rfl),
      fun E hE => by
        have hlift : (⨅ y, ⨅ (_ : P y), ⨅ v, ⨅ (_ : Rel y v ∧ ∀ j < base, v.mem j = mem₀ j),
            haltedReachSet w₂ p E (pc + (RCode.branch cond pos neg).size) v) ≤
          ⨅ y, ⨅ (_ : P y), ⨅ v, ⨅ (_ : Rel y v ∧ ∀ j < base, v.mem j = u.mem j),
            haltedReachSet w₂ p E (pc + 1 + neg.size) v :=
          le_iInf₂ fun y hy => le_iInf₂ fun v ⟨hvr, hvm⟩ =>
            le_trans (iInf₂_le_of_le y hy (iInf₂_le v (hrel_trans y v hvr hvm))) (by
              rw [hsz]
              exact haltedReachSet_le_of_const (s := ⟨pc + 1 + neg.size, v⟩)
                (s₁ := ⟨pc + neg.size + pos.size + 2, v⟩) (hjp v))
        exact le_trans (hlift.trans (hh E hE))
          (haltedReachSet_le_of_const (s := ⟨pc, u⟩) (s₁ := ⟨pc + 1, u⟩) hst)⟩

private theorem rMultiPred_branch {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n T₀ : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (takePos : Bool) (cond : Cond r) (pos neg : RCode (wordBasis isExact) r) {x₀ : RData r}
    {P₀ : RData r → Prop} (hx₀ : x₀.frontier ≤ S_peak)
    (hc : if takePos then cond.Holds x₀.toData else ¬cond.Holds x₀.toData)
    (ih : ∀ u, u.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (u.comap f) →
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
          (if takePos then pos else neg)).rename f) u P₀
            ((randMultiStepFactor C a maxBits * T₀ : ℕ) : ℝ≥0∞))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f)) :
    let step := if takePos then 1 else 2
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (.branch cond pos neg)).rename f) x P₀
      ((randMultiStepFactor C a maxBits * (T₀ + step) : ℕ) : ℝ≥0∞) := fun {p pc} hpc => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  have hfr_of {u : RData n} (hru : RMultiRel r D base w₁ w₂ x₀ (u.comap f)) :
      u.frontier ≤ base + packedWords S_peak w₁ w₂ :=
    hru.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base
  rw [compileRCodeMultiWithRand_branch, RCode.rename] at hpc ⊢
  obtain ⟨hsc, hec, hhc⟩ := rMulti_cond_rSim hf hw₂ cond hxb (hfr_of hr) hr hpc.append_left
  let step : ℕ := if takePos then 1 else 2
  have reassoc {m₀ : ℕ → ℕ} {c₀ : RCode .exact n} {u : RData n} {T' : ℝ≥0∞}
      (h : RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base,
          v.mem j = m₀ j)
        c₀ u P₀ T') :
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => (v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f)) ∧ ∀ j < base,
          v.mem j = m₀ j)
        c₀ u P₀ T' := fun hp =>
    let ⟨a, b, c⟩ := h hp
    ⟨fun T_h hc => a T_h fun y hy v ⟨h1, h2, h3⟩ => hc y hy v ⟨⟨h1, h2⟩, h3⟩,
     fun N => (b N).trans (add_le_add le_rfl (iSup₂_le fun y hy => iSup₂_le fun v ⟨h1, h2, h3⟩ =>
       le_iSup₂_of_le y hy (le_iSup₂_of_le v ⟨⟨h1, h2⟩, h3⟩ le_rfl))),
     fun E hE => (le_iInf₂ fun y hy => le_iInf₂ fun v ⟨h1, h2, h3⟩ =>
       iInf₂_le_of_le y hy (iInf₂_le v ⟨⟨h1, h2⟩, h3⟩)).trans (c E hE)⟩
  have hbr (u : RData n) (hu : u.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ x₀ (u.comap f) ∧
      RMultiLoopSynced r D cond x₀ (u.comap f) ∧ ∀ j < base, u.mem j = x.mem j) :
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => (v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f)) ∧ ∀ j < base,
          v.mem j = x.mem j)
        (.branch ((Cond.eq (Fin.castAdd 1 (multiCondReg r D))
          (Fin.castAdd 1 (multiOneReg r D))).rename f)
          ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) pos).rename f)
          ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) neg).rename f))
        u P₀ ((F * T₀ : ℕ) + if takePos then 1 else 2) := fun hpbr => by
    cases takePos with
    | true =>
      exact rSimPred_branch_helper true (pos :=
          (compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) pos).rename f) (neg :=
          (compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) neg).rename f) (hfr_of hu.2.1)
        (by
          change u.regs _ = u.regs _
          exact (hu.2.2.1.2.mpr (by simpa using hc)).trans hu.2.2.1.1.symm)
        (reassoc (ih u hu.1 hu.2.1)) hu.2.2.2 hpbr
    | false =>
      exact rSimPred_branch_helper false (pos :=
          (compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) pos).rename f) (neg :=
          (compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) neg).rename f) (hfr_of hu.2.1)
        (by
          change u.regs _ ≠ u.regs _
          exact fun he => mt hu.2.2.1.2.mp (by simpa using hc) (he.trans hu.2.2.1.1))
        (reassoc (ih u hu.1 hu.2.1)) hu.2.2.2 hpbr
  refine ⟨fun T_hor hct => hsc T_hor fun _ _ u ⟨_, hu⟩ => by
      simpa [RCode.size, Nat.add_assoc] using
        (hbr u hu hpc.seq_right).1 T_hor fun z hz v ⟨⟨h1, h2⟩, h3⟩ => by
        simpa [RCode.size, Nat.add_assoc] using hct z hz v ⟨h1, h2, h3⟩,
    fun N => (hec N).trans <| by
      rw [Cslib.Probability.PMF.tsum_pure_mul]
      have hst_b : 1 ≤ step ∧ step ≤ 2 := by cases takePos <;> decide
      refine le_trans ?_ (add_le_add (show (sC : ℝ≥0∞) + ((F * T₀ : ℕ) + step) ≤
          (F * (T₀ + step) : ℕ) by
        exact_mod_cast (show sC + (F * T₀ + step) ≤ F * (T₀ + step) by nlinarith)) le_rfl)
      rw [add_assoc (sC : ℝ≥0∞)]
      refine add_le_add le_rfl (iSup₂_le fun u ⟨_, hu⟩ => ((hbr u hu hpc.seq_right).2.1 N).trans
        (add_le_add (by cases takePos <;> simp [step])
          (iSup₂_le fun z hz => iSup₂_le fun v ⟨⟨h1, h2⟩, h3⟩ =>
          le_iSup₂_of_le z hz (le_iSup₂_of_le v ⟨h1, h2, h3⟩
            (by rw [Nat.add_assoc]; exact le_rfl))))),
    fun E hE => by
      have hhc' := hhc E hE
      rw [Cslib.Probability.PMF.tsum_pure_mul] at hhc'
      exact (le_iInf₂ fun u ⟨_, hu⟩ => le_trans
          (le_iInf₂ fun z hz => le_iInf₂ fun v ⟨⟨h1, h2⟩, h3⟩ =>
        iInf₂_le_of_le z hz (iInf₂_le_of_le v ⟨h1, h2, h3⟩ (by rw [Nat.add_assoc]; exact le_rfl)))
        ((hbr u hu hpc.seq_right).2.2 E hE)).trans hhc'⟩

private theorem rMultiPred_loopPre {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n T₀ : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r) {x₀ : RData r}
    {P₀ : RData r → Prop} (hx₀ : x₀.frontier ≤ S_peak) (hT : 1 ≤ T₀)
    (hin : ∀ u, u.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (u.comap f) →
      RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (u.comap f) →
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j) ((rMultiLoopCode C a isU cond body).rename f)
        u P₀ ((randMultiStepFactor C a maxBits *
          T₀ - (6 * (3 * oversampleCap C a) + 5) : ℕ) : ℝ≥0∞))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f)) :
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (if isU then .loopUntil cond body else .loop cond body)).rename f)
      x P₀ ((randMultiStepFactor C a maxBits * T₀ : ℕ) : ℝ≥0∞) := fun {p pc} hpc => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hcode : compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      .seq ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
        (rMultiLoopCode C a isU cond body) := by
    cases isU <;> simp [compileRCodeMultiWithRand_loop, compileRCodeMultiWithRand_loopUntil,
      rMultiLoopCode, D]
  rw [hcode, RCode.rename] at hpc ⊢
  have hfr0 : x.frontier ≤ base + packedWords S_peak w₁ w₂ :=
    hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base
  obtain ⟨hsc, hec, hhc⟩ := rMulti_cond_rSim hf hw₂ cond hxb hfr0 hr hpc.append_left
  refine ⟨fun T_hor hct => hsc T_hor fun _ _ u ⟨hu_eq, hub, hur, hsy, hum⟩ => by
      subst hu_eq
      exact (hin u hub hur hsy hpc.seq_right).1 T_hor fun z hz v ⟨hvb, hvr, hvm⟩ => by
        simpa only [RCode.size, Nat.add_assoc] using
          hct z hz v ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩,
    fun N => (hec N).trans <| by
      rw [Cslib.Probability.PMF.tsum_pure_mul]
      have hfg := randMultiStepFactor_ge_cond C a maxBits
      have hle : F ≤ F * T₀ := Nat.le_mul_of_pos_right F hT
      refine le_trans ?_ (add_le_add (show (sC : ℝ≥0∞) + ((F * T₀ - sC : ℕ) : ℝ≥0∞) ≤
        ((F * T₀ : ℕ) : ℝ≥0∞) by exact_mod_cast (show sC + (F * T₀ - sC) ≤ F * T₀ by omega)) le_rfl)
      rw [add_assoc (sC : ℝ≥0∞)]
      exact add_le_add le_rfl (iSup₂_le fun u ⟨_, hub, hur, hsy, hum⟩ =>
        ((hin u hub hur hsy hpc.seq_right).2.1 N).trans (add_le_add le_rfl
          (iSup₂_le fun z hz => iSup₂_le fun v ⟨hvb, hvr, hvm⟩ => le_iSup₂_of_le z hz
            (le_iSup₂_of_le v ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩
              (by simp only [RCode.size, Nat.add_assoc, le_rfl]))))),
    fun E hE => by
      have hhc' := hhc E hE
      rw [Cslib.Probability.PMF.tsum_pure_mul] at hhc'
      exact (le_iInf₂ fun u ⟨_, hub, hur, hsy, hum⟩ => le_trans (le_iInf₂ fun z hz =>
        le_iInf₂ fun v ⟨hvb, hvr, hvm⟩ => iInf₂_le_of_le z hz (iInf₂_le_of_le v
          ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩
            (by simp only [RCode.size, Nat.add_assoc, le_rfl])))
        ((hin u hub hur hsy hpc.seq_right).2.2 E hE)).trans hhc'⟩

private theorem rMultiPred_loopIter {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n T₁ T₂ : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r) {x₀ : RData r}
    {Q P₀ : RData r → Prop} (hx₀ : x₀.frontier ≤ S_peak) (hQfr : ∀ y, Q y → y.frontier ≤ S_peak)
    (hc : if isU then ¬cond.Holds x₀.toData else cond.Holds x₀.toData)
    (ihb : ∀ x, x.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f) →
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f)
        x Q ((randMultiStepFactor C a maxBits * T₁ : ℕ) : ℝ≥0∞))
    (ihl : ∀ y, Q y → ∀ v, v.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y
      (v.comap f) →
      RMultiLoopSynced r (3 * oversampleCap C a) cond y (v.comap f) →
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun z w => w.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z (w.comap f) ∧
          ∀ j < base, w.mem j = v.mem j)
        ((rMultiLoopCode C a isU cond body).rename f) v P₀
        ((randMultiStepFactor C a maxBits * T₂ - (6 * (3 * oversampleCap C a) + 5) : ℕ) : ℝ≥0∞))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f))
    (hsy : RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f)) :
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((rMultiLoopCode C a isU cond body).rename f) x P₀
      ((randMultiStepFactor C a maxBits * (T₁ + 2 + T₂) - (6 * (3 * oversampleCap C a) + 5) : ℕ) :
        ℝ≥0∞) :=
    fun {p pc} hpc => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hfr_of {y : RData r} {u : RData n} (hy : y.frontier ≤ S_peak)
      (hru : RMultiRel r D base w₁ w₂ y (u.comap f)) : u.frontier ≤ base +
        packedWords S_peak w₁ w₂ :=
    hru.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hy le_rfl) base
  have hent : ((rMultiLoopCode C a isU cond body).rename f).Enters x
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).seq
        ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))).rename f) := by
    cases isU with
    | false => exact .loop ((hsy.2.mpr hc).trans hsy.1.symm)
    | true => exact .loopUntil (fun he => mt hsy.2.mp hc (he.trans hsy.1))
  obtain ⟨k, hstep, hbody, hback⟩ := hpc.loop_iteration (w := w₂) hent
  obtain ⟨hsb, heb, hhb⟩ := ihb x hxb hr hbody.append_left
  refine ⟨fun T_hor hct => demonicSafeWithin_of_pure (hfr_of hx₀ hr) hstep fun _ _ _ =>
      hsb _ fun y hy u ⟨hub, hur, hum⟩ =>
        (rMulti_cond_rSim hf hw₂ cond hub (hfr_of (hQfr y hy) hur) hur hbody.seq_right).1 _
          fun _ _ v ⟨_, hvb, hvr, hsy', hvm⟩ => by
            rw [Nat.add_assoc]
            exact demonicSafeWithin_of_pure (hfr_of (hQfr y hy) hvr)
              (fun _ => stepRandResizable_jump hback) fun _ _ _ =>
              (ihl y hy v hvb hvr hsy' hpc).1 _ fun z hz w ⟨hwb, hwr, hwm⟩ =>
                (hct z hz w ⟨hwb, hwr, fun j hj =>
                  (hwm j hj).trans ((hvm j hj).trans (hum j hj))⟩).anti (by omega),
    fun N => by
      have hfg := randMultiStepFactor_ge_cond C a maxBits
      have hmul : F * (T₁ + 2 + T₂) = F * T₁ + F * 2 + F * T₂ := by ring
      refine le_trans ?_ (add_le_add (show (1 : ℝ≥0∞) + (F * T₁ : ℕ) + sC + 1 +
          ((F * T₂ - sC : ℕ) : ℝ≥0∞) ≤
        ((F * (T₁ + 2 + T₂) - sC : ℕ) : ℝ≥0∞) by exact_mod_cast (by omega :
          1 + F * T₁ + sC + 1 + (F * T₂ - sC) ≤ F * (T₁ + 2 + T₂) - sC)) le_rfl)
      refine (supExpectedStepsWithin_le_of_const hstep).trans ?_
      rw [add_assoc (1 : ℝ≥0∞), add_assoc (1 : ℝ≥0∞), add_assoc (1 : ℝ≥0∞), add_assoc (1 : ℝ≥0∞)]
      refine add_le_add le_rfl ((heb N).trans ?_)
      rw [add_assoc ((F * T₁ : ℕ) : ℝ≥0∞), add_assoc ((F * T₁ : ℕ) : ℝ≥0∞),
        add_assoc ((F * T₁ : ℕ) : ℝ≥0∞)]
      refine add_le_add le_rfl (iSup₂_le fun y hy =>
        iSup₂_le fun u ⟨hub, hur, hum⟩ =>
          ((rMulti_cond_rSim hf hw₂ cond hub (hfr_of (hQfr y hy) hur) hur hbody.seq_right).2.1
            N).trans ?_)
      rw [Cslib.Probability.PMF.tsum_pure_mul, add_assoc (sC : ℝ≥0∞), add_assoc (sC : ℝ≥0∞)]
      refine add_le_add le_rfl (iSup₂_le fun v ⟨_, hvb, hvr, hsy', hvm⟩ => ?_)
      rw [Nat.add_assoc, add_assoc (1 : ℝ≥0∞)]
      exact (supExpectedStepsWithin_le_of_const fun _ => stepRandResizable_jump hback).trans
        (add_le_add le_rfl ((ihl y hy v hvb hvr hsy' hpc).2.1 N |>.trans (add_le_add le_rfl
          (iSup₂_le fun z hz => iSup₂_le fun w ⟨hwb, hwr, hwm⟩ => le_iSup₂_of_le z hz
            (le_iSup₂_of_le w ⟨hwb, hwr, fun j hj =>
              (hwm j hj).trans ((hvm j hj).trans (hum j hj))⟩ le_rfl))))),
    fun E hE => (le_iInf₂ fun y hy => le_iInf₂ fun u ⟨hub, hur, hum⟩ => by
      have hhc := (rMulti_cond_rSim hf hw₂ cond hub
          (hfr_of (hQfr y hy) hur) hur hbody.seq_right).2.2 E hE
      rw [Cslib.Probability.PMF.tsum_pure_mul] at hhc
      exact (le_iInf₂ fun v ⟨_, hvb, hvr, hsy', hvm⟩ => by
        rw [Nat.add_assoc]
        exact ((le_iInf₂ fun z hz => le_iInf₂ fun w ⟨hwb, hwr, hwm⟩ =>
            iInf₂_le_of_le z hz (iInf₂_le w
          ⟨hwb, hwr, fun j hj => (hwm j hj).trans ((hvm j hj).trans (hum j hj))⟩)).trans
          ((ihl y hy v hvb hvr hsy' hpc).2.2 E hE)).trans
          (haltedReachSet_le_of_const (s := ⟨k + _, v⟩) (s₁ := ⟨pc, v⟩)
            fun _ => stepRandResizable_jump (s := ⟨k + _, v⟩) hback)).trans hhc).trans
      ((hhb E hE).trans (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨k, x⟩) hstep))⟩

private theorem rMultiPred_atom {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n T₀ : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c₀ : RCode (wordBasis isExact) r} {x₀ : RData r} {P₀ : RData r → Prop}
    (hrf : IsRandFreeR c₀) (hmb : rMaxConstBits c₀ ≤ maxBits)
    (heq : compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c₀ =
      compileRCodeMulti isExact (oversampleCap C a) c₀)
    (hd : RDemonicExec w₁ S_peak c₀ x₀ T₀ P₀) (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f)) :
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c₀).rename f)
      x P₀ ((randMultiStepFactor C a maxBits * T₀ : ℕ) : ℝ≥0∞) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  rw [heq]
  have hmul : multiStepFactor cap (rMaxConstBits c₀) * T₀ ≤ F * T₀ :=
    Nat.mul_le_mul_right T₀
      ((show multiStepFactor cap (rMaxConstBits c₀) ≤ multiStepFactor cap maxBits by
        dsimp [multiStepFactor]
        nlinarith).trans hFop)
  have hren : RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      ((compileRCodeMulti isExact cap c₀).rename f) x (F * T₀)
      (fun v => ∃ y, P₀ y ∧ v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j) :=
    ((compileRCodeMulti_exec hw₂ (cap_mul_le hC) hfitEnd hrf hr hd).rename hf).mono hmul <| by
      rintro v ⟨u, ⟨y, hpy, hry, hmu⟩, hv⟩
      subst hv
      exact ⟨y, hpy, hry.tgt_bounded.extend hf hxb, by rwa [RData.comap_extend hf], hmu⟩
  exact fun {p pc} hp => rSimPred_of_demonic (Rel := fun y v => v.Bounded w₂ ∧
    RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j) (P := P₀) hren hp

private theorem rMultiPred_seq {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n T₁ T₂ : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n}
    (c₁ c₂ : RCode (wordBasis isExact) r) {Q₀ P₀ : RData r → Prop} {x : RData n}
    (h₁ : RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c₁).rename f)
      x Q₀ ((randMultiStepFactor C a maxBits * T₁ : ℕ) : ℝ≥0∞))
    (h₂ : ∀ y, Q₀ y → ∀ u, u.Bounded w₂ →
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (u.comap f) →
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun z v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c₂).rename f)
        u P₀ ((randMultiStepFactor C a maxBits * T₂ : ℕ) : ℝ≥0∞)) :
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (.seq c₁ c₂)).rename f)
      x P₀ ((randMultiStepFactor C a maxBits * (T₁ + T₂) : ℕ) : ℝ≥0∞) := by
  intro p pc hpc
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  rw [compileRCodeMultiWithRand_seq, RCode.rename] at hpc ⊢
  obtain ⟨hs₁, he₁, hh₁⟩ := h₁ hpc.append_left
  let tr (u v : RData n) (z : RData r) (hum : ∀ j < base, u.mem j = x.mem j)
      (hvb : v.Bounded w₂) (hvr : RMultiRel r D base w₁ w₂ z (v.comap f))
      (hvm : ∀ j < base, v.mem j = u.mem j) :
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ z (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j :=
    ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩
  refine ⟨fun T_hor hct => hs₁ T_hor fun y hy u ⟨hub, hur, hum⟩ =>
      (h₂ y hy u hub hur hpc.seq_right).1 T_hor fun z hz v ⟨hvb, hvr, hvm⟩ => by
        simpa [RCode.size, Nat.add_assoc] using hct z hz v (tr u v z hum hvb hvr hvm),
    fun N => (he₁ N).trans <| by
      have hlift : (⨆ y, ⨆ (_ : Q₀ y), ⨆ u, ⨆ (_ : u.Bounded w₂ ∧
          RMultiRel r D base w₁ w₂ y (u.comap f) ∧ ∀ j < base, u.mem j = x.mem j),
          supExpectedStepsWithin w₂ p N (.running ⟨pc + ((compileRCodeMultiWithRand isExact cap
            (rMultiRand C a) c₁).rename f).size, u⟩)) ≤ ((F * T₂ : ℕ) : ℝ≥0∞) +
          ⨆ z, ⨆ (_ : P₀ z), ⨆ v, ⨆ (_ : v.Bounded w₂ ∧
            RMultiRel r D base w₁ w₂ z (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.seq
              ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c₁).rename f)
              ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c₂).rename f)).size, v⟩) :=
        iSup₂_le fun y hy => iSup₂_le fun u ⟨hub, hur, hum⟩ =>
          (h₂ y hy u hub hur hpc.seq_right).2.1 N |>.trans
            (add_le_add le_rfl (iSup₂_le fun z hz => iSup₂_le fun v ⟨hvb, hvr, hvm⟩ =>
              le_iSup₂_of_le (α := ℝ≥0∞) z hz (le_iSup₂_of_le (α := ℝ≥0∞) v
                (tr u v z hum hvb hvr hvm) (by rw [RCode.size, Nat.add_assoc]))))
      exact (add_le_add le_rfl hlift).trans_eq (by push_cast; ring),
    fun E hE => (le_iInf₂ fun y hy => le_iInf₂ fun u ⟨hub, hur, hum⟩ =>
      le_trans (le_iInf₂ fun z hz => le_iInf₂ fun v ⟨hvb, hvr, hvm⟩ =>
        iInf₂_le_of_le z hz (iInf₂_le_of_le v (tr u v z hum hvb hvr hvm)
          (by simp only [RCode.size, Nat.add_assoc, le_rfl])))
        ((h₂ y hy u hub hur hpc.seq_right).2.2 E hE)).trans (hh₁ E hE)⟩

private theorem rMultiPred_loopExit {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n}
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r)
    {x₀ : RData r} {P₀ : RData r → Prop} (hL : x₀.frontier ≤ S_peak)
    (hc : if isU then cond.Holds x₀.toData else ¬cond.Holds x₀.toData) (hp_y : P₀ x₀)
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f))
    (hsy : RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f)) :
    let D := 3 * oversampleCap C a
    let k := if isU then 1 else 2
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((rMultiLoopCode C a isU cond body).rename f) x P₀
      ((randMultiStepFactor C a maxBits * k - (6 * D + 5) : ℕ) : ℝ≥0∞) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  have hfr : x.frontier ≤ base + packedWords S_peak w₁ w₂ :=
    hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hL le_rfl) base
  let P_out (v : RData n) : Prop :=
    ∃ y, P₀ y ∧ v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
      ∀ j < base, v.mem j = x.mem j
  cases isU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact fun {p pc} hp => rSimPred_of_demonic ((RDemonicExec.loop_exit
      (c := (Cond.eq (Fin.castAdd 1 (multiCondReg r D)) (Fin.castAdd 1 (multiOneReg r D))).rename f)
      (P := P_out) hfr (by
        change x.regs _ ≠ x.regs _
        exact fun he => mt hsy.2.mp hc (he.trans hsy.1))
      ⟨x₀, hp_y, hxb, hr, fun _ _ => rfl⟩).mono (show 2 ≤ F * 2 - sC by omega) fun _ h => h) hp
  | true =>
    simp only [↓reduceIte] at hc ⊢
    exact fun {p pc} hp => rSimPred_of_demonic ((RDemonicExec.loopUntil_exit
      (c := (Cond.eq (Fin.castAdd 1 (multiCondReg r D)) (Fin.castAdd 1 (multiOneReg r D))).rename f)
      (P := P_out) hfr (by
        change x.regs _ = x.regs _
        exact (hsy.2.mpr hc).trans hsy.1.symm)
      ⟨x₀, hp_y, hxb, hr, fun _ _ => rfl⟩).mono (show 1 ≤ F * 1 - sC by omega) fun _ h => h) hp

private theorem rMulti_rSimPred {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} (hbits : rMaxConstBits c ≤ maxBits)
    {src : RData r} {T : ℕ} {P : RData r → Prop} (h : RDemonicExec w₁ S_peak c src T P) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let Lp := base + packedWords S_peak w₁ w₂
    let F := randMultiStepFactor C a maxBits
    let sC := 6 * D + 5
    let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
      RSimPred w₂ Lp (Rel x.mem) ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename
        f)
        x P ((F * T : ℕ) : ℝ≥0∞)) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
        RMultiLoopSynced r D cond src (x.comap f) →
        RSimPred w₂ Lp (Rel x.mem) ((rMultiLoopCode C a isU cond body).rename f)
          x P ((F * T - sC : ℕ) : ℝ≥0∞)) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set Lp := base + packedWords S_peak w₁ w₂
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  have hFrand : multiRandExpectedSteps C a ≤ F := le_max_right _ _
  have hfr_of {y : RData r} {u : RData n} (hy : y.frontier ≤ S_peak)
      (hru : RMultiRel r D base w₁ w₂ y (u.comap f)) : u.frontier ≤ Lp :=
    hru.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hy le_rfl) base
  induction h with
  | skip hL hp =>
    refine ⟨fun x hxb hr => by
      rw [compileRCodeMultiWithRand_skip, RCode.rename]
      exact rSimPred_of_demonic (.skip (hfr_of hL hr) ⟨_, hp, hxb, hr, fun _ _ => rfl⟩),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @op o x₀ y₀ P₀ hL he hp =>
    exact ⟨rMultiPred_atom hf hw₂ hC hfitEnd trivial hbits
      (compileRCodeMultiWithRand_op _ _ _ _) (.op hL he hp),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @grow dst x₀ P₀ hL hfit hp =>
    exact ⟨rMultiPred_atom hf hw₂ hC hfitEnd trivial (Nat.zero_le _)
      (compileRCodeMultiWithRand_grow _ _ _ _) (.grow hL hfit hp),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @shrink x₀ P₀ hL hk hp =>
    exact ⟨rMultiPred_atom hf hw₂ hC hfitEnd trivial (Nat.zero_le _)
      (compileRCodeMultiWithRand_shrink _ _ _) (.shrink hL hk hp),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @rand d s x₀ P₀ hL hfit hp =>
    refine ⟨fun x hxb hr => by
      rw [compileRCodeMultiWithRand_rand, Nat.mul_one]
      exact rSim_to_rSimPred (rSim_mono
        (rMulti_rand_rSim hf hw₂ ha hC d s hxb (hfr_of hL hr) hr) (by exact_mod_cast hFrand)
        fun _ _ _ h => h) fun y hy => by
          supp_cases hy with ⟨k, _, rfl⟩
          exact hp k.val (Nat.le_of_lt_succ k.isLt),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @seq c₁ c₂ _ _ _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨fun x hxb hr => rMultiPred_seq c₁ c₂
      ((ih₁ (le_trans (le_max_left _ _) hbits)).1 x hxb hr)
      fun y hy => (ih₂ y hy (le_trans (le_max_right _ _) hbits)).1,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @branch_pos cond pos neg _ _ _ hc hb ih =>
    exact ⟨rMultiPred_branch hf hw₂ true cond pos neg hb.frontier_le hc
      (ih (le_trans (le_max_left _ _) hbits)).1, fun u _ _ heq => by cases u <;> cases heq⟩
  | @branch_neg cond pos neg _ _ _ hc hb ih =>
    exact ⟨rMultiPred_branch hf hw₂ false cond pos neg hb.frontier_le hc
      (ih (le_trans (le_max_right _ _) hbits)).1, fun u _ _ heq => by cases u <;> cases heq⟩
  | @loop_exit cond body x₀ P₀ hL hc hp_y =>
    have hin := rMultiPred_loopExit (C := C) (a := a) (base := base) (w₁ := w₁) (w₂ := w₂)
      (maxBits := maxBits) (f := f) false cond body hL hc hp_y
    exact ⟨rMultiPred_loopPre hf hw₂ false cond body hL (by omega) hin, by
      rintro ⟨⟩ _ _ heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hin
      · cases heq⟩
  | @loopUntil_exit cond body x₀ P₀ hL hc hp_y =>
    have hin := rMultiPred_loopExit (C := C) (a := a) (base := base) (w₁ := w₁) (w₂ := w₂)
      (maxBits := maxBits) (f := f) true cond body hL hc hp_y
    exact ⟨rMultiPred_loopPre hf hw₂ true cond body hL (by omega) hin, by
      rintro ⟨⟩ _ _ heq
      · cases heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hin⟩
  | @loop_iter cond body _ _ _ _ _ hc hb hl ihb ihl =>
    have hin := rMultiPred_loopIter hf hw₂ false cond body hb.frontier_le
      (fun y hy => (hl y hy).frontier_le) hc (ihb hbits).1 fun y hy =>
        (ihl y hy hbits).2 false cond body rfl
    exact ⟨rMultiPred_loopPre hf hw₂ false cond body hb.frontier_le (by omega) hin, by
      rintro ⟨⟩ _ _ heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hin
      · cases heq⟩
  | @loopUntil_iter cond body _ _ _ _ _ hc hb hl ihb ihl =>
    have hin := rMultiPred_loopIter hf hw₂ true cond body hb.frontier_le
      (fun y hy => (hl y hy).frontier_le) hc (ihb hbits).1 fun y hy =>
        (ihl y hy hbits).2 true cond body rfl
    exact ⟨rMultiPred_loopPre hf hw₂ true cond body hb.frontier_le (by omega) hin, by
      rintro ⟨⟩ _ _ heq
      · cases heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hin⟩
  | @mono c₀ x₀ T₁' T₂' Q' P' _ hT hPQ ih =>
    have hmp {s : ℕ} {c' : RCode .exact n} {x : RData n}
        (hm : RSimPred w₂ Lp (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j) c' x Q' ((F * T₁' - s : ℕ) : ℝ≥0∞)) :
        RSimPred w₂ Lp (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j) c' x P' ((F * T₂' - s : ℕ) : ℝ≥0∞) := fun hp => by
      obtain ⟨hs, he, hh⟩ := hm hp
      exact ⟨fun T_hor hct => hs T_hor fun y hy => hct y (hPQ y hy),
        fun N => (he N).trans (add_le_add (by
          exact_mod_cast Nat.sub_le_sub_right (Nat.mul_le_mul_left F hT) s)
          (iSup₂_le fun y hy => le_iSup₂_of_le y (hPQ y hy) le_rfl)),
        fun E hE => (le_iInf₂ fun y hy => iInf₂_le_of_le y (hPQ y hy) le_rfl).trans (hh E hE)⟩
    exact ⟨fun x hxb hr => hmp (s := 0) ((ih hbits).1 x hxb hr),
      fun isU cond body heq x hxb hr hsy =>
        hmp (s := sC) ((ih hbits).2 isU cond body heq x hxb hr hsy)⟩

private theorem rSingleRel_set {r base w₁ w₂ : ℕ} (hle : w₁ ≤ w₂) {d s : Fin r}
    {x₀ : RData r} {t : RData (rSingleRegs r)} (hr : RSingleRel r base w₁ w₂ x₀ t)
    (hfit : Fits w₁ (x₀.regs s)) (v : ℕ) (hv : v ≤ x₀.regs s) :
    RSingleRel r base w₁ w₂ (x₀.set d v) (t.set (Fin.castAdd 3 (singleReg r d)) v) := by
  have hv1 : Fits w₁ v := hfit.of_le hv
  refine ⟨hr.src_bounded.set hv1, hr.tgt_bounded.set (hv1.mono hle), ?_, hr.frontier_eq, ?_⟩
  · have hcm : (t.set (Fin.castAdd 3 (singleReg r d)) v).toData.comap (Fin.castAdd 3) =
        (t.toData.comap (Fin.castAdd 3)).set (singleReg r d) v := by
      ext i
      · change Function.update t.regs (Fin.castAdd 3 (singleReg r d)) v (Fin.castAdd 3 i) =
          Function.update (fun j => t.regs (Fin.castAdd 3 j)) (singleReg r d) v i
        rcases eq_or_ne i (singleReg r d) with rfl | hne
        · simp
        · rw [Function.update_of_ne hne, Function.update_of_ne fun he =>
            hne (Fin.castAdd_injective _ _ he)]
      · rfl
    rw [hcm]
    exact singleRel_set hle hr.data_rel d hv1
  · change Function.update t.regs _ v (rSingleSizeReg r) = x₀.frontier
    rw [Function.update_of_ne fun he => by
      have := congrArg Fin.val he
      simp [singleReg, singleRegs] at this
      omega]
    exact hr.size_eq

private theorem rSingle_cond_iff {r base w₁ w₂ n : ℕ} {f : Fin (rSingleRegs r) → Fin n}
    (cond : Cond r) {y : RData r} {u : RData n} (hru : RSingleRel r base w₁ w₂ y (u.comap f)) :
    ((cond.rename (Fin.castAdd 3 ∘ singleReg r)).rename f).Holds u.toData ↔ cond.Holds y.toData :=
      by
  have hre (i : Fin r) : u.toData.regs (f (Fin.castAdd 3 (singleReg r i))) = y.toData.regs i :=
    hru.data_rel.reg_eq i
  cases cond <;> simp only [Cond.rename, Cond.Holds, Function.comp_apply, hre]

private theorem rSingle_of_demonic {isExact : Bool} {r base L_pk S_out k w₁ w₂ n : ℕ}
    {f : Fin (rSingleRegs r) → Fin n} (hf : f.Injective) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hSo : L_pk ≤ S_out) (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    {c₀ : RCode (wordBasis isExact) r} {x₀ y₀ : RData r}
    (hd : RDemonicExec w₁ L_pk c₀ x₀ k (· = y₀)) {x : RData n} (hxb : x.Bounded w₂)
    (hr : RSingleRel r base w₁ w₂ x₀ (x.comap f)) :
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c₀).rename f) x (PMF.pure y₀)
      (rSingleStepFactor * (k : ℝ≥0∞)) := by
  have hSo' : base + packedWords L_pk w₁ w₂ ≤ base + packedWords S_out w₁ w₂ :=
    Nat.add_le_add_left (packedWords_mono hSo le_rfl) base
  have hex := compileRCodeSingleWithRand_exec (rSingleRandCode r) hw₂ hle (hfitO.of_le hSo')
    (fun _ d s x₁ t₁ Q hrt hx₁ hfit₁ hQ => by
      dsimp only [rSingleRandCode]
      have hfr1 : t₁.frontier ≤ base + packedWords L_pk w₁ w₂ :=
        hrt.frontier_eq.trans_le (Nat.add_le_add_left (packedWords_mono hx₁ le_rfl) base)
      have hreg1 : t₁.regs (Fin.castAdd 3 (singleReg r s)) = x₁.regs s := hrt.data_rel.reg_eq s
      exact (RDemonicExec.rand hfr1 (hreg1 ▸ hfit₁.mono hle) fun v hv =>
        ⟨x₁.set d v, hQ v (hreg1 ▸ hv), rSingleRel_set hle hrt hfit₁ v (hreg1 ▸ hv),
          fun _ _ => rfl⟩).mono (by norm_num [rSingleStepFactor]) fun _ h => h) hr hd
  have hs : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c₀).rename f) x (PMF.pure y₀)
      ((rSingleStepFactor * k : ℕ) : ℝ≥0∞) :=
    rSim_of_demonic (((hex.mono_peak hSo').rename hf).mono le_rfl <| by
      rintro v ⟨u, ⟨_, rfl, hry, hmu⟩, hv⟩
      subst hv
      exact ⟨hry.tgt_bounded.extend hf hxb, by rwa [RData.comap_extend hf], hmu⟩)
  exact fun {p pc} hp => by simpa only [Nat.cast_mul] using hs hp

private theorem rSingle_loopIter {isExact : Bool} {r base S_out w₁ w₂ n : ℕ}
    {f : Fin (rSingleRegs r) → Fin n} (isU : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) {x₀ : RData r} {μ₁ : PMF (RData r)}
    {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞}
    (hx₀ : x₀.frontier ≤ S_out) (hpost : ∀ y ∈ μ₁.support, y.frontier ≤ S_out)
    (hc : if isU then ¬cond.Holds x₀.toData else cond.Holds x₀.toData)
    {x : RData n} (hr : RSingleRel r base w₁ w₂ x₀ (x.comap f))
    (hb : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) body).rename f) x μ₁
      (rSingleStepFactor * T₁))
    (hl : ∀ y ∈ μ₁.support, ∀ u, u.Bounded w₂ → RSingleRel r base w₁ w₂ y (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun z v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ z (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeSingleWithRand isExact (rSingleRandCode r)
          (if isU then .loopUntil cond body else .loop cond body)).rename f) u (μ₂ y)
        (rSingleStepFactor * T₂ y)) :
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r)
        (if isU then .loopUntil cond body else .loop cond body)).rename f) x (μ₁.bind μ₂)
      (rSingleStepFactor * (T₁ + 2 + ∑' y, μ₁ y * T₂ y)) := by
  have hent : ((compileRCodeSingleWithRand isExact (rSingleRandCode r)
      (if isU then .loopUntil cond body else .loop cond body)).rename f).Enters x
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) body).rename f) := by
    cases isU with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, compileRCodeSingleWithRand_loop,
        RCode.rename] at hc ⊢
      exact .loop ((rSingle_cond_iff cond hr).mpr hc)
    | true =>
      simp only [↓reduceIte, compileRCodeSingleWithRand_loopUntil, RCode.rename] at hc ⊢
      exact .loopUntil (mt (rSingle_cond_iff cond hr).mp hc)
  exact fun {p pc} hp => rSim_mono (rSim_loop_enter
    (hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base) hent
    (fun y hy u ⟨_, hur, _⟩ =>
      hur.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hpost y hy) le_rfl) base)
    hb fun y hy u ⟨hub, hur, hum⟩ =>
      rSim_mono (hl y hy u hub hur) le_rfl fun _ _ _ ⟨hvb, hvr, hvm⟩ =>
        ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩)
    (by
      rw [mul_add, mul_add, ← ENNReal.tsum_mul_left]
      exact add_le_add (add_le_add le_rfl (by norm_num [rSingleStepFactor]))
        (tsum_le_tsum fun _ => by rw [mul_left_comm]))
    (fun _ _ _ h => h) hp

private theorem rSingle_rSim {isExact : Bool} {r base S_peak w₁ w₂ n : ℕ}
    {f : Fin (rSingleRegs r) → Fin n} (hf : f.Injective) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞} (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let Lp := base + packedWords S_peak w₁ w₂
    let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    ∀ x, x.Bounded w₂ → RSingleRel r base w₁ w₂ src (x.comap f) →
      RSim w₂ Lp (Rel x.mem) ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename f)
        x μ (rSingleStepFactor * T) := by
  have hfr_of {S' : ℕ} {y : RData r} {u : RData n} (hy : y.frontier ≤ S')
      (hru : RSingleRel r base w₁ w₂ y (u.comap f)) : u.frontier ≤ base + packedWords S' w₁ w₂ :=
    hru.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hy le_rfl) base
  suffices hgen : ∀ (S_out : ℕ), S_peak ≤ S_out → Fits w₂ (base + packedWords S_out w₁ w₂) →
      ∀ x, x.Bounded w₂ → RSingleRel r base w₁ w₂ src (x.comap f) →
        RSim w₂ (base + packedWords S_out w₁ w₂)
          (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
            ∀ j < base, v.mem j = x.mem j)
          ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename f) x μ
          (rSingleStepFactor * T) from
    hgen S_peak le_rfl hfitEnd
  clear hfitEnd
  induction h with
  | of_demonicExec hd =>
    exact fun _ hSo hfitO _ hxb hr => rSingle_of_demonic hf hw₂ hle hSo hfitO hd hxb hr
  | @rand _ d s x₀ hL hfit =>
    intro S_out hSo _ x hxb hr
    rw [compileRCodeSingleWithRand_rand, rSingleRandCode, RCode.rename]
    have hreg : x.regs (f (Fin.castAdd 3 (singleReg r s))) = x₀.regs s := hr.data_rel.reg_eq s
    intro p pc hp
    refine rSim_rand_step (d := d) (s := s) (d' := f (Fin.castAdd 3 (singleReg r d)))
      (s' := f (Fin.castAdd 3 (singleReg r s))) (T := (rSingleStepFactor : ℝ≥0∞) * 1)
      (Rel := fun y v => v.Bounded w₂ ∧
        RSingleRel r base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j)
      (hfr_of (hL.trans hSo) hr) hreg (hreg ▸ hfit.mono hle)
      (by norm_num [rSingleStepFactor]) (fun k => ?_) hp
    refine ⟨hxb.set ((hfit.of_le (Nat.le_of_lt_succ k.isLt)).mono hle), ?_, fun _ _ => rfl⟩
    have hcm : (x.set (f (Fin.castAdd 3 (singleReg r d))) k.val).comap f =
        (x.comap f).set (Fin.castAdd 3 (singleReg r d)) k.val := by
      ext i
      · simp [RData.comap, RData.set, Function.update, hf.eq_iff]
      · rfl
      · rfl
    rw [hcm]
    exact rSingleRel_set hle hr hfit k.val (Nat.le_of_lt_succ k.isLt)
  | mono _ hT ih =>
    intro S_out hSo hfitO x hxb hr
    exact rSim_mono (ih S_out hSo hfitO x hxb hr) (mul_le_mul_right hT _) fun _ _ _ h => h
  | mono_peak hL _ ih =>
    intro S_out hSo hfitO
    exact ih S_out (hL.trans hSo) hfitO
  | @seq _ _ _ _ μ₁ _ _ T₂ _ _ ih₁ ih₂ =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_seq, RCode.rename]
    refine rSim_mono (rSim_seq (ih₁ S_out hSo hfitO x hxb hr) fun y hy u ⟨hub, hur, hum⟩ =>
      rSim_mono (ih₂ y hy S_out hSo hfitO u hub hur) le_rfl
        fun _ _ _ ⟨hvb, hvr, hvm⟩ => ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩)
      (le_of_eq (by
        rw [mul_add, ← ENNReal.tsum_mul_left]
        exact congrArg _ (tsum_congr fun y => mul_left_comm _ _ _)))
      fun _ _ _ h => h
  | branch_pos hc hb ih =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_branch, RCode.rename]
    exact rSim_mono (rSim_branch_pos (hfr_of (hb.frontier_le.trans hSo) hr)
        ((rSingle_cond_iff _ hr).mpr hc) (ih S_out hSo hfitO x hxb hr))
      (by rw [mul_add, mul_one]; exact add_le_add le_rfl (by norm_num [rSingleStepFactor]))
      fun _ _ _ h => h
  | branch_neg hc hb ih =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_branch, RCode.rename]
    exact rSim_mono (rSim_branch_neg (hfr_of (hb.frontier_le.trans hSo) hr)
        (mt (rSingle_cond_iff _ hr).mp hc) (ih S_out hSo hfitO x hxb hr))
      (by rw [mul_add]; exact add_le_add le_rfl (by norm_num [rSingleStepFactor])) fun _ _ _ h => h
  | @loop_iter _ cond body _ _ _ _ _ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO x hxb hr => rSingle_loopIter false cond body
      (hb.frontier_le.trans hSo) (fun y hy => (hl y hy).frontier_le.trans hSo) hc hr
      (ihb S_out hSo hfitO x hxb hr) fun y hy => ihl y hy S_out hSo hfitO
  | @loopUntil_iter _ cond body _ _ _ _ _ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO x hxb hr => rSingle_loopIter true cond body
      (hb.frontier_le.trans hSo) (fun y hy => (hl y hy).frontier_le.trans hSo) hc hr
      (ihb S_out hSo hfitO x hxb hr) fun y hy => ihl y hy S_out hSo hfitO
  | @loop_geometric L_pk cond body I Q μ_body T_body B_body p_exit x₁ hp_pos hp_top hb hB hinv
      hp_exit hfr hx ihb =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_loop, RCode.rename]
    refine rSim_mono (rSim_loop_geometric hp_pos hp_top
      (RelS := fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        (∀ j < base, v.mem j = x.mem j) ∧ y.frontier ≤ L_pk)
      (fun z u ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, hfr_of (h4.trans hSo) h2, rSingle_cond_iff _ h2⟩)
      hinv hp_exit
      (fun z hi hc u ⟨hub, hur, hum, _⟩ => rSim_mono (ihb z hi hc S_out hSo hfitO u hub hur)
        (mul_le_mul_right (hB z hi hc) _) fun y hy v ⟨hvb, hvr, hvm⟩ =>
          ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj), (hb z hi hc).post_frontier_le y hy⟩)
      hx ⟨hxb, hr, fun _ _ => rfl, hx.elim (fun ⟨hc, hi⟩ => (hb _ hi hc).frontier_le)
        (fun ⟨hc, hq⟩ => hfr _ hc hq)⟩) ?_ fun _ _ _ h => h
    simp_rw [ENNReal.div_eq_inv_mul, mul_add]
    refine add_le_add (add_le_add (le_of_eq (by ac_rfl)) ?_) (by norm_num [rSingleStepFactor])
    rw [mul_left_comm]
    exact mul_le_mul_right (by norm_num [rSingleStepFactor]) _

private theorem rMulti_bodyCond {isExact : Bool} {C a r base S_out w₁ w₂ n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (cond : Cond r) (body : RCode (wordBasis isExact) r) {x : RData n} {μ₁ : PMF (RData r)}
    {T₁ : ℝ≥0∞} {mem₀ : ℕ → ℕ} (hmem : ∀ j < base, x.mem j = mem₀ j)
    (hpost : ∀ y ∈ μ₁.support, y.frontier ≤ S_out)
    (hb : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f) x μ₁
        T₁) :
    let D := 3 * oversampleCap C a
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        RMultiLoopSynced r D cond y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j)
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f))
      x μ₁ (T₁ + (6 * D + 5 : ℕ)) := by
  let D := 3 * oversampleCap C a
  have hst : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        RMultiLoopSynced r D cond y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j)
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f))
      x (μ₁.bind PMF.pure) (T₁ + ∑' y, μ₁ y * (6 * D + 5 : ℕ)) :=
    rSim_seq hb fun y hy v ⟨hvb, hvr, hvm⟩ =>
      rSim_mono (rMulti_cond_rSim hf hw₂ cond hvb
        (hvr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hpost y hy) le_rfl) base) hvr)
        le_rfl fun _ _ w ⟨hw_eq, hwb, hwr, hws, hwm⟩ =>
          hw_eq ▸ ⟨hwb, hwr, hws, fun j hj => (hwm j hj).trans ((hvm j hj).trans (hmem j hj))⟩
  rw [PMF.bind_pure, ENNReal.tsum_mul_right, μ₁.tsum_coe, one_mul] at hst
  exact fun {p pc} hp => hst hp

private theorem rMulti_branch {isExact : Bool} {C a r base S_out w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (takePos : Bool) (cond : Cond r) (pos neg : RCode (wordBasis isExact) r) {x₀ : RData r}
    {μb : PMF (RData r)} {Tb : ℝ≥0∞} (hx₀ : x₀.frontier ≤ S_out)
    (hc : if takePos then cond.Holds x₀.toData else ¬cond.Holds x₀.toData)
    (ih : ∀ u, u.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
          (if takePos then pos else neg)).rename f) u μb
            ((randMultiStepFactor C a maxBits : ℝ≥0∞) * Tb))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f)) :
    let step : ℝ≥0∞ := if takePos then 1 else 2
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (.branch cond pos neg)).rename f) x μb
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * (Tb + step)) :=
    fun {p pc} hp => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ F := by exact_mod_cast randMultiStepFactor_ge_cond C a maxBits
  rw [compileRCodeMultiWithRand_branch, RCode.rename, RCode.rename] at hp ⊢
  dsimp only [Cond.rename] at hp ⊢
  let step : ℝ≥0∞ := if takePos then 1 else 2
  have hseq : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base,
        v.mem j = x.mem j)
      (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f |>.seq
        (.branch (.eq (f (Fin.castAdd 1 (multiCondReg r D))) (f (Fin.castAdd 1 (multiOneReg r D))))
          ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) pos).rename f)
          ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) neg).rename f)))
      x ((PMF.pure x₀).bind fun _ => μb) ((sC : ℝ≥0∞) + ∑' _,
        (PMF.pure x₀) _ * ((F : ℝ≥0∞) * Tb + step)) :=
    rSim_seq (rMulti_cond_rSim hf hw₂ cond hxb
      (hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base) hr)
      fun _ _ u ⟨hu_eq, hub, hur, ⟨hone, hcond⟩, hum⟩ {p' pc'} hp' => by
        subst hu_eq
        have hfr_u := hur.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base
        cases takePos with
        | true =>
          dsimp only [↓reduceIte, step] at hc ⊢
          exact rSim_mono (rSim_branch_pos
              (neg := (compileRCodeMultiWithRand isExact (oversampleCap C a)
            (rMultiRand C a) neg).rename f) hfr_u
            (by change u.regs _ = u.regs _; exact (hcond.mpr hc).trans hone.symm) (ih u hub hur))
            le_rfl (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj => (h3 j hj).trans (hum j hj)⟩) hp'
        | false =>
          dsimp only [Bool.false_eq_true, ↓reduceIte, step] at hc ⊢
          exact rSim_mono (rSim_branch_neg
              (pos := (compileRCodeMultiWithRand isExact (oversampleCap C a)
            (rMultiRand C a) pos).rename f) hfr_u
            (by change u.regs _ ≠ u.regs _; exact fun he => mt hcond.mp hc (he.trans hone))
              (ih u hub hur))
            le_rfl (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj => (h3 j hj).trans (hum j hj)⟩) hp'
  rw [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul] at hseq
  refine rSim_mono hseq ?_ (fun _ _ _ h => h) hp
  rw [mul_add, ← add_assoc, add_comm (sC : ℝ≥0∞), add_assoc]
  refine add_le_add le_rfl ?_
  cases takePos with
  | true =>
    simp only [↓reduceIte, mul_one]
    exact (add_le_add le_rfl one_le_two).trans hFcond
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hFcond.trans (by rw [← one_add_one_eq_two, mul_add, mul_one]; exact le_self_add)

private theorem rMulti_loopIter {isExact : Bool} {C a r base S_out w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r) {x₀ : RData r}
    {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞}
    (hx₀ : x₀.frontier ≤ S_out) (hpost : ∀ y ∈ μ₁.support, y.frontier ≤ S_out)
    (hc : if isU then ¬cond.Holds x₀.toData else cond.Holds x₀.toData)
    (ihb : ∀ x, x.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f)
        x μ₁ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₁))
    (ihl : ∀ y ∈ μ₁.support, ∀ u, u.Bounded w₂ →
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (u.comap f) →
      RMultiLoopSynced r (3 * oversampleCap C a) cond y (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun z v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((rMultiLoopCode C a isU cond body).rename f) u (μ₂ y)
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₂ y - (6 * (3 * oversampleCap C a) + 5 : ℕ)))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f))
    (hsy : RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f)) :
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((rMultiLoopCode C a isU cond body).rename f) x (μ₁.bind μ₂)
      ((randMultiStepFactor C a maxBits : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) -
        (6 * (3 * oversampleCap C a) + 5 : ℕ)) := fun {p pc} hp => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hstep : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        RMultiLoopSynced r D cond y (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j)
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f))
      x μ₁ ((F : ℝ≥0∞) * T₁ + (6 * D + 5 : ℕ)) :=
    rMulti_bodyCond hf hw₂ cond body (fun _ _ => rfl) hpost (ihb x hxb hr)
  have hent : ((rMultiLoopCode C a isU cond body).rename f).Enters x
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f)) := by
    cases isU with
    | false => exact .loop ((hsy.2.mpr hc).trans hsy.1.symm)
    | true => exact .loopUntil (fun he => mt hsy.2.mp hc (he.trans hsy.1))
  refine rSim_mono (rSim_loop_enter
    (hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base) hent
    (fun y hy u ⟨_, hur, _, _⟩ => hur.frontier_eq ▸ Nat.add_le_add_left
      (packedWords_mono (hpost y hy) le_rfl) base)
    hstep fun y hy u ⟨hub, hur, hsy', hum⟩ => rSim_mono (ihl y hy u hub hur hsy') le_rfl
      fun _ _ v ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj => (h3 j hj).trans (hum j hj)⟩) ?_
    (fun _ _ _ h => h) hp
  refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
  simp only [mul_add, ← ENNReal.tsum_mul_left]
  have hsum : (∑' y, μ₁ y * ((F : ℝ≥0∞) * T₂ y - sC)) ≤ ∑' y, (F : ℝ≥0∞) * (μ₁ y * T₂ y) :=
    tsum_le_tsum fun y => (mul_le_mul_right tsub_le_self _).trans_eq (mul_left_comm _ _ _)
  calc (F : ℝ≥0∞) * T₁ + sC + 2 + (∑' y, μ₁ y * ((F : ℝ≥0∞) * T₂ y - sC)) + sC
      ≤ (F : ℝ≥0∞) * T₁ + ((sC + 2) + sC) + ∑' y, (F : ℝ≥0∞) * (μ₁ y * T₂ y) := by
        rw [add_right_comm _ _ (sC : ℝ≥0∞)]
        refine add_le_add ?_ hsum
        rw [add_assoc ((F : ℝ≥0∞) * T₁), add_assoc ((F : ℝ≥0∞) * T₁)]
    _ ≤ (F : ℝ≥0∞) * T₁ + (F : ℝ≥0∞) * 2 + ∑' y, (F : ℝ≥0∞) * (μ₁ y * T₂ y) :=
        add_le_add (add_le_add le_rfl (by exact_mod_cast (show sC + 2 + sC ≤ F * 2 by
          have := randMultiStepFactor_ge_cond C a maxBits; omega))) le_rfl

private theorem rMulti_loopPre {isExact : Bool} {C a r base S' w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r) {x₀ : RData r}
    {μ₀ : PMF (RData r)} {T₀ : ℝ≥0∞} (hx₀ : x₀.frontier ≤ S')
    (hge : ((6 * (3 * oversampleCap C a) + 5 : ℕ) : ℝ≥0∞) ≤
      (randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀)
    (hin : ∀ x, x.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f) →
      RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f) →
      RSim w₂ (base + packedWords S' w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j)
        ((rMultiLoopCode C a isU cond body).rename f) x μ₀
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀ -
          (6 * (3 * oversampleCap C a) + 5 : ℕ))) :
    let D := 3 * oversampleCap C a
    let Lp := base + packedWords S' w₁ w₂
    let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ x₀ (x.comap f) →
      RSim w₂ Lp (Rel x.mem) ((compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) (if isU then .loopUntil cond body else .loop cond body)).rename f)
        x μ₀ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀)) ∧
    (∀ isU' cond' body',
      (if isU then RCode.loopUntil cond body else .loop cond body) =
        (if isU' then .loopUntil cond' body' else .loop cond' body') →
      ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ x₀ (x.comap f) →
        RMultiLoopSynced r D cond' x₀ (x.comap f) →
        RSim w₂ Lp (Rel x.mem) ((rMultiLoopCode C a isU' cond' body').rename f) x μ₀
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀ - (6 * D + 5 : ℕ))) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  refine ⟨fun x hxb hr {p pc} hp => ?_, fun isU' cond' body' heq => by
    cases isU <;> cases isU' <;> cases heq
    · exact hin
    · exact hin⟩
  have hceq : compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      RCode.seq ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
        (rMultiLoopCode C a isU cond body) := by
    cases isU
    · exact compileRCodeMultiWithRand_loop ..
    · exact compileRCodeMultiWithRand_loopUntil ..
  rw [hceq] at hp ⊢
  have hfr : x.frontier ≤ base + packedWords S' w₁ w₂ :=
    hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base
  have hs : RSim w₂ (base + packedWords S' w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((RCode.seq ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
        (rMultiLoopCode C a isU cond body)).rename f) x ((PMF.pure x₀).bind fun _ => μ₀)
      ((sC : ℕ) + ∑' y, (PMF.pure x₀) y * ((F : ℝ≥0∞) * T₀ - sC)) :=
    rSim_seq (rMulti_cond_rSim hf hw₂ cond hxb hfr hr)
      fun _ _ u ⟨hu_eq, hub, hur, hsy, hum⟩ => by
        subst hu_eq
        exact rSim_mono (hin u hub hur hsy) le_rfl
          fun _ _ _ ⟨hvb, hvr, hvm⟩ => ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩
  rw [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul, add_tsub_cancel_of_le hge] at hs
  exact hs hp

private theorem rMulti_loopGeometric {isExact : Bool} {C a r base L_pk S_out w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (cond : Cond r) (body : RCode (wordBasis isExact) r) {I Q : RData r → Prop}
    {μ_body : RData r → PMF (RData r)} {T_body : RData r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞}
    {x₀ : RData r} (hSo : L_pk ≤ S_out) (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hpost : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, y.frontier ≤ L_pk)
    (hB : ∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, RLoopStateInv cond I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hx : RLoopStateInv cond I Q x₀) (hfr0 : x₀.frontier ≤ L_pk)
    (ihb : ∀ z, I z → cond.Holds z.toData → ∀ u, u.Bounded w₂ →
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f)
        u (μ_body z) ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T_body z))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f))
    (hsy : RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f)) :
    let D := 3 * oversampleCap C a
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((rMultiLoopCode C a false cond body).rename f) x (loopExitRPMF cond μ_body x₀)
      ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) -
        (6 * D + 5 : ℕ)) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) := by
    exact_mod_cast randMultiStepFactor_ge_cond C a maxBits
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 :=
    hFcond.trans (by rw [← one_add_one_eq_two, mul_add, mul_one]; exact le_self_add)
  refine fun {p pc} hp => rSim_mono (rSim_loop_geometric hp_pos hp_top
    (cond' := (Cond.eq (Fin.castAdd 1 (multiCondReg r D))
      (Fin.castAdd 1 (multiOneReg r D))).rename f)
    (Rel := fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
      ∀ j < base, v.mem j = x.mem j)
    (RelS := fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
      RMultiLoopSynced r D cond y (v.comap f) ∧ (∀ j < base, v.mem j = x.mem j) ∧
      y.frontier ≤ L_pk)
    (fun z u ⟨h1, h2, ⟨ho, hc⟩, h4, h5⟩ => ⟨⟨h1, h2, h4⟩,
      h2.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (h5.trans hSo) le_rfl) base, by
        change u.regs _ = u.regs _ ↔ _
        exact ⟨fun he => hc.mp (he.trans ho), fun h => (hc.mpr h).trans ho.symm⟩⟩)
    hinv hp_exit
    (fun z hi hc u ⟨hub, hur, _, hum, _⟩ => rSim_mono
      (rMulti_bodyCond hf hw₂ cond body hum (fun y hy => (hpost z hi hc y hy).trans hSo)
        (ihb z hi hc u hub hur))
      (add_le_add (mul_le_mul_right (hB z hi hc) _) le_rfl)
      fun y hy v ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4, hpost z hi hc y hy⟩)
    hx ⟨hxb, hr, hsy, fun _ _ => rfl, hfr0⟩) ?_ (fun _ _ _ h => h) hp
  refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
  rw [mul_add (F : ℝ≥0∞), ← mul_div_assoc (F : ℝ≥0∞), mul_add (F : ℝ≥0∞)]
  calc ((F : ℝ≥0∞) * B_body + sC + 2) / p_exit + 2 + sC
      = ((F : ℝ≥0∞) * B_body + (sC + 2)) / p_exit + (sC + 2) := by ac_rfl
    _ ≤ ((F : ℝ≥0∞) * B_body + F * 2) / p_exit + F * 2 :=
        add_le_add (ENNReal.div_le_div_right (add_le_add le_rfl hF2) _) hF2

private theorem rMulti_rSim_core {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    (hbits : rMaxConstBits c ≤ maxBits) {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let Lp := base + packedWords S_peak w₁ w₂
    let F := randMultiStepFactor C a maxBits
    let sC := 6 * D + 5
    let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
      RSim w₂ Lp (Rel x.mem) ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename f)
        x μ ((F : ℝ≥0∞) * T)) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
        RMultiLoopSynced r D cond src (x.comap f) →
        RSim w₂ Lp (Rel x.mem) ((rMultiLoopCode C a isU cond body).rename f)
          x μ ((F : ℝ≥0∞) * T - sC)) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) := by
    exact_mod_cast randMultiStepFactor_ge_cond C a maxBits
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 :=
    hFcond.trans (le_mul_of_one_le_right zero_le one_le_two)
  suffices hgen : ∀ (S_out : ℕ), S_peak ≤ S_out → Fits w₂ (base + packedWords S_out w₁ w₂) →
      let Lp' := base + packedWords S_out w₁ w₂
      (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
        RSim w₂ Lp' (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
            ∀ j < base, v.mem j = x.mem j)
          ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename f)
          x μ ((F : ℝ≥0∞) * T)) ∧
      (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
        ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
          RMultiLoopSynced r D cond src (x.comap f) →
          RSim w₂ Lp' (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
              ∀ j < base, v.mem j = x.mem j)
            ((rMultiLoopCode C a isU cond body).rename f) x μ ((F : ℝ≥0∞) * T - sC)) from
    hgen S_peak le_rfl hfitEnd
  clear hfitEnd
  induction h with
  | of_demonicExec hd =>
    intro S_out hSo hfitO
    have hd' := hd.mono_peak hSo
    refine ⟨fun x hxb hr {p pc} hp => by
      simpa only [Nat.cast_mul] using
        rSimPred_to_rSim_pure ((rMulti_rSimPred hf hw₂ ha hC hfitO hbits hd').1 x hxb hr) hp,
      fun isU cond body heq x hxb hr hsy {p pc} hp => by
        simpa only [ENNReal.natCast_sub, Nat.cast_mul] using
          rSimPred_to_rSim_pure
            ((rMulti_rSimPred hf hw₂ ha hC hfitO hbits hd').2 isU cond body heq x hxb hr hsy) hp⟩
  | rand hL _ =>
    intro S_out hSo hfitO
    refine ⟨fun x hxb hr => by
      rw [compileRCodeMultiWithRand_rand, mul_one]
      have hfr' := hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hL.trans hSo) le_rfl) _
      have hFr : (multiRandExpectedSteps C a : ℝ≥0∞) ≤ (F : ℝ≥0∞) := by
        exact_mod_cast le_max_right _ _
      exact fun {p pc} hp => rSim_mono (rMulti_rand_rSim hf hw₂ ha hC _ _ hxb hfr' hr)
        hFr (fun _ _ _ h => h) hp,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | mono _ hT ih =>
    intro S_out hSo hfitO
    exact ⟨fun x hxb hr => rSim_mono ((ih hbits S_out hSo hfitO).1 x hxb hr) (mul_le_mul_right hT _)
        fun _ _ _ h => h,
      fun isU cond body heq x hxb hr hsy =>
        rSim_mono ((ih hbits S_out hSo hfitO).2 isU cond body heq x hxb hr hsy)
        (tsub_le_tsub_right (mul_le_mul_right hT _) _) fun _ _ _ h => h⟩
  | mono_peak hL _ ih =>
    intro S_out hSo hfitO
    exact ih hbits S_out (hL.trans hSo) hfitO
  | @seq _ _ _ _ μ₁ _ _ T₂ _ _ ih₁ ih₂ =>
    intro S_out hSo hfitO
    refine ⟨fun x hxb hr => by
      rw [compileRCodeMultiWithRand_seq, RCode.rename]
      exact fun {p pc} hp => rSim_mono (rSim_seq
        ((ih₁ (le_trans (le_max_left _ _) hbits) S_out hSo hfitO).1 x hxb hr)
        fun y hy u ⟨hub, hur, hum⟩ =>
          rSim_mono ((ih₂ y hy (le_trans (le_max_right _ _) hbits) S_out hSo hfitO).1 u hub hur)
            le_rfl fun _ _ _ ⟨hvb, hvr, hvm⟩ => ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩)
        (le_of_eq (by
          rw [mul_add, ← ENNReal.tsum_mul_left]
          exact congrArg _ (tsum_congr fun y => mul_left_comm _ _ _)))
        (fun _ _ _ h => h) hp,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @branch_pos _ cond pos neg _ _ _ hc hb ih =>
    intro S_out hSo hfitO
    exact ⟨rMulti_branch hf hw₂ true cond pos neg (hb.frontier_le.trans hSo) hc
      (ih (le_trans (le_max_left _ _) hbits) S_out hSo hfitO).1, fun u _ _ heq => by
        cases u <;> cases heq⟩
  | @branch_neg _ cond pos neg _ _ _ hc hb ih =>
    intro S_out hSo hfitO
    exact ⟨rMulti_branch hf hw₂ false cond pos neg (hb.frontier_le.trans hSo) hc
      (ih (le_trans (le_max_right _ _) hbits) S_out hSo hfitO).1, fun u _ _ heq => by
        cases u <;> cases heq⟩
  | @loop_iter _ cond body _ μ₁ _ T₁ T₂ hc hb hl ihb ihl
  | @loopUntil_iter _ cond body _ μ₁ _ T₁ T₂ hc hb hl ihb ihl =>
    intro S_out hSo hfitO
    have hge : (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) := by
      rw [mul_add, mul_add]
      exact (le_self_add.trans hF2).trans (le_add_self.trans le_self_add)
    first
      | exact rMulti_loopPre hf hw₂ false cond body (hb.frontier_le.trans hSo) hge
          (rMulti_loopIter hf hw₂ false cond body (hb.frontier_le.trans hSo)
            (fun y hy => (hl y hy).frontier_le.trans hSo) hc (ihb hbits S_out hSo hfitO).1
            fun y hy => (ihl y hy hbits S_out hSo hfitO).2 false cond body rfl)
      | exact rMulti_loopPre hf hw₂ true cond body (hb.frontier_le.trans hSo) hge
          (rMulti_loopIter hf hw₂ true cond body (hb.frontier_le.trans hSo)
            (fun y hy => (hl y hy).frontier_le.trans hSo) hc (ihb hbits S_out hSo hfitO).1
            fun y hy => (ihl y hy hbits S_out hSo hfitO).2 true cond body rfl)
  | @loop_geometric L_pk cond body I Q μ_body _ B_body p_exit x₀ hp_pos hp_top hb hB hinv
      hp_exit hfr hx ihb =>
    intro S_out hSo hfitO
    have hfr0 := hx.elim (fun ⟨hc, hi⟩ => (hb _ hi hc).frontier_le) (fun ⟨hc, hq⟩ => hfr _ hc hq)
    have hinner := rMulti_loopGeometric hf hw₂ cond body hSo hp_pos hp_top
      (fun z hi hc => (hb z hi hc).post_frontier_le) hB hinv hp_exit hx hfr0
      (fun z hi hc => (ihb z hi hc hbits S_out hSo hfitO).1)
    exact rMulti_loopPre hf hw₂ false cond body (hfr0.trans hSo)
      (by
        change (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * ((B_body + 2) / p_exit + 2)
        rw [mul_add]
        exact (le_self_add.trans hF2).trans le_add_self) hinner

private theorem rBidir_lift_pack {r C w₂ Lp T : ℕ} {code : Code .exact (bidirRegs r C)}
    (hreg : IsRegOnlyCode code) {x : RData (rBidirRegs r C)} {y : Data (bidirRegs r C)}
    (hxb : x.Bounded w₂) (hfr : x.frontier ≤ Lp)
    (he : ExecWithin w₂ code (x.toData.comap (Fin.castAdd 3)) y T)
    (hyb : y.Bounded w₂) (hym : y.mem = x.mem) :
    let u : RData (rBidirRegs r C) := RData.extend (Fin.castAdd 3) ⟨y.regs, y.mem, x.frontier⟩ x
    RDemonicExec w₂ Lp ((RCode.ofCode code).rename (Fin.castAdd 3)) x T (· = u) ∧
      u.Bounded w₂ ∧ u.regs ⟨bidirRegs r C, by dsimp [rBidirRegs]; omega⟩ =
        x.regs ⟨bidirRegs r C, by dsimp [rBidirRegs]; omega⟩ := by
  have hinj := Fin.castAdd_injective (bidirRegs r C) 3
  have hd : RDemonicExec w₂ Lp (RCode.ofCode code) (x.comap (Fin.castAdd 3)) T
      (· = ⟨y.regs, y.mem, x.frontier⟩) :=
    .of_execBounded hfr (Nat.zero_le _) (.of_execWithin_regOnly hreg he)
  have hyr : (RData.mk y.regs y.mem x.frontier).Bounded w₂ :=
    ⟨hyb, hxb.2.1, fun a ha => hym ▸ hxb.2.2 a ha⟩
  refine ⟨hd.rename_eq hinj, hyr.extend hinj hxb,
    RData.extend_regs_of_forall_ne _ _ _ fun j hj => by
      have := congrArg Fin.val hj
      simp only [Fin.val_castAdd] at this
      exact absurd this (Nat.ne_of_lt j.isLt)⟩

private theorem compileRCodeRand_sim_grow {isExact : Bool} {C a r base S_peak w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    {src : RData r} {tgt t₁ : RData (rRandBidirRegs r C a)} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (hfr0 : t₁.frontier ≤ base + packedWords S_peak w₁ w₂) (ht₁m : t₁.mem = tgt.mem)
    (ht₁b : t₁.Bounded w₂)
    (hrel₁ : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (t₁.comap (rBidirMultiMap r (oversampleCap C a))))
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let cap := oversampleCap C a
    let D := 3 * cap
    RSim w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap (rBidirMultiMap r cap)) ∧
        ∀ addr < base, v.mem addr = tgt.mem addr)
      (((RCode.ofCode (unpackAllRegsCode r D)).rename (Fin.castAdd 3)).seq
        (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
          (rBidirSingleMap r cap)).seq ((RCode.ofCode (packAllRegsCode r D)).rename
            (Fin.castAdd 3))))
      t₁ μ (rSingleStepFactor * T + (r * (13 * D + 25) : ℕ)) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  have hszIdxS : rBidirSingleMap r cap (rSingleSizeReg r) =
      ⟨bidirRegs r cap, by dsimp [rBidirRegs]; omega⟩ :=
    Fin.ext (by dsimp [rBidirSingleMap, rSingleSizeReg]; simp)
  have hszIdxM : rBidirMultiMap r cap (rMultiSizeReg r D) =
      ⟨bidirRegs r cap, by dsimp [rBidirRegs]; omega⟩ :=
    Fin.ext (by simp [rBidirMultiMap, rMultiSizeReg, D])
  have hdm1 : (t₁.comap (rBidirMultiMap r cap)).toData.comap (Fin.castAdd 1) =
      (t₁.comap (Fin.castAdd 3)).toData.comap (Fin.castAdd r) :=
    Data.ext (funext fun k => congrArg t₁.regs (Fin.ext (by simp [rBidirMultiMap, k.isLt]))) rfl
  obtain ⟨up, hup, hupb, hupm, huprel⟩ :=
    unpackAllRegsCode_exec hw₂ hle (ht₁b.1.comap (Fin.castAdd 3)) (hdm1 ▸ hrel₁.data_rel)
  obtain ⟨hrup, hub, husz⟩ := rBidir_lift_pack
      (unpackAllRegsCode_isRegOnlyCode r D) ht₁b hfr0 hup hupb hupm
  set u := RData.extend (Fin.castAdd 3) ⟨up.regs, up.mem, t₁.frontier⟩ t₁
  have hsu : RSingleRel r base w₁ w₂ src (u.comap (rBidirSingleMap r cap)) :=
    ⟨hrel₁.src_bounded, hub.comap _, by
      have hcm : (u.comap (rBidirSingleMap r cap)).toData.comap (Fin.castAdd 3) =
          up.comap (bidirSingleMap r cap) := Data.ext (funext fun k => by
            have hk_eq : rBidirSingleMap r cap (Fin.castAdd 3 k) =
                Fin.castAdd 3 (bidirSingleMap r cap k) :=
              Fin.ext (by dsimp [rBidirSingleMap]; simp [k.isLt])
            change u.regs _ = _
            rw [hk_eq]
            exact RData.extend_regs_apply (Fin.castAdd_injective (bidirRegs r cap) 3) _ _ _) rfl
      rwa [hcm], hrel₁.frontier_eq, by
      change u.regs (rBidirSingleMap r cap (rSingleSizeReg r)) = src.frontier
      rw [hszIdxS]
      exact husz.trans (hszIdxM ▸ hrel₁.size_eq)⟩
  let RelOut (y : RData r) (w : RData (rBidirRegs r cap)) : Prop :=
    w.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (w.comap (rBidirMultiMap r cap)) ∧
      ∀ addr < base, w.mem addr = tgt.mem addr
  have hmid : RSim w₂ (base + packedWords S_peak w₁ w₂) RelOut
      (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
        (rBidirSingleMap r cap)).seq
        ((RCode.ofCode (packAllRegsCode r D)).rename (Fin.castAdd 3)))
      u (μ.bind PMF.pure) ((rSingleStepFactor : ℝ≥0∞) * T + ∑' y, μ y * (r * (3 * D + 8) : ℕ)) :=
    rSim_seq (rSingle_rSim (rBidirSingleMap_injective r cap) (by omega) hle hfitEnd h u hub hsu)
      (μ₂ := fun y => PMF.pure y) (T₂ := fun _ => (r * (3 * D + 8) : ℕ)) fun y hy v
        ⟨hvb, hvr, hvm⟩ => by
      have hcm : (v.comap (rBidirSingleMap r cap)).toData.comap (Fin.castAdd 3) =
          (v.comap (Fin.castAdd 3)).toData.comap (bidirSingleMap r cap) :=
        Data.ext (funext fun k => by simp [rBidirSingleMap, k.isLt]) rfl
      obtain ⟨pk, hpk, hpkb, hpkm, hpkrel⟩ :=
        packAllRegsCode_exec hw₂ (cap_mul_le hC) (hvb.1.comap (Fin.castAdd 3)) (hcm ▸ hvr.data_rel)
      obtain ⟨hrpk, hwb, hwsz⟩ := rBidir_lift_pack (packAllRegsCode_isRegOnlyCode r D) hvb
        (hvr.frontier_eq ▸ Nat.add_le_add_left
          (packedWords_mono (h.post_frontier_le y hy) le_rfl) base)
        hpk hpkb hpkm
      refine rSim_of_demonic (Rel := RelOut) (hrpk.mono le_rfl fun w hw => ?_)
      subst hw
      have hcm2 : ((RData.extend (Fin.castAdd 3) ⟨pk.regs, pk.mem, v.frontier⟩ v).comap
          (rBidirMultiMap r cap)).toData.comap (Fin.castAdd 1) = pk.comap (Fin.castAdd r) :=
        Data.ext (funext fun k => by
          have hkeq : rBidirMultiMap r cap (Fin.castAdd 1 k) = Fin.castAdd 3 (Fin.castAdd r k) :=
            Fin.ext (by simp [rBidirMultiMap, k.isLt])
          change (RData.extend (Fin.castAdd 3) _ v).regs _ = _
          rw [hkeq]
          exact RData.extend_regs_apply (Fin.castAdd_injective (bidirRegs r cap) 3) _ _ _) rfl
      exact ⟨hwb, ⟨hvr.src_bounded, hwb.comap _, hcm2 ▸ hpkrel, hvr.frontier_eq, by
        change (RData.extend (Fin.castAdd 3) _ v).regs (rBidirMultiMap r cap (rMultiSizeReg r D)) =
          y.frontier
        rw [hszIdxM]
        exact hwsz.trans (hszIdxS ▸ hvr.size_eq)⟩,
        fun addr ha => (congrFun hpkm addr).trans
          ((hvm addr ha).trans ((congrFun hupm addr).trans (congrFun ht₁m addr)))⟩
  have hseq : RSim w₂ (base + packedWords S_peak w₁ w₂) RelOut _ t₁
      ((PMF.pure src).bind fun _ => μ.bind PMF.pure) _ :=
    rSim_seq (rSim_of_demonic (Rel := fun _ v => v = u) (y := src) hrup) fun _ _ v hv => by
      subst hv; exact hmid
  rw [PMF.pure_bind, PMF.bind_pure] at hseq
  refine fun {p pc} hp => rSim_mono hseq ?_ (fun _ _ _ h => h) hp
  simp only [Cslib.Probability.PMF.tsum_pure_mul, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact le_of_eq (by
    rw [← add_assoc, add_comm ((r * (10 * D + 17) : ℕ) : ℝ≥0∞), add_assoc]
    congr 1
    exact_mod_cast (by ring : r * (10 * D + 17) + r * (3 * D + 8) = r * (13 * D + 25)))

private theorem rSim_to_program_props {C a r base S_peak w₁ w₂ : ℕ}
    {c' : RCode .exact (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T_body : ℝ≥0∞} (out : Fin (rRandBidirRegs r C a))
    (hpost : ∀ y ∈ μ.support, y.frontier ≤ S_peak)
    (hsim : RSim w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧
        RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y
          (v.comap (rBidirMultiMap r (oversampleCap C a))) ∧
        ∀ addr < base, v.mem addr = tgt.mem addr) c' tgt μ T_body) :
    let Lp := base + packedWords S_peak w₁ w₂
    let p := c'.program out
    RDemonicFaultFree w₂ p ⟨0, tgt⟩ ∧ PeakFrontierLe w₂ Lp p ⟨0, tgt⟩ ∧
      AlmostSurelyHaltsDemonic w₂ p ⟨0, tgt⟩ ∧ expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_body + 1 ∧
      ∀ (adv : RAdv (rRandBidirRegs r C a)) (y : RData r),
        (⨆ t : ℕ, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
          (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)) = μ y := by
  set Lp := base + packedWords S_peak w₁ w₂
  set p := c'.program out
  have hhalt : p[0 + c'.size]? = some (.halt out) := by simp [p, RCode.program]
  obtain ⟨hs, he, hh⟩ := hsim (RProgram.Contains.self p).append_left
  have hsafe (T_hor : ℕ) : DemonicSafeWithin w₂ Lp T_hor p ⟨0, tgt⟩ :=
    hs T_hor fun y hy u ⟨_, hur, _⟩ _ k _ cfg hcfg => by
      have hfr_u : u.frontier ≤ Lp :=
        hur.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hpost y hy) le_rfl) base
      cases k with
      | zero =>
        simp only [evalRandDemonic, runRandResizable_zero, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hcfg
        subst hcfg
        exact hfr_u
      | succ k =>
        simp only [evalRandDemonic, runRandResizable_succ,
          stepRandResizable_halt (s := ⟨0 + c'.size, u⟩) hhalt, pure_bind, runRandResizable_halted,
          ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hcfg
        subst hcfg
        exact hfr_u
  have hff : RDemonicFaultFree w₂ p ⟨0, tgt⟩ := fun adv t =>
    (PMF.apply_eq_zero_iff _ _).mpr fun hm => (hsafe t adv t le_rfl .faulted hm).ne_faulted rfl
  have hexp : expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_body + 1 := by
    rw [expectedTimeDemonic, ← iSup_supExpectedStepsWithin]
    refine iSup_le fun N => (he N).trans (add_le_add le_rfl
      ((Cslib.Probability.PMF.tsum_mul_le_of_support μ (c := 1) fun _ _ => iSup₂_le fun u _ =>
        iSup_le fun _ => by
          cases N with
          | zero => simp
          | succ _ =>
            rw [expectedStepsWithinAdv_running_succ, stepRandResizable_halt hhalt,
              ProbComp.expect_pure]
            simp [expectedStepsWithinAdv, RCfg.runningSet, PMF.toOuterMeasure_pure_apply]).trans_eq
              (by simp)))
  have hdisj : Pairwise fun y₁ y₂ => Disjoint (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y₁)
      (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y₂) := fun _ _ hne => Set.disjoint_left.mpr <| by
    rintro _ ⟨_, _, rfl, hr₁, _⟩ ⟨_, _, h2, hr₂, _⟩
    injection h2 with _ hd
    subst hd
    exact hne (rMultiRel_unique hr₁ hr₂)
  have hfib adv := iSup_disjoint_fiber_eq μ (fun t => evalRandDemonic w₂ adv p t ⟨0, tgt⟩)
    (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem) (RCfg.haltedSet _)
    (fun _ => evalRandDemonic_toOuterMeasure_mono w₂ adv p _ fun _ ⟨v, d, hc, _⟩ => ⟨v, d, hc⟩)
    (fun _ _ ⟨v, d, hc, _⟩ => ⟨v, d, hc⟩) hdisj fun y =>
      (le_mul_of_one_le_right' (le_iInf₂ fun u ⟨_, hur, hum⟩ => le_iInf fun _ =>
        le_iSup_of_le 1 (le_of_eq (by
          rw [evalRandDemonic, runRandResizable_succ,
            stepRandResizable_halt (s := ⟨0 + c'.size, u⟩) hhalt]
          simp [PMF.toOuterMeasure_pure_apply, show RCfg.halted (u.regs out) u ∈
            rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y from
              ⟨u.regs out, u, rfl, hur, hum⟩])))).trans
        ((le_tsum (f := fun z => μ z * ⨅ u, ⨅ (_ : u.Bounded w₂ ∧
            RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z
              (u.comap (rBidirMultiMap r (oversampleCap C a))) ∧
            ∀ j < base, u.mem j = tgt.mem j),
            haltedReachSet w₂ p (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)
              (0 + c'.size) u) y).trans
          ((hh (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y) fun _ ⟨v, d, hc, _⟩ =>
            ⟨v, d, hc⟩).trans
            (iInf_le _ adv)))
  exact ⟨hff, fun adv t cfg hc => (hsafe t adv t le_rfl cfg hc).frontierLe,
    ⟨hff, fun adv => (hfib adv).1⟩, hexp, fun adv => (hfib adv).2⟩

/-- Adaptive-adversary resizable bidirectional randomized lifting on flat
`(compileRCodeRand isExact C a c).program out` for full `ExecRCodeDist` derivations (including
`of_demonicExec` with `.grow`, `.shrink`, and `.rand`, `.loopUntil`, and unbounded
`.loop_geometric`). Matches exact peak frontier `base + packedWords S_peak w₁ w₂`, exact live
frontier `base + packedWords y.frontier w₁ w₂`, preserved prefix memory `< base`, width-uniform
expected step dilation, and exact limiting halting probability `μ y` on each decoded
`rBidirHaltedFiber`. (Raw target `ExecRCodeDist` cannot hold in general because `.grow` leaves
adversary-dependent residue in dead scratch registers.) -/
theorem compileRCodeRand_program {isExact : Bool} {C a r base S_peak w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (out : Fin (rRandBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (tgt.comap (rBidirMultiMap r (oversampleCap C a))))
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let Lp := base + packedWords S_peak w₁ w₂
    let p := (compileRCodeRand isExact C a c).program out
    let T_tgt : ℝ≥0∞ := (if w₁ ≤ w₂ then
        rSingleStepFactor * T + randBidirOverhead r C a
      else randMultiStepFactor C a (rMaxConstBits c) * T + 2) + 1
    RDemonicFaultFree w₂ p ⟨0, tgt⟩ ∧
    PeakFrontierLe w₂ Lp p ⟨0, tgt⟩ ∧
    AlmostSurelyHaltsDemonic w₂ p ⟨0, tgt⟩ ∧
    expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    ∀ (adv : RAdv (rRandBidirRegs r C a)) (y : RData r),
      (⨆ t : ℕ, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
        (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)) = μ y := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set Lp := base + packedWords S_peak w₁ w₂
  set c' := compileRCodeRand isExact C a c
  set p := c'.program out
  set wSlot := Fin.castAdd 3 (Fin.castAdd r
    (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩))
  set t₁ := tgt.set wSlot w₂
  have hfr0 : tgt.frontier ≤ Lp :=
    hrel.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono h.frontier_le le_rfl) base
  have h1 : RDemonicExec (B := .exact) w₂ Lp (.op (.exactWidth wSlot)) tgt 1 (· = t₁) :=
    .op hfr0 (RData.put_of_fits (fits_self w₂)) rfl
  have ht₁b : t₁.Bounded w₂ := htb.set (fits_self w₂)
  have hrel₁ : RMultiRel r D base w₁ w₂ src (t₁.comap (rBidirMultiMap r cap)) :=
    ⟨hrel.src_bounded, ht₁b.comap _, multiRel_frame_ge hrel.data_rel (ht₁b.1.comap _)
      (fun k hk => Function.update_of_ne (by fin_index [rBidirMultiMap, wSlot, multiScratch, D]) _
        _)
      rfl, hrel.frontier_eq, (Function.update_of_ne (by
        fin_index [rBidirMultiMap, rMultiSizeReg, wSlot, multiScratch, multiRegs,
          multiScratchCount, bidirRegs, D]) _ _).trans hrel.size_eq⟩
  have hwSlot : t₁.regs wSlot = w₂ := by simp [t₁]
  have hw₁eq : t₁.regs (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r D))) = w₁ := by
    have hlt := (multiWidthReg r D).isLt
    exact (congrArg t₁.regs (Fin.ext (by simp [rBidirMultiMap, hlt, D]))).symm.trans
      hrel₁.data_rel.width_eq
  have hsz_eq : c' = .seq (.op (.exactWidth wSlot))
      (.branch (.lt wSlot (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r D))))
        ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename (rBidirMultiMap r cap))
        (((RCode.ofCode (unpackAllRegsCode r D)).rename (Fin.castAdd 3)).seq
          (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
            (rBidirSingleMap r cap)).seq
            ((RCode.ofCode (packAllRegsCode r D)).rename (Fin.castAdd 3))))) := by
    unfold c' compileRCodeRand; exact compileRCodeWithRand_def ..
  set Rel := fun (y : RData r) (v : RData (rRandBidirRegs r C a)) =>
    v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap (rBidirMultiMap r cap)) ∧
      ∀ addr < base, v.mem addr = tgt.mem addr
  refine rSim_to_program_props out h.post_frontier_le ?_
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    have hfull : RSim w₂ Lp Rel _ tgt ((PMF.pure src).bind fun _ => μ) _ :=
      rSim_seq (rSim_of_demonic (Rel := fun _ v => v = t₁) (y := src) h1)
      fun _ _ v₁ hv₁ => by
        subst hv₁
        exact rSim_branch_neg (x := t₁)
          (cond := .lt wSlot (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r D))))
          (pos := (compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename
            (rBidirMultiMap r cap))
          hfr0 (by change ¬(t₁.regs wSlot < t₁.regs _); rw [hwSlot, hw₁eq]; omega)
          (compileRCodeRand_sim_grow (tgt := tgt)
            (t₁ := t₁) hw₂ hle hC hfitEnd hfr0 rfl ht₁b hrel₁ h)
    rw [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul, ← hsz_eq] at hfull
    refine rSim_mono hfull (le_of_eq ?_) fun _ _ _ h => h
    have hov : (1 : ℝ≥0∞) + ((r * (13 * D + 25) : ℕ) + 2) = randBidirOverhead r C a := by
      exact_mod_cast (by dsimp only [randBidirOverhead, D, cap]; ring :
        1 + (r * (13 * D + 25) + 2) = randBidirOverhead r C a)
    rw [← hov]
    dsimp only [D, cap]
    push_cast
    ac_rfl
  · simp only [hle, ↓reduceIte]
    have hm_sim : RSim w₂ Lp Rel
        ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename (rBidirMultiMap r cap))
        t₁ μ ((randMultiStepFactor C a (rMaxConstBits c) : ℝ≥0∞) * T) :=
      (rMulti_rSim_core (rBidirMultiMap_injective r cap) hw₂ ha hC hfitEnd le_rfl h).1 t₁ ht₁b hrel₁
    have hfull : RSim w₂ Lp Rel _ tgt ((PMF.pure src).bind fun _ => μ) _ :=
      rSim_seq (rSim_of_demonic (Rel := fun _ v => v = t₁) (y := src) h1)
      fun _ _ v₁ hv₁ => by
        subst hv₁
        exact rSim_branch_pos (x := t₁)
          (cond := .lt wSlot (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r D))))
          (neg := ((RCode.ofCode (unpackAllRegsCode r D)).rename (Fin.castAdd 3)).seq
            (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
              (rBidirSingleMap r cap)).seq
              ((RCode.ofCode (packAllRegsCode r D)).rename (Fin.castAdd 3))))
          hfr0 (by change t₁.regs wSlot < t₁.regs _; rw [hwSlot, hw₁eq]; omega) hm_sim
    rw [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul, ← hsz_eq] at hfull
    exact rSim_mono hfull (le_of_eq (by rw [← one_add_one_eq_two]; push_cast; ac_rfl))
        fun _ _ _ h => h

/-- Zero-extra-argument resizable bidirectional randomized front door (`a = 1`). -/
theorem compileRCodeRandExpected_program {isExact : Bool} {C r base S_peak w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rRandBidirRegs r C 1)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (out : Fin (rRandBidirRegs r C 1)) (htb : tgt.Bounded w₂)
    (hrel : RMultiRel r (3 * oversampleCap C 1) base w₁ w₂ src
      (tgt.comap (rBidirMultiMap r (oversampleCap C 1))))
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let Lp := base + packedWords S_peak w₁ w₂
    let p := (compileRCodeRandExpected isExact C c).program out
    let T_tgt : ℝ≥0∞ := (if w₁ ≤ w₂ then
        rSingleStepFactor * T + randBidirOverhead r C 1
      else randMultiStepFactor C 1 (rMaxConstBits c) * T + 2) + 1
    RDemonicFaultFree w₂ p ⟨0, tgt⟩ ∧
    PeakFrontierLe w₂ Lp p ⟨0, tgt⟩ ∧
    AlmostSurelyHaltsDemonic w₂ p ⟨0, tgt⟩ ∧
    expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    ∀ (adv : RAdv (rRandBidirRegs r C 1)) (y : RData r),
      (⨆ t : ℕ, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
        (rBidirHaltedFiber r C 1 base w₁ w₂ tgt.mem y)) = μ y :=
  compileRCodeRand_program hw₂ le_rfl hC hfitEnd out htb hrel h

end Cslib.WordRAM.WordSize

end



