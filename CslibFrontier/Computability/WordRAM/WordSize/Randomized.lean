/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
public import CslibFrontier.Computability.WordRAM.WordSize.Compile
public import CslibFrontier.Computability.WordRAM.WordSize.Oversample
import CslibFrontier.Computability.WordRAM.Randomized.Rename
import CslibFrontier.Computability.WordRAM.Resizable.RandomizedRename
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bidirectional randomized Word-RAM word-size lifting

This original module lifts randomized fixed-memory structured Word-RAM programs over either
`Basis.standard` (`isExact = false`) or `Basis.exact` (`isExact = true`) onto `Code .exact`
running at any runtime target word width `2 ≤ w₂` obeying `w₁ ≤ C * w₂`, covering both word
growth (`w₁ ≤ w₂`) and word shrinkage (`w₂ < w₁`) uniformly in `w₂` while preserving tight packed
memory `packedWords S w₁ w₂ = (S * w₁ + w₂ - 1) / w₂` (zero slack words) and zero sampling bias.
Flat-program lifting `compileCodeRand_program` and adaptive-adversary resizable `RCode` lifting
`compileRCodeRand` live in `CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable`.

Choosing limb-capacity parameter `oversampleCap C a = 2 * C + a + 1` gives scratch width
`7 * (3 * oversampleCap C a) + 14 = 42 * C + 21 * a + 35`, accommodating
`oversampleCode (3 * C) a` (`39 * C + 18 * a + 23` registers) and both `copyToScratch` and
`copyFromScratch` windows directly inside `compileCodeWithRand` and `compileRCodeWithRand`.

* **Growing fast path (`w₁ ≤ w₂`):** `compileCodeRand_execRandBounded_two_pow` (whose dyadic
  hypothesis is guarded by `w₂ < w₁ →`) forwards each `rand` directly to a single native `rand`
  instruction for arbitrary (including non-dyadic) draws, with worst-case width-uniform time
  `singleStepFactor * T + randBidirOverhead r C a`, zero retries, exact distribution match, and
  at most `R` target `rand` calls whenever the source computation is `R`-query-bounded.
* **Shrinking path (`w₂ < w₁ ≤ C * w₂`):** wraps `oversampleCode (3 * C) a` as `multiRandCode`
  inside the multi-limb scratch bank, giving zero-bias width-uniform expected-time execution for
  every `a : ℕ`, deterministic-clock first-try probability deficit at most `R / 2 ^ (a * w₂)`
  (strictly below `R / M ^ a` when `1 ≤ R`, `0 < M`, and `M ≤ 2 ^ w₂`), and finite worst-case
  zero-retry execution for arbitrary `a` (including `a = 0`) whenever every executed source draw
  has dyadic cardinality `b + 1 = 2 ^ t`.
* **Fixed-memory `loopUntil` handling:** `compileCodeRand_execRCodeDist`,
  `compileCodeRand_firstTry_halted_le`, and `compileCodeRand_execRandBounded_two_pow` lift full
  `ExecRandBounded` derivations including `Code.loopUntil`. `compileCodeRand_execCodeDistBounded`
  targets `ExecCodeDistBounded` at tight frontier `base + packedWords S w₁ w₂` and guards
  `IsLoopUntilFree c` by `w₂ < w₁ →` (supporting full `Code` in the growing regime `w₁ ≤ w₂`;
  shrinking-regime `loopUntil` lifting is tracked on `#13297`). `compileCodeRand_execCodeDist`
  delegates to it for compatibility.

## Main definitions

* `Cslib.WordRAM.WordSize.oversampleCap`, `Cslib.WordRAM.WordSize.randBidirRegs`: capacity
  parameter and fixed-memory bidirectional register count.
* `Cslib.WordRAM.WordSize.multiRandFirstTrySteps`, `Cslib.WordRAM.WordSize.multiRandExpectedSteps`,
  `Cslib.WordRAM.WordSize.randMultiFirstTryFactor`, `Cslib.WordRAM.WordSize.randMultiStepFactor`,
  `Cslib.WordRAM.WordSize.randBidirOverhead`: width-uniform step bounds and dispatch overhead.
* `Cslib.WordRAM.WordSize.decodeMultiData`, `Cslib.WordRAM.WordSize.bidirHaltedFiber`: logical
  state decoder and disjoint fixed-memory halting fibers.
* `Cslib.WordRAM.WordSize.IsLoopUntilFree`: structural predicate excluding `Code.loopUntil`.
* `Cslib.WordRAM.WordSize.MultiLoopSynced`: synchronization invariant matching source `cond.Holds`
  to the compiled multi-limb condition registers at loop headers.
* `Cslib.WordRAM.WordSize.multiRandCode`: scratch-embedded multi-limb oversampling gadget.
* `Cslib.WordRAM.WordSize.compileCodeRand`: parameterized bidirectional randomized compiler for
  `Code`.
* `Cslib.WordRAM.WordSize.compileCodeRandExpected`, `Cslib.WordRAM.WordSize.compileCodeRandPow2`:
  transparent `abbrev` front doors fixing `a = 1` and `a = 0` on opaque `compileCodeRand`.

## Main results

* `Cslib.WordRAM.WordSize.multiRandCode_execRandBounded_two_pow`,
  `Cslib.WordRAM.WordSize.multiRandCode_execCodeDist`,
  `Cslib.WordRAM.WordSize.multiRandCode_execRCodeDist`: dyadic worst-case, fixed-memory
  distributional, and frontier-preserving resizable specifications of `multiRandCode`.
* `Cslib.WordRAM.WordSize.compileCodeRand_execRandBounded_two_pow`: zero-retry worst-case lifting
  (unrestricted draws for `w₁ ≤ w₂`; dyadic draws for `w₂ < w₁`).
* `Cslib.WordRAM.WordSize.compileCodeRand_execRCodeDist`,
  `Cslib.WordRAM.WordSize.compileCodeRand_execCodeDist`: zero-bias expected-time lifting for
  fixed-memory `Code` (valid for every `a : ℕ`).
* `Cslib.WordRAM.WordSize.compileCodeRand_firstTry_halted_le`,
  `Cslib.WordRAM.WordSize.compileCodeRand_firstTry_halted_lt`: deterministic-clock first-try
  halting-probability bounds.

## References

* [KuszmaulLiangZhou2026] William Kuszmaul, Jingxun Liang, and Renfei Zhou, *Succinct Dynamic
  Rank/Select: Bypassing the Tree-Structure Bottleneck*, SODA 2026 (`arXiv:2510.19175v1`,
  Section 5.1, PDF p. 16 / printed p. 15: memory accesses restricted to the active word prefix).
* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017], Sections 2.1,
  2.3, and 2.4 (discrete expectation and geometric waiting times).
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

/-- Worst-case instruction count of `multiRandCode C a` when the first oversampling trial accepts
(adding `copyToScratch`, high-limb tail clearing, and `copyFromScratch`). -/
abbrev multiRandFirstTrySteps (C a : ℕ) : ℕ :=
  oversampleFirstTrySteps (3 * C) a + 15 * C + 9 * a + 11

/-- Width-uniform expected instruction upper bound of `multiRandCode C a` (every `a : ℕ`). -/
abbrev multiRandExpectedSteps (C a : ℕ) : ℕ :=
  oversampleExpectedSteps (3 * C) a + 15 * C + 9 * a + 11

/-- Per-source-step first-try instruction dilation factor on the multi-limb path. -/
abbrev randMultiFirstTryFactor (C a maxBits : ℕ) : ℕ :=
  max (multiStepFactor (oversampleCap C a) maxBits) (multiRandFirstTrySteps C a)

/-- Per-source-step expected instruction dilation factor on the multi-limb path (every `a`). -/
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

private abbrev clearScratchSlice {r d : ℕ} (start len : ℕ) (h : start + len ≤ 7 * d + 14) :
    Code .exact (multiRegs r d) :=
  Cslib.WordRAM.Multiword.Exact.clearCode (List.ofFn (scratchSlice r d start len h))

private def singleRandCode (r : ℕ) (d s : Fin r) : Code .exact (singleRegs r) :=
  .rand (singleReg r d) (singleReg r s)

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

/-- Zero-extra-argument expected-time bidirectional randomized compiler for `Code` (`a = 1`). -/
abbrev compileCodeRandExpected (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (randBidirRegs r C 1) :=
  compileCodeRand isExact C 1 c

/-- Zero-extra-argument zero-retry bidirectional compiler for `Code` (`a = 0`). -/
abbrev compileCodeRandPow2 (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (randBidirRegs r C 0) :=
  compileCodeRand isExact C 0 c

/-! ## Shared invariant, decoder, and PMF helpers -/

/-- `w₁ ≤ C * w₂` implies `w₁ ≤ oversampleCap C a * w₂`. -/
theorem cap_mul_le {C a w₁ w₂ : ℕ} (hC : w₁ ≤ C * w₂) :
    w₁ ≤ oversampleCap C a * w₂ :=
  hC.trans (Nat.mul_le_mul_right w₂ (by dsimp [oversampleCap]; omega))

private theorem width_le_radix_three_mul {C w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    2 ^ w₁ ≤ radix w₂ ^ (3 * C) :=
  two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)

private def decodeSingleData (r base S w₁ w₂ : ℕ) (tailMem : ℕ → ℕ)
    (tgt : Data (singleRegs r)) : Data r :=
  ⟨fun i => tgt.regs (singleReg r i),
    fun a => if a < S then readWord base w₁ w₂ tgt.mem a else tailMem a⟩

private theorem decodeSingle_eq {r base S w₁ w₂ : ℕ} {tailMem : ℕ → ℕ} {src : Data r}
    {tgt : Data (singleRegs r)} (hrel : SingleRel r base S w₁ w₂ src tgt)
    (htail : ∀ a, S ≤ a → src.mem a = tailMem a) :
    decodeSingleData r base S w₁ w₂ tailMem tgt = src := by
  ext i
  · exact hrel.reg_eq i
  · dsimp only [decodeSingleData]
    split_ifs with hi
    · exact hrel.packed.read_eq i hi
    · exact (htail i (Nat.not_lt.mp hi)).symm

/-- Decoding a target state related to `src` by `MultiRel` recovers `src` given tail agreement. -/
theorem decodeMulti_eq {r d base S w₁ w₂ : ℕ} {tailMem : ℕ → ℕ} {src : Data r}
    {tgt : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src tgt)
    (htail : ∀ a, S ≤ a → src.mem a = tailMem a) :
    decodeMultiData r d base S w₁ w₂ tailMem tgt = src := by
  ext i
  · exact hrel.reg_eq i
  · dsimp only [decodeMultiData]
    split_ifs with hi
    · exact hrel.packed.read_eq i hi
    · exact (htail i (Nat.not_lt.mp hi)).symm

private theorem clearScratchSlice_exec {r d w₂ L start len : ℕ} (h : start + len ≤ 7 * d + 14)
    (x : Data (multiRegs r d)) :
    ∃ y, ExecBounded w₂ L (clearScratchSlice start len h) x y len ∧ y.mem = x.mem ∧
      (∀ j : Fin (multiRegs r d),
        r * d + 4 + start ≤ j.val → j.val < r * d + 4 + start + len → y.regs j = 0) ∧
      ∀ j : Fin (multiRegs r d),
        j.val < r * d + 4 + start ∨ r * d + 4 + start + len ≤ j.val → y.regs j = x.regs j := by
  let ds := List.ofFn (scratchSlice r d start len h)
  obtain ⟨y, hy, hy0, hym, hyf⟩ := Cslib.WordRAM.Multiword.Exact.exec_clearCode (w := w₂) ds x
  refine ⟨y, ?_, hym, fun j h1 h2 =>
    hy0 j (List.mem_ofFn.mpr ⟨⟨j.val - (r * d + 4 + start), by omega⟩, Fin.ext (by
      dsimp [scratchSlice, multiScratch]; omega)⟩), fun j hj => hyf j fun hmem => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hmem
    dsimp [scratchSlice, multiScratch] at hj
    omega⟩
  simpa [ds] using ExecBounded.of_execWithin_regOnly (L := L)
    (Cslib.WordRAM.Multiword.Exact.isRegOnly_clearCode ds) hy

private theorem multiRel_extend_scratch' {r d m base S w₁ w₂ : ℕ} (hm : m ≤ 7 * d + 14)
    {src : Data r} {x : Data (multiRegs r d)} {u : Data m}
    (hrel : MultiRel r d base S w₁ w₂ src x) (hub : u.Bounded w₂) (hmem : u.mem = x.mem) :
    MultiRel r d base S w₁ w₂ src (u.extend (scratchEmbed r d m hm) x) :=
  multiRel_frame_ge hrel
    (Data.Bounded.extend (scratchEmbed_injective r d m hm) hub hrel.tgt_bounded)
    (fun j hj => Function.extend_apply' u.regs x.regs j fun ⟨k, hk⟩ => by
      have hv := congrArg Fin.val hk
      dsimp [scratchEmbed] at hv
      omega) hmem

private theorem cond_steps_le_multiStepFactor (C a maxBits : ℕ) :
    6 * (3 * oversampleCap C a) + 7 ≤ multiStepFactor (oversampleCap C a) maxBits := by
  wram_omega

/-- Condition-check overhead fits within `randMultiStepFactor`. -/
theorem randMultiStepFactor_ge_cond (C a maxBits : ℕ) :
    6 * (3 * oversampleCap C a) + 7 ≤ randMultiStepFactor C a maxBits :=
  (cond_steps_le_multiStepFactor C a maxBits).trans (le_max_left _ _)

private theorem randMultiFirstTryFactor_ge_cond (C a maxBits : ℕ) :
    6 * (3 * oversampleCap C a) + 7 ≤ randMultiFirstTryFactor C a maxBits :=
  (cond_steps_le_multiStepFactor C a maxBits).trans (le_max_left _ _)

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
    multiRel_frame_ge hrel (ExecBounded.bounded hy hrel.tgt_bounded)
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
    multiRel_frame_ge hrel_u (ExecBounded.bounded hy₂ hrel_u.tgt_bounded)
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
    exact hy20 _ (by simp [Nat.add_assoc]) (by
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
  have hval_out : value (radix w₂) y₂
      (List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))) = v := by
    rw [value, ← hsp, Nat.ofDigits_append, hslice_take,
      List.eq_replicate_iff.mpr ⟨rfl, hslice_drop⟩, Nat.ofDigits_replicate_zero, mul_zero, add_zero]
    rfl
  obtain ⟨z, hz, hrel_z, hzm⟩ := copyFromScratch_exec (L := L) (osOut_le C a) hrel_2 d
    ((hrel_y.src_regs_lt s).of_le hvle) hbd_out hval_out
  exact ⟨z, hy₂.seq hz, hrel_z, hzm.trans (hym₂.trans hum), hvle⟩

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
    (a := a) (L := L) hw₂ (Data.Bounded.comap hrel_y.tgt_bounded emb) hbd_in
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

/-- Exact zero-bias fixed-memory access-bounded distributional specification of
`multiRandCode C a d s` at any address bound `L` for `2 ≤ w₂` and every `a : ℕ`. -/
theorem multiRandCode_execCodeDistBounded {r C a base S w₁ w₂ L : ℕ} (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r}
    {x : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    ∃ μ, ExecCodeDistBounded w₂ L (multiRandCode C a d s) x μ (multiRandExpectedSteps C a) ∧
      (∀ z ∈ μ.support, z.mem = x.mem ∧
        ∃ k : Fin (b + 1), MultiRel r D base S w₁ w₂ (src.set d k.val) z) ∧
      μ.map (decodeMultiData r D base S w₁ w₂ src.mem) =
        (ProbComp.unifFin b).eval.map fun k => src.set d k.val := by
  classical
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  have hinj := scratchEmbed_injective r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let b := src.regs s
  obtain ⟨y, hey, hym, hrel_y, hbd_in, hin_val⟩ := multiRand_prepare (L := L) hw₂ hC s hrel
  obtain ⟨μ_os, hmos, hsup_os, hlaw_os⟩ := oversampleCode_execCodeDistBounded (d := 3 * C) (a := a)
    (L := L) hw₂ (Data.Bounded.comap hrel_y.tgt_bounded emb) hbd_in
  let pick (w : Data (multiRegs r D)) : Data (multiRegs r D) :=
    if h : OversamplePost (3 * C) a w₂ (y.comap emb) (w.comap emb) then
      (multiRand_finish (L := L) d s hrel_y hin_val h).choose
    else w
  have hpick {u} (hu : OversamplePost (3 * C) a w₂ (y.comap emb) u) :
      pick (u.extend emb y) = (multiRand_finish (L := L) d s hrel_y hin_val hu).choose := by
    dsimp only [pick]
    simp only [show (u.extend emb y).comap emb = u from Data.comap_extend hinj u y, hu, ↓reduceDIte]
  have hmid := (hmos.rename hinj).seq_const (μ₂ := fun w => PMF.pure (pick w))
    (T₂ := fun _ => ((osTailLen C a + (D + 1) : ℕ) : ℝ≥0∞))
    (B₂ := ((osTailLen C a + (D + 1) : ℕ) : ℝ≥0∞))
    (fun w hw => by
      supp_cases hw with ⟨u, hu, rfl⟩
      rw [hpick (hsup_os u hu)]
      exact ExecCodeDistBounded.of_execBounded
        (multiRand_finish (L := L) d s hrel_y hin_val (hsup_os u hu)).choose_spec.1)
    (fun _ _ => le_rfl)
  have hfull := ((ExecCodeDistBounded.of_execBounded hey).seq_pure hmid).mono
    (T' := (multiRandExpectedSteps C a : ℝ≥0∞)) (by
      have hle : D + 1 + (oversampleExpectedSteps (3 * C) a + (osTailLen C a + (D + 1))) =
          multiRandExpectedSteps C a := by
        wram_omega
      exact_mod_cast hle.le)
  refine ⟨_, hfull, fun z hz => ?_, ?_⟩
  · supp_cases hz with ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    rw [hpick (hsup_os u hu)]
    have hsp := (multiRand_finish (L := L) d s hrel_y hin_val (hsup_os u hu)).choose_spec
    exact ⟨hsp.2.2.1.trans hym, ⟨_, Nat.lt_succ_of_le hsp.2.2.2⟩, hsp.2.1⟩
  · have hlaw' : μ_os.map (oversampleOutFin (3 * C) a w₂ b) = (ProbComp.unifFin b).eval := by
      dsimp only [b]; rw [← hin_val]; exact hlaw_os
    rw [← hlaw', PMF.map_comp, PMF.map_bind, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    dsimp only [Function.comp_def]
    rw [hpick (hsup_os u hu), PMF.pure_map]
    exact congrArg PMF.pure (multiRand_decode_out (L := L) d s hrel_y hin_val (hsup_os u hu))

/-- Exact zero-bias fixed-memory distributional specification of `multiRandCode C a d s` for
`2 ≤ w₂` and every `a : ℕ`. -/
theorem multiRandCode_execCodeDist {r C a base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r}
    {x : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    ∃ μ, ExecCodeDist w₂ (multiRandCode C a d s) x μ (multiRandExpectedSteps C a) ∧
      (∀ z ∈ μ.support, z.mem = x.mem ∧
        ∃ k : Fin (b + 1), MultiRel r D base S w₁ w₂ (src.set d k.val) z) ∧
      μ.map (decodeMultiData r D base S w₁ w₂ src.mem) =
        (ProbComp.unifFin b).eval.map fun k => src.set d k.val :=
  let ⟨μ, hμ, hs, hm⟩ := multiRandCode_execCodeDistBounded (L := 0) hw₂ hC d s hrel
  ⟨μ, hμ.toExecCodeDist, hs, hm⟩

private theorem rCode_ofCode_rename {B : Basis} {m n : ℕ} (f : Fin m → Fin n) (c : Code B m) :
    (RCode.ofCode c).rename f = RCode.ofCode (c.rename f) := by
  induction c with
  | skip | op _ | rand _ _ => rfl
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ =>
    simp only [RCode.ofCode, RCode.rename, Code.rename, Program.Code.map, ih₁, ih₂]
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [RCode.ofCode, RCode.rename, Code.rename, Program.Code.map, ih]

/-- Frontier-preserving resizable distributional specification of
`RCode.ofCode (multiRandCode C a d s)` for `2 ≤ w₂` and every `a : ℕ`, valid at any hardware
frontier `x.frontier ≤ L_peak` (including `x.frontier = 2 ^ w₂`). -/
theorem multiRandCode_execRCodeDist {r C a base S w₁ w₂ L_peak : ℕ} (hw₂ : 2 ≤ w₂)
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
  obtain ⟨μ_os, hmos, hsup_os, hlaw_os⟩ := oversampleCode_execRCodeDist (d := 3 * C) (a := a)
    (x := yR.comap emb) (L_peak := L_peak) hw₂ (hrel_y.tgt_bounded.comap emb) hL hbd_in
  have hmos_lift : ExecRCodeDist w₂ (RCode.ofCode ((oversampleCode (3 * C) a).rename emb)) yR
      (μ_os.map fun u => u.extend emb yR) (oversampleExpectedSteps (3 * C) a) L_peak :=
    rCode_ofCode_rename emb _ ▸ ExecRCodeDist.rename hinj hmos
  let pick (w : RData (multiRegs r D)) : RData (multiRegs r D) :=
    if h : OversamplePost (3 * C) a w₂ (y.comap emb) (w.toData.comap emb) then
      let z := (multiRand_finish (L := 0) d s hrel_y hin_val h).choose
      ⟨z.regs, z.mem, x.frontier⟩
    else w
  have hpost {u} (hu : u ∈ μ_os.support) : OversamplePost (3 * C) a w₂ (y.comap emb) u.toData :=
    (hsup_os u hu).2
  have hpick {u} (hu : u ∈ μ_os.support) :
      pick (u.extend emb yR) =
        let z := (multiRand_finish (L := 0) d s hrel_y hin_val (hpost hu)).choose
        ⟨z.regs, z.mem, x.frontier⟩ := by
    have aux (v : Data (oversampleRegs (3 * C) a)) (hv : v = u.toData) :
        (if h : OversamplePost (3 * C) a w₂ (y.comap emb) v then
          let z := (multiRand_finish (L := 0) d s hrel_y hin_val h).choose
          (⟨z.regs, z.mem, x.frontier⟩ : RData (multiRegs r D))
        else u.extend emb yR) =
          let z := (multiRand_finish (L := 0) d s hrel_y hin_val (hpost hu)).choose
          ⟨z.regs, z.mem, x.frontier⟩ := by
      subst hv
      simp only [hpost hu, ↓reduceDIte]
    exact aux _ (Data.comap_extend hinj _ _)
  have hmid := hmos_lift.seq_const (μ₂ := fun w => PMF.pure (pick w))
    (T₂ := fun _ => ((osTailLen C a + (D + 1) : ℕ) : ℝ≥0∞))
    (B₂ := ((osTailLen C a + (D + 1) : ℕ) : ℝ≥0∞))
    (fun w hw => by
      supp_cases hw with ⟨u, hu, rfl⟩
      have hfr : u.frontier = x.frontier := (hsup_os u hu).1
      rw [hpick hu]
      simpa only [RData.extend_frontier, hfr] using
        ExecRCodeDist.of_demonicExec (RDemonicExec.of_execBounded (x := u.extend emb yR)
          (L_peak := L_peak) (by simpa [hfr] using hL) (Nat.zero_le _)
          (multiRand_finish (L := 0) d s hrel_y hin_val (hpost hu)).choose_spec.1))
    (fun _ _ => le_rfl)
  have hfull := (hprep.seq_pure hmid).mono (T' := (multiRandExpectedSteps C a : ℝ≥0∞)) (by
    have hle : D + 1 + (oversampleExpectedSteps (3 * C) a + (osTailLen C a + (D + 1))) =
        multiRandExpectedSteps C a := by
      wram_omega
    exact_mod_cast hle.le)
  refine ⟨_, hfull, fun z hz => ?_, ?_⟩
  · supp_cases hz with ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    rw [hpick hu]
    have hsp := (multiRand_finish (L := 0) d s hrel_y hin_val (hsup_os u hu).2).choose_spec
    exact ⟨rfl, hsp.2.2.1.trans hym, ⟨_, Nat.lt_succ_of_le hsp.2.2.2⟩, hsp.2.1⟩
  · have hlaw' : μ_os.map (fun u => oversampleOutFin (3 * C) a w₂ b u.toData) =
        (ProbComp.unifFin b).eval := by
      dsimp only [b]; rw [← hin_val]; exact hlaw_os
    rw [← hlaw', PMF.map_comp, PMF.map_bind, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    dsimp only [Function.comp_def]
    rw [hpick hu, PMF.pure_map]
    exact congrArg PMF.pure (multiRand_decode_out (L := 0) d s hrel_y hin_val (hsup_os u hu).2)

/-! ### Black-box first-try lifting along injective register embeddings -/

private theorem multiRandCode_rename_firstTry_halted_le {r C a base S w₁ w₂ n pc t_rem : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r} {z : Data n}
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
  have hz₁b : z₁.Bounded w₂ := Data.Bounded.extend hf (ExecBounded.bounded hy hrel.tgt_bounded) hzb
  have hz₁c : z₁.comap f = y := Data.comap_extend hf y z
  have hrc : ((oversampleCode (3 * C) a).rename emb).rename f =
      (oversampleCode (3 * C) a).rename f' := Code.rename_comp emb f _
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
  have h1 := execWithin_rename_evalRand_le hf hy.toExecWithin rfl hp_unfold.append_left hE
    (t_rem := oversampleFirstTrySteps (3 * C) a + (t_suf + t_rem))
  have hcm_z : z₁.comap f' = y.comap emb :=
    Data.ext (funext fun i => congrFun (congrArg Data.regs hz₁c) (emb i)) rfl
  have h2 := oversampleCode_rename_firstTry_halted_le hf' hw₂ hp2.append_left (hz₁b.comap f')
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
    have hstep := execWithin_rename_evalRand_le hf hw₀.toExecWithin hcm hp3 hE (t_rem := t_rem)
    have hwb : (w₀.extend f (u.extend f' z₁)).Bounded w₂ :=
      Data.Bounded.extend hf (ExecBounded.bounded hw₀ (multiRel_extend_scratch' (osRegs_le C a)
        hrel_y hpu'.1 hpu'.2.1).tgt_bounded) (Data.Bounded.extend hf' hpu'.1 hz₁b)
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

private theorem traceSim_seq {n r w L F K extra : ℕ} {Rel : Data r → Data n → Prop}
    {dec : Data n → Data r} {c₂ : Code .exact n}
    {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    {m₁' : ProbComp (Data n × ℕ)} {m₂' : Data n → ProbComp (Data n × ℕ)}
    (hdec : ∀ s u, Rel s u → dec u = s)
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
    (by simpa using ht₁) hd₁ (fun u ⟨z₁, hz₁, hru⟩ => (hsp u z₁ hz₁ hru.1 hru.2.2).1)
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
      by simp [decodeSingle_eq hrel htail], by simp⟩
  | @op o x₀ y₀ hb ho =>
    obtain ⟨y, ⟨ny, hny, hey⟩, hry, hmy⟩ := compileOpSingle_execBounded hw₂ hle hfit hrel hb ho
    have hst : ∀ a, S ≤ a → y₀.mem a = tailMem a := fun a ha =>
      (execRandBounded_mem_tail (.op hb ho) (y₀, 1) rfl a ha).trans (htail a ha)
    refine ⟨pure (y, ny), by simpa only [compileCodeSingleWithRand_op] using
      ExecRandBounded.of_execBoundedExact hey, fun z' q' htr => by
        cases htr
        exact ⟨(y₀, 1), 0, .pure _, ⟨hry, hst, hmy⟩, by omega, le_rfl⟩,
      by simp [decodeSingle_eq hry hst], by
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
      L htail h₁ ht₁ hd₁ he₁ (by omega) fun z₁ hz₁ ht' u hu => ih₂ z₁ hz₁ ht' hu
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
      (extra := 2) L htail h₁ ht₁ hd₁ he₁ (by decide) fun z₁ hz₁ ht' u hu => ih₂ z₁ hz₁ ht' hu
    exact ⟨_, by
      rw [compileCodeSingleWithRand_loop]
      exact hm₁'.loop_iter ((hcd hrel _).mpr hc) fun z' hz' => by
        rw [← compileCodeSingleWithRand_loop]
        exact hc₂ z' hz', hts, hds, hes⟩
  | @loopUntil_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂ =>
    obtain ⟨m₁', hm₁', ht₁, hd₁, he₁⟩ := ih₁ htail hrel
    obtain ⟨pick, hc₂, hts, hds, hes⟩ := singleExec_bind (c₂ := .loopUntil cond body)
      (m₁ := (m₁, m₁')) (extra := 2) L htail h₁ ht₁ hd₁ he₁ (by decide)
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

/-- Invariant linking a source loop condition to the materialized condition/one registers. -/
@[expose] def MultiLoopSynced (r d : ℕ) (cond : Cond r) (src : Data r) (u : Data (multiRegs r d)) :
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
    (fun z' q' htr => let ⟨z, q, h1, h2, h3, h4, h5, h6⟩ := ht₁ z' q' htr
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
      (ih (le_trans (le_max_left _ _) hbits) htail
        ((OracleComp.queriesSatisfy_map_iff _ _).mp hpow)).1 yc hryc,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @branch_neg cond pos neg _ _ hc _ ih =>
    exact ⟨fun tgt hrel => multiTwoPow_branch hw₂ false cond pos neg hc tgt hrel fun yc hryc =>
      (ih (le_trans (le_max_right _ _) hbits) htail
        ((OracleComp.queriesSatisfy_map_iff _ _).mp hpow)).1 yc hryc,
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

private theorem bidir_exactWidth_step {r C a base S w₁ w₂ L : ℕ} {src : Data r}
    {tgt : Data (randBidirRegs r C a)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r))) :
    let D := 3 * oversampleCap C a
    let wSlot := Fin.castAdd r (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩)
    let t₁ := tgt.set wSlot w₂
    ExecBoundedExact (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt t₁ 1 ∧
      t₁.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ src (t₁.comap (Fin.castAdd r)) ∧
      t₁.regs wSlot = w₂ ∧ t₁.regs (Fin.castAdd r (multiWidthReg r D)) = w₁ ∧
      t₁.mem = tgt.mem := by
  set D := 3 * oversampleCap C a
  set wSlot := Fin.castAdd r (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩)
  set t₁ := tgt.set wSlot w₂
  have h1 : ExecBoundedExact (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt t₁ 1 :=
    .of_exec_regOnly trivial (.op (by
      simp [Op.exactWidth, Op.eval, StandardOp.evalExact, Data.put, fits_self, t₁]))
  have ht₁b : t₁.Bounded w₂ := htb.set (fits_self w₂)
  have hrel₁ : MultiRel r D base S w₁ w₂ src (t₁.comap (Fin.castAdd r)) :=
    multiRel_frame_ge hrel (Data.Bounded.comap ht₁b _) (fun k hk =>
      Function.update_of_ne (fun h => by
        have := congrArg Fin.val h
        dsimp [wSlot, multiScratch] at this
        omega) _ _) rfl
  exact ⟨h1, ht₁b, hrel₁, by simp, hrel₁.width_eq, rfl⟩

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
  let packStep (v : Data (randBidirRegs r C a)) : Data (randBidirRegs r C a) × ℕ :=
    if hp : packOk v then
      let pk := packAllRegsCode_exec hw₂ (cap_mul_le hC) hp.choose_spec.2.1 hp.choose_spec.2.2
      (pk.choose, pk.choose_spec.1.choose)
    else (v, 0)
  let packOne (v : Data (randBidirRegs r C a)) : ProbComp (Data (randBidirRegs r C a) × ℕ) :=
    pure (packStep v)
  let packFn (z' : Data (singleRegs r) × ℕ) : Data (randBidirRegs r C a) × ℕ :=
    let res := packStep (z'.1.extend (bidirSingleMap r cap) u)
    (res.1, z'.2 + res.2)
  have hpk z' q' (hq' : HasTrace ms z' q') :
      ∃ z q, HasTrace m z q ∧ ∃ hex : packOk (z'.1.extend (bidirSingleMap r cap) u),
        hex.choose.1 = z.1 ∧ (∀ j, S ≤ j → z.1.mem j = src.mem j) ∧
        (∀ j < base, z'.1.mem j = u.mem j) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q := by
    obtain ⟨z, q, hzt, ⟨hrs, hst, hsm⟩, hzs, hzq⟩ := hts z' q' hq'
    let v := z'.1.extend (bidirSingleMap r cap) u
    have hex : packOk v := ⟨z, hzt.mem_support, Data.Bounded.extend hinj hrs.tgt_bounded hub, by
      simpa [v, Data.comap_extend hinj] using hrs⟩
    have heq : hex.choose.1 = z.1 :=
      (decodeSingle_eq hex.choose_spec.2.2
        (execRandBounded_mem_tail h _ hex.choose_spec.1)).symm.trans
        (by simpa [v, Data.comap_extend hinj] using decodeSingle_eq hrs hst)
    exact ⟨z, q, hzt, hex, heq, hst, hsm, hzs, hzq⟩
  refine ⟨packFn, packOne, fun v hv => ?_, fun _ => pure_bind _ _, fun z' q' hq' => ?_, ?_⟩
  · supp_cases hv with ⟨z', hz', rfl⟩
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
    obtain ⟨_, _, _, hex, -⟩ := hpk z' q' hq'
    have pk := (packAllRegsCode_exec hw₂ (cap_mul_le hC) hex.choose_spec.2.1
      hex.choose_spec.2.2).choose_spec
    change ExecRandBounded w₂ _ _ _ (packOne (z'.1.extend (bidirSingleMap r cap) u))
    simp only [packOne, packStep, hex, ↓reduceDIte]
    exact ExecRandBounded.of_execBoundedExact
      (.of_exec_regOnly (packAllRegsCode_isRegOnlyCode r D) pk.1.choose_spec.2)
  · obtain ⟨z, q, hzt, hex, heq, hst, hsm, hzs, hzq⟩ := hpk z' q' hq'
    have pk := (packAllRegsCode_exec hw₂ (cap_mul_le hC) hex.choose_spec.2.1
      hex.choose_spec.2.2).choose_spec
    simp only [packFn, packStep, hex, ↓reduceDIte]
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
    simp only [packFn, packStep, hex, ↓reduceDIte]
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
  obtain ⟨h1, ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step (L := L) htb hrel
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
`Code.loopUntil`). On the growing fast path (`w₁ ≤ w₂`), holds for arbitrary (including non-dyadic)
draws with worst-case time `singleStepFactor * T + randBidirOverhead r C a` and at most `R` target
`rand` calls; on the shrinking path (`w₂ < w₁`), requires every executed source `rand` to have
dyadic range `b + 1 = 2 ^ t`. Valid for every oversampling exponent `a : ℕ` (including `a = 0`). -/
theorem compileCodeRand_execRandBounded_two_pow {isExact : Bool} {C a r base S w₁ w₂ T R : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m)
    (hpow : w₂ < w₁ → OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t) m)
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
    obtain ⟨h1, ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step (L := L) htb hrel
    obtain ⟨mm, hmm, htm, hdm⟩ :=
      (multi_execRandBounded_two_pow_core hw₂ hC hfit le_rfl (fun _ _ => rfl) h
        (hpow (Nat.lt_of_not_ge hle))).1 _ hrel₁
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
        Data.Bounded.extend hinj hzr.tgt_bounded ht₁b, hzm, ?_⟩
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
  have hsc_eq {u} (hex : sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u)) :
      stepC u = PMF.pure (sys.of_exec hex.1 (compileCondMulti_execBounded
        (L := base + packedWords S w₁ w₂) (by omega) cond hex.2).choose_spec.1).choose :=
    dite_eq_left hex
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
    exact ⟨hex, hsc_eq hex ▸ hox.2.2, hox.1, hox.2.1.symm ▸ hc0.2.1,
      hox.2.1.symm ▸ ⟨hc0.2.2.2.1, hc0.2.2.2.2⟩,
      fun j hj => hox.2.1.symm ▸ (congrFun hc0.2.2.1 j).trans ((hsb u hu).2.2 j hj)⟩
  refine ⟨μb.bind stepC, sys.mono (sys.seq hμb (T₂ := fun _ => (6 * D + 5 : ℕ)) fun u hu =>
      (hsc_sp u hu).2.1)
    (by rw [ENNReal.tsum_mul_right, μb.tsum_coe, one_mul]), fun u hu => ?_, ?_⟩
  · simp only [PMF.support_bind, Set.mem_iUnion, exists_prop] at hu
    obtain ⟨v, hv, huv⟩ := hu
    obtain ⟨hex, -, hi', hr', hs', hm'⟩ := hsc_sp v hv
    rw [hsc_eq hex] at huv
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
      rw [hsc_eq hex, PMF.pure_map]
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

private def codeDistBoundedSys (r C a base S w₁ w₂ : ℕ) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    MultiDistSys r C a base S w₁ w₂ false where
  State := Data (multiRegs r (3 * oversampleCap C a))
  toData := id
  inv _ := True
  Judge := ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
  of_exec _ h := ⟨_, trivial, rfl, .of_execBounded h⟩
  of_rand _ hr :=
    let ⟨μ, hμ, hs, hm⟩ := multiRandCode_execCodeDistBounded
      (L := base + packedWords S w₁ w₂) hw₂ hC _ _ hr
    ⟨μ, hμ, fun z hz => ⟨trivial, hs z hz⟩, hm⟩
  mono := ExecCodeDistBounded.mono
  seq := ExecCodeDistBounded.seq
  branch_pos := ExecCodeDistBounded.branch_pos
  branch_neg := ExecCodeDistBounded.branch_neg
  loop_exit _ := ExecCodeDistBounded.loop_exit
  loop_iter := ExecCodeDistBounded.loop_iter
  loopUntil_exit h := by cases h
  loopUntil_iter h := by cases h

private def rCodeDistSys (r C a base S w₁ w₂ : ℕ) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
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
    let ⟨μ, hμ, hs, hm⟩ := multiRandCode_execRCodeDist hw₂ hC _ _ hfr.le hr
    ⟨μ, hμ, fun z hz => ⟨(hs z hz).1.trans hfr, (hs z hz).2⟩, hm⟩
  mono := ExecRCodeDist.mono
  seq := ExecRCodeDist.seq
  branch_pos := ExecRCodeDist.branch_pos
  branch_neg := ExecRCodeDist.branch_neg
  loop_exit := fun {cd body x} hfr hnc => ExecRCodeDist.loop_exit hfr.le hnc
  loop_iter := ExecRCodeDist.loop_iter
  loopUntil_exit := fun _ {cd body x} hfr hc => ExecRCodeDist.loopUntil_exit hfr.le hc
  loopUntil_iter _ := ExecRCodeDist.loopUntil_iter

/-- Full-`Code` (including `Code.loopUntil`) zero-bias distributional lifting into `ExecRCodeDist`
on `RCode.ofCode (compileCodeRand isExact C a c)` at constant packed frontier
`base + packedWords S w₁ w₂` (requiring only `base + packedWords S w₁ w₂ ≤ 2 ^ w₂`). -/
theorem compileCodeRand_execRCodeDist {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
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
    obtain ⟨h1e, ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step (L := L) htb hrel
    have h1 : ExecRCodeDist (B := .exact) w₂ (.op (.exactWidth wSlot)) ⟨tgt.regs, tgt.mem, L⟩
        (PMF.pure t₁) 1 L := by
      simpa only [Nat.cast_one, RCode.ofCode, Data.set_mem, t₁, wSlot, D] using
        ExecRCodeDist.of_demonicExec
          (RDemonicExec.of_execBounded (x := ⟨tgt.regs, tgt.mem, L⟩) (L_peak := L) le_rfl le_rfl
            ⟨1, le_rfl, h1e⟩)
    obtain ⟨μm, hμm, hsm, hmm⟩ := (multiDist_sim_core (rCodeDistSys r C a base S w₁ w₂ hw₂ hC)
      hw₂ hC hfit le_rfl (fun h => by cases h) (fun _ _ => rfl) h).1
        (t₁.comap (Fin.castAdd r)) rfl hrel₁
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    have hren : ExecRCodeDist w₂ (RCode.ofCode
        ((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c).rename
          (Fin.castAdd r))) t₁ (μm.map fun u => u.extend (Fin.castAdd r) t₁) _ L :=
      rCode_ofCode_rename (Fin.castAdd r) _ ▸ ExecRCodeDist.rename hinj hμm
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
      refine ⟨huf, Data.Bounded.extend hinj hur.tgt_bounded ht₁b, hum, ?_⟩
      rwa [show (u.extend (Fin.castAdd r) t₁).toData.comap (Fin.castAdd r) = u.toData from
        Data.comap_extend hinj _ _]
    · rw [← hmm, PMF.map_comp]
      exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun u _ => by
        dsimp only [Function.comp_apply]
        rw [show (u.extend (Fin.castAdd r) t₁).toData.comap (Fin.castAdd r) = u.toData from
          Data.comap_extend hinj _ _]
        rfl

/-- Tight frontier-bounded compositional `ExecCodeDistBounded` lifting for `compileCodeRand` at
address limit `L = base + packedWords S w₁ w₂`, preserving memory outside `[base, L)`. Supports
full `Code` (including `Code.loopUntil`) in the growing regime `w₁ ≤ w₂` and requires
`IsLoopUntilFree c` only in the shrinking regime `w₂ < w₁` (since `ExecCodeDistBounded` has no
`loopUntil` iteration constructor; shrinking-regime `loopUntil` lifting is tracked on `#13297`). -/
theorem compileCodeRand_execCodeDistBounded {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} (hlf : w₂ < w₁ → IsLoopUntilFree c) {src : Data r}
    {tgt : Data (randBidirRegs r C a)} {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2
    ∃ μ, ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧
        (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        (∀ addr, L ≤ addr → z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
          (z.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval := by
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    obtain ⟨m', hm', htr, hd, hexp⟩ := single_bidir_execRandBounded hw₂ hle hC hfit htb hrel h
    have hcd := (ExecCodeDistBounded.of_execRandBounded hm').mono hexp
    refine ⟨_, hcd, fun z hz => ?_, hd⟩
    have hhi := hcd.mem_eq_of_ge z hz
    rw [ProbComp.eval_map, PMF.support_map, Set.mem_image, ProbComp.support_eval] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
    obtain ⟨_, _, _, hzb, hur, hut, hum, -⟩ := htr z' q' hq'
    exact ⟨hzb, hum, hhi, by rwa [decodeMulti_eq hur hut]⟩
  · simp only [hle, ↓reduceIte]
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩)
    set t₁ := tgt.set wSlot w₂
    obtain ⟨h1e, ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step (L := L) htb hrel
    have h1 : ExecCodeDistBounded (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt
        (PMF.pure t₁) 1 := by
      simpa only [Nat.cast_one] using ExecCodeDistBounded.of_execBoundedExact h1e
    obtain ⟨μm, hμm, hsm, hmm⟩ := (multiDist_sim_core (codeDistBoundedSys r C a base S w₁ w₂ hw₂ hC)
      hw₂ hC hfit le_rfl (fun _ => hlf (Nat.lt_of_not_ge hle)) (fun _ _ => rfl) h).1
        (t₁.comap (Fin.castAdd r)) trivial hrel₁
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    have hcd : ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c) tgt
        (μm.map fun u => u.extend (Fin.castAdd r) t₁)
        (randMultiStepFactor C a (maxConstBits c) *
          ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2) := by
      unfold compileCodeRand
      rw [compileCodeWithRand_def]
      exact (h1.seq_pure (.branch_pos
        (by change t₁.regs wSlot < t₁.regs _; rw [hwSlot, hw₁eq]; omega) (hμm.rename hinj))).mono
        (le_of_eq (by rw [← one_add_one_eq_two]; ac_rfl))
    refine ⟨_, hcd, fun z hz => ?_, ?_⟩
    · have hhi := hcd.mem_eq_of_ge z hz
      supp_cases hz with ⟨u, hu, rfl⟩
      obtain ⟨-, hur, hum⟩ := hsm u hu
      have hur' : MultiRel r D base S w₁ w₂ (decodeMultiData r D base S w₁ w₂ src.mem u) u := hur
      rw [← Data.comap_extend hinj u t₁] at hur'
      exact ⟨Data.Bounded.extend hinj hur.tgt_bounded ht₁b, hum, hhi, hur'⟩
    · rw [← hmm, PMF.map_comp]
      exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun u _ =>
        congrArg (decodeMultiData r D base S w₁ w₂ src.mem) (Data.comap_extend hinj u t₁)

/-- Compositional `ExecCodeDist` lifting for `IsLoopUntilFree` structured programs (`ExecCodeDist`
has no `loopUntil` iteration constructor; see `compileCodeRand_execRCodeDist` and
`compileCodeRand_program` for full `Code`). -/
theorem compileCodeRand_execCodeDist {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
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
        (Prod.fst <$> m).eval :=
  let ⟨μ, hcd, hs, hm⟩ := compileCodeRand_execCodeDistBounded hw₂ hC hfit (fun _ => hlf) htb hrel h
  ⟨μ, hcd.toExecCodeDist, fun z hz => let ⟨h1, h2, _, h3⟩ := hs z hz; ⟨h1, h2, h3⟩, hm⟩

/-! ## Section 5: Deterministic-clock first-try probability deficit bounds -/

private noncomputable def maxRejectProb (C a w₁ w₂ : ℕ) : ℝ≥0∞ :=
  Finset.univ.sup' ⟨⟨0, Nat.two_pow_pos w₁⟩, Finset.mem_univ _⟩ fun b : Fin (2 ^ w₁) =>
    oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (b.val + 1)

private theorem maxRejectProb_lt_two_pow {C a w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    maxRejectProb C a w₁ w₂ < 1 / ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞) := by
  refine (Finset.sup'_lt_iff _).mpr fun b _ =>
    oversampleRejectProb_lt_two_pow (lt_of_lt_of_le b.isLt (width_le_radix_three_mul hw₂ hC))

private noncomputable def expectedQueries {α : Type} (m : ProbComp α) : ℝ≥0∞ :=
  OracleComp.expectedCost ProbComp.unifOracle (fun _ => 1) m

private abbrev multiFirstTryRel (r C a base S w₁ w₂ n : ℕ)
    (f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n) (mem₀ : ℕ → ℕ)
    (s : Data r) (u : Data n) : Prop :=
  u.Bounded w₂ ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂ s (u.comap f) ∧
    ∀ j < base, u.mem j = mem₀ j

private def MultiFirstTryBound (C a r base S w₁ w₂ maxBits n : ℕ)
    (f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n)
    (p : Program .exact n) (E : Set (RandCfg n))
    (sync : Data (multiRegs r (3 * oversampleCap C a)) → Prop) (credit : ℕ)
    (tgtCode : Code .exact (multiRegs r (3 * oversampleCap C a)))
    (x₀ : Data r) (m : ProbComp (Data r × ℕ)) : Prop :=
  let F := randMultiFirstTryFactor C a maxBits
  ∀ x pc t_tot, x.Bounded w₂ →
    MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x₀ (x.comap f) →
    sync (x.comap f) →
    p.Contains pc ((tgtCode.rename f).assemble pc) →
    (∀ z ∈ m.support, F * z.2 - credit ≤ t_tot) →
    (∑' z, m.eval z * ⨅ (u : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f x.mem z.1 u),
        (evalRand w₂ p (t_tot - (F * z.2 - credit)) ⟨pc + tgtCode.size, u⟩).toOuterMeasure E) ≤
      (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E + maxRejectProb C a w₁ w₂ * expectedQueries m

private abbrev multiCodeFirstTry {isExact : Bool} (C a r base S w₁ w₂ maxBits n : ℕ)
    (f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n)
    (p : Program .exact n) (E : Set (RandCfg n))
    (c : Code (wordBasis isExact) r) (x₀ : Data r) (m : ProbComp (Data r × ℕ)) : Prop :=
  MultiFirstTryBound C a r base S w₁ w₂ maxBits n f p E (fun _ => True) 0
    (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c) x₀ m

private abbrev multiLoopFirstTry {isExact : Bool} (C a r base S w₁ w₂ maxBits n : ℕ)
    (f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n)
    (p : Program .exact n) (E : Set (RandCfg n))
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    (x₀ : Data r) (m : ProbComp (Data r × ℕ)) : Prop :=
  MultiFirstTryBound C a r base S w₁ w₂ maxBits n f p E
    (MultiLoopSynced r (3 * oversampleCap C a) cond x₀) (6 * (3 * oversampleCap C a) + 5)
    (multiLoopCode C a isU cond body) x₀ m

private theorem multiFirstTry_loopPre {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {x₀ : Data r} {m : ProbComp (Data r × ℕ)} (hmin : ∀ z ∈ m.support, 1 ≤ z.2)
    (hin : multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body x₀ m) :
    multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E
      (if isU then .loopUntil cond body else .loop cond body) x₀ m := by
  intro x pc t_tot hxb hr _ hp ht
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
    exact (by dsimp only [sC, D]; omega : sC ≤ 6 * (3 * oversampleCap C a) + 7).trans
      (hFs.trans ((Nat.le_mul_of_pos_right F (hmin z₀ hz₀)).trans h1))
  have hc1 := execWithin_rename_evalRand_le hf hyc.toExecWithin rfl hp'.append_left hE
    (t_rem := t_tot - sC)
  have hsy : MultiLoopSynced r D cond x₀ ((yc.extend f x).comap f) := by
    rw [Data.comap_extend hf]
    exact ⟨hone, hcond⟩
  have hi := hin (yc.extend f x) (pc + (compileCondMulti r D cond).size) (t_tot - sC)
    (Data.Bounded.extend hf hryc.tgt_bounded hxb) (by rwa [Data.comap_extend hf]) hsy hp2
    fun z hz => by
      have h1 : F * z.2 ≤ t_tot := ht z hz
      change F * z.2 - sC ≤ t_tot - sC
      omega
  have hsz : pc + (compileCondMulti r D cond).size + (multiLoopCode C a isU cond body).size =
      pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a)
        (if isU then .loopUntil cond body else .loop cond body)).size := by
    rw [hc_eq]
    exact Nat.add_assoc pc _ _
  refine (Cslib.Probability.PMF.tsum_mul_mono_support m.eval fun z hz =>
    le_iInf₂ fun u ⟨hub, hur, hum⟩ => iInf₂_le_of_le u
      ⟨hub, hur, fun j hj => (hum j hj).trans (congrFun hmyc j)⟩ (by
        have h1 : F * z.2 ≤ t_tot := ht z (ProbComp.support_eval m ▸ hz)
        have h2 : F * 1 ≤ F * z.2 := Nat.mul_le_mul_left F (hmin z (ProbComp.support_eval m ▸ hz))
        rw [hsz]
        exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
          change t_tot - F * z.2 ≤ t_tot - sC - (F * z.2 - sC)
          omega))).trans
    (hi.trans (add_le_add (hc1.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
      change sC + (t_tot - sC) ≤ t_tot
      omega))) le_rfl))

private theorem multiFirstTry_loopExit {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n}
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {x₀ : Data r}
    (hc : if isU then cond.Holds x₀ else ¬cond.Holds x₀) :
    multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body x₀
      (pure (x₀, if isU then 1 else 2)) := by
  intro x pc t_tot hxb hr ⟨hone, hcond⟩ hp ht
  let cap := oversampleCap C a
  let D := 3 * cap
  let F := randMultiFirstTryFactor C a maxBits
  let sC := 6 * D + 5
  let k : ℕ := if isU then 1 else 2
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
    refine ((iInf₂_le x ⟨hxb, hr, fun _ _ => rfl⟩).trans ?_).trans le_self_add
    rw [← evalRand_of_step hs2, ← evalRand_of_step hs1]
    exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
      simp only [F, sC, D, cap, k, Bool.false_eq_true, ↓reduceIte] at htb hFs ⊢
      omega)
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
    refine ((iInf₂_le x ⟨hxb, hr, fun _ _ => rfl⟩).trans ?_).trans le_self_add
    rw [← evalRand_of_step hs1]
    exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
      simp only [F, sC, D, cap, k, ↓reduceIte] at htb hFs ⊢
      omega)

private theorem multiFirstTry_lift_step {r C a base S w₁ w₂ n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n}
    {p : Program .exact n} {E : Set (RandCfg n)} {baseMem : ℕ → ℕ}
    {x₁ : Data r} {m₂ : ProbComp (Data r × ℕ)} {pc₁ t₁ pcOut : ℕ}
    {tOut : Data r × ℕ → ℕ} {rhs : ℝ≥0∞}
    (h : ∀ u, multiFirstTryRel r C a base S w₁ w₂ n f baseMem x₁ u →
      ∃ (mem' : ℕ → ℕ) (pc' : ℕ) (t' : Data r × ℕ → ℕ),
        (∀ j < base, mem' j = baseMem j) ∧
        (∀ z₂ ∈ m₂.support, ∀ v,
          (evalRand w₂ p (tOut z₂) ⟨pcOut, v⟩).toOuterMeasure E ≤
            (evalRand w₂ p (t' z₂) ⟨pc', v⟩).toOuterMeasure E) ∧
        (∑' z₂, m₂.eval z₂ * ⨅ (v : Data n)
            (_ : multiFirstTryRel r C a base S w₁ w₂ n f mem' z₂.1 v),
            (evalRand w₂ p (t' z₂) ⟨pc', v⟩).toOuterMeasure E) ≤
          (evalRand w₂ p t₁ ⟨pc₁, u⟩).toOuterMeasure E + rhs) :
    (∑' z₂, m₂.eval z₂ * ⨅ (v : Data n)
        (_ : multiFirstTryRel r C a base S w₁ w₂ n f baseMem z₂.1 v),
        (evalRand w₂ p (tOut z₂) ⟨pcOut, v⟩).toOuterMeasure E) ≤
      (⨅ (u : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f baseMem x₁ u),
        (evalRand w₂ p t₁ ⟨pc₁, u⟩).toOuterMeasure E) + rhs := by
  rw [ENNReal.iInf_add]
  refine le_iInf fun u => ?_
  by_cases hu : multiFirstTryRel r C a base S w₁ w₂ n f baseMem x₁ u
  · rw [iInf_pos hu]
    obtain ⟨mem', pc', t', hmem, heval, hbound⟩ := h u hu
    exact (Cslib.Probability.PMF.tsum_mul_mono_support m₂.eval fun z₂ hz₂ =>
      le_iInf₂ fun v ⟨hvb, hvr, hvm⟩ => iInf₂_le_of_le v
        ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hmem j hj)⟩
        (heval z₂ (ProbComp.support_eval _ ▸ hz₂) v)).trans hbound
  · simp [hu]

private theorem multiFirstTry_bind_sum {r : ℕ} {m₁ : ProbComp (Data r × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)} {combine : Data r × ℕ → Data r × ℕ → Data r × ℕ}
    {g h : Data r × ℕ → ℝ≥0∞} {q rhs : ℝ≥0∞}
    (hstep : ∀ z₁ ∈ m₁.support, g z₁ ≤ h z₁ + q * expectedQueries (m₂ z₁.1))
    (h₁ : (∑' z₁, m₁.eval z₁ * h z₁) ≤ rhs + q * expectedQueries m₁) :
    (∑' z₁, m₁.eval z₁ * g z₁) ≤ rhs + q * expectedQueries
      (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (combine z₁ z₂)) := by
  refine (Cslib.Probability.PMF.tsum_mul_mono_support m₁.eval fun z₁ hz₁ =>
    hstep z₁ (ProbComp.support_eval _ ▸ hz₁)).trans ?_
  simp_rw [mul_add, tsum_add, show ∀ z₁, m₁.eval z₁ * (q * expectedQueries (m₂ z₁.1)) =
    q * (m₁.eval z₁ * expectedQueries (m₂ z₁.1)) from fun _ => by ac_rfl, ENNReal.tsum_mul_left]
  refine (add_le_add h₁ le_rfl).trans_eq ?_
  rw [add_assoc, ← mul_add]
  congr 2
  simp only [expectedQueries, OracleComp.expectedCost_bind, OracleComp.expectedCost_pure,
    mul_zero, tsum_zero, add_zero]
  rfl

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
    (htail : multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body z₁.1 m₂) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiFirstTryFactor C a maxBits
    let sC := 6 * D + 5
    (∑' z₂, m₂.eval z₂ * ⨅ (v : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f x.mem z₂.1 v),
        (evalRand w₂ p (t_tot - (F * (z₁.2 + z₂.2 + 2) - sC))
          ⟨pc + (multiLoopCode C a isU cond body).size, v⟩).toOuterMeasure E) ≤
      (⨅ (u : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f x.mem z₁.1 u),
        (evalRand w₂ p (t_tot - 1 - F * z₁.2) ⟨hiter.start +
          (compileCodeMultiWithRand isExact cap (multiRandCode C a) body).size,
          u⟩).toOuterMeasure E) + maxRejectProb C a w₁ w₂ * expectedQueries m₂ := by
  intro cap D F sC
  dsimp only [F, sC, D, cap] at hmem ht₁ ⊢
  have hp_c := hiter.contains.append_right
  rw [Program.Code.length_assemble, Program.Code.size_map] at hp_c
  have hFs : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  refine multiFirstTry_lift_step fun u ⟨hub, hur, hum⟩ => ?_
  obtain ⟨yc, hyc, hryc, hmyc, hone', hcond'⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hur
  have t_rem_ok : ∀ z₂ ∈ m₂.support, F * z₂.2 - sC ≤ t_tot - 1 - F * z₁.2 - sC - 1 :=
    fun z₂ hz₂ => by
      have := hmem z₂ hz₂
      dsimp only [F, sC, D, cap] at this hFs ht₁ ⊢
      omega
  have h2' := htail (yc.extend f u) pc (t_tot - 1 - F * z₁.2 - sC - 1)
    (Data.Bounded.extend hf hryc.tgt_bounded hub) (by rwa [Data.comap_extend hf])
    (by rw [Data.comap_extend hf]; exact ⟨hone', hcond'⟩) hp t_rem_ok
  have hbk := evalRand_of_step (t := t_tot - 1 - F * z₁.2 - sC - 1) (hiter.back (yc.extend f u))
  have hcc := execWithin_rename_evalRand_le hf hyc.toExecWithin rfl hp_c hE
    (t_rem := t_tot - 1 - F * z₁.2 - sC - 1 + 1)
  have hlen_bk : hiter.start + ((Code.seq (compileCodeMultiWithRand isExact cap
      (multiRandCode C a) body) (compileCondMulti r D cond)).rename f).size =
      hiter.start + (compileCodeMultiWithRand isExact cap (multiRandCode C a) body).size +
        (compileCondMulti r D cond).size := by
    rw [Code.size_rename]
    exact (Nat.add_assoc ..).symm
  rw [hlen_bk] at hbk
  refine ⟨(yc.extend f u).mem, _, _, fun j hj => (congrFun hmyc j).trans (hum j hj),
    fun z₂ hz₂ _ => evalRand_toOuterMeasure_mono w₂ p _ hE (by
      have := hmem z₂ hz₂
      have hmul : F * (z₁.2 + z₂.2 + 2) = F * z₁.2 + F * z₂.2 + F * 2 := by ring
      dsimp only [F, sC, D, cap] at this hmul hFs ht₁ ⊢
      omega),
    h2'.trans (add_le_add ?_ le_rfl)⟩
  rw [← hbk]
  exact hcc.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
    dsimp only [F, sC, D, cap] at hFs ht₁ ⊢
    omega))

private theorem multiFirstTry_loopIter {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {x₀ : Data r} {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    (hc : if isU then ¬cond.Holds x₀ else cond.Holds x₀)
    (hbody : multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E body x₀ m₁)
    (htail : ∀ z₁ ∈ m₁.support,
      multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body z₁.1 (m₂ z₁.1)) :
    multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body x₀
      (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2)) := by
  intro x pc t_tot hxb hr ⟨hone, hcond⟩ hp ht
  let cap := oversampleCap C a
  let D := 3 * cap
  let F := randMultiFirstTryFactor C a maxBits
  let sC := 6 * D + 5
  let q := maxRejectProb C a w₁ w₂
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
  have h1' := hbody x hiter.start (t_tot - 1) hxb hr trivial hiter.contains.append_left
    fun z₁ hz₁ => by
      have := ht₁ z₁ hz₁
      change F * z₁.2 ≤ t_tot - 1
      omega
  obtain ⟨z₁₀, hz₁₀⟩ := ProbComp.support_nonempty m₁
  have ht_pos : 1 ≤ t_tot := by
    have := ht₁ z₁₀ hz₁₀
    omega
  have hent : evalRand w₂ p t_tot ⟨pc, x⟩ = evalRand w₂ p (t_tot - 1) ⟨hiter.start, x⟩ :=
    Nat.sub_add_cancel ht_pos ▸ evalRand_of_step hiter.enter
  rw [hent]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, Cslib.Probability.PMF.tsum_bind_mul,
    Cslib.Probability.PMF.tsum_pure_mul]
  exact multiFirstTry_bind_sum (combine := fun z₁ z₂ => (z₂.1, z₁.2 + z₂.2 + 2))
    (fun z₁ hz₁ => multiFirstTry_loopIter_step hf hw₂ hE isU cond body hiter hp
      (fun z₂ hz₂ => hmem_mL hz₁ hz₂) (ht₁ z₁ hz₁) (htail z₁ hz₁)) h1'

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
    refine ⟨pc + cond'.size + cNeg.size + 2, ?_, ?_, fun z hz u => ?_⟩
    · have h := hpbr.cons_tail.append_right.cons_tail
      rw [Program.Code.length_assemble] at h
      convert h using 1
      · rw [Program.Code.size_map]
        change _ = pc + cond'.size + 1 + cNeg.size + 1
        omega
      · rw [Program.Code.size_map]
        exact congrArg _ (by change _ = pc + cond'.size + cNeg.size + 2; omega)
    · rw [← evalRand_of_step hstep_b]
      exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
        change t_tot - sC - 1 + 1 ≤ t_tot - sC
        omega)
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
    refine ⟨pc + cond'.size + 1, hpbr.cons_tail.append_left, ?_, fun z hz u => ?_⟩
    · rw [← evalRand_of_step hstep_b]
      have : F ≤ F * 2 := by omega
      exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
        change t_tot - sC - 1 + 1 ≤ t_tot - sC
        omega)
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
    rw [← evalRand_of_step hst]
    have hz' := ht_z z hz
    simp only [Bool.false_eq_true, ↓reduceIte] at hz'
    have hmul : F * (z.2 + 2) = F * z.2 + F * 2 := by ring
    exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
      dsimp only [F, sC, D, cap] at hsf hz' hmul ⊢
      omega)

private theorem multiFirstTry_branch {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r) {x₀ : Data r}
    {mb : ProbComp (Data r × ℕ)} (hc : if takePos then cond.Holds x₀ else ¬cond.Holds x₀)
    (ih : multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E
      (if takePos then pos else neg) x₀ mb) :
    multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E (.branch cond pos neg) x₀
      ((fun z => (z.1, z.2 + if takePos then 1 else 2)) <$> mb) := by
  intro x pc t_tot hxb hr _ hp ht
  let cap := oversampleCap C a
  let D := 3 * cap
  let F := randMultiFirstTryFactor C a maxBits
  let step := if takePos then 1 else 2
  set sC := 6 * D + 5
  obtain ⟨yc, hyc, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  let x₁ := yc.extend f x
  have hx₁b : x₁.Bounded w₂ := Data.Bounded.extend hf hryc.tgt_bounded hxb
  have hx₁r : MultiRel r D base S w₁ w₂ x₀ (x₁.comap f) := by rwa [Data.comap_extend hf]
  let cPos := compileCodeMultiWithRand isExact cap (multiRandCode C a) pos
  let cNeg := compileCodeMultiWithRand isExact cap (multiRandCode C a) neg
  let cond' := (compileCondMulti r D cond).rename f
  have hp' : p.Contains pc ((Code.seq cond' (Code.rename f (.branch (.eq (multiCondReg r D)
      (multiOneReg r D)) cPos cNeg))).assemble pc) := by rwa [compileCodeMultiWithRand_branch] at hp
  have hpbr := hp'.append_right
  rw [Program.Code.length_assemble] at hpbr
  have hcsz : cond'.size = (compileCondMulti r D cond).size := Code.size_rename ..
  have hc1 := execWithin_rename_evalRand_le hf hyc.toExecWithin rfl hp'.append_left hE
    (t_rem := t_tot - sC)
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
  have hib := ih x₁ pc_b (t_tot - sC - 1) hx₁b hx₁r trivial hpb' fun z hz => by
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
    (ih₁ : multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E c₁ x₀ m₁)
    (ih₂ : ∀ z₁ ∈ m₁.support,
      multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E c₂ z₁.1 (m₂ z₁.1)) :
    multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E (.seq c₁ c₂) x₀
      (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2)) := by
  intro x pc t_tot hxb hr _ hp ht
  let cap := oversampleCap C a
  set F := randMultiFirstTryFactor C a maxBits
  set q := maxRejectProb C a w₁ w₂
  have hp' : p.Contains pc ((Code.seq
      ((compileCodeMultiWithRand isExact cap (multiRandCode C a) c₁).rename f)
      ((compileCodeMultiWithRand isExact cap (multiRandCode C a) c₂).rename f)).assemble pc) := by
    rwa [compileCodeMultiWithRand_seq, Code.rename] at hp
  have hp₂ := hp'.append_right
  rw [Program.Code.length_assemble] at hp₂
  simp only [Nat.sub_zero] at ht ⊢
  have ht₁ : ∀ z₁ ∈ m₁.support, F * z₁.2 ≤ t_tot := fun z₁ hz₁ => by
    obtain ⟨z₂, hz₂⟩ := ProbComp.support_nonempty (m₂ z₁.1)
    have h1 : F * (z₁.2 + z₂.2) ≤ t_tot := ht (z₂.1, z₁.2 + z₂.2)
      (OracleComp.mem_supportWith_bind_iff.mpr
        ⟨z₁, hz₁, OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂, hz₂, rfl⟩⟩)
    nlinarith
  have hstep₂ z₁ (hz₁ : z₁ ∈ m₁.support) :
      (∑' z₂, (m₂ z₁.1).eval z₂ *
          ⨅ (v : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f x.mem z₂.1 v),
          (evalRand w₂ p (t_tot - F * (z₁.2 + z₂.2)) ⟨pc + (compileCodeMultiWithRand isExact cap
            (multiRandCode C a) (.seq c₁ c₂)).size, v⟩).toOuterMeasure E) ≤
        (⨅ (u : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f x.mem z₁.1 u),
          (evalRand w₂ p (t_tot - F * z₁.2) ⟨pc + (compileCodeMultiWithRand isExact cap
            (multiRandCode C a) c₁).size, u⟩).toOuterMeasure E) +
          q * expectedQueries (m₂ z₁.1) := by
    refine multiFirstTry_lift_step fun u hu => ?_
    have h2' := ih₂ z₁ hz₁ u _ (t_tot - F * z₁.2) hu.1 hu.2.1 trivial hp₂ fun z₂ hz₂ => by
      have h1 : F * (z₁.2 + z₂.2) ≤ t_tot := ht (z₂.1, z₁.2 + z₂.2)
        (OracleComp.mem_supportWith_bind_iff.mpr
          ⟨z₁, hz₁, OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂, hz₂, rfl⟩⟩)
      have := Nat.mul_add F z₁.2 z₂.2
      change F * z₂.2 ≤ t_tot - F * z₁.2
      omega
    simp only [Code.size_rename, Nat.sub_zero] at h2'
    refine ⟨u.mem, _, _, hu.2.2, fun z₂ _ _ => le_of_eq ?_, h2'⟩
    have hpc_eq : pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a) c₁).size +
        (compileCodeMultiWithRand isExact cap (multiRandCode C a) c₂).size =
        pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a) (c₁.seq c₂)).size := by
      rw [compileCodeMultiWithRand_seq]
      exact Nat.add_assoc pc _ _
    rw [hpc_eq, Nat.mul_add, ← Nat.sub_sub]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, Cslib.Probability.PMF.tsum_bind_mul,
    Cslib.Probability.PMF.tsum_pure_mul]
  exact multiFirstTry_bind_sum (combine := fun z₁ z₂ => (z₂.1, z₁.2 + z₂.2))
    hstep₂ (ih₁ x pc t_tot hxb hr trivial hp'.append_left ht₁)

private theorem multiFirstTry_rand {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) {p : Program .exact n} {E : Set (RandCfg n)}
    (hE : E ⊆ RandCfg.haltedSet n) (d s : Fin r) {x₀ : Data r} (hwf : Fits w₁ (x₀.regs s)) :
    multiCodeFirstTry (isExact := isExact) C a r base S w₁ w₂ maxBits n f p E (.rand d s) x₀
      (ProbComp.unifFin (x₀.regs s) >>= fun k => pure (x₀.set d k.val, 1)) := by
  intro x pc t_tot hxb hr _ hp ht
  set m : ProbComp (Data r × ℕ) :=
    ProbComp.unifFin (x₀.regs s) >>= fun k => pure (x₀.set d k.val, 1)
  set F := randMultiFirstTryFactor C a maxBits
  have hFrand : multiRandFirstTrySteps C a ≤ F := Nat.le_max_right _ _
  have hp' : p.Contains pc (((multiRandCode C a d s).rename f).assemble pc) := by
    rwa [compileCodeMultiWithRand_rand] at hp
  have hft := multiRandCode_rename_firstTry_halted_le (r := r) (C := C) (a := a) (base := base)
    (S := S) (w₁ := w₁) (w₂ := w₂) (t_rem := t_tot - F) hf hw₂ hC d s hxb hr hp' hE
  have hF_le : F ≤ t_tot := by
    have h1 := ht (x₀.set d 0, 1) (OracleComp.mem_supportWith_bind_iff.mpr
      ⟨⟨0, Nat.succ_pos _⟩, ProbComp.mem_support_unifFin _ _, rfl⟩)
    simpa only [mul_one, Nat.sub_zero] using h1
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
    Cslib.Probability.PMF.tsum_pure_mul, compileCodeMultiWithRand_rand, hqeq, mul_one, Nat.sub_zero]
  refine (tsum_le_tsum fun k => mul_le_mul_right (le_iInf₂ fun w ⟨hwb, hwr, hwm⟩ =>
    iInf₂_le w ⟨hwb, hwr, fun j _ => congrFun hwm j⟩) _).trans (hft.trans (add_le_add hmono hqle))

private theorem multi_firstTry_core {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits)
    {src : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w₁ S c src m) :
    multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E c src m ∧
      ∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
        multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body src m := by
  let cap := oversampleCap C a
  set F := randMultiFirstTryFactor C a maxBits
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  induction h with
  | @skip x₀ =>
    refine ⟨fun x pc t_tot hxb hr _ _ _ => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    simp only [ProbComp.eval_pure, Cslib.Probability.PMF.tsum_pure_mul, Nat.mul_zero, Nat.sub_zero,
      compileCodeMultiWithRand_skip, Code.size, Cslib.Program.Code.size, Nat.add_zero]
    exact (iInf₂_le x ⟨hxb, hr, fun _ _ => rfl⟩).trans le_self_add
  | @op o x₀ y₀ hb ho =>
    refine ⟨fun x pc t_tot hxb hr _ hp ht => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨yt, hyt, hry, hmy⟩ := compileOpMulti_execBounded hw₂ (cap_mul_le hC) hfit hbits hr hb ho
    have htb : F ≤ t_tot := by simpa only [Nat.mul_one, Nat.sub_zero] using ht (y₀, 1) rfl
    have hstep := execWithin_rename_evalRand_le hf hyt.toExecWithin rfl
      (by simpa [compileCodeMultiWithRand_op] using hp) hE (t_rem := t_tot - F)
    have hmono := evalRand_toOuterMeasure_mono w₂ p ⟨pc, x⟩ hE
      (show multiStepFactor cap maxBits + (t_tot - F) ≤ t_tot by omega)
    simp only [ProbComp.eval_pure, Cslib.Probability.PMF.tsum_pure_mul, Nat.mul_one, Nat.sub_zero,
      compileCodeMultiWithRand_op]
    exact ((iInf₂_le (yt.extend f x) ⟨Data.Bounded.extend hf hry.tgt_bounded hxb, by
      simpa [Data.comap_extend hf] using hry, hmy⟩).trans (hstep.trans hmono)).trans le_self_add
  | @rand d s x₀ hwf =>
    exact ⟨multiFirstTry_rand hf hw₂ hC hE d s hwf, fun u _ _ hc => by cases u <;> cases hc⟩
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
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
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
    obtain ⟨-, ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step (L := 0) htb hrel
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
    have hm_ft := (multi_firstTry_core (Fin.castAdd_injective (multiRegs r D) r) hw₂ hC hfit
      hEf le_rfl h).1 t₁ _ (F * T + 1) ht₁b hrel₁ trivial hpm fun z hz =>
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
    have hs1 : evalRand w₂ p (F * T + 2 + 1) ⟨0, tgt⟩ = evalRand w₂ p (F * T + 2) ⟨1, t₁⟩ :=
      evalRand_of_step (stepRand_op (s := ⟨0, tgt⟩) hp_unfold.append_left.head
        (by simp [Op.exactWidth, Op.eval, StandardOp.evalExact, Data.put, fits_self, t₁]))
    have hs2 : evalRand w₂ p (F * T + 2) ⟨1, t₁⟩ =
        evalRand w₂ p (F * T + 1) ⟨2 + (negBr.size + 1), t₁⟩ := by
      have hc : (Cond.lt wSlot (Fin.castAdd r (multiWidthReg r D))).Holds t₁ := by
        change t₁.regs wSlot < t₁.regs _
        rw [hwSlot, hw₁eq]
        omega
      have hst := stepRand_branch (w := w₂) (s := ⟨1, t₁⟩) hpbr.head
      simp only [hc, ↓reduceIte] at hst
      exact evalRand_of_step (by
        change stepRand w₂ p (.running ⟨1, t₁⟩) =
          pure (RandCfg.running ⟨0 + 1 + negBr.size + 2, t₁⟩) at hst
        simpa only [show 0 + 1 + negBr.size + 2 = 2 + (negBr.size + 1) by omega] using hst)
    have hqR : expectedQueries m ≤ R := by
      simpa [expectedQueries] using OracleComp.expectedCost_le_of_isCostBounded ProbComp.unifOracle
        hR
    rw [hs1, hs2]
    exact hlhs.trans (hm_ft.trans (add_le_add le_rfl
      ((mul_le_mul_right hqR (maxRejectProb C a w₁ w₂)).trans_eq (mul_comm _ _))))

/-- Parameterized deterministic-clock first-try probability bound on
`(compileCodeRand isExact C a c).program out` for full `ExecRandBounded` derivations (every
`a : ℕ`, `w₁ ≤ C * w₂`): the probability deficit on any source event `E` is `0` when `w₁ ≤ w₂` and
at most `R / 2 ^ (a * w₂)` when `w₂ < w₁`. -/
theorem compileCodeRand_firstTry_halted_le {isExact : Bool} {C a r base S w₁ w₂ T R : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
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
  refine (compileCodeRand_firstTry_aux hw₂ hC hfit out htb hrel h hT hR E).trans
    (add_le_add le_rfl ?_)
  split_ifs
  · exact le_rfl
  · rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_right (maxRejectProb_lt_two_pow hw₂ hC).le _

/-- Strict first-try bound against any positive modulus `0 < M` with `M ≤ 2 ^ w₂` on the shrinking
path (`w₂ < w₁`) when `1 ≤ R` (valid for every `a : ℕ`). -/
theorem compileCodeRand_firstTry_halted_lt {isExact : Bool} {C a r base S w₁ w₂ T R M : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hgt : w₂ < w₁) (hRpos : 1 ≤ R)
    (hMpos : 0 < M) (hM : M ≤ 2 ^ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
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
  have hle := compileCodeRand_firstTry_aux hw₂ hC hfit out htb hrel h hT hR E
  have hnot : ¬w₁ ≤ w₂ := not_le.mpr hgt
  simp only [hnot, ↓reduceIte] at hle
  obtain ⟨bmax, -, hbmax⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin (2 ^ w₁)))) ⟨⟨0, Nat.two_pow_pos w₁⟩, Finset.mem_univ _⟩
    fun b => oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (b.val + 1)
  have hlt : (R : ℝ≥0∞) * maxRejectProb C a w₁ w₂ < (R : ℝ≥0∞) / (M : ℝ≥0∞) ^ a := by
    have hsum := sum_oversampleRejectProb_lt (w₂ := w₂) (d := 3 * C) (a := a) (k := R) (M := M)
      hRpos hMpos hM (bs := fun _ : Fin R => bmax.val)
      fun _ => lt_of_lt_of_le bmax.isLt (width_le_radix_three_mul hw₂ hC)
    simpa [maxRejectProb, hbmax] using hsum
  exact lt_of_le_of_lt hle (ENNReal.add_lt_add_left
    (ne_top_of_le_ne_top ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)) hlt)

end Cslib.WordRAM.WordSize

end
