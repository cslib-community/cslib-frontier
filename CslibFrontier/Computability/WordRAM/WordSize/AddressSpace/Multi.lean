/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Multi
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftReadOnly
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.ResizeWord
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Linarith

/-!
# Multi-limb word-size simulation for address-space word RAMs (`w₁ ≤ C * w₂`)

This module compiles structured address-space programs running at uniform CPU and port width `w₁`
over `wordBasis isExact` into exact-basis programs with the same capability signature `σ` running at
uniform CPU and port width `w₂ ≥ 2` with `w₁ ≤ C * w₂`. Source registers are encoded as `d = 3 * C`
little-endian half-word (`Multiword.radix w₂`) limbs, and each port `t` is tightly packed starting
at a compile-time anchor `baseOf t` with live target frontier
`baseOf t + packedWords (src t).frontier w₁ w₂` and preservation of cells below `baseOf t`. The
target register file extends `multiRegs r d` with `k` logical-frontier slots indexed by an injection
`portIdx : ι → Fin k`; the twelve resize scratch lanes reuse the head of `multiScratchCount d`.

Every flat data step (const, copy, ALU, load, and store) delegates to `compileOpMulti`: stores lift
through `Code.ofCode` using their `canWrite` witness, loads from possibly read-only ports lift
through `Code.ofCodeReadOnly` using `compileOpMulti_load_storeFree`, and register-only operations
lift port-free through `Code.ofCodeRegOnly` at `L = 0`. Control flow evaluates multi-limb guards
with `asMultiCondClean`, normalizes the flag pair to `{0, 1}` with zeroed working scratch and base
register at loop headers, and clears flags at bodies and exits. Growth and shrink delegate to
`WordSize.AddressSpace.growWordCode` and `shrinkWordCode`; the grown index together with
`addressSpaceLen` and `addressSpaceWidth` are expanded into destination limbs by `splitWordCode` and
`copyFromScratch`. A `compileRand` hook delegates `Atom.rand` translation and is irrelevant to
`CodeExecPeak`; `compileMulti` installs a faulting placeholder `rand`.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.asMultiRegs`, `asMultiEmbed`, `asMultiLimb`,
  `asMultiBaseReg`, `asMultiWidthReg`, `asMultiCondReg`, `asMultiOneReg`, `asMultiScratch`,
  `asMultiSizeReg`, `asMultiResizeMap`, `asMultiFlag`: register layout and loop-header flag test.
* `Cslib.WordRAM.WordSize.AddressSpace.asMaxConstBits`, `asMultiStepFactor`: compile-time literal
  bit-length bound and per-step dilation.
* `Cslib.WordRAM.WordSize.AddressSpace.ASMultiWorkZero`, `ASMultiScratchZero`, `clearASMultiFlags`,
  `clearASMultiAll`, `asMultiCondClean`: canonical scratch predicates, clearing epilogues, and
  normalized guard evaluation.
* `Cslib.WordRAM.WordSize.AddressSpace.ASMultiRel`: multi-limb simulation invariant relating
  `w₁`-bounded source data and `w₂`-bounded target data across all ports.
* `Cslib.WordRAM.WordSize.AddressSpace.compileMultiWithRand`, `compileMulti`: structured
  multi-limb compiler with pluggable `rand` hook and its deterministic specialization.

## Main results

* `Cslib.WordRAM.WordSize.AddressSpace.clearASMultiFlags_execPeak`, `clearASMultiAll_execPeak`,
  `asMultiCondClean_execPeak`: scratch-clearing and guard-evaluation `CodeExecPeak` lemmas.
* `Cslib.WordRAM.WordSize.AddressSpace.compileMultiWithRand_execPeak`,
  `compileMultiWithRand_execPeak_loop`, `compileMulti_execPeak`: deterministic `CodeExecPeak`
  simulation and synced loop-header form with exact per-run packed peaks, global per-port ceiling
  bounds, scratch zeroing, unused `sizeReg` preservation, and preserved `< baseOf t` backgrounds.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.Multiword (radix value Bounded)
open Cslib.WordRAM.Multiword.Exact (clearCode isRegOnly_clearCode exec_clearCode divModSteps)

variable {ι : Type*} {σ : AddressSpaceSig ι}

/-! ## Register layout, step factor, and simulation relation -/

/-- Target register count for multi-limb simulation with `r` source registers of `d` limbs each and
`k` logical frontier slots. -/
abbrev asMultiRegs (r d k : ℕ) : ℕ := multiRegs r d + k

/-- Embed the `multiRegs r d` window of `Compile.MultiBase` into `asMultiRegs r d k`. -/
abbrev asMultiEmbed (r d k : ℕ) (i : Fin (multiRegs r d)) : Fin (asMultiRegs r d k) :=
  Fin.castAdd k i

/-- Physical register holding limb `l` of logical source register `i`. -/
abbrev asMultiLimb (r d k : ℕ) (i : Fin r) (l : Fin d) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiLimb r d i l)

/-- Per-operation base-anchor scratch register inherited from `multiBaseReg`. -/
abbrev asMultiBaseReg (r d k : ℕ) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiBaseReg r d)

/-- Physical register holding logical source width `w₁`. -/
abbrev asMultiWidthReg (r d k : ℕ) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiWidthReg r d)

/-- Physical register holding the Boolean guard flag. -/
abbrev asMultiCondReg (r d k : ℕ) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiCondReg r d)

/-- Physical register holding `1` alongside `asMultiCondReg` at compiled branch/loop guards. -/
abbrev asMultiOneReg (r d k : ℕ) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiOneReg r d)

/-- Working scratch window of `multiScratchCount d` registers. -/
abbrev asMultiScratch (r d k : ℕ) (m : Fin (multiScratchCount d)) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiScratch r d m)

/-- Physical register holding the logical frontier of the `j`-th port slot. -/
abbrev asMultiSizeReg (r d k : ℕ) (j : Fin k) : Fin (asMultiRegs r d k) :=
  ⟨multiRegs r d + j.val, Nat.add_lt_add_left j.isLt _⟩

/-- Injective embedding of the twelve resize lanes into the head of the scratch window. -/
abbrev asMultiResizeMap (r d k : ℕ) (i : Fin 12) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (scratchEmbed r d 12 (by omega) i)

/-- Flag-equality test `asMultiCondReg = asMultiOneReg` guarding compiled branches and loops. -/
abbrev asMultiFlag (r d k : ℕ) : Cond (asMultiRegs r d k) :=
  .eq (asMultiCondReg r d k) (asMultiOneReg r d k)

/-- Maximum `Nat.log 2 v + 1` over `Op.const _ v` atoms in an address-space program (`0` when no
constant atom is present). -/
@[expose] def asMaxConstBits {B : Basis} {r : ℕ} : AddressSpace.Code σ B r → ℕ
  | Cslib.Program.Code.skip => 0
  | Cslib.Program.Code.op a =>
    match a with
    | .op (.const _ v) => Nat.log 2 v + 1
    | _ => 0
  | Cslib.Program.Code.seq c₁ c₂ | Cslib.Program.Code.branch _ c₁ c₂ =>
    max (asMaxConstBits c₁) (asMaxConstBits c₂)
  | Cslib.Program.Code.loop _ body | Cslib.Program.Code.loopUntil _ body => asMaxConstBits body

/-- Per-source-step dilation factor of the address-space multi-limb compiler (`d = 3 * C`),
including the per-op base-anchor `const` and `7 * d + 17`-step scratch and flag clear. -/
@[expose] def asMultiStepFactor (C maxBits : ℕ) : ℕ :=
  multiStepFactor C maxBits + (7 * (3 * C) + 18)

private theorem asMultiEmbed_inj (r d k : ℕ) : Function.Injective (asMultiEmbed r d k) :=
  Fin.castAdd_injective _ _

private theorem asMultiResizeMap_inj (r d k : ℕ) :
    Function.Injective (asMultiResizeMap r d k) :=
  (asMultiEmbed_inj r d k).comp (scratchEmbed_injective r d 12 (by omega))

private def IsKept (r d k : ℕ) (j : Fin (asMultiRegs r d k)) : Prop :=
  j.val < r * d ∨ j.val = r * d + 1 ∨ multiRegs r d ≤ j.val

private theorem isKept_limb (r d k : ℕ) (i : Fin r) (l : Fin d) :
    IsKept r d k (asMultiLimb r d k i l) :=
  .inl (multiLimb_lt r d i l)

private theorem isKept_width (r d k : ℕ) : IsKept r d k (asMultiWidthReg r d k) :=
  .inr (.inl rfl)

private theorem isKept_size (r d k : ℕ) (q : Fin k) : IsKept r d k (asMultiSizeReg r d k q) :=
  .inr (.inr (Nat.le_add_right _ _))

private theorem not_isKept_base (r d k : ℕ) : ¬IsKept r d k (asMultiBaseReg r d k) := by
  unfold IsKept
  simp only [asMultiBaseReg, asMultiEmbed, Fin.val_castAdd, multiBaseReg, multiRegs,
    multiScratchCount]
  omega

private theorem not_isKept_cond (r d k : ℕ) : ¬IsKept r d k (asMultiCondReg r d k) := by
  unfold IsKept
  simp only [asMultiCondReg, asMultiEmbed, Fin.val_castAdd, multiCondReg, multiRegs,
    multiScratchCount]
  omega

private theorem not_isKept_one (r d k : ℕ) : ¬IsKept r d k (asMultiOneReg r d k) := by
  unfold IsKept
  simp only [asMultiOneReg, asMultiEmbed, Fin.val_castAdd, multiOneReg, multiRegs,
    multiScratchCount]
  omega

private theorem not_isKept_scratch (r d k : ℕ) (m : Fin (multiScratchCount d)) :
    ¬IsKept r d k (asMultiScratch r d k m) := by
  have hm := m.isLt
  unfold IsKept
  dsimp only [multiScratchCount] at hm
  simp only [asMultiScratch, asMultiEmbed, Fin.val_castAdd, multiScratch, multiRegs,
    multiScratchCount]
  omega

private theorem not_isKept_resize (r d k : ℕ) (m : Fin 12) :
    ¬IsKept r d k (asMultiResizeMap r d k m) :=
  not_isKept_scratch r d k ⟨m.val, by
    dsimp only [multiScratchCount]
    omega⟩

private theorem ne_of_isKept {r d k : ℕ} {a b : Fin (asMultiRegs r d k)}
    (ha : IsKept r d k a) (hb : ¬IsKept r d k b) : a ≠ b :=
  fun h => hb (h ▸ ha)

private theorem size_ne_embed {r d k : ℕ} (q : Fin k) (i : Fin (multiRegs r d)) :
    asMultiSizeReg r d k q ≠ asMultiEmbed r d k i := fun h => by
  have hv := congrArg Fin.val h
  have hi := i.isLt
  simp only [asMultiEmbed, Fin.val_castAdd] at hv
  omega

private theorem size_inj {r d k : ℕ} : Function.Injective (asMultiSizeReg r d k) := fun _ _ h =>
  Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp only [asMultiSizeReg] at hv
    omega)

private def asMultiWorkList (r d k : ℕ) : List (Fin (asMultiRegs r d k)) :=
  asMultiBaseReg r d k :: List.ofFn (asMultiScratch r d k)

/-- `asMultiBaseReg` and all `multiScratchCount d` working scratch registers are zero (leaving
`asMultiCondReg` and `asMultiOneReg` unconstrained). -/
@[expose] def ASMultiWorkZero (r d k : ℕ) (tgt : AddressSpace.Data ι (asMultiRegs r d k)) :
    Prop :=
  tgt.regs (asMultiBaseReg r d k) = 0 ∧
    ∀ m : Fin (multiScratchCount d), tgt.regs (asMultiScratch r d k m) = 0

/-- Both flag registers, `asMultiBaseReg`, and all working scratch registers are zero. -/
@[expose] def ASMultiScratchZero (r d k : ℕ) (tgt : AddressSpace.Data ι (asMultiRegs r d k)) :
    Prop :=
  tgt.regs (asMultiCondReg r d k) = 0 ∧ tgt.regs (asMultiOneReg r d k) = 0 ∧
    ASMultiWorkZero r d k tgt

/-- Port-free code zeroing `asMultiCondReg` and `asMultiOneReg` (`2` steps). -/
def clearASMultiFlags (r d k : ℕ) : AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  AddressSpace.Code.ofCodeRegOnly (clearCode [asMultiCondReg r d k, asMultiOneReg r d k])

private def clearASMultiScratch (r d k : ℕ) : AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  AddressSpace.Code.ofCodeRegOnly (clearCode (asMultiWorkList r d k))

/-- Port-free code zeroing both flags, `asMultiBaseReg`, and all working scratch registers
(`7 * d + 17` steps). -/
def clearASMultiAll (r d k : ℕ) : AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  .seq (clearASMultiFlags r d k) (clearASMultiScratch r d k)

/-- Evaluate `cd` via `compileCondMulti`, canonicalize `asMultiCondReg` to `0`/`1` with
`asMultiOneReg = 1`, and wipe `asMultiBaseReg` and working scratch (`13 * d + 23` steps). -/
def asMultiCondClean (r d k : ℕ) (cd : Cond r) :
    AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  .seq ((AddressSpace.Code.ofCodeRegOnly (compileCondMulti r d cd)).rename (asMultiEmbed r d k)) <|
  .seq (.branch (asMultiFlag r d k) .skip (.op (.const (asMultiCondReg r d k) 0))) <|
  clearASMultiScratch r d k

/-- Multi-limb simulation invariant linking `w₁`-bounded, uniformly `w₁`-wide source data `src` and
`w₂`-bounded, uniformly `w₂`-wide target data `tgt` with `d` bounded little-endian `radix w₂` limbs
per source register, `w₁` in the width register, per-port logical frontiers in `sizeReg ∘ portIdx`,
and per-port packed memory anchored at `baseOf`. Base, flag, and scratch registers are unconstrained
beyond `tgt_bounded`. -/
structure ASMultiRel {ι : Type*} (r d k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (src : AddressSpace.Data ι r) (tgt : AddressSpace.Data ι (asMultiRegs r d k)) : Prop where
  /-- Source data is bounded at CPU width `w₁`. -/
  src_bounded : src.Bounded w₁
  /-- Target data is bounded at CPU width `w₂`. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Every source port has cell width `w₁`. -/
  src_width : ∀ t, (src.addressSpaces t).width = w₁
  /-- Every target port has cell width `w₂`. -/
  tgt_width : ∀ t, (tgt.addressSpaces t).width = w₂
  /-- The width register holds `w₁`. -/
  width_eq : tgt.regs (asMultiWidthReg r d k) = w₁
  /-- Every limb of every logical register is strictly below `radix w₂`. -/
  limbs_bounded : ∀ (i : Fin r) (l : Fin d), tgt.regs (asMultiLimb r d k i l) < radix w₂
  /-- Each logical register's `d` limbs reconstruct `src.regs i` in base `radix w₂`. -/
  reg_eq : ∀ i : Fin r,
    Nat.ofDigits (radix w₂) (List.ofFn fun l : Fin d => tgt.regs (asMultiLimb r d k i l)) =
      src.regs i
  /-- Each target port's frontier is `baseOf t + packedWords (src t).frontier w₁ w₂`. -/
  frontier_eq : ∀ t, (tgt.addressSpaces t).frontier =
    baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂
  /-- Each port's `sizeReg` stores its source logical frontier. -/
  size_eq : ∀ t, tgt.regs (asMultiSizeReg r d k (portIdx t)) = (src.addressSpaces t).frontier
  /-- Each target port tightly packs the corresponding source port above `baseOf t`. -/
  packed : ∀ t, PackedMem (baseOf t) (src.addressSpaces t).frontier w₁ w₂
    (src.addressSpaces t).mem (tgt.addressSpaces t).mem

private theorem asMultiRel_of_kept {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {x y : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x) (hyb : y.Bounded w₂)
    (has : y.addressSpaces = x.addressSpaces)
    (hkept : ∀ j, IsKept r d k j → y.regs j = x.regs j) :
    ASMultiRel r d k w₁ w₂ portIdx baseOf src y where
  src_bounded := hrel.src_bounded
  tgt_bounded := hyb
  src_width := hrel.src_width
  tgt_width t := has ▸ hrel.tgt_width t
  width_eq := (hkept _ (isKept_width r d k)).trans hrel.width_eq
  limbs_bounded i l := hkept _ (isKept_limb r d k i l) ▸ hrel.limbs_bounded i l
  reg_eq i := by
    simp only [hkept _ (isKept_limb r d k i _)]
    exact hrel.reg_eq i
  frontier_eq t := has ▸ hrel.frontier_eq t
  size_eq t := (hkept _ (isKept_size r d k (portIdx t))).trans (hrel.size_eq t)
  packed t := has ▸ hrel.packed t

private theorem asMultiRel_set_scratch {r d k w₁ w₂ v : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {x : AddressSpace.Data ι (asMultiRegs r d k)}
    {j : Fin (asMultiRegs r d k)} (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x)
    (hj : ¬IsKept r d k j) (hv : Fits w₂ v) :
    ASMultiRel r d k w₁ w₂ portIdx baseOf src (x.set j v) :=
  asMultiRel_of_kept hrel (hrel.tgt_bounded.set hv) rfl fun _ hk =>
    Function.update_of_ne (ne_of_isKept hk hj) _ _

private theorem toMultiRel {r d k base S w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {mem : ℕ → ℕ} {src : AddressSpace.Data ι r} {srcF : WordRAM.Data r}
    {x : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x)
    (hmemF : ∀ a, Fits w₂ (mem a)) (hsregs : srcF.regs = src.regs)
    (hbase : x.regs (asMultiBaseReg r d k) = base)
    (hpack : PackedMem base S w₁ w₂ srcF.mem mem) :
    MultiRel r d base S w₁ w₂ srcF ⟨(x.comap (asMultiEmbed r d k)).regs, mem⟩ where
  tgt_bounded := ⟨(hrel.tgt_bounded.comap _).1, hmemF⟩
  src_regs_lt i := hsregs ▸ hrel.src_bounded.1 i
  base_eq := hbase
  width_eq := hrel.width_eq
  limbs_bounded i _ ha := by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
    exact hrel.limbs_bounded i l
  reg_eq i := by
    change Nat.ofDigits (radix w₂)
      ((List.ofFn (multiLimb r d i)).map (x.comap (asMultiEmbed r d k)).regs) = srcF.regs i
    rw [List.map_ofFn]
    exact (hrel.reg_eq i).trans (congrFun hsregs.symm i)
  packed := hpack

private theorem fromMultiRel_regs {r d k base S w₁ w₂ : ℕ} {srcF : WordRAM.Data r}
    {yd : WordRAM.Data (multiRegs r d)} {y : AddressSpace.Data ι (asMultiRegs r d k)}
    (hryd : MultiRel r d base S w₁ w₂ srcF yd)
    (hin : ∀ i : Fin (multiRegs r d), y.regs (asMultiEmbed r d k i) = yd.regs i) :
    y.regs (asMultiWidthReg r d k) = w₁ ∧
    (∀ (i : Fin r) (l : Fin d), y.regs (asMultiLimb r d k i l) < radix w₂) ∧
    ∀ i : Fin r,
      Nat.ofDigits (radix w₂) (List.ofFn fun l : Fin d => y.regs (asMultiLimb r d k i l)) =
        srcF.regs i := by
  refine ⟨(hin _).trans hryd.width_eq,
    fun i l => hin (multiLimb r d i l) ▸ hryd.limbs_bounded i _ (List.mem_ofFn.mpr ⟨l, rfl⟩),
    fun i => ?_⟩
  have hr := hryd.reg_eq i
  simp only [value, multiLimbList, List.map_ofFn, Function.comp_def] at hr
  simp only [asMultiLimb, hin]
  exact hr

/-! ## Compiler definition -/

private def withClear {r d k : ℕ}
    (c : AddressSpace.Code σ .exact (asMultiRegs r d k)) :
    AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  .seq c (clearASMultiAll r d k)

private def liftFlatOp (isExact : Bool) (C : ℕ) {r k : ℕ} (t : ι) (ht : (σ t).canWrite = true)
    (base : ℕ) (o : WordRAM.Op (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k) :=
  .seq (.op (.const (asMultiBaseReg r (3 * C) k) base))
    ((AddressSpace.Code.ofCode t ht (compileOpMulti isExact C o)).rename
      (asMultiEmbed r (3 * C) k))

private def liftFlatOpRO (isExact : Bool) (C : ℕ) {r k : ℕ} (t : ι)
    (base : ℕ) (o : WordRAM.Op (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k) :=
  .seq (.op (.const (asMultiBaseReg r (3 * C) k) base))
    ((AddressSpace.Code.ofCodeReadOnly t (compileOpMulti isExact C o)).rename
      (asMultiEmbed r (3 * C) k))

private def liftFlatOpReg (isExact : Bool) (C : ℕ) {r k : ℕ}
    (o : WordRAM.Op (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k) :=
  .seq (.op (.const (asMultiBaseReg r (3 * C) k) 0))
    ((AddressSpace.Code.ofCodeRegOnly (compileOpMulti isExact C o)).rename
      (asMultiEmbed r (3 * C) k))

private def storeWordToLimbs (r d : ℕ) (dst : Fin r) : WordRAM.Code .exact (multiRegs r d) :=
  .seq ((splitWordCode d).rename (scratchEmbed r d (d + 5) (by omega)))
    (copyFromScratch r d 5 (by omega) dst)

private def storeKeptToLimbs {r d k : ℕ} (dst : Fin r) (s : Fin (asMultiRegs r d k)) :
    AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  .seq (.op (.copy (asMultiResizeMap r d k 4) s))
    ((AddressSpace.Code.ofCodeRegOnly (storeWordToLimbs r d dst)).rename (asMultiEmbed r d k))

private def setupResize {r d k : ℕ} (portIdx : ι → Fin k) (baseOf : ι → ℕ) (t : ι) :
    AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  .seq (.op (.const (asMultiResizeMap r d k 0) (baseOf t))) <|
  .seq (.op (.copy (asMultiResizeMap r d k 9) (asMultiWidthReg r d k))) <|
  .op (.copy (asMultiResizeMap r d k 10) (asMultiSizeReg r d k (portIdx t)))

private def bumpSize {r d k : ℕ} (op : BinOp) (q : Fin k) :
    AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  .seq (.op (.const (asMultiResizeMap r d k 0) 1))
    (.op (.exactBin op (asMultiSizeReg r d k q) (asMultiSizeReg r d k q)
      (asMultiResizeMap r d k 0)))

private def compileOpMAS (isExact : Bool) (C : ℕ) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ) :
    AddressSpace.Op σ (wordBasis isExact) r →
      AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)
  | .const dst v => withClear (liftFlatOpReg isExact C (.const dst v))
  | .copy dst s => withClear (liftFlatOpReg isExact C (.copy dst s))
  | .alu f dst args => withClear (liftFlatOpReg isExact C (.alu f dst args))
  | .store t ht a s => withClear (liftFlatOp isExact C t ht (baseOf t) (.store a s))
  | .load dst t a => withClear (liftFlatOpRO isExact C t (baseOf t) (.load dst a))
  | .shrink t hs => withClear <|
      .seq (setupResize portIdx baseOf t) <|
      .seq ((shrinkWordCode t hs).rename (asMultiResizeMap r (3 * C) k)) <|
      bumpSize .sub (portIdx t)
  | .addressSpaceLen dst t =>
    withClear (storeKeptToLimbs dst (asMultiSizeReg r (3 * C) k (portIdx t)))
  | .addressSpaceWidth dst _ =>
    withClear (storeKeptToLimbs dst (asMultiWidthReg r (3 * C) k))

private def compileGrowMAS (C : ℕ) {r k : ℕ} (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (dst : Fin r) (t : ι) (hg : (σ t).canGrow = true) :
    AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k) :=
  withClear <|
    .seq (storeKeptToLimbs dst (asMultiSizeReg r (3 * C) k (portIdx t))) <|
    .seq (setupResize portIdx baseOf t) <|
    .seq ((growWordCode t hg).rename (asMultiResizeMap r (3 * C) k)) <|
    bumpSize .add (portIdx t)

/-- Compile structured address-space code over `wordBasis isExact` onto the multi-limb exact-basis
target (`3 * C` digits per source register, valid for `2 ≤ w₂` and `w₁ ≤ C * w₂`), clearing scratch
and flags and threading `Atom.rand` through `compileRand`. -/
def compileMultiWithRand (isExact : Bool) (C : ℕ) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)) :
    AddressSpace.Code σ (wordBasis isExact) r →
      AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)
  | Cslib.Program.Code.skip => .skip
  | Cslib.Program.Code.op (.op o) => compileOpMAS isExact C portIdx baseOf o
  | Cslib.Program.Code.op (.grow dst t hg) => compileGrowMAS C portIdx baseOf dst t hg
  | Cslib.Program.Code.op (.rand dst s) => compileRand dst s
  | Cslib.Program.Code.seq c₁ c₂ =>
    .seq (compileMultiWithRand isExact C portIdx baseOf compileRand c₁)
      (compileMultiWithRand isExact C portIdx baseOf compileRand c₂)
  | Cslib.Program.Code.branch cd p q =>
    .seq (asMultiCondClean r (3 * C) k cd)
      (.branch (asMultiFlag r (3 * C) k)
        (.seq (clearASMultiFlags r (3 * C) k)
          (compileMultiWithRand isExact C portIdx baseOf compileRand p))
        (.seq (clearASMultiFlags r (3 * C) k)
          (compileMultiWithRand isExact C portIdx baseOf compileRand q)))
  | Cslib.Program.Code.loop cd body =>
    .seq (asMultiCondClean r (3 * C) k cd)
      (.seq (.loop (asMultiFlag r (3 * C) k)
        (.seq (clearASMultiFlags r (3 * C) k)
          (.seq (compileMultiWithRand isExact C portIdx baseOf compileRand body)
            (asMultiCondClean r (3 * C) k cd))))
        (clearASMultiFlags r (3 * C) k))
  | Cslib.Program.Code.loopUntil cd body =>
    .seq (asMultiCondClean r (3 * C) k cd)
      (.seq (.loopUntil (asMultiFlag r (3 * C) k)
        (.seq (clearASMultiFlags r (3 * C) k)
          (.seq (compileMultiWithRand isExact C portIdx baseOf compileRand body)
            (asMultiCondClean r (3 * C) k cd))))
        (clearASMultiFlags r (3 * C) k))

/-- Deterministic specialization of `compileMultiWithRand`, emitting a faulting target `rand`
placeholder on `Atom.rand` as `compileCodeMulti` does. -/
@[expose] def compileMulti (isExact : Bool) (C : ℕ) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ) (c : AddressSpace.Code σ (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k) :=
  let z : Fin (asMultiRegs r (3 * C) k) := ⟨0, by
    dsimp [asMultiRegs, multiRegs, multiScratchCount]
    omega⟩
  compileMultiWithRand isExact C portIdx baseOf (fun _ _ => .rand z z) c

/-- Equation lemma for `compileMultiWithRand` on `Code.skip`. -/
@[simp] theorem compileMultiWithRand_skip (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)) :
    compileMultiWithRand isExact C portIdx baseOf f .skip = .skip := by
  rw [compileMultiWithRand]

/-- Equation lemma for `compileMultiWithRand` on `Code.rand`. -/
@[simp] theorem compileMultiWithRand_rand (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)) (dst s : Fin r) :
    compileMultiWithRand isExact C portIdx baseOf f (.rand dst s) = f dst s := by
  rw [compileMultiWithRand]

/-- Equation lemma for `compileMultiWithRand` on `Code.seq`. -/
@[simp] theorem compileMultiWithRand_seq (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (c₁ c₂ : AddressSpace.Code σ (wordBasis isExact) r) :
    compileMultiWithRand isExact C portIdx baseOf f (.seq c₁ c₂) =
      .seq (compileMultiWithRand isExact C portIdx baseOf f c₁)
        (compileMultiWithRand isExact C portIdx baseOf f c₂) := by
  rw [compileMultiWithRand]

/-- Equation lemma for `compileMultiWithRand` on `Code.branch`. -/
@[simp] theorem compileMultiWithRand_branch (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (cd : Cond r) (p q : AddressSpace.Code σ (wordBasis isExact) r) :
    compileMultiWithRand isExact C portIdx baseOf f (.branch cd p q) =
      .seq (asMultiCondClean r (3 * C) k cd)
        (.branch (asMultiFlag r (3 * C) k)
          (.seq (clearASMultiFlags r (3 * C) k)
            (compileMultiWithRand isExact C portIdx baseOf f p))
          (.seq (clearASMultiFlags r (3 * C) k)
            (compileMultiWithRand isExact C portIdx baseOf f q))) := by
  rw [compileMultiWithRand]

/-- Equation lemma for `compileMultiWithRand` on `Code.loop`. -/
@[simp] theorem compileMultiWithRand_loop (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    compileMultiWithRand isExact C portIdx baseOf f (.loop cd body) =
      .seq (asMultiCondClean r (3 * C) k cd)
        (.seq (.loop (asMultiFlag r (3 * C) k)
          (.seq (clearASMultiFlags r (3 * C) k)
            (.seq (compileMultiWithRand isExact C portIdx baseOf f body)
              (asMultiCondClean r (3 * C) k cd))))
          (clearASMultiFlags r (3 * C) k)) := by
  rw [compileMultiWithRand]

/-- Equation lemma for `compileMultiWithRand` on `Code.loopUntil`. -/
@[simp] theorem compileMultiWithRand_loopUntil (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    compileMultiWithRand isExact C portIdx baseOf f (.loopUntil cd body) =
      .seq (asMultiCondClean r (3 * C) k cd)
        (.seq (.loopUntil (asMultiFlag r (3 * C) k)
          (.seq (clearASMultiFlags r (3 * C) k)
            (.seq (compileMultiWithRand isExact C portIdx baseOf f body)
              (asMultiCondClean r (3 * C) k cd))))
          (clearASMultiFlags r (3 * C) k)) := by
  rw [compileMultiWithRand]

private theorem compileMultiWithRand_op (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (o : AddressSpace.Op σ (wordBasis isExact) r) :
    compileMultiWithRand isExact C portIdx baseOf f (.op o) =
      compileOpMAS isExact C portIdx baseOf o := by
  rw [compileMultiWithRand]

private theorem compileMultiWithRand_grow (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (dst : Fin r) (t : ι) (hg : (σ t).canGrow = true) :
    compileMultiWithRand isExact C portIdx baseOf f (.grow dst t hg) =
      compileGrowMAS C portIdx baseOf dst t hg := by
  rw [compileMultiWithRand]

/-! ## Clearing, condition cleaning, and lifting helpers -/

private theorem clearList_exec [DecidableEq ι] {r d k w₂ : ℕ}
    (ds : List (Fin (asMultiRegs r d k))) (hds : ∀ q ∈ ds, ¬IsKept r d k q)
    {x : AddressSpace.Data ι (asMultiRegs r d k)} (hx : x.Bounded w₂) :
    ∃ y : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (AddressSpace.Code.ofCodeRegOnly (clearCode ds)) x
        (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) ds.length ∧
      y.Bounded w₂ ∧ y.addressSpaces = x.addressSpaces ∧
      (∀ q ∈ ds, y.regs q = 0) ∧ (∀ q ∉ ds, y.regs q = x.regs q) ∧
      ∀ j, IsKept r d k j → y.regs j = x.regs j := by
  obtain ⟨yd, hyd, hy0, _, hyf⟩ := exec_clearCode (w := w₂) ds ⟨x.regs, fun _ => 0⟩
  have hrun := CodeExecPeak.of_execBounded_zero (σ := σ) (x := x)
    (ExecBounded.of_execWithin_regOnly (isRegOnly_clearCode ds) hyd)
  obtain ⟨_, _, ⟨rfl, _⟩, hyb⟩ := (hrun.post_bounded hx).exists_post
  exact ⟨⟨yd.regs, x.addressSpaces⟩, hrun, hyb, rfl, hy0, hyf,
    fun j hj => hyf j fun hm => hds j hm hj⟩

/-- `clearASMultiFlags` zeroes both flag registers in `2` steps, preserving `ASMultiRel`, address
spaces, all `sizeReg` slots, and upgrading `ASMultiWorkZero` to `ASMultiScratchZero`. -/
theorem clearASMultiFlags_execPeak [DecidableEq ι] {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {src : AddressSpace.Data ι r}
    {x : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x) :
    ∃ y : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (clearASMultiFlags r d k) x
        (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 2 ∧
      ASMultiRel r d k w₁ w₂ portIdx baseOf src y ∧ y.addressSpaces = x.addressSpaces ∧
      y.regs (asMultiCondReg r d k) = 0 ∧ y.regs (asMultiOneReg r d k) = 0 ∧
      (ASMultiWorkZero r d k x → ASMultiScratchZero r d k y) ∧
      ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q) := by
  let ds : List (Fin (asMultiRegs r d k)) := [asMultiCondReg r d k, asMultiOneReg r d k]
  obtain ⟨y, hy, hyb, has, hy0, hyf, hkept⟩ := clearList_exec (σ := σ) ds (fun q hq => by
    simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact not_isKept_cond r d k
    · exact not_isKept_one r d k) hrel.tgt_bounded
  have hc0 : y.regs (asMultiCondReg r d k) = 0 := hy0 _ (by simp [ds])
  have ho0 : y.regs (asMultiOneReg r d k) = 0 := hy0 _ (by simp [ds])
  have hout (q : Fin (asMultiRegs r d k)) (hqc : q.val ≠ r * d + 2) (hqo : q.val ≠ r * d + 3) :
      y.regs q = x.regs q :=
    hyf q fun hm => by
      simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> first | exact hqc rfl | exact hqo rfl
  refine ⟨y, hy, asMultiRel_of_kept hrel hyb has hkept, has, hc0, ho0,
    fun ⟨hwb, hws⟩ => ⟨hc0, ho0,
      (hout _ (by simp [asMultiBaseReg]) (by simp [asMultiBaseReg])).trans hwb,
      fun m => (hout _ (by
          simp only [asMultiScratch, asMultiEmbed, Fin.val_castAdd, multiScratch]
          omega)
        (by
          simp only [asMultiScratch, asMultiEmbed, Fin.val_castAdd, multiScratch]
          omega)).trans (hws m)⟩,
    fun q => hkept _ (isKept_size r d k q)⟩

private theorem clearASMultiScratch_execPeak [DecidableEq ι] {r d k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {src : AddressSpace.Data ι r}
    {x : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x) :
    ∃ y : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (clearASMultiScratch r d k) x
        (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) (7 * d + 15) ∧
      ASMultiRel r d k w₁ w₂ portIdx baseOf src y ∧ y.addressSpaces = x.addressSpaces ∧
      ASMultiWorkZero r d k y ∧
      y.regs (asMultiCondReg r d k) = x.regs (asMultiCondReg r d k) ∧
      y.regs (asMultiOneReg r d k) = x.regs (asMultiOneReg r d k) ∧
      ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q) := by
  obtain ⟨y, hy, hyb, has, hy0, hyf, hkept⟩ :=
    clearList_exec (σ := σ) (asMultiWorkList r d k) (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact not_isKept_base r d k
      · obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hq'
        exact not_isKept_scratch r d k m) hrel.tgt_bounded
  have hkeep (q : Fin (asMultiRegs r d k)) (h1 : r * d < q.val) (h2 : q.val < r * d + 4) :
      y.regs q = x.regs q :=
    hyf q fun hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp [asMultiBaseReg] at h1
      · obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hm'
        simp only [asMultiScratch, asMultiEmbed, Fin.val_castAdd, multiScratch] at h2
        omega
  refine ⟨y, ?_, asMultiRel_of_kept hrel hyb has hkept, has,
    ⟨hy0 _ (List.mem_cons_self ..), fun m => hy0 _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨m, rfl⟩))⟩,
    hkeep _ (by simp [asMultiCondReg]) (by simp [asMultiCondReg]),
    hkeep _ (by simp [asMultiOneReg]) (by simp [asMultiOneReg]),
    fun q => hkept _ (isKept_size r d k q)⟩
  change CodeExecPeak w₂ (AddressSpace.Code.ofCodeRegOnly (clearCode (asMultiWorkList r d k))) x _ _
  exact hy.mono_bound (by simp [asMultiWorkList, multiScratchCount])

/-- `clearASMultiAll` zeroes both flags, `asMultiBaseReg`, and all working scratch registers in
`7 * d + 17` steps, preserving `ASMultiRel`, address spaces, and all `sizeReg` slots. -/
theorem clearASMultiAll_execPeak [DecidableEq ι] {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {src : AddressSpace.Data ι r}
    {x : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x) :
    ∃ y : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (clearASMultiAll r d k) x
        (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) (7 * d + 17) ∧
      ASMultiRel r d k w₁ w₂ portIdx baseOf src y ∧ y.addressSpaces = x.addressSpaces ∧
      ASMultiScratchZero r d k y ∧
      ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q) := by
  obtain ⟨u, hu, hru, huas, huc, huo, _, husz⟩ := clearASMultiFlags_execPeak (σ := σ) hrel
  obtain ⟨y, hy, hry, hyas, hyw, hyc, hyo, hysz⟩ := clearASMultiScratch_execPeak (σ := σ) hru
  refine ⟨y, (CodeExecPeak.seq_eq_same hu (fun p => by rw [huas])
    (hy.mono (fun _ pk ⟨hz, hp⟩ => ⟨hz, fun p => (hp p).trans (by rw [huas])⟩) le_rfl)).mono_bound
      (by omega),
    hry, hyas.trans huas, ⟨hyc.trans huc, hyo.trans huo, hyw⟩,
    fun q => (hysz q).trans (husz q)⟩

private theorem liftRegZero_exec [DecidableEq ι] {r d k w₂ T : ℕ}
    {code : WordRAM.Code .exact (multiRegs r d)}
    {x : AddressSpace.Data ι (asMultiRegs r d k)} {yd : WordRAM.Data (multiRegs r d)}
    (hx : x.Bounded w₂)
    (h : ExecBounded w₂ 0 code ⟨(x.comap (asMultiEmbed r d k)).regs, fun _ => 0⟩ yd T) :
    let y : AddressSpace.Data ι (asMultiRegs r d k) :=
      (⟨yd.regs, x.addressSpaces⟩ : AddressSpace.Data ι (multiRegs r d)).extend
        (asMultiEmbed r d k) x
    CodeExecPeak (σ := σ) w₂
      ((AddressSpace.Code.ofCodeRegOnly code).rename (asMultiEmbed r d k)) x
      (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) T ∧
    y.Bounded w₂ ∧ y.addressSpaces = x.addressSpaces ∧
    (∀ i : Fin (multiRegs r d), y.regs (asMultiEmbed r d k i) = yd.regs i) ∧
    ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q) := by
  have he := (CodeExecPeak.of_execBounded_zero (σ := σ)
    (x := x.comap (asMultiEmbed r d k)) h).rename_eq (asMultiEmbed_inj r d k)
  obtain ⟨_, _, ⟨rfl, _⟩, hyb⟩ := (he.post_bounded hx).exists_post
  exact ⟨he, hyb, rfl,
    fun i => AddressSpace.Data.extend_regs_apply (asMultiEmbed_inj r d k) _ _ i,
    fun q => AddressSpace.Data.extend_regs_of_notMem _ _ fun ⟨j, hj⟩ => size_ne_embed q j hj.symm⟩

private theorem asMultiRel_of_regZero {r d k base S w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {src : AddressSpace.Data ι r} {srcF : WordRAM.Data r}
    {x y : AddressSpace.Data ι (asMultiRegs r d k)} {yd : WordRAM.Data (multiRegs r d)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x)
    (hsrc' : (⟨srcF.regs, src.addressSpaces⟩ : AddressSpace.Data ι r).Bounded w₁)
    (hryd : MultiRel r d base S w₁ w₂ srcF yd) (hyb : y.Bounded w₂)
    (has : y.addressSpaces = x.addressSpaces)
    (hin : ∀ i : Fin (multiRegs r d), y.regs (asMultiEmbed r d k i) = yd.regs i)
    (hsz : ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q)) :
    ASMultiRel r d k w₁ w₂ portIdx baseOf ⟨srcF.regs, src.addressSpaces⟩ y := by
  obtain ⟨hweq, hlb, hre⟩ := fromMultiRel_regs hryd hin
  exact ⟨hsrc', hyb, hrel.src_width, fun p => has ▸ hrel.tgt_width p, hweq, hlb, hre,
    fun p => has ▸ hrel.frontier_eq p, fun p => (hsz _).trans (hrel.size_eq p),
    fun p => has ▸ hrel.packed p⟩

/-- `asMultiCondClean` evaluates `cd` into a canonical `0`/`1` flag in `asMultiCondReg` with
`asMultiOneReg = 1` and establishes `ASMultiWorkZero` in `13 * d + 23` steps, preserving
`ASMultiRel`, address spaces, and all `sizeReg` slots. -/
theorem asMultiCondClean_execPeak [DecidableEq ι] {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} (hw₂ : 1 ≤ w₂) (cd : Cond r) {src : AddressSpace.Data ι r}
    {x : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x) :
    ∃ v : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (asMultiCondClean r d k cd) x
        (fun z pk => z = v ∧ ∀ p, pk p = (x.addressSpaces p).frontier) (13 * d + 23) ∧
      ASMultiRel r d k w₁ w₂ portIdx baseOf src v ∧ v.addressSpaces = x.addressSpaces ∧
      v.regs (asMultiOneReg r d k) = 1 ∧
      v.regs (asMultiCondReg r d k) = (if cd.Holds ⟨src.regs, fun _ => 0⟩ then 1 else 0) ∧
      ASMultiWorkZero r d k v ∧
      ∀ q : Fin k, v.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q) := by
  have hmrel := toMultiRel (S := 0) (mem := fun _ => 0) (srcF := ⟨src.regs, fun _ => 0⟩) hrel
    (fun _ => fits_zero w₂) rfl rfl (packedMem_zero (by omega) fun _ _ _ => rfl)
  obtain ⟨yd, hyd, hryd, _, hy1, hyiff⟩ := compileCondMulti_execBounded (L := 0) hw₂ cd hmrel
  obtain ⟨he1, hu₁b, hu₁as, hin, hu₁sz⟩ := liftRegZero_exec (σ := σ) hrel.tgt_bounded hyd
  set u₁ := (⟨yd.regs, x.addressSpaces⟩ : AddressSpace.Data ι (multiRegs r d)).extend
    (asMultiEmbed r d k) x
  have hru₁ : ASMultiRel r d k w₁ w₂ portIdx baseOf src u₁ :=
    asMultiRel_of_regZero hrel hrel.src_bounded hryd hu₁b hu₁as hin hu₁sz
  have h1' : u₁.regs (asMultiOneReg r d k) = 1 := (hin _).trans hy1
  have hiff' : u₁.regs (asMultiCondReg r d k) = 1 ↔ cd.Holds ⟨src.regs, fun _ => 0⟩ :=
    (hin (multiCondReg r d)).symm ▸ hyiff
  have hnorm : ∃ w : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) (B := .exact) w₂
        (.branch (asMultiFlag r d k) .skip (.op (.const (asMultiCondReg r d k) 0))) u₁
        (fun z pk => z = w ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 3 ∧
      ASMultiRel r d k w₁ w₂ portIdx baseOf src w ∧ w.addressSpaces = x.addressSpaces ∧
      w.regs (asMultiOneReg r d k) = 1 ∧
      w.regs (asMultiCondReg r d k) = (if cd.Holds ⟨src.regs, fun _ => 0⟩ then 1 else 0) ∧
      ∀ q : Fin k, w.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q) := by
    by_cases hc : cd.Holds ⟨src.regs, fun _ => 0⟩
    · exact ⟨u₁, (CodeExecPeak.branch_pos (c := asMultiFlag r d k) (x := u₁)
        (show u₁.regs (asMultiCondReg r d k) = u₁.regs (asMultiOneReg r d k) by
          rw [h1', hiff'.mpr hc])
        (.skip ⟨rfl, fun _ => rfl⟩)).mono_bound (by decide),
        hru₁, hu₁as, h1', (ite_eq_left hc).symm ▸ hiff'.mpr hc, hu₁sz⟩
    · refine ⟨u₁.set (asMultiCondReg r d k) 0, CodeExecPeak.branch_neg (c := asMultiFlag r d k)
        (show u₁.regs (asMultiCondReg r d k) ≠ u₁.regs (asMultiOneReg r d k) by
          rw [h1']
          exact mt hiff'.mp hc)
        (CodeExecPeak.const (fits_zero w₂)),
        asMultiRel_set_scratch hru₁ (not_isKept_cond r d k) (fits_zero w₂), rfl,
        (Function.update_of_ne (fun h => by
          have := congrArg Fin.val h
          simp [asMultiOneReg, asMultiCondReg] at this) _ _).trans h1',
        by simp [AddressSpace.Data.set, hc],
        fun q => (Function.update_of_ne (size_ne_embed q _) _ _).trans (hu₁sz q)⟩
  obtain ⟨w, he2, hrw, hwas, hw1, hwc, hwsz⟩ := hnorm
  obtain ⟨v, he3, hrv, hvas, hvw, hvc, hvo, hvsz⟩ := clearASMultiScratch_execPeak (σ := σ) hrw
  refine ⟨v, (CodeExecPeak.seq_eq_same he1 (fun _ => le_rfl)
    (CodeExecPeak.seq_eq_same he2 (fun p => by rw [hu₁as, hwas])
      (he3.mono (fun _ pk ⟨hz, hp⟩ => ⟨hz, fun p => (hp p).trans (by rw [hwas])⟩)
        le_rfl))).mono_bound (by omega),
    hrv, hvas.trans hwas, hvo.trans hw1, hvc.trans hwc, hvw,
    fun q => (hvsz q).trans (hwsz q)⟩

private theorem flag_holds {r d k : ℕ} {u : AddressSpace.Data ι (asMultiRegs r d k)}
    {Q : Prop} [Decidable Q] (h1 : u.regs (asMultiOneReg r d k) = 1)
    (hc : u.regs (asMultiCondReg r d k) = if Q then 1 else 0) :
    (asMultiFlag r d k).Holds ⟨u.regs, fun _ => 0⟩ ↔ Q := by
  change u.regs (asMultiCondReg r d k) = u.regs (asMultiOneReg r d k) ↔ Q
  rw [h1, hc]
  split_ifs with h <;> simp [h]

/-! ## Per-atom correctness -/

private def PreClearPost {ι : Type*} (r d k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (tgt : AddressSpace.Data ι (asMultiRegs r d k))
    (post : AddressSpace.Data ι r → (ι → ℕ) → Prop)
    (u : AddressSpace.Data ι (asMultiRegs r d k)) (pk : ι → ℕ) : Prop :=
  ∃ y pk₁, post y pk₁ ∧ ASMultiRel r d k w₁ w₂ portIdx baseOf y u ∧
    (∀ p, pk p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
    (∀ j : Fin k, j ∉ Set.range portIdx →
      u.regs (asMultiSizeReg r d k j) = tgt.regs (asMultiSizeReg r d k j)) ∧
    ∀ p a, a < baseOf p → (u.addressSpaces p).mem a = (tgt.addressSpaces p).mem a

private def SimPost {ι : Type*} (r d k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (tgt : AddressSpace.Data ι (asMultiRegs r d k))
    (post : AddressSpace.Data ι r → (ι → ℕ) → Prop)
    (z : AddressSpace.Data ι (asMultiRegs r d k)) (pk₂ : ι → ℕ) : Prop :=
  (∃ y pk₁, post y pk₁ ∧ ASMultiRel r d k w₁ w₂ portIdx baseOf y z ∧
    ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
  (ASMultiScratchZero r d k tgt → ASMultiScratchZero r d k z) ∧
  (∀ j : Fin k, j ∉ Set.range portIdx →
    z.regs (asMultiSizeReg r d k j) = tgt.regs (asMultiSizeReg r d k j)) ∧
  ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a

private theorem withClear_exec [DecidableEq ι] {r d k w₁ w₂ T : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {c : AddressSpace.Code σ .exact (asMultiRegs r d k)}
    {tgt : AddressSpace.Data ι (asMultiRegs r d k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (h : CodeExecPeak w₂ c tgt (PreClearPost r d k w₁ w₂ portIdx baseOf tgt post) T) :
    CodeExecPeak w₂ (withClear c) tgt
      (SimPost r d k w₁ w₂ portIdx baseOf tgt post) (T + (7 * d + 17)) :=
  h.frontier_le.seq fun _ pk ⟨⟨y, pk₁, hp, hru, hpk, hout, hbg⟩, hfr⟩ => by
    obtain ⟨z, e, hrz, has, hzs, hsz⟩ := clearASMultiAll_execPeak (σ := σ) hru
    refine e.mono (fun _ pk₂ ⟨hz, hpk₂⟩ => ?_) le_rfl
    rw [show (fun p => max (pk p) (pk₂ p)) = pk from
      funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hfr p))]
    exact hz ▸ ⟨⟨y, pk₁, hp, hrz, hpk⟩, fun _ => hzs,
      fun j hj => (hsz j).trans (hout j hj), fun p a ha => has ▸ hbg p a ha⟩

private theorem mk_preClear_same {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src src' : AddressSpace.Data ι r} {tgt u : AddressSpace.Data ι (asMultiRegs r d k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop} {pk : ι → ℕ}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src tgt)
    (hp : post src' (fun p => (src.addressSpaces p).frontier))
    (hru : ASMultiRel r d k w₁ w₂ portIdx baseOf src' u)
    (hpk : ∀ p, pk p = (tgt.addressSpaces p).frontier)
    (hout : ∀ j : Fin k, j ∉ Set.range portIdx →
      u.regs (asMultiSizeReg r d k j) = tgt.regs (asMultiSizeReg r d k j))
    (hbg : ∀ p a, a < baseOf p → (u.addressSpaces p).mem a = (tgt.addressSpaces p).mem a) :
    PreClearPost r d k w₁ w₂ portIdx baseOf tgt post u pk :=
  ⟨src', _, hp, hru, fun p => (hpk p).trans (hrel.frontier_eq p), hout, hbg⟩

private theorem liftCompiled_exec [DecidableEq ι] {isExact : Bool}
    {C r k base S w₁ w₂ maxBits : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ} {mem : ℕ → ℕ}
    {lifted : AddressSpace.Code σ .exact (multiRegs r (3 * C))}
    {Has : AddressSpaceStore ι → (ℕ → ℕ) → Prop}
    {o : WordRAM.Op (wordBasis isExact) r} {src : AddressSpace.Data ι r}
    {srcF srcF' : WordRAM.Data r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hbits : maxConstBits (.op o) ≤ maxBits)
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hfitB : Fits w₂ base) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hmemF : ∀ a, Fits w₂ (mem a)) (hsregs : srcF.regs = src.regs)
    (hpack : PackedMem base S w₁ w₂ srcF.mem mem)
    (hb : o.BoundedAccess S srcF) (he : o.eval w₁ srcF = some srcF')
    (hlift : ∀ {x₁ : AddressSpace.Data ι (multiRegs r (3 * C))}
        {yd : WordRAM.Data (multiRegs r (3 * C))},
      x₁.Bounded w₂ → x₁.addressSpaces = tgt.addressSpaces →
      ExecBounded w₂ (base + packedWords S w₁ w₂) (compileOpMulti isExact C o)
        ⟨x₁.regs, mem⟩ yd (multiStepFactor C maxBits) →
      ∃ y₁ : AddressSpace.Data ι (multiRegs r (3 * C)),
        CodeExecPeak w₂ lifted x₁
          (fun u pk => u = y₁ ∧ ∀ p, pk p = (x₁.addressSpaces p).frontier)
          (multiStepFactor C maxBits) ∧
        y₁.regs = yd.regs ∧ Has y₁.addressSpaces yd.mem) :
    let d := 3 * C
    ∃ (y : AddressSpace.Data ι (asMultiRegs r d k)) (ym : ℕ → ℕ),
      CodeExecPeak w₂ (.seq (.op (.const (asMultiBaseReg r d k) base))
          (lifted.rename (asMultiEmbed r d k))) tgt
        (fun u pk => u = y ∧ ∀ p, pk p = (tgt.addressSpaces p).frontier)
        (1 + multiStepFactor C maxBits) ∧
      y.Bounded w₂ ∧ y.regs (asMultiWidthReg r d k) = w₁ ∧
      (∀ (i : Fin r) (l : Fin d), y.regs (asMultiLimb r d k i l) < radix w₂) ∧
      (∀ i : Fin r,
        Nat.ofDigits (radix w₂) (List.ofFn fun l : Fin d => y.regs (asMultiLimb r d k i l)) =
          srcF'.regs i) ∧
      (∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = tgt.regs (asMultiSizeReg r d k q)) ∧
      PackedMem base S w₁ w₂ srcF'.mem ym ∧
      (∀ a < base, ym a = mem a) ∧ Has y.addressSpaces ym := by
  let d := 3 * C
  let tgt₁ := tgt.set (asMultiBaseReg r d k) base
  have hrel₁ := asMultiRel_set_scratch hrel (not_isKept_base r d k) hfitB
  have hmrel := toMultiRel hrel₁ hmemF hsregs (Function.update_self _ _ _) hpack
  obtain ⟨yd, hyd, hryd, hym⟩ := compileOpMulti_execBounded hw₂ hC hfit hbits hmrel hb he
  obtain ⟨y₁, hy₁, hy₁r, hhas⟩ := hlift (hrel₁.tgt_bounded.comap _) rfl hyd
  have e2 := hy₁.rename_eq (asMultiEmbed_inj r d k)
  obtain ⟨_, _, ⟨rfl, _⟩, hyb⟩ := (e2.post_bounded hrel₁.tgt_bounded).exists_post
  have hin (i : Fin (multiRegs r d)) :
      (y₁.extend (asMultiEmbed r d k) tgt₁).regs (asMultiEmbed r d k i) = yd.regs i :=
    (AddressSpace.Data.extend_regs_apply (asMultiEmbed_inj r d k) _ _ i).trans (congrFun hy₁r i)
  obtain ⟨hweq, hlb, hre⟩ := fromMultiRel_regs hryd hin
  exact ⟨_, yd.mem, CodeExecPeak.seq_eq_same (CodeExecPeak.const hfitB) (fun _ => le_rfl) e2,
    hyb, hweq, hlb, hre,
    fun q => (AddressSpace.Data.extend_regs_of_notMem _ _ fun ⟨j, hj⟩ =>
      size_ne_embed q j hj.symm).trans (Function.update_of_ne (size_ne_embed q _) _ _),
    hryd.packed, hym, hhas⟩

private theorem liftRO_sim [DecidableEq ι] {isExact : Bool} {C r k base S w₁ w₂ maxBits : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {mem : ℕ → ℕ}
    {lifted : AddressSpace.Code σ .exact (multiRegs r (3 * C))}
    {o : WordRAM.Op (wordBasis isExact) r} {src : AddressSpace.Data ι r}
    {srcF srcF' : WordRAM.Data r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hbits : maxConstBits (.op o) ≤ maxBits)
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hfitB : Fits w₂ base) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hmemF : ∀ a, Fits w₂ (mem a)) (hsregs : srcF.regs = src.regs)
    (hpack : PackedMem base S w₁ w₂ srcF.mem mem)
    (hb : o.BoundedAccess S srcF) (he : o.eval w₁ srcF = some srcF')
    (hsrc' : (⟨srcF'.regs, src.addressSpaces⟩ : AddressSpace.Data ι r).Bounded w₁)
    (hp : post ⟨srcF'.regs, src.addressSpaces⟩ (fun p => (src.addressSpaces p).frontier))
    (hlift : ∀ {x₁ : AddressSpace.Data ι (multiRegs r (3 * C))}
        {yd : WordRAM.Data (multiRegs r (3 * C))},
      x₁.addressSpaces = tgt.addressSpaces →
      ExecBounded w₂ (base + packedWords S w₁ w₂) (compileOpMulti isExact C o)
        ⟨x₁.regs, mem⟩ yd (multiStepFactor C maxBits) →
      CodeExecPeak w₂ lifted x₁ (fun u pk => u = ⟨yd.regs, x₁.addressSpaces⟩ ∧
        ∀ p, pk p = (x₁.addressSpaces p).frontier) (multiStepFactor C maxBits)) :
    CodeExecPeak (σ := σ) w₂ (withClear (.seq (.op (.const (asMultiBaseReg r (3 * C) k) base))
        (lifted.rename (asMultiEmbed r (3 * C) k)))) tgt
      (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) := by
  obtain ⟨y, _, hy, hyb, hweq, hlb, hre, hsz, _, _, has⟩ := liftCompiled_exec (σ := σ)
    (Has := fun as _ => as = tgt.addressSpaces) hw₂ hC hbits hrel hfitB hfit hmemF hsregs hpack
    hb he fun _ hx₁as hyd => ⟨_, hlift hx₁as hyd, rfl, hx₁as⟩
  have hru : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf ⟨srcF'.regs, src.addressSpaces⟩ y :=
    ⟨hsrc', hyb, hrel.src_width, fun p => has ▸ hrel.tgt_width p, hweq, hlb, hre,
      fun p => has ▸ hrel.frontier_eq p, fun p => (hsz _).trans (hrel.size_eq p),
      fun p => has ▸ hrel.packed p⟩
  exact (withClear_exec (hy.mono (fun _ pk ⟨hu, hpk⟩ =>
    hu ▸ mk_preClear_same hrel hp hru hpk (fun j _ => hsz j)
      (fun p a _ => by rw [has])) le_rfl)).mono_bound (by
    dsimp only [asMultiStepFactor]
    omega)

private theorem regOp_exec [DecidableEq ι] {isExact : Bool} {C r k w₁ w₂ maxBits : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {o : WordRAM.Op (wordBasis isExact) r} {src : AddressSpace.Data ι r} {srcF' : WordRAM.Data r}
    {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hbits : maxConstBits (.op o) ≤ maxBits)
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hb : o.BoundedAccess 0 ⟨src.regs, fun _ => 0⟩)
    (he : o.eval w₁ ⟨src.regs, fun _ => 0⟩ = some srcF')
    (hsrc' : (⟨srcF'.regs, src.addressSpaces⟩ : AddressSpace.Data ι r).Bounded w₁)
    (hp : post ⟨srcF'.regs, src.addressSpaces⟩ (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) w₂ (withClear (liftFlatOpReg isExact C o)) tgt
      (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) :=
  liftRO_sim (base := 0) (S := 0) (mem := fun _ => 0) hw₂ hC hbits hrel (fits_zero w₂) (by simp)
    (fun _ => fits_zero w₂) rfl (packedMem_zero (by omega) fun _ _ _ => rfl) hb he hsrc' hp
    fun _ hyd => CodeExecPeak.of_execBounded_zero (σ := σ) (by simpa using hyd)

private theorem loadOp_exec [DecidableEq ι] {isExact : Bool} {C r k w₁ w₂ maxBits : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι} {dst a : Fin r}
    {src src' : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hfit : Fits w₂ (baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂))
    (he : (AddressSpace.Op.load (σ := σ) (B := wordBasis isExact) dst t a).eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) w₂
      (withClear (liftFlatOpRO isExact C t (baseOf t) (.load dst a))) tgt
      (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) := by
  obtain ⟨v, hrd, hput⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨halt, rfl⟩ := AddressSpace.read?_eq_some.mp hrd
  obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp hput
  have hmf (addr : ℕ) : Fits w₂ ((tgt.addressSpaces t).mem addr) :=
    hrel.tgt_width t ▸ (hrel.tgt_bounded.2 t).mem_fits addr
  exact liftRO_sim (S := (src.addressSpaces t).frontier) (o := .load dst a)
    (srcF := src.toWordRAMData t) hw₂ hC (Nat.zero_le _) hrel (by fits) hfit.le hmf rfl
    (hrel.packed t) halt rfl (hrel.src_bounded.set hv) hp fun hx₁as hyd =>
      CodeExecPeak.of_execBounded_storeFree (σ := σ) (compileOpMulti_load_storeFree isExact C dst a)
        (hx₁as ▸ (hrel.frontier_eq t).symm.le) (fun addr _ => hx₁as ▸ hmf addr)
        (by simpa [AddressSpace.Data.toWordRAMData, hx₁as] using hyd)

private theorem storeOp_exec [DecidableEq ι] {isExact : Bool} {C r k w₁ w₂ maxBits : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι}
    {ht : (σ t).canWrite = true} {a s : Fin r}
    {src src' : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hfit : Fits w₂ (baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂))
    (he : (AddressSpace.Op.store (B := wordBasis isExact) t ht a s).eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (withClear (liftFlatOp isExact C t ht (baseOf t) (.store a s))) tgt
      (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) := by
  have hsb := AddressSpace.Op.eval_bounded hrel.src_bounded he
  have hsw := AddressSpace.Op.eval_width_eq he
  obtain ⟨bank, hwr, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨halt, _, rfl⟩ := AddressSpace.write?_eq_some.mp hwr
  have hwt := hrel.tgt_width t
  obtain ⟨y, _, hy, hyb, hweq, hlb, hre, hsz, hypack, hybg, hyw, hyf, hyne, hytm⟩ :=
    liftCompiled_exec (isExact := isExact) (base := baseOf t) (S := (src.addressSpaces t).frontier)
      (maxBits := maxBits)
      (Has := fun as m => (∀ p, (as p).width = w₂) ∧
        (∀ p, (as p).frontier = (tgt.addressSpaces p).frontier) ∧
        (∀ p, p ≠ t → as p = tgt.addressSpaces p) ∧ (as t).mem = m)
      (o := .store a s) (srcF := src.toWordRAMData t) hw₂ hC (Nat.zero_le _) hrel
      (by fits) hfit.le (fun addr => hwt ▸ (hrel.tgt_bounded.2 t).mem_fits addr) rfl
      (hrel.packed t) halt rfl
      fun {x₁ yd} hx₁b hx₁as hyd =>
        ⟨x₁.embedWordRAM t yd, CodeExecPeak.of_execBounded ht (fun _ => hx₁as ▸ hwt.symm.le)
          (hx₁as ▸ (hrel.frontier_eq t).symm.le) (fun _ => hx₁b.1)
          (fun addr _ => hx₁as ▸ hwt ▸ (hrel.tgt_bounded.2 t).mem_fits addr)
          (by simpa [AddressSpace.Data.toWordRAMData, hx₁as] using hyd), rfl,
          fun p => by simp [hx₁as, hrel.tgt_width p], fun p => by simp [hx₁as],
          fun p hpne => (AddressSpace.Data.embedWordRAM_addressSpaces_ne hpne x₁ yd).trans
            (congrFun hx₁as p), by simp⟩
  have hsfr (p : ι) :
      ((src.setAddressSpace t ⟨(src.addressSpaces t).width, (src.addressSpaces t).frontier,
        Function.update (src.addressSpaces t).mem (src.regs a) (src.regs s)⟩).addressSpaces
        p).frontier = (src.addressSpaces p).frontier := by
    by_cases hpt : p = t <;> simp [AddressSpace.Data.setAddressSpace, hpt]
  have hru : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf _ y :=
    ⟨hsb, hyb, fun p => (hsw p).trans (hrel.src_width p), hyw, hweq, hlb, hre,
      fun p => (hyf p).trans ((hrel.frontier_eq p).trans (by rw [hsfr p])),
      fun p => (hsz _).trans ((hrel.size_eq p).trans (hsfr p).symm),
      fun p => by
        rcases eq_or_ne p t with rfl | hpne
        · rw [hytm]
          simpa [AddressSpace.Data.setAddressSpace, AddressSpace.Data.toWordRAMData] using hypack
        · rw [hyne p hpne]
          simpa [AddressSpace.Data.setAddressSpace, Function.update_of_ne hpne] using
            hrel.packed p⟩
  exact (withClear_exec (hy.mono (fun _ pk ⟨hu, hpk⟩ =>
    hu ▸ mk_preClear_same hrel hp hru hpk (fun j _ => hsz j) fun p addr ha => by
      rcases eq_or_ne p t with rfl | hpne
      · exact hytm ▸ hybg addr ha
      · rw [hyne p hpne]) le_rfl)).mono_bound (by
    dsimp only [asMultiStepFactor]
    omega)

private theorem as_copy_eq [DecidableEq ι] {w r' v : ℕ} {x : AddressSpace.Data ι r'}
    (dst s : Fin r') (hs : x.regs s = v) :
    CodeExecPeak (σ := σ) (B := .exact) w (.op (.copy dst s)) x
      (fun y pk => y = x.set dst v ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 1 :=
  .op (by simp [AddressSpace.Op.eval, hs]) ⟨rfl, fun _ => rfl⟩

private theorem storeKeptToLimbs_exec [DecidableEq ι] {r d k w₁ w₂ v : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {dst : Fin r} {s : Fin (asMultiRegs r d k)}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r d k)}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2))
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src tgt)
    (hs : tgt.regs s = v) (hv : Fits w₁ v) :
    ∃ y : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (storeKeptToLimbs dst s) tgt
        (fun u pk => u = y ∧ ∀ p, pk p = (tgt.addressSpaces p).frontier) (3 * d + 8) ∧
      ASMultiRel r d k w₁ w₂ portIdx baseOf (src.set dst v) y ∧
      y.addressSpaces = tgt.addressSpaces ∧
      ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = tgt.regs (asMultiSizeReg r d k q) := by
  have hv₂ : Fits w₂ v := hs ▸ hrel.tgt_bounded.1 s
  let u := tgt.set (asMultiResizeMap r d k 4) v
  have hru := asMultiRel_set_scratch hrel (not_isKept_resize r d k 4) hv₂
  have hmrel := toMultiRel (S := 0) (mem := fun _ => 0) (srcF := ⟨src.regs, fun _ => 0⟩) hru
    (fun _ => fits_zero w₂) rfl rfl (packedMem_zero (by omega) fun _ _ _ => rfl)
  let hm : d + 5 ≤ 7 * d + 14 := by omega
  let ux : WordRAM.Data (multiRegs r d) := ⟨(u.comap (asMultiEmbed r d k)).regs, fun _ => 0⟩
  have hin4 : (ux.comap (scratchEmbed r d (d + 5) hm)).regs (splitWordIn d) = v := by
    change u.regs (asMultiResizeMap r d k 4) = v
    simp [u, AddressSpace.Data.set]
  obtain ⟨z, hz, hzb, hzval, hzm, _⟩ := splitWordCode_exec hw₂ d
    (ux.comap (scratchEmbed r d (d + 5) hm)) (hin4.symm ▸ hv₂)
  obtain ⟨h₁, hr₁⟩ := execScratchRegOnly (L := 0) hm (splitWordCode_isRegOnlyCode d) hmrel hz hzm
  have hext := extend_slice_map hm (show 5 + d ≤ d + 5 by omega) z ux
  have hmod := Nat.mod_eq_of_lt (lt_of_lt_of_le hv (two_pow_le_radix_pow hcap))
  change value (radix w₂) z (List.ofFn fun m : Fin d => ⟨5 + m.val, _⟩) = _ at hzval
  obtain ⟨yd, h₂, hr₂, _⟩ := copyFromScratch_exec (L := 0) (by omega) hr₁ dst hv
    (bounded_of_map_eq hext hzb) ((value_of_map_eq hext).trans (by rw [hzval, hin4, hmod]))
  obtain ⟨hlift, hyb, has, hin, hsz⟩ :=
    liftRegZero_exec (σ := σ) (code := storeWordToLimbs r d dst) hru.tgt_bounded (h₁.seq h₂)
  exact ⟨_, (CodeExecPeak.seq_eq_same (as_copy_eq (σ := σ) (asMultiResizeMap r d k 4) s hs)
      (fun _ => le_rfl) hlift).mono_bound (by omega),
    asMultiRel_of_regZero hru (hrel.src_bounded.set hv) hr₂ hyb has hin hsz, has,
    fun q => (hsz q).trans (Function.update_of_ne (size_ne_embed q _) _ _)⟩

private theorem seq_const_copy2 [DecidableEq ι] {w r d k v₀ v₁ v₂ : ℕ}
    {d₀ d₁ d₂ s₁ s₂ : Fin (asMultiRegs r d k)}
    {x : AddressSpace.Data ι (asMultiRegs r d k)} (hx : x.Bounded w)
    (hd₀ : ¬IsKept r d k d₀) (hd₁ : ¬IsKept r d k d₁) (hd₂ : ¬IsKept r d k d₂)
    (hs₁k : IsKept r d k s₁) (hs₂k : IsKept r d k s₂)
    (hne01 : d₀ ≠ d₁) (hne02 : d₀ ≠ d₂) (hne12 : d₁ ≠ d₂)
    (hf₀ : Fits w v₀) (hv₁ : x.regs s₁ = v₁) (hv₂ : x.regs s₂ = v₂) :
    let u := ((x.set d₀ v₀).set d₁ v₁).set d₂ v₂
    CodeExecPeak (σ := σ) (B := .exact) w
      (.seq (.op (.const d₀ v₀)) (.seq (.op (.copy d₁ s₁)) (.op (.copy d₂ s₂)))) x
      (fun z pk => z = u ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 3 ∧
    u.Bounded w ∧ u.addressSpaces = x.addressSpaces ∧
    (∀ j, IsKept r d k j → u.regs j = x.regs j) ∧
    u.regs d₀ = v₀ ∧ u.regs d₁ = v₁ ∧ u.regs d₂ = v₂ := by
  have hr1 : (x.set d₀ v₀).regs s₁ = v₁ := by
    simp [AddressSpace.Data.set, ne_of_isKept hs₁k hd₀, hv₁]
  have hr2 : ((x.set d₀ v₀).set d₁ v₁).regs s₂ = v₂ := by
    simp [AddressSpace.Data.set, ne_of_isKept hs₂k hd₁, ne_of_isKept hs₂k hd₀, hv₂]
  refine ⟨CodeExecPeak.seq_eq_same (CodeExecPeak.const hf₀) (fun _ => le_rfl)
      (CodeExecPeak.seq_eq_same (as_copy_eq d₁ s₁ hr1) (fun _ => le_rfl) (as_copy_eq d₂ s₂ hr2)),
    ((hx.set hf₀).set (hv₁ ▸ hx.1 s₁)).set (hv₂ ▸ hx.1 s₂), rfl,
    fun j hj => by
      simp [AddressSpace.Data.set, ne_of_isKept hj hd₂, ne_of_isKept hj hd₁, ne_of_isKept hj hd₀],
    by simp [AddressSpace.Data.set, hne02, hne01],
    by simp [AddressSpace.Data.set, hne12],
    by simp [AddressSpace.Data.set]⟩

private theorem setupResize_exec [DecidableEq ι] {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {t : ι} {src : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src tgt) (hfitB : Fits w₂ (baseOf t)) :
    ∃ u : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (setupResize portIdx baseOf t) tgt
        (fun z pk => z = u ∧ ∀ p, pk p = (tgt.addressSpaces p).frontier) 3 ∧
      u.Bounded w₂ ∧ u.addressSpaces = tgt.addressSpaces ∧
      (∀ j, IsKept r d k j → u.regs j = tgt.regs j) ∧
      u.regs (asMultiResizeMap r d k 0) = baseOf t ∧
      u.regs (asMultiResizeMap r d k 9) = w₁ ∧
      u.regs (asMultiResizeMap r d k 10) = (src.addressSpaces t).frontier := by
  have hri := asMultiResizeMap_inj r d k
  obtain ⟨e, hb, has, hk, h0, h9, h10⟩ := seq_const_copy2 (σ := σ) hrel.tgt_bounded
    (not_isKept_resize r d k 0) (not_isKept_resize r d k 9) (not_isKept_resize r d k 10)
    (isKept_width r d k) (isKept_size r d k (portIdx t))
    (hri.ne (by decide)) (hri.ne (by decide)) (hri.ne (by decide))
    hfitB hrel.width_eq (hrel.size_eq t)
  exact ⟨_, e, hb, has, hk, h0, h9, h10⟩

private theorem bumpSize_exec [DecidableEq ι] {r d k w₂ cur nxt : ℕ} {op : BinOp} {q : Fin k}
    {x : AddressSpace.Data ι (asMultiRegs r d k)} (hw₂ : 0 < w₂) (hx : x.Bounded w₂)
    (hcur : x.regs (asMultiSizeReg r d k q) = cur) (hev : op.evalExact cur 1 = some nxt)
    (hfit : Fits w₂ nxt) :
    let y := (x.set (asMultiResizeMap r d k 0) 1).set (asMultiSizeReg r d k q) nxt
    CodeExecPeak (σ := σ) w₂ (bumpSize op q) x
      (fun z pk => z = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 2 ∧
    y.Bounded w₂ ∧ y.addressSpaces = x.addressSpaces ∧
    y.regs (asMultiSizeReg r d k q) = nxt ∧
    ∀ j, IsKept r d k j → j ≠ asMultiSizeReg r d k q → y.regs j = x.regs j := by
  have h1 : Fits w₂ 1 := Nat.one_lt_two_pow hw₂.ne'
  have hne : asMultiSizeReg r d k q ≠ asMultiResizeMap r d k 0 := size_ne_embed q _
  have he : CodeExecPeak (σ := σ) w₂
      (.op (.exactBin op (asMultiSizeReg r d k q) (asMultiSizeReg r d k q)
        (asMultiResizeMap r d k 0))) (x.set (asMultiResizeMap r d k 0) 1)
      (fun z pk => z = _ ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 1 :=
    CodeExecPeak.exactBin (by
      change op.evalExact (Function.update x.regs _ 1 _) (Function.update x.regs _ 1 _) = some nxt
      rw [Function.update_of_ne hne, Function.update_self, hcur]
      exact hev) hfit
  exact ⟨CodeExecPeak.seq_eq_same (CodeExecPeak.const h1) (fun _ => le_rfl) he,
    (hx.set h1).set hfit, rfl, Function.update_self _ _ _,
    fun j hjk hjn => (Function.update_of_ne hjn _ _).trans
      (Function.update_of_ne (ne_of_isKept hjk (not_isKept_resize r d k 0)) _ _)⟩

private theorem resize_post_rel [DecidableEq ι] {r d k w₁ w₂ nxt : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {t : ι} {sbank : AddressSpace} {src : AddressSpace.Data ι r}
    {tgt y : AddressSpace.Data ι (asMultiRegs r d k)}
    (hpInj : Function.Injective portIdx)
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src tgt)
    (hsbb : sbank.Bounded) (hsbw : sbank.width = w₁) (hsbf : sbank.frontier = nxt)
    (hyb : y.Bounded w₂) (hytw : (y.addressSpaces t).width = w₂)
    (hytf : (y.addressSpaces t).frontier = baseOf t + packedWords nxt w₁ w₂)
    (hyo : ∀ p, p ≠ t → y.addressSpaces p = tgt.addressSpaces p)
    (hypack : PackedMem (baseOf t) nxt w₁ w₂ sbank.mem (y.addressSpaces t).mem)
    (hynxt : y.regs (asMultiSizeReg r d k (portIdx t)) = nxt)
    (hyk : ∀ j, IsKept r d k j → j ≠ asMultiSizeReg r d k (portIdx t) → y.regs j = tgt.regs j) :
    ASMultiRel r d k w₁ w₂ portIdx baseOf (src.setAddressSpace t sbank) y ∧
      ∀ j : Fin k, j ∉ Set.range portIdx →
        y.regs (asMultiSizeReg r d k j) = tgt.regs (asMultiSizeReg r d k j) := by
  have hlimb (i : Fin r) (l : Fin d) :
      y.regs (asMultiLimb r d k i l) = tgt.regs (asMultiLimb r d k i l) :=
    hyk _ (isKept_limb r d k i l) (size_ne_embed _ _).symm
  refine ⟨⟨hrel.src_bounded.setAddressSpace hsbb, hyb, fun p => ?_, fun p => ?_,
    (hyk _ (isKept_width r d k) (size_ne_embed _ _).symm).trans hrel.width_eq,
    fun i l => hlimb i l ▸ hrel.limbs_bounded i l,
    fun i => by
      simp only [hlimb]
      exact hrel.reg_eq i,
    fun p => ?_, fun p => ?_, fun p => ?_⟩,
    fun j hj => hyk _ (isKept_size r d k j) (size_inj.ne fun he => hj ⟨t, he.symm⟩)⟩
  · rcases eq_or_ne p t with rfl | hne
    · simpa [AddressSpace.Data.setAddressSpace] using hsbw
    · simpa [AddressSpace.Data.setAddressSpace, Function.update_of_ne hne] using hrel.src_width p
  · rcases eq_or_ne p t with rfl | hne
    · exact hytw
    · rw [hyo p hne]
      exact hrel.tgt_width p
  · rcases eq_or_ne p t with rfl | hne
    · simp [AddressSpace.Data.setAddressSpace, hytf, hsbf]
    · rw [hyo p hne]
      simpa [AddressSpace.Data.setAddressSpace, Function.update_of_ne hne] using hrel.frontier_eq p
  · rcases eq_or_ne p t with rfl | hne
    · simp [AddressSpace.Data.setAddressSpace, hynxt, hsbf]
    · rw [hyk _ (isKept_size r d k (portIdx p)) (size_inj.ne (hpInj.ne hne))]
      simpa [AddressSpace.Data.setAddressSpace, Function.update_of_ne hne] using hrel.size_eq p
  · rcases eq_or_ne p t with rfl | hne
    · simpa [AddressSpace.Data.setAddressSpace, hsbf] using hypack
    · rw [hyo p hne]
      simpa [AddressSpace.Data.setAddressSpace, Function.update_of_ne hne] using hrel.packed p

private theorem extend_resize_kept {r d k : ℕ} {gz : AddressSpace.Data ι 12}
    {u tgt : AddressSpace.Data ι (asMultiRegs r d k)}
    (huk : ∀ j, IsKept r d k j → u.regs j = tgt.regs j) {j : Fin (asMultiRegs r d k)}
    (hj : IsKept r d k j) :
    (gz.extend (asMultiResizeMap r d k) u).regs j = tgt.regs j :=
  (AddressSpace.Data.extend_regs_of_notMem _ _ fun ⟨m, hm⟩ =>
    not_isKept_resize r d k m (hm ▸ hj)).trans (huk j hj)

private theorem multiStep_ge (C maxBits : ℕ) :
    4 * C + 13 * (3 * C) + 69 ≤ multiStepFactor C maxBits := by
  dsimp only [multiStepFactor, divModSteps]
  nlinarith

private theorem fits_frontier_w₂ {base S_peak S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) (hL : S ≤ S_peak) (hfitS : Fits w₁ S) :
    Fits w₂ S := by
  by_cases hle : w₁ ≤ w₂
  · exact hfitS.mono hle
  · have h1 : S ≤ packedWords S w₁ w₂ := le_packedWords_of_le hw₂ (by omega)
    have h2 : packedWords S w₁ w₂ ≤ packedWords S_peak w₁ w₂ := packedWords_mono hL le_rfl
    fits

private theorem fits_packed_mono {base s₁ s₂ w₁ w₂ : ℕ}
    (hf : Fits w₂ (base + packedWords s₂ w₁ w₂)) (hs : s₁ ≤ s₂) :
    Fits w₂ (base + packedWords s₁ w₁ w₂) := by
  have := packedWords_mono (w₁ := w₁) (w₂ := w₂) hs le_rfl
  fits

private theorem shrinkOp_exec [DecidableEq ι] {isExact : Bool} {C r k w₁ w₂ maxBits : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι}
    {hs : (σ t).canShrink = true} {src src' : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpInj : Function.Injective portIdx) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hfit : Fits w₂ (baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂))
    (he : (AddressSpace.Op.shrink (B := wordBasis isExact) t hs).eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (compileOpMAS isExact C portIdx baseOf (.shrink t hs)) tgt
      (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) := by
  let d := 3 * C
  obtain ⟨sbank, hpop, rfl⟩ := Option.map_eq_some_iff.mp he
  have hsbb := (hrel.src_bounded.2 t).pop? hpop
  obtain ⟨hpos, hsbeq⟩ := AddressSpace.pop?_eq_some.mp hpop
  obtain ⟨S, hS⟩ : ∃ S, (src.addressSpaces t).frontier = S + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨u, hsu, hub, huas, huk, hu0, hu9, hu10⟩ :=
    setupResize_exec (σ := σ) (t := t) hrel (by fits)
  have huasc : (u.comap (asMultiResizeMap r d k)).addressSpaces = tgt.addressSpaces := huas
  have hsh := (shrinkWordCode_exec (hs := hs) (x := u.comap (asMultiResizeMap r d k))
    (hub.comap _) (huasc ▸ hrel.tgt_width t) hu0 hu9 (hu10.trans hS)
    (huasc ▸ (hrel.frontier_eq t).trans (by rw [hS]))
    (huasc ▸ hS ▸ hrel.packed t) (hS ▸ hfit)).rename (asMultiResizeMap_inj r d k)
  have hdlt := packedWords_succ_le (S := S) hC
  have hge := multiStep_ge C maxBits
  have hmain := CodeExecPeak.seq_eq_same hsu (fun p => by rw [huas])
    (hsh.frontier_le.seq (post := PreClearPost r d k w₁ w₂ portIdx baseOf tgt post) (n₂ := 2)
      fun _ pk₁ ⟨⟨gz, ⟨hgzb, hgzw, hgzf, hgzo, _, _, _, hpack, hgzm, hpk₁⟩, hzeq⟩, hfr⟩ => by
        subst hzeq
        have hz₀b : (gz.extend (asMultiResizeMap r d k) u).Bounded w₂ :=
          hgzb.extend fun j _ => hub.1 j
        have hfitSS : Fits w₂ (S + 1) :=
          (hrel.size_eq t).trans hS ▸ hrel.tgt_bounded.1 _
        obtain ⟨eb, hyb, _, hynxt, hybk⟩ := bumpSize_exec (σ := σ) (op := .sub) (nxt := S)
          (by omega) hz₀b
          ((extend_resize_kept huk (isKept_size r d k (portIdx t))).trans
            ((hrel.size_eq t).trans hS)) (by simp [BinOp.evalExact]) (by fits)
        have hpack' : PackedMem (baseOf t) S w₁ w₂ sbank.mem (gz.addressSpaces t).mem :=
          ⟨fun i hi => (hpack.read_eq i hi).trans (by
            rw [← hsbeq, hS]
            exact (Function.update_of_ne hi.ne _ _).symm), hpack.mem_lt, hpack.trailing⟩
        obtain ⟨hr', hout⟩ := resize_post_rel hpInj hrel hsbb
          (by
            rw [← hsbeq]
            exact hrel.src_width t)
          (by
            rw [← hsbeq, hS]
            rfl)
          hyb hgzw hgzf (fun p hne => (hgzo p hne).trans (by rw [huasc])) hpack' hynxt
          (fun j hj hjn => (hybk j hj hjn).trans (extend_resize_kept huk hj))
        refine eb.mono (fun _ pk₂ ⟨hz, hpk₂⟩ => ?_) le_rfl
        rw [show (fun p => max (pk₁ p) (pk₂ p)) = pk₁ from
          funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hfr p))]
        exact hz ▸ mk_preClear_same hrel hp hr' (fun p => (hpk₁ p).trans (by rw [huasc]))
          hout fun p addr ha => by
            rcases eq_or_ne p t with rfl | hne
            · exact (hgzm addr ha).trans (by rw [huasc])
            · change (gz.addressSpaces p).mem addr = _
              rw [hgzo p hne, huasc])
  exact (withClear_exec hmain).mono_bound (by
    dsimp only [asMultiStepFactor, d]
    omega)

private theorem growAtom_exec [DecidableEq ι] {C r k w₁ w₂ maxBits : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι}
    {hg : (σ t).canGrow = true} {dst : Fin r} {src : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpInj : Function.Injective portIdx) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hfitEnd : Fits w₂ (baseOf t + packedWords ((src.addressSpaces t).frontier + 1) w₁ w₂))
    (hfitS : Fits w₁ ((src.addressSpaces t).frontier + 1))
    (hp : ∀ v t', (src.addressSpaces t).push? v = some t' →
      let y := (src.setAddressSpace t t').set dst (src.addressSpaces t).frontier
      post y (fun i => (y.addressSpaces i).frontier)) :
    CodeExecPeak w₂ (compileGrowMAS C portIdx baseOf dst t hg) tgt
      (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) := by
  let d := 3 * C
  set S := (src.addressSpaces t).frontier
  have hfitS₂ : Fits w₂ (S + 1) := fits_frontier_w₂ (by omega) hfitEnd le_rfl hfitS
  obtain ⟨u₀, hsk, hru₀, hu₀as, hu₀sz⟩ := storeKeptToLimbs_exec (σ := σ) (dst := dst)
    (s := asMultiSizeReg r d k (portIdx t)) hw₂ (width_le_three_mul_half hw₂ hC)
    hrel (hrel.size_eq t) (by fits)
  obtain ⟨u, hsu, hub, huas, huk, hu0, hu9, hu10⟩ :=
    setupResize_exec (σ := σ) (t := t) hru₀ (by fits)
  have huasc : (u.comap (asMultiResizeMap r d k)).addressSpaces = u₀.addressSpaces := huas
  have hutgt : (u.comap (asMultiResizeMap r d k)).addressSpaces = tgt.addressSpaces :=
    huas.trans hu₀as
  have hgr := (growWordCode_exec (hg := hg) (x := u.comap (asMultiResizeMap r d k))
    (hub.comap _) (huasc ▸ hru₀.tgt_width t) hu0 hu9 hu10 (huasc ▸ hru₀.frontier_eq t)
    (huasc ▸ hru₀.packed t) hfitS₂ hfitEnd).rename (asMultiResizeMap_inj r d k)
  have hdlt := packedWords_succ_le (S := S) hC
  have hge := multiStep_ge C maxBits
  have hmain := CodeExecPeak.seq_eq_same hsk (fun p => by rw [hu₀as])
    (CodeExecPeak.seq_eq_same hsu (fun p => by rw [huas])
    (hgr.frontier_le.seq (post := PreClearPost r d k w₁ w₂ portIdx baseOf tgt post) (n₂ := 2)
      fun _ pk₁ ⟨⟨gz, ⟨hgzb, hgzw, hgzf, hgzo, _, _, _, ⟨nv, hnv, hpack⟩, hgzm, hpkt, hpko⟩,
        hzeq⟩, hfr⟩ => by
        subst hzeq
        have hpush : (src.addressSpaces t).push? nv =
            some ⟨(src.addressSpaces t).width, S + 1,
              Function.update (src.addressSpaces t).mem S nv⟩ :=
          AddressSpace.push?_eq_some.mpr ⟨(hrel.src_width t).symm ▸ hnv, rfl⟩
        have hz₀b : (gz.extend (asMultiResizeMap r d k) u).Bounded w₂ :=
          hgzb.extend fun j _ => hub.1 j
        obtain ⟨eb, hyb, _, hynxt, hybk⟩ := bumpSize_exec (σ := σ) (op := .add) (nxt := S + 1)
          (by omega) hz₀b
          ((extend_resize_kept huk (isKept_size r d k (portIdx t))).trans (hru₀.size_eq t))
          rfl hfitS₂
        obtain ⟨hr', hout⟩ := resize_post_rel (t := t) hpInj hru₀
          ((hrel.src_bounded.2 t).push? hpush) (hrel.src_width t) rfl
          hyb hgzw hgzf (fun p hne => (hgzo p hne).trans (congrFun huasc p)) hpack hynxt
          (fun j hj hjn => (hybk j hj hjn).trans (extend_resize_kept huk hj))
        refine eb.mono (fun _ pk₂ ⟨hz, hpk₂⟩ => ?_) le_rfl
        rw [show (fun p => max (pk₁ p) (pk₂ p)) = pk₁ from
          funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hfr p))]
        refine hz ▸ ⟨_, _, hp nv _ hpush, hr', fun p => ?_,
          fun j hj => (hout j hj).trans (hu₀sz j), fun p addr ha => ?_⟩
        · rcases eq_or_ne p t with rfl | hne
          · rw [hpkt]
            simp [AddressSpace.Data.set, AddressSpace.Data.setAddressSpace, S]
          · rw [hpko p hne, hutgt, hrel.frontier_eq p]
            simp [AddressSpace.Data.set, AddressSpace.Data.setAddressSpace,
              Function.update_of_ne hne]
        · rcases eq_or_ne p t with rfl | hne
          · exact (hgzm addr ha).trans (by rw [hutgt])
          · change (gz.addressSpaces p).mem addr = _
            rw [hgzo p hne, hutgt]))
  exact (withClear_exec hmain).mono_bound (by
    dsimp only [asMultiStepFactor, d, S, AddressSpace.Data.set] at hdlt ⊢
    omega)

private theorem storeKept_sim [DecidableEq ι] {C r k w₁ w₂ maxBits v : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {dst : Fin r} {s : Fin (asMultiRegs r (3 * C) k)}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hs : tgt.regs s = v) (hv : Fits w₁ v)
    (hp : post (src.set dst v) (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) w₂ (withClear (storeKeptToLimbs dst s)) tgt
      (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) := by
  have hge := multiStep_ge C maxBits
  obtain ⟨y, hy, hry, has, hsz⟩ := storeKeptToLimbs_exec (σ := σ) hw₂
    (width_le_three_mul_half hw₂ hC) hrel hs hv
  exact (withClear_exec (hy.mono (fun _ pk ⟨hu, hpk⟩ =>
    hu ▸ mk_preClear_same hrel hp hry hpk (fun j _ => hsz j)
      (fun p a _ => by rw [has])) le_rfl)).mono_bound (by
    dsimp only [asMultiStepFactor]
    omega)

private theorem compileOpMAS_exec [DecidableEq ι] {isExact : Bool} {C r k w₁ w₂ maxBits : ℕ}
    {portIdx : ι → Fin k} {baseOf S_peak : ι → ℕ}
    {o : AddressSpace.Op σ (wordBasis isExact) r} {src src' : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpInj : Function.Injective portIdx) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hbits : asMaxConstBits (AddressSpace.Code.op o) ≤ maxBits)
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hS : ∀ p, (src.addressSpaces p).frontier ≤ S_peak p)
    (he : o.eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (compileOpMAS isExact C portIdx baseOf o) tgt
      (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) := by
  have hfitP (p : ι) : Fits w₂ (baseOf p + packedWords (src.addressSpaces p).frontier w₁ w₂) :=
    fits_packed_mono (hfitEnd p) (hS p)
  cases o with
  | const dst v =>
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp he
    exact regOp_exec (o := .const dst v) hw₂ hC hbits hrel trivial
      (WordRAM.Data.put_eq_some.mpr ⟨hv, rfl⟩) (hrel.src_bounded.set hv) hp
  | copy dst s =>
    cases he
    exact regOp_exec (o := .copy dst s) hw₂ hC (Nat.zero_le _) hrel trivial rfl
      (hrel.src_bounded.set (hrel.src_bounded.1 s)) hp
  | alu f dst args =>
    obtain ⟨v, hinterp, hput⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp hput
    exact regOp_exec (o := .alu f dst args) hw₂ hC (Nat.zero_le _) hrel trivial
      (Option.bind_eq_some_iff.mpr ⟨v, hinterp, WordRAM.Data.put_eq_some.mpr ⟨hv, rfl⟩⟩)
      (hrel.src_bounded.set hv) hp
  | store t ht a s => exact storeOp_exec hw₂ hC hrel (hfitP t) he hp
  | load dst t a => exact loadOp_exec hw₂ hC hrel (hfitP t) he hp
  | shrink t hs => exact shrinkOp_exec hpInj hw₂ hC hrel (hfitP t) he hp
  | addressSpaceLen dst t =>
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp he
    exact storeKept_sim hw₂ hC hrel (hrel.size_eq t) hv hp
  | addressSpaceWidth dst t =>
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp he
    rw [hrel.src_width t] at hv hp
    exact storeKept_sim hw₂ hC hrel hrel.width_eq hv hp

/-! ## Structured simulation and synced loops -/

private theorem hpeak_left [DecidableEq ι] {B' : Basis} {r w T : ℕ} {S_peak : ι → ℕ}
    {c₂ : AddressSpace.Code σ B' r} {mid post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (h₂ : ∀ y pk₁, mid y pk₁ →
      CodeExecPeak w c₂ y (fun z pk₂ => post z (fun p => max (pk₁ p) (pk₂ p))) T)
    (hpeak : ∀ y pk, post y pk → y.Bounded w → ∀ p, pk p ≤ S_peak p) :
    ∀ y pk₁, mid y pk₁ → y.Bounded w → ∀ p, pk₁ p ≤ S_peak p := by
  intro y pk₁ hy hby p
  obtain ⟨z, pk₂, hpz, hbz⟩ := ((h₂ y pk₁ hy).post_bounded hby).exists_post
  exact (Nat.le_max_left _ _).trans (hpeak z _ hpz hbz p)

private theorem pk_max_packed {w₁ w₂ : ℕ} {baseOf pk₁ pk₂ pk₁' pk₂' : ι → ℕ}
    (h₁ : ∀ p, pk₁' p = baseOf p + packedWords (pk₁ p) w₁ w₂)
    (h₂ : ∀ p, pk₂' p = baseOf p + packedWords (pk₂ p) w₁ w₂) (p : ι) :
    max (pk₁' p) (pk₂' p) = baseOf p + packedWords (max (pk₁ p) (pk₂ p)) w₁ w₂ := by
  rw [h₁ p, h₂ p]
  exact (Monotone.map_max (f := fun s => baseOf p + packedWords s w₁ w₂)
    (fun _ _ hs => Nat.add_le_add_left (packedWords_mono hs le_rfl) _)).symm

private theorem sim_join [DecidableEq ι] {r d k w₁ w₂ T : ℕ} {portIdx : ι → Fin k}
    {baseOf S_peak : ι → ℕ} {c₂ : AddressSpace.Code σ .exact (asMultiRegs r d k)}
    {tgt : AddressSpace.Data ι (asMultiRegs r d k)}
    {mid post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p)
    (ih₂ : ∀ y pk₁, mid y pk₁ →
      (∀ z (pk₂ : ι → ℕ), post z (fun p => max (pk₁ p) (pk₂ p)) → z.Bounded w₁ →
        ∀ p, pk₂ p ≤ S_peak p) →
      ∀ {u : AddressSpace.Data ι (asMultiRegs r d k)},
        ASMultiRel r d k w₁ w₂ portIdx baseOf y u →
        CodeExecPeak w₂ c₂ u
          (SimPost r d k w₁ w₂ portIdx baseOf u
            (fun z pk₂ => post z (fun p => max (pk₁ p) (pk₂ p)))) T) :
    ∀ u pk₁', SimPost r d k w₁ w₂ portIdx baseOf tgt mid u pk₁' →
      CodeExecPeak w₂ c₂ u
        (fun z pk₂' => SimPost r d k w₁ w₂ portIdx baseOf tgt post z
          (fun p => max (pk₁' p) (pk₂' p))) T := by
  rintro u pk₁' ⟨⟨y, pk₁, hy, hru, hpk₁⟩, hsz₁, hout₁, hbg₁⟩
  refine (ih₂ y pk₁ hy (fun z pk₂ hpz hbz p =>
    (Nat.le_max_right _ _).trans (hpeak z _ hpz hbz p)) hru).mono ?_ le_rfl
  rintro z pk₂' ⟨⟨y₂, pk₂, hp₂, hrz, hpk₂⟩, hsz₂, hout₂, hbg₂⟩
  exact ⟨⟨y₂, _, hp₂, hrz, pk_max_packed hpk₁ hpk₂⟩,
    fun hs => hsz₂ (hsz₁ hs), fun j hj => (hout₂ j hj).trans (hout₁ j hj),
    fun p a ha => (hbg₂ p a ha).trans (hbg₁ p a ha)⟩

private def Synced {ι : Type*} (r d k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (cd : Cond r) (src : AddressSpace.Data ι r)
    (tgt : AddressSpace.Data ι (asMultiRegs r d k)) : Prop :=
  ASMultiRel r d k w₁ w₂ portIdx baseOf src tgt ∧
    tgt.regs (asMultiOneReg r d k) = 1 ∧
    tgt.regs (asMultiCondReg r d k) = (if cd.Holds ⟨src.regs, fun _ => 0⟩ then 1 else 0) ∧
    ASMultiWorkZero r d k tgt

private def LoopPost {ι : Type*} (r d k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (cd : Cond r) (tgt : AddressSpace.Data ι (asMultiRegs r d k))
    (post : AddressSpace.Data ι r → (ι → ℕ) → Prop)
    (z : AddressSpace.Data ι (asMultiRegs r d k)) (pk₂ : ι → ℕ) : Prop :=
  (∃ y pk₁, post y pk₁ ∧ Synced r d k w₁ w₂ portIdx baseOf cd y z ∧
    ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
  (∀ j : Fin k, j ∉ Set.range portIdx →
    z.regs (asMultiSizeReg r d k j) = tgt.regs (asMultiSizeReg r d k j)) ∧
  ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a

private abbrev asMkLoop {B' : Basis} {r' : ℕ} (isUntil : Bool) (cd : Cond r')
    (body : AddressSpace.Code σ B' r') : AddressSpace.Code σ B' r' :=
  if isUntil then .loopUntil cd body else .loop cd body

private abbrev asMultiLoopBody {isExact : Bool} (C : ℕ) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k) :=
  .seq (clearASMultiFlags r (3 * C) k)
    (.seq (compileMultiWithRand isExact C portIdx baseOf compileRand body)
      (asMultiCondClean r (3 * C) k cd))

private def LoopSpec [DecidableEq ι] {isExact : Bool} (C r k w₁ w₂ maxBits : ℕ)
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (isUntil : Bool) (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r)
    (src : AddressSpace.Data ι r) (post : AddressSpace.Data ι r → (ι → ℕ) → Prop) (T : ℕ) : Prop :=
  let d := 3 * C
  let K := asMultiStepFactor C maxBits
  13 * d + 25 ≤ K * T ∧
  ∀ {tgt}, Synced r d k w₁ w₂ portIdx baseOf cd src tgt →
    CodeExecPeak w₂ (asMkLoop isUntil (asMultiFlag r d k)
        (asMultiLoopBody C portIdx baseOf compileRand cd body)) tgt
      (LoopPost r d k w₁ w₂ portIdx baseOf cd tgt post) (K * T - (13 * d + 25))

private theorem loop_wrap [DecidableEq ι] {isExact : Bool} {C r k w₁ w₂ maxBits T : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)}
    (hw₂ : 2 ≤ w₂) (isU : Bool) (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r)
    {src : AddressSpace.Data ι r} {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hinner : LoopSpec C r k w₁ w₂ maxBits portIdx baseOf compileRand isU cd body src post T)
    {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt) :
    CodeExecPeak w₂
      (compileMultiWithRand isExact C portIdx baseOf compileRand (asMkLoop isU cd body)) tgt
      (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits * T) := by
  let d := 3 * C
  have hcode : compileMultiWithRand isExact C portIdx baseOf compileRand (asMkLoop isU cd body) =
      .seq (asMultiCondClean r d k cd) (.seq (asMkLoop isU (asMultiFlag r d k)
        (asMultiLoopBody C portIdx baseOf compileRand cd body)) (clearASMultiFlags r d k)) := by
    cases isU <;> rfl
  rw [hcode]
  obtain ⟨u, heu, hru, huas, hu1, huc, huw, husz⟩ :=
    asMultiCondClean_execPeak (σ := σ) (by omega) cd hrel
  have htail := (hinner.2 ⟨hru, hu1, huc, huw⟩).frontier_le.seq
    (post := SimPost r d k w₁ w₂ portIdx baseOf tgt post) (n₂ := 2)
    fun _ pk ⟨⟨⟨y, pk₁, hp, ⟨hrv, _, _, hvw⟩, hpk⟩, hout, hbg⟩, hfr⟩ => by
      obtain ⟨z, hez, hrz, hzas, _, _, hzs, hzsz⟩ := clearASMultiFlags_execPeak (σ := σ) hrv
      refine hez.mono (fun _ pk₂ ⟨hz, hpk₂⟩ => ?_) le_rfl
      rw [show (fun p => max (pk p) (pk₂ p)) = pk from
        funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hfr p))]
      exact hz ▸ ⟨⟨y, pk₁, hp, hrz, hpk⟩, fun _ => hzs hvw,
        fun j hj => (hzsz j).trans ((hout j hj).trans (husz j)),
        fun p a ha => hzas ▸ huas ▸ hbg p a ha⟩
  have hle := hinner.1
  exact (CodeExecPeak.seq_eq_same heu (fun p => by rw [huas]) htail).mono_bound (by omega)

private theorem asMultiStep_ge (C maxBits : ℕ) :
    13 * (3 * C) + 26 ≤ asMultiStepFactor C maxBits := by
  have := multiStep_ge C maxBits
  dsimp only [asMultiStepFactor]
  omega

private theorem loop_iter_spec [DecidableEq ι] {isExact : Bool} {C r k w₁ w₂ maxBits T₁ T₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf S_peak : ι → ℕ}
    {compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)}
    (hw₂ : 2 ≤ w₂) (isU : Bool) (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r)
    {src : AddressSpace.Data ι r} {mid post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p)
    (ihb : ∀ {tgt}, ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt →
      CodeExecPeak w₂ (compileMultiWithRand isExact C portIdx baseOf compileRand body) tgt
        (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt mid) (asMultiStepFactor C maxBits * T₁))
    (ihl : ∀ y pk₁, mid y pk₁ →
      (∀ z (pk₂ : ι → ℕ), post z (fun p => max (pk₁ p) (pk₂ p)) → z.Bounded w₁ →
        ∀ p, pk₂ p ≤ S_peak p) →
      LoopSpec C r k w₁ w₂ maxBits portIdx baseOf compileRand isU cd body y
        (fun z pk₂ => post z (fun p => max (pk₁ p) (pk₂ p))) T₂)
    (hmk : ∀ {tgt Mid m₁ m₂}, Synced r (3 * C) k w₁ w₂ portIdx baseOf cd src tgt →
      CodeExecPeak w₂ (asMultiLoopBody C portIdx baseOf compileRand cd body) tgt Mid m₁ →
      (∀ v pk₁, Mid v pk₁ → CodeExecPeak w₂ (asMkLoop isU (asMultiFlag r (3 * C) k)
          (asMultiLoopBody C portIdx baseOf compileRand cd body)) v
        (fun z pk₂ => LoopPost r (3 * C) k w₁ w₂ portIdx baseOf cd tgt post z
          (fun p => max (pk₁ p) (pk₂ p))) m₂) →
      CodeExecPeak w₂ (asMkLoop isU (asMultiFlag r (3 * C) k)
          (asMultiLoopBody C portIdx baseOf compileRand cd body)) tgt
        (LoopPost r (3 * C) k w₁ w₂ portIdx baseOf cd tgt post) (m₁ + m₂ + 2)) :
    LoopSpec C r k w₁ w₂ maxBits portIdx baseOf compileRand isU cd body src post
      (T₁ + T₂ + 2) := by
  let d := 3 * C
  let K := asMultiStepFactor C maxBits
  have hKc : 13 * d + 26 ≤ K := asMultiStep_ge C maxBits
  refine ⟨by
    dsimp only [K, d] at hKc ⊢
    rw [Nat.mul_add]
    omega, fun {tgt} hsy => ?_⟩
  obtain ⟨t₀, het₀, hrt₀, ht₀as, _, _, _, ht₀sz⟩ := clearASMultiFlags_execPeak (σ := σ) hsy.1
  have hstep : CodeExecPeak w₂ (asMultiLoopBody C portIdx baseOf compileRand cd body) tgt
      (LoopPost r d k w₁ w₂ portIdx baseOf cd tgt mid) (2 + (K * T₁ + (13 * d + 23))) :=
    CodeExecPeak.seq_eq_same het₀ (fun p => by rw [ht₀as])
      ((ihb hrt₀).frontier_le.seq fun _ pk ⟨⟨⟨y, pk₁, hp, hru, hpk⟩, _, hout, hbg⟩, hfr⟩ => by
        obtain ⟨v, hev, hrv, hvas, hv1, hvc, hvw, hvsz⟩ :=
          asMultiCondClean_execPeak (σ := σ) (by omega) cd hru
        refine hev.mono (fun _ pk₂ ⟨hz, hpk₂⟩ => ?_) le_rfl
        rw [show (fun p => max (pk p) (pk₂ p)) = pk from
          funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hfr p))]
        exact hz ▸ ⟨⟨y, pk₁, hp, ⟨hrv, hv1, hvc, hvw⟩, hpk⟩,
          fun j hj => (hvsz j).trans ((hout j hj).trans (ht₀sz j)),
          fun p a ha => hvas ▸ ht₀as ▸ hbg p a ha⟩)
  refine (hmk (m₂ := K * T₂ - (13 * d + 25)) hsy hstep ?_).mono_bound (by
    dsimp only [K, d] at hKc ⊢
    rw [Nat.mul_add, Nat.mul_add]
    omega)
  rintro v pk₁' ⟨⟨y, pk₁, hy, hsyv, hpk₁⟩, hout₁, hbg₁⟩
  refine ((ihl y pk₁ hy fun z pk₂ hpz hbz p =>
    (Nat.le_max_right _ _).trans (hpeak z _ hpz hbz p)).2 hsyv).mono ?_ le_rfl
  rintro z pk₂' ⟨⟨y₂, pk₂, hp₂, hsyz, hpk₂⟩, hout₂, hbg₂⟩
  exact ⟨⟨y₂, _, hp₂, hsyz, pk_max_packed hpk₁ hpk₂⟩,
    fun j hj => (hout₂ j hj).trans (hout₁ j hj),
    fun p a ha => (hbg₂ p a ha).trans (hbg₁ p a ha)⟩

private theorem branch_exec [DecidableEq ι] (takePos : Bool) {C r k w₁ w₂ maxBits T : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} (hw₂ : 2 ≤ w₂) (cd : Cond r)
    {pos neg : AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hc : if takePos then cd.Holds ⟨src.regs, fun _ => 0⟩ else ¬cd.Holds ⟨src.regs, fun _ => 0⟩)
    (hbr : ∀ {u}, ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src u →
      CodeExecPeak w₂ (if takePos then pos else neg) u
        (SimPost r (3 * C) k w₁ w₂ portIdx baseOf u post) (asMultiStepFactor C maxBits * T)) :
    CodeExecPeak w₂
      (.seq (asMultiCondClean r (3 * C) k cd)
        (.branch (asMultiFlag r (3 * C) k) (.seq (clearASMultiFlags r (3 * C) k) pos)
          (.seq (clearASMultiFlags r (3 * C) k) neg))) tgt
      (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post)
      (asMultiStepFactor C maxBits * (T + if takePos then 1 else 2)) := by
  let d := 3 * C
  have hKc : 13 * d + 26 ≤ asMultiStepFactor C maxBits := asMultiStep_ge C maxBits
  obtain ⟨u, heu, hru, huas, hu1, huc, huw, husz⟩ :=
    asMultiCondClean_execPeak (σ := σ) (by omega) cd hrel
  obtain ⟨u₀, heu₀, hru₀, hu₀as, _, _, hu₀s, hu₀sz⟩ := clearASMultiFlags_execPeak (σ := σ) hru
  have harm : CodeExecPeak w₂
      (.seq (clearASMultiFlags r d k) (if takePos then pos else neg)) u
      (SimPost r d k w₁ w₂ portIdx baseOf tgt post) (2 + asMultiStepFactor C maxBits * T) :=
    CodeExecPeak.seq_eq_same heu₀ (fun p => by rw [hu₀as])
      ((hbr hru₀).mono (fun _ _ ⟨hp, hsc, hout, hbg⟩ => ⟨hp, fun _ => hsc (hu₀s huw),
        fun j hj => (hout j hj).trans ((hu₀sz j).trans (husz j)),
        fun p a ha => huas ▸ hu₀as ▸ hbg p a ha⟩) le_rfl)
  have hbranch : CodeExecPeak w₂
      (.branch (asMultiFlag r d k) (.seq (clearASMultiFlags r d k) pos)
        (.seq (clearASMultiFlags r d k) neg)) u
      (SimPost r d k w₁ w₂ portIdx baseOf tgt post)
      (2 + asMultiStepFactor C maxBits * T + if takePos then 1 else 2) := by
    cases takePos
    · exact harm.branch_neg (mt (flag_holds hu1 huc).mp hc)
    · exact harm.branch_pos ((flag_holds hu1 huc).mpr hc)
  exact (CodeExecPeak.seq_eq_same heu (fun p => by rw [huas]) hbranch).mono_bound (by
    rw [Nat.mul_add]
    cases takePos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte, Nat.mul_one]
      omega)

private theorem loop_exit_spec [DecidableEq ι] {isExact : Bool} {C r k w₁ w₂ maxBits : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)}
    (isU : Bool) (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r)
    {src : AddressSpace.Data ι r} {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hc : if isU then cd.Holds ⟨src.regs, fun _ => 0⟩ else ¬cd.Holds ⟨src.regs, fun _ => 0⟩)
    (hp : post src (fun p => (src.addressSpaces p).frontier)) :
    LoopSpec C r k w₁ w₂ maxBits portIdx baseOf compileRand isU cd body src post
      (if isU then 1 else 2) := by
  have hKc := asMultiStep_ge C maxBits
  cases isU
  · exact ⟨by
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega, fun hsy =>
      (CodeExecPeak.loop_exit (mt (flag_holds hsy.2.1 hsy.2.2.1).mp hc)
        ⟨⟨src, _, hp, hsy, hsy.1.frontier_eq⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩).mono_bound
        (by
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega)⟩
  · exact ⟨by
        simp only [↓reduceIte, Nat.mul_one]
        omega, fun hsy =>
      (CodeExecPeak.loopUntil_exit ((flag_holds hsy.2.1 hsy.2.2.1).mpr hc)
        ⟨⟨src, _, hp, hsy, hsy.1.frontier_eq⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩).mono_bound
        (by
          simp only [↓reduceIte, Nat.mul_one]
          omega)⟩

private theorem grow_le_peak [DecidableEq ι] {r w₁ : ℕ} {S_peak : ι → ℕ} {dst : Fin r} {t : ι}
    {x : AddressSpace.Data ι r} {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hxb : x.Bounded w₁) (hfitS : Fits w₁ ((x.addressSpaces t).frontier + 1))
    (hp : ∀ v t', (x.addressSpaces t).push? v = some t' →
      let y := (x.setAddressSpace t t').set dst (x.addressSpaces t).frontier
      post y (fun i => (y.addressSpaces i).frontier))
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p) :
    (x.addressSpaces t).frontier + 1 ≤ S_peak t := by
  have hpush0 : (x.addressSpaces t).push? 0 = some _ :=
    AddressSpace.push?_eq_some.mpr ⟨fits_zero _, rfl⟩
  simpa [AddressSpace.Data.set, AddressSpace.Data.setAddressSpace] using
    hpeak _ _ (hp 0 _ hpush0)
      ((hxb.setAddressSpace ((hxb.2 t).push? hpush0)).set (by fits)) t

private theorem compileMulti_exec_aux [DecidableEq ι] {isExact : Bool}
    {C r k w₁ w₂ maxBits T : ℕ} {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx)
    (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {S_peak : ι → ℕ}
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    {c : AddressSpace.Code σ (wordBasis isExact) r} {src : AddressSpace.Data ι r}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (h : CodeExecPeak w₁ c src post T) (hbits : asMaxConstBits c ≤ maxBits)
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p) :
    (∀ {tgt}, ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt →
      CodeExecPeak w₂ (compileMultiWithRand isExact C portIdx baseOf compileRand c) tgt
        (SimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post)
        (asMultiStepFactor C maxBits * T)) ∧
    match c with
    | Cslib.Program.Code.loop cd body =>
      LoopSpec C r k w₁ w₂ maxBits portIdx baseOf compileRand false cd body src post T
    | Cslib.Program.Code.loopUntil cd body =>
      LoopSpec C r k w₁ w₂ maxBits portIdx baseOf compileRand true cd body src post T
    | _ => True := by
  induction h with
  | skip hp =>
    exact ⟨fun hr => .skip ⟨⟨_, _, hp, hr, hr.frontier_eq⟩, id, fun _ _ => rfl, fun _ _ _ => rfl⟩,
      trivial⟩
  | op he hp =>
    exact ⟨fun hr => compileMultiWithRand_op .. ▸ Nat.mul_one _ ▸
      compileOpMAS_exec hpInj hw₂ hC hbits hfitEnd hr
        (hpeak _ _ hp (AddressSpace.Op.eval_bounded hr.src_bounded he)) he hp, trivial⟩
  | @grow _ t _ _ _ hfitS hp =>
    refine ⟨fun hr => ?_, trivial⟩
    rw [compileMultiWithRand_grow, Nat.mul_one]
    have hleS := grow_le_peak hr.src_bounded hfitS hp hpeak
    exact growAtom_exec hpInj hw₂ hC hr (fits_packed_mono (hfitEnd t) hleS) hfitS hp
  | seq _ h₂ ih₁ ih₂ =>
    simp only [asMaxConstBits, Nat.max_le] at hbits
    exact ⟨fun hr => by
      rw [compileMultiWithRand_seq, Nat.mul_add]
      exact ((ih₁ hbits.1 (hpeak_left h₂ hpeak)).1 hr).seq
        (sim_join hpeak fun y pk hy hk => (ih₂ y pk hy hbits.2 hk).1), trivial⟩
  | branch_pos hc _ ih =>
    simp only [asMaxConstBits, Nat.max_le] at hbits
    exact ⟨fun hr => compileMultiWithRand_branch .. ▸
      branch_exec true hw₂ _ hr hc (ih hbits.1 hpeak).1, trivial⟩
  | branch_neg hc _ ih =>
    simp only [asMaxConstBits, Nat.max_le] at hbits
    exact ⟨fun hr => compileMultiWithRand_branch .. ▸
      branch_exec false hw₂ _ hr hc (ih hbits.2 hpeak).1, trivial⟩
  | @loop_exit cd body _ _ hc hp =>
    have hsp : LoopSpec C r k w₁ w₂ maxBits portIdx baseOf compileRand false cd body _ _ 2 :=
      loop_exit_spec false cd body hc hp
    exact ⟨loop_wrap hw₂ false cd body hsp, hsp⟩
  | @loop_iter cd body _ _ _ _ _ hc _ hl ihb ihl =>
    have hsp := loop_iter_spec hw₂ false cd body hpeak
      (ihb hbits (hpeak_left hl hpeak)).1 (fun y pk hy hk => (ihl y pk hy hbits hk).2)
      fun hsy hb hr => hb.loop_iter ((flag_holds hsy.2.1 hsy.2.2.1).mpr hc) hr
    exact ⟨loop_wrap hw₂ false cd body hsp, hsp⟩
  | @loopUntil_exit cd body _ _ hc hp =>
    have hsp : LoopSpec C r k w₁ w₂ maxBits portIdx baseOf compileRand true cd body _ _ 1 :=
      loop_exit_spec true cd body hc hp
    exact ⟨loop_wrap hw₂ true cd body hsp, hsp⟩
  | @loopUntil_iter cd body _ _ _ _ _ hc _ hl ihb ihl =>
    have hsp := loop_iter_spec hw₂ true cd body hpeak
      (ihb hbits (hpeak_left hl hpeak)).1 (fun y pk hy hk => (ihl y pk hy hbits hk).2)
      fun hsy hb hr => hb.loopUntil_iter (mt (flag_holds hsy.2.1 hsy.2.2.1).mp hc) hr
    exact ⟨loop_wrap hw₂ true cd body hsp, hsp⟩
  | @mono c _ _ _ _ _ _ hpost hb ih =>
    have ⟨ih₁, ih₂⟩ := ih hbits fun y pk hp => hpeak y pk (hpost y pk hp)
    have hmul := Nat.mul_le_mul_left (asMultiStepFactor C maxBits) hb
    refine ⟨fun hr => (ih₁ hr).mono
      (fun _ _ ⟨⟨y, pk₁, hp, hr', hpk⟩, rest⟩ => ⟨⟨y, pk₁, hpost y pk₁ hp, hr', hpk⟩, rest⟩)
      hmul, ?_⟩
    cases c with
    | loop cd body | loopUntil cd body =>
      exact ⟨le_trans ih₂.1 hmul, fun hsy => (ih₂.2 hsy).mono
        (fun _ _ ⟨⟨y, pk₁, hp, hs, hpk⟩, rest⟩ => ⟨⟨y, pk₁, hpost y pk₁ hp, hs, hpk⟩, rest⟩)
        (Nat.sub_le_sub_right hmul _)⟩
    | _ => trivial

/-- Deterministic `CodeExecPeak` simulation of `compileMultiWithRand` for `2 ≤ w₂` and
`w₁ ≤ C * w₂` (valid for any `compileRand`, as `CodeExecPeak` executes no `rand` atoms). Each target
per-port peak equals `baseOf p + packedWords (pk₁ p) w₁ w₂` for some reachable source peak `pk₁` and
is bounded by the global ceiling `baseOf p + packedWords (S_peak p) w₁ w₂`; background cells below
`baseOf p`, scratch zeroing, and unused `sizeReg` slots are preserved. -/
theorem compileMultiWithRand_execPeak {isExact : Bool} [DecidableEq ι] {C r k w₁ w₂ T : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {S_peak : ι → ℕ}
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    {c : AddressSpace.Code σ (wordBasis isExact) r}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (h : CodeExecPeak w₁ c src post T)
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p) :
    CodeExecPeak w₂ (compileMultiWithRand isExact C portIdx baseOf compileRand c) tgt
      (fun z pk₂ =>
        (∃ y pk₁, post y pk₁ ∧ ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf y z ∧
          ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
        (∀ p, pk₂ p ≤ baseOf p + packedWords (S_peak p) w₁ w₂) ∧
        (ASMultiScratchZero r (3 * C) k tgt → ASMultiScratchZero r (3 * C) k z) ∧
        (∀ j : Fin k, j ∉ Set.range portIdx →
          z.regs (asMultiSizeReg r (3 * C) k j) = tgt.regs (asMultiSizeReg r (3 * C) k j)) ∧
        ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a)
      (asMultiStepFactor C (asMaxConstBits c) * T) :=
  ((compileMulti_exec_aux hpInj baseOf compileRand hw₂ hC hfitEnd h le_rfl hpeak).1 hrel).mono
    (fun _ _ ⟨⟨y, pk₁, hp, hr, hpk⟩, rest⟩ => ⟨⟨y, pk₁, hp, hr, hpk⟩,
      fun p => (hpk p).le.trans (Nat.add_le_add_left
        (packedWords_mono (hpeak y pk₁ hp hr.src_bounded p) le_rfl) _), rest⟩) le_rfl

/-- Synced loop-header deterministic simulation when the guard flag for `cd` is already canonical
and `ASMultiWorkZero` holds, saving the initial `asMultiCondClean` and trailing `clearASMultiFlags`
(`13 * (3 * C) + 25` steps). -/
theorem compileMultiWithRand_execPeak_loop {isExact : Bool} [DecidableEq ι] {C r k w₁ w₂ T : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {S_peak : ι → ℕ}
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    (isUntil : Bool) (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r)
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (h1 : tgt.regs (asMultiOneReg r (3 * C) k) = 1)
    (hc : tgt.regs (asMultiCondReg r (3 * C) k) =
      if cd.Holds ⟨src.regs, fun _ => 0⟩ then 1 else 0)
    (hwork : ASMultiWorkZero r (3 * C) k tgt)
    (h : CodeExecPeak w₁ (if isUntil then .loopUntil cd body else .loop cd body) src post T)
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p) :
    let d := 3 * C
    let step := AddressSpace.Code.seq (clearASMultiFlags r d k)
      (.seq (compileMultiWithRand isExact C portIdx baseOf compileRand body)
        (asMultiCondClean r d k cd))
    ∃ m, m + (13 * d + 25) ≤ asMultiStepFactor C (asMaxConstBits body) * T ∧
      CodeExecPeak w₂
        (if isUntil then .loopUntil (asMultiFlag r d k) step else .loop (asMultiFlag r d k) step)
        tgt (fun z pk₂ =>
          (∃ y pk₁, post y pk₁ ∧ ASMultiRel r d k w₁ w₂ portIdx baseOf y z ∧
            z.regs (asMultiOneReg r d k) = 1 ∧
            z.regs (asMultiCondReg r d k) =
              (if cd.Holds ⟨y.regs, fun _ => 0⟩ then 1 else 0) ∧
            ASMultiWorkZero r d k z ∧
            ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
          (∀ p, pk₂ p ≤ baseOf p + packedWords (S_peak p) w₁ w₂) ∧
          (∀ j : Fin k, j ∉ Set.range portIdx →
            z.regs (asMultiSizeReg r d k j) = tgt.regs (asMultiSizeReg r d k j)) ∧
          ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a) m := by
  have hsp : LoopSpec C r k w₁ w₂ (asMaxConstBits body) portIdx baseOf compileRand isUntil cd body
      src post T := by
    cases isUntil
    · exact (compileMulti_exec_aux (c := .loop cd body) hpInj baseOf compileRand hw₂ hC hfitEnd
        h le_rfl hpeak).2
    · exact (compileMulti_exec_aux (c := .loopUntil cd body) hpInj baseOf compileRand hw₂ hC
        hfitEnd h le_rfl hpeak).2
  refine ⟨_, (Nat.sub_add_cancel hsp.1).le, (hsp.2 ⟨hrel, h1, hc, hwork⟩).mono ?_ le_rfl⟩
  rintro _ _ ⟨⟨y, pk₁, hp, ⟨hr, ho, hcf, hw⟩, hpk⟩, rest⟩
  exact ⟨⟨y, pk₁, hp, hr, ho, hcf, hw, hpk⟩,
    fun p => (hpk p).le.trans (Nat.add_le_add_left
      (packedWords_mono (hpeak y pk₁ hp hr.src_bounded p) le_rfl) _), rest⟩

/-- Deterministic `CodeExecPeak` simulation of `compileMulti` for `2 ≤ w₂` and `w₁ ≤ C * w₂`. -/
theorem compileMulti_execPeak {isExact : Bool} [DecidableEq ι] {C r k w₁ w₂ T : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {S_peak : ι → ℕ}
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    {c : AddressSpace.Code σ (wordBasis isExact) r}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (h : CodeExecPeak w₁ c src post T)
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p) :
    CodeExecPeak w₂ (compileMulti isExact C portIdx baseOf c) tgt
      (fun z pk₂ =>
        (∃ y pk₁, post y pk₁ ∧ ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf y z ∧
          ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
        (∀ p, pk₂ p ≤ baseOf p + packedWords (S_peak p) w₁ w₂) ∧
        (ASMultiScratchZero r (3 * C) k tgt → ASMultiScratchZero r (3 * C) k z) ∧
        (∀ j : Fin k, j ∉ Set.range portIdx →
          z.regs (asMultiSizeReg r (3 * C) k j) = tgt.regs (asMultiSizeReg r (3 * C) k j)) ∧
        ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a)
      (asMultiStepFactor C (asMaxConstBits c) * T) :=
  compileMultiWithRand_execPeak hpInj baseOf _ hw₂ hC hfitEnd hrel h hpeak

/-! ## Boundary and non-vacuity witness -/

section Examples

private def exSig : AddressSpaceSig Bool
  | false => .readOnly
  | true => .readWrite .full

private def exPortIdx : Bool → Fin 2
  | false => 0
  | true => 1

private def exBaseOf : Bool → ℕ
  | false => 0
  | true => 1

private def exSrc : AddressSpace.Data Bool 3 :=
  AddressSpace.Data.init fun
    | false => AddressSpace.ofList 5 [21, 18]
    | true => AddressSpace.ofList 5 []

private def exTgt : AddressSpace.Data Bool (asMultiRegs 3 6 2) :=
  ((AddressSpace.Data.init fun
    | false => AddressSpace.ofList 3 [5, 2, 1, 1]
    | true => AddressSpace.ofList 3 [7]).set
    (asMultiWidthReg 3 6 2) 5).set (asMultiSizeReg 3 6 2 0) 2

private theorem exSrc_bounded : exSrc.Bounded 5 := by
  refine AddressSpace.Data.bounded_init 5 ?_
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem exTgt_bounded : exTgt.Bounded 3 := by
  refine ((AddressSpace.Data.bounded_init 3 ?_).set (by decide)).set (by decide)
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem exTgt_regs_of_ne {j : Fin (asMultiRegs 3 6 2)}
    (hw : j ≠ asMultiWidthReg 3 6 2) (hs : j ≠ asMultiSizeReg 3 6 2 0) :
    exTgt.regs j = 0 := by
  change Function.update (Function.update (fun _ => 0) _ 5) _ 2 j = 0
  rw [Function.update_of_ne hs, Function.update_of_ne hw]

private theorem exTgt_limb_zero (i : Fin 3) (l : Fin 6) :
    exTgt.regs (asMultiLimb 3 6 2 i l) = 0 :=
  exTgt_regs_of_ne
    (fun h => by
      have hlt := multiLimb_lt 3 6 i l
      have hv := congrArg Fin.val h
      simp only [asMultiLimb, asMultiWidthReg, asMultiEmbed, Fin.val_castAdd,
        multiWidthReg] at hv
      omega)
    (size_ne_embed 0 _).symm

private theorem exRel : ASMultiRel 3 6 2 5 3 exPortIdx exBaseOf exSrc exTgt where
  src_bounded := exSrc_bounded
  tgt_bounded := exTgt_bounded
  src_width := by rintro (_ | _) <;> rfl
  tgt_width := by rintro (_ | _) <;> rfl
  width_eq := by decide
  limbs_bounded i l := exTgt_limb_zero i l ▸ Nat.two_pow_pos _
  reg_eq := by
    simp only [exTgt_limb_zero]
    decide
  frontier_eq := by rintro (_ | _) <;> decide
  size_eq := by rintro (_ | _) <;> decide
  packed := by
    rintro (_ | _)
    · refine ⟨fun i hi => ?_, fun a _ ha => by
          change a < 4 at ha
          interval_cases a <;> decide,
        fun bit hlo hhi => by
          change 10 ≤ bit at hlo
          change bit < 12 at hhi
          interval_cases bit <;> decide⟩
      refine Nat.eq_of_testBit_eq fun j => ?_
      rw [testBit_readWord, readBit_eq_testBit (by decide)]
      change i < 2 at hi
      by_cases hj : j < 5
      · interval_cases i <;> interval_cases j <;> decide
      · rw [decide_eq_false hj, Bool.false_and]
        have hlt : (exSrc.addressSpaces false).mem i < 2 ^ j :=
          lt_of_lt_of_le (by interval_cases i <;> decide : _ < 2 ^ 5)
            (Nat.pow_le_pow_right Nat.two_pos (by omega))
        exact (Nat.testBit_lt_two_pow hlt).symm
    · exact packedMem_zero (base := 1) (S := 0) (w₁ := 5) (w₂ := 3) (by decide)
        fun _ hlo hhi => by
          simp only [packedWords_zero, Nat.add_zero] at hhi
          omega

private def exCode : AddressSpace.Code exSig (wordBasis true) 3 :=
  .seq (.op (.const 1 1)) <|
  .seq (.op (.load 0 false 1)) <|
  .branch (.lt 1 0)
    (.seq (.grow 1 true rfl) <|
     .seq (.op (.store true rfl 1 0)) <|
     .seq (.op (.addressSpaceLen 1 true)) <|
     .seq (.op (.addressSpaceWidth 2 false)) <|
     .op (.shrink true rfl))
    .skip

private def exPost (y : AddressSpace.Data Bool 3) (pk : Bool → ℕ) : Prop :=
  y.regs 0 = 18 ∧ y.regs 1 = 1 ∧ y.regs 2 = 5 ∧ (y.addressSpaces true).frontier = 0 ∧
    pk false ≤ 2 ∧ pk true ≤ 1

private theorem exCode_exec : CodeExecPeak 5 exCode exSrc exPost 8 := by
  unfold exCode
  refine CodeExecPeak.mono_bound (b₁ := 1 + (1 + ((1 + (1 + (1 + (1 + 1)))) + 1))) ?_ le_rfl
  refine CodeExecPeak.seq_eq_same (CodeExecPeak.const (by decide)) (fun _ => le_rfl) ?_
  refine CodeExecPeak.seq_eq_same (y := (exSrc.set 1 1).set 0 18)
    (.op (y := (exSrc.set 1 1).set 0 18) rfl ⟨rfl, fun _ => rfl⟩) (fun _ => le_rfl) ?_
  refine CodeExecPeak.branch_pos (by decide) (CodeExecPeak.grow_seq (by decide) ?_)
  intro v t' hpush
  obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
  refine CodeExecPeak.mono_bound (b₁ := 1 + (1 + (1 + 1))) ?_ (by decide)
  refine CodeExecPeak.seq_eq_same
    (CodeExecPeak.store (show 0 < 1 by decide) (show Fits 5 18 by decide))
    (fun p : Bool => by cases p <;> exact le_rfl) ?_
  refine CodeExecPeak.seq_eq_same
    (CodeExecPeak.addressSpaceLen (show Fits 5 1 by decide)) (fun _ => le_rfl) ?_
  refine CodeExecPeak.seq_eq_same
    (.op (AddressSpace.Data.put_eq_some.mpr ⟨show Fits 5 5 by decide, rfl⟩) ⟨rfl, fun _ => rfl⟩)
    (fun _ => le_rfl) ?_
  exact (CodeExecPeak.shrink (show 1 ≤ 1 by decide)).mono (fun _ pk ⟨hz, hpk⟩ => hz ▸
    ⟨rfl, rfl, rfl, rfl, (hpk false).le, (hpk true).le⟩) le_rfl

-- Non-vacuity in the shrinking regime `w₁ = 5 > w₂ = 3` (`C = 2`, `d = 6`, `radix 3 = 2`):
-- loads `18 ≥ 2 ^ w₂` from a `.readOnly` port, takes a multi-limb `lt` branch guarding `grow`,
-- runs `store`/`addressSpaceLen`/`addressSpaceWidth`/`shrink` on a `.full` port with a preserved
-- header word at `0 < baseOf true = 1`, and yields zeroed scratch and bounded packed peaks.
private example : CodeExecPeak 3 (compileMulti true 2 exPortIdx exBaseOf exCode) exTgt
    (fun z pk => z.Bounded 3 ∧
      Nat.ofDigits 2 (List.ofFn fun l : Fin 6 => z.regs (asMultiLimb 3 6 2 0 l)) = 18 ∧
      Nat.ofDigits 2 (List.ofFn fun l : Fin 6 => z.regs (asMultiLimb 3 6 2 1 l)) = 1 ∧
      Nat.ofDigits 2 (List.ofFn fun l : Fin 6 => z.regs (asMultiLimb 3 6 2 2 l)) = 5 ∧
      (z.addressSpaces true).frontier = 1 ∧ (z.addressSpaces true).mem 0 = 7 ∧
      ASMultiScratchZero 3 6 2 z ∧ pk false ≤ 4 ∧ pk true ≤ 3)
    (asMultiStepFactor 2 (asMaxConstBits exCode) * 8) := by
  have hinj : Function.Injective exPortIdx := by decide
  have hfit : ∀ p : Bool, Fits 3 (exBaseOf p + packedWords (cond p 1 2) 5 3) := by decide
  have hnk {j : Fin (asMultiRegs 3 6 2)} (hj : ¬IsKept 3 6 2 j) : exTgt.regs j = 0 :=
    exTgt_regs_of_ne (ne_of_isKept (isKept_width 3 6 2) hj).symm
      (ne_of_isKept (isKept_size 3 6 2 0) hj).symm
  have hsz : ASMultiScratchZero 3 6 2 exTgt :=
    ⟨hnk (not_isKept_cond 3 6 2), hnk (not_isKept_one 3 6 2),
      hnk (not_isKept_base 3 6 2), fun m => hnk (not_isKept_scratch 3 6 2 m)⟩
  refine (compileMulti_execPeak (C := 2) (S_peak := fun p => cond p 1 2) hinj exBaseOf
    (by decide) (by decide) hfit exRel exCode_exec
    (fun _ _ hp _ p => match p with
      | false => hp.2.2.2.2.1
      | true => hp.2.2.2.2.2)).mono ?_ le_rfl
  rintro z pk ⟨⟨y, _, ⟨hy0, hy1, hy2, hyf, _, _⟩, hrz, _⟩, hpk, hclr, _, hbg⟩
  refine ⟨hrz.tgt_bounded, (hrz.reg_eq 0).trans hy0, (hrz.reg_eq 1).trans hy1,
    (hrz.reg_eq 2).trans hy2,
    (hrz.frontier_eq true).trans (by simp [exBaseOf, hyf]),
    hbg true 0 (by decide), hclr hsz, hpk false, hpk true⟩

end Examples

end Cslib.WordRAM.WordSize.AddressSpace

end
