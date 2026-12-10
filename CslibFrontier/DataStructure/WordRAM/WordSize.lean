/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Compile
public import CslibFrontier.DataStructure.WordRAM.StateTransition

import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# Bidirectional Word-Size Adjustment for Fixed-Memory Word-RAM Data Structures

This file lifts the deterministic bidirectional word-size compiler in
`CslibFrontier.Computability.WordRAM.WordSize.Compile` (`wordBasis isExact` → `Basis.exact`,
valid across both growing `w₁ ≤ w₂` and shrinking `w₂ < w₁ ≤ C * w₂` for `2 ≤ w₂` and
`Fits w₂ w₁`, i.e., `w₁ < 2 ^ w₂`) to fixed-memory
Word-RAM data-structure interfaces while packing `S` logical `w₁`-bit words tightly into
`packedWords S w₁ w₂ = (S * w₁ + w₂ - 1) / w₂` contiguous `w₂`-bit words:

1. **Shared single-word lane bridge (`lane`, `packSelectedRegs`, `unpackSelectedRegs`,
   `fixedAllocSpan`, `fixedInitPrefix`, `setFrontierFromBase`):** Reuses the
   upper `r` registers `Fin.natAdd (multiRegs r d) i` of `multiRegs r d + r` as caller-facing
   single-word I/O and initialization-parameter lanes, leaving the multi-limb logical registers,
   base register, and logical-width register in the persistent prefix `[0, r * d + 2)`. Inputs and
   outputs transported across those lanes fit in `min w₁ w₂` bits; `unpackSelectedRegs` writes
   `min (src.regs i) (2 ^ w₂ - 1)` (matching `src.regs i` whenever `Fits w₂ (src.regs i)`).
   Shared initialization helpers also back the randomized fixed-memory and resizable wrappers.
2. **Standalone `DynamicProgram` and `DynamicCertificate` (`adjustDynamicProgram`,
   `dynamicProgramToStandard`, `initBidirData`, `adjustDynamicCertificate`,
   `adjustDynamicCertificate_amortized`, `adjustDynamicCertificate_bound`):** Keeps register count
   `bidirRegs r C`, packs source memory prefix `[0, S)` into `[base, base + packedWords S w₁ w₂)`
   given a caller-supplied `ExecBoundedExact w₁ S` access-bound premise `haccess` and `Fits w₂`
   bounds on lane inputs and outputs (`Fits w₂ w₁` is explicit in `initBidirData_multiRel` and
   `initBidirData_rep`, and implicit via `MultiRel` in `bidirDynamicRep`),
   and lifts native amortized and worst-case instruction bounds with step factor
   `detStepFactor C w₁ w₂ (maxConstBits P.code)` (constant for fixed `C` and `maxConstBits P.code`)
   plus per-call dispatch and lane-conversion overhead `detBodyOverhead r C w₁ w₂ +
   ioOverhead (3 * C) inRegs.length outRegs.length`.
3. **Fixed-parameter deterministic `SubroutineCode` and `StateTransitionImpl`
   (`wrapBidirBodyWith`, `fixedInitSetupWith`, `adjustSubroutineCodeWith`, `adjustSubroutineCode`,
   `adjustStateTransition`):** Reports tight capacity `packedWords (cert.space + srcBase) w₁ w₂`
   (definitionally `packedWords cert.space w₁ w₂` when `srcBase = 0`, zero trailing slack words
   beyond ceiling division) given `Fits w₂ w₁`, caller-supplied `ExecBoundedExact w₁ (cert.space +
   srcBase)` access bounds `hsetup_acc` and `hstep_acc`, and `Fits w₂` lane input/output bounds.
   These are **fixed-parameter `(w₁, w₂, srcBase, space)` wrappers**: their operation `code` is
   uniform (independent of `(w₁, w₂, srcBase, base, space)`), whereas `allocSpan` and `initSetup`
   take `(w₁, w₂, srcBase, space)` at compile time, ignore `P.allocSpan`, and materialize
   `packedWords (space + srcBase) w₁ w₂`, `w₁`, `srcBase`, and `srcBase + space` via
   `loadWordConstCode` (so `allocSpan` and `initSetup` AST sizes and `spanTime`/`setupTime` scale
   as `Θ(log(space + srcBase) + log w₁)`). Uniform runtime `allocSpan`/`initSetup` lifting is
   tracked on `#13297`.
4. **Combined word-size and register-count reduction:** Lives in the companion module
   `CslibFrontier.DataStructure.WordRAM.WordSizeRegisterReduce` so deterministic callers of this
   module do not import `RegisterReduce`.

## Main definitions

* `Cslib.DataStructure.WordRAM.WordSize.lane`, `packSelectedRegs`, `unpackSelectedRegs`,
  `fixedDecode`, `fixedRep`, `initBidirData`, `laneInput`, `laneEncode`, `laneArgMatch`,
  `laneDecode`: shared bidirectional multi-limb/lane representation and register-only I/O bridge.
* `Cslib.DataStructure.WordRAM.WordSize.allocSpanCore`, `fixedAllocSpan`, `fixedInitPrefix`,
  `setFrontierFromBase`: shared fixed-parameter subroutine initialization gadgets.
* `Cslib.DataStructure.WordRAM.WordSize.wrapBidirBodyWith`, `fixedInitSetupWith`,
  `adjustSubroutineCodeWith`: shared deterministic/randomized code and subroutine builders
  parameterized by limb count `d` and body compiler `compile`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustDynamicProgram`, `dynamicProgramToStandard`,
  `bidirDynamicRep`, `adjustDynamicCertificate`: fixed-memory `DynamicProgram` and
  `DynamicCertificate` wrappers.
* `Cslib.DataStructure.WordRAM.WordSize.fixedInitSetup`, `adjustSubroutineCode`,
  `adjustStateTransition`: fixed-parameter `(w₁, w₂, srcBase, space)` deterministic
  `SubroutineCode` and `StateTransitionImpl` wrappers.

## Main results

* `Cslib.DataStructure.WordRAM.WordSize.packSelectedRegs_exec`,
  `Cslib.DataStructure.WordRAM.WordSize.unpackSelectedRegs_exec`,
  `Cslib.DataStructure.WordRAM.WordSize.wrapBidirBody_execBounded`: bounded execution rules for
  lane packing, lane unpacking, and compiled deterministic bodies.
* `Cslib.DataStructure.WordRAM.WordSize.initBidirData_rep`: initializes `bidirDynamicRep` from
  any bounded source state `x₀`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustDynamicCertificate_amortized`,
  `Cslib.DataStructure.WordRAM.WordSize.adjustDynamicCertificate_bound`: native amortized and
  worst-case instruction-bound transport.
-/

public section

namespace Cslib.DataStructure.WordRAM.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize
open Cslib.WordRAM.Multiword (radix value Bounded value_congr value_eq_zero_of_forall one_lt_radix
  radix_fits)
open Cslib.WordRAM.Multiword.Exact (clearCode isRegOnly_clearCode exec_clearCode)
open Cslib.WordRAM.Multiword.Schoolbook (registers)
open Cslib.DataStructure Cslib.DataStructure.WordRAM

attribute [local wram_arith] multiScratchCount multiRegs bidirRegs multiStepFactor
  Cslib.WordRAM.Multiword.Exact.divModSteps

universe u v z

/-! ## §1. Shared bidirectional lane layout and register-only I/O bridge -/

/-- Caller-facing single-word lane for logical register `i : Fin r` inside `multiRegs r d + r`. -/
abbrev lane (r d : ℕ) (i : Fin r) : Fin (multiRegs r d + r) :=
  Fin.natAdd (multiRegs r d) i

/-- Instruction budget for packing `k` single-word lanes into `d`-limb registers. -/
abbrev packSteps (d k : ℕ) : ℕ := k * (3 * d + 8)

/-- Instruction budget for unpacking `k` `d`-limb registers into single-word lanes. -/
abbrev unpackSteps (d k : ℕ) : ℕ := k * (10 * d + 17)

/-- Combined per-call instruction budget for lane packing and unpacking. -/
abbrev ioOverhead (d k_in k_out : ℕ) : ℕ := packSteps d k_in + unpackSteps d k_out

/-- Per-source-step instruction dilation of deterministic `compileCode`. -/
abbrev detStepFactor (C w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then singleStepFactor else multiStepFactor C maxBits

/-- Per-call runtime-dispatch and bidirectional conversion overhead of deterministic `compileCode`.
-/
abbrev detBodyOverhead (r C w₁ w₂ : ℕ) : ℕ :=
  if w₁ ≤ w₂ then r * (13 * (3 * C) + 25) + 3 else 2

private theorem one_le_detStepFactor (C w₁ w₂ maxBits : ℕ) : 1 ≤ detStepFactor C w₁ w₂ maxBits := by
  simp only [detStepFactor, singleStepFactor, multiStepFactor]
  split_ifs
  · omega
  · omega

/-- Logical registers with indices in `regs` overwritten from the caller-facing lanes of `phys`. -/
@[expose] def updateFromLanes (r d : ℕ) (regs : List (Fin r))
    (phys : Fin (multiRegs r d + r) → ℕ) (src : Data r) : Data r where
  regs j := if j ∈ regs then phys (lane r d j) else src.regs j
  mem := src.mem

/-- Updating lanes preserves every source register outside `regs`. -/
theorem updateFromLanes_of_not_mem {r d : ℕ} {regs : List (Fin r)}
    {phys : Fin (multiRegs r d + r) → ℕ} {src : Data r} {j : Fin r} (hj : j ∉ regs) :
    (updateFromLanes r d regs phys src).regs j = src.regs j := by
  simp [updateFromLanes, hj]

/-- Updating all registers flagged by `input` reproduces `src.prepare input`. -/
theorem updateFromLanes_eq_prepare {r d : ℕ} {regs : List (Fin r)} {input : Fin r → Bool}
    (hcov : ∀ i, input i = true → i ∈ regs) (honly : ∀ i ∈ regs, input i = true)
    (phys : Fin (multiRegs r d + r) → ℕ) (src : Data r) :
    updateFromLanes r d regs phys src = src.prepare input (fun i => phys (lane r d i)) := by
  ext j
  · cases hj : input j with
    | false =>
      have hnm : j ∉ regs := fun hm => by simpa [hj] using honly j hm
      simp [updateFromLanes, hj, hnm]
    | true => simp [updateFromLanes, hj, hcov j hj]
  · rfl

/-- Decode the multi-limb prefix of `z : Data (multiRegs r d + r)` into a logical `Data r`, filling
addresses `≥ S` with `0`. -/
@[expose] def fixedDecode (r d base S w₁ w₂ : ℕ) (z : Data (multiRegs r d + r)) : Data r where
  regs i := value (radix w₂) (z.comap (Fin.castAdd r)) (multiLimbList r d i)
  mem a := if a < S then readWord base w₁ w₂ z.mem a else 0

/-- `fixedDecode` recovers `src` under `MultiRel` whenever `src.mem` vanishes at addresses `≥ S`. -/
theorem fixedDecode_eq {r d base S w₁ w₂ : ℕ} {src : Data r} {z : Data (multiRegs r d + r)}
    (hrel : MultiRel r d base S w₁ w₂ src (z.comap (Fin.castAdd r)))
    (htail : ∀ a, S ≤ a → src.mem a = 0) :
    fixedDecode r d base S w₁ w₂ z = src := by
  ext i
  · exact hrel.reg_eq i
  · dsimp only [fixedDecode]
    split_ifs with hi
    · exact hrel.packed.read_eq i hi
    · exact (htail i (Nat.not_lt.mp hi)).symm

/-- Combine upper access bound `base + packedWords S w₁ w₂` and lower-prefix preservation `< base`
into `Modifies` on the tight packed block footprint. -/
theorem modifies_packed {base S w₁ w₂ : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hlo : ∀ a < base, m₂ a = m₁ a) (hhi : ∀ a, base + packedWords S w₁ w₂ ≤ a → m₂ a = m₁ a) :
    Modifies (Block.mk base (packedWords S w₁ w₂)).footprint m₁ m₂ := by
  intro a ha
  simp only [Block.mem_footprint, Block.Owns] at ha
  rcases lt_or_ge a base with h | h
  · exact hlo a h
  · exact hhi a (by omega)

private theorem fits_src_of_packed {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hSw₁ : Fits w₁ S)
    (hfit : Fits w₂ (base + packedWords S w₁ w₂)) : Fits w₂ S := by
  rcases le_or_gt w₁ w₂ with hle | hgt
  · exact hSw₁.mono hle
  · exact hfit.of_le ((le_packedWords_of_le hw₂ hgt.le).trans (Nat.le_add_left _ _))

/-- Recover the logical register index and limb offset encoded by `multiLimb r d i k`. -/
theorem multiLimb_div_mod (r d : ℕ) (i : Fin r) (k : Fin d) :
    (multiLimb r d i k).val / d = i.val ∧ (multiLimb r d i k).val % d = k.val := by
  dsimp only [multiLimb]
  stride_omega

private def splitScratchToLimb (r d : ℕ) (dst : Fin r) : Code .exact (multiRegs r d) :=
  .seq ((splitWordCode d).rename (scratchEmbed r d (d + 5) (by omega)))
    (copyFromScratch r d 5 (by omega) dst)

private theorem splitScratchToLimb_isRegOnlyCode (r d : ℕ) (dst : Fin r) :
    IsRegOnlyCode (splitScratchToLimb r d dst) :=
  ⟨isRegOnlyCode_rename _ _ (splitWordCode_isRegOnlyCode d),
    copyFromScratch_isRegOnlyCode r d 5 (by omega) dst⟩

private theorem splitScratchToLimb_exec {r d base S w₁ w₂ v : ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (dst : Fin r)
    (hx4 : x.regs (multiScratch r d ⟨4, by wram_omega⟩) = v) (hv₁ : Fits w₁ v) :
    ∃ y, ExecWithin w₂ (splitScratchToLimb r d dst) x y (3 * d + 7) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  let fS := scratchEmbed r d (d + 5) (by omega)
  have hfS := scratchEmbed_injective r d (d + 5) (by omega)
  obtain ⟨z, hz, hzb, hzval, hzm, _⟩ := splitWordCode_exec hw₂ d (x.comap fS)
    (by simpa [fS, scratchEmbed, splitWordIn] using hrel.tgt_bounded.1 _)
  have h1 := hz.rename hfS
  let u := z.extend fS x
  have hrel_u : MultiRel r d base S w₁ w₂ src u := multiRel_frame_ge hrel
    (h1.bounded hrel.tgt_bounded) (fun j hj => Function.extend_apply' _ _ _ fun ⟨_, hm⟩ => by
      fin_index [fS, multiScratch]) hzm
  have hmap : (List.ofFn (scratchSlice r d 5 d (by omega))).map u.regs =
      (splitWordOut d).map z.regs := List.ext_getElem (by simp [splitWordOut, registers])
    fun m hm _ => by
      have hm' : m < d := by simpa using hm
      simp only [List.getElem_map, List.getElem_ofFn, u, Data.extend, splitWordOut, registers]
      exact (congrArg (Function.extend fS z.regs x.regs)
        (Fin.ext (by dsimp [fS, scratchEmbed, scratchSlice, multiScratch]; omega))).trans
        (hfS.extend_apply z.regs x.regs ⟨5 + m, by omega⟩)
  have hv_eq : value (radix w₂) u (List.ofFn (scratchSlice r d 5 d (by omega))) = v := by
    simp only [value] at hzval ⊢
    rw [hmap, hzval]
    simpa [fS, scratchEmbed, splitWordIn, hx4] using Nat.mod_eq_of_lt (lt_of_lt_of_le hv₁ hcap)
  obtain ⟨y, hy, hry, hym⟩ := copyFromScratch_exec (w₁ := w₁) (L := 0) (by omega : 5 + d ≤ _)
    hrel_u dst hv₁ (bounded_of_map_eq hmap hzb) hv_eq
  exact ⟨y, (h1.seq hy.toExecWithin).mono (by omega), hry, hym.trans hzm⟩

private def packOneLane (r d : ℕ) (i : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq (.op (.copy (Fin.castAdd r (multiScratch r d ⟨4, by wram_omega⟩)) (lane r d i)))
    ((splitScratchToLimb r d i).rename (Fin.castAdd r))

/-- Pack the listed caller-facing single-word lanes `lane r d i` into their `d`-limb registers. -/
def packSelectedRegs (r d : ℕ) : List (Fin r) → Code .exact (multiRegs r d + r)
  | [] => .skip
  | i :: rest => .seq (packSelectedRegs r d rest) (packOneLane r d i)

/-- `packSelectedRegs` executes only register instructions (no memory accesses or `rand`). -/
theorem packSelectedRegs_isRegOnlyCode (r d : ℕ) (regs : List (Fin r)) :
    IsRegOnlyCode (packSelectedRegs r d regs) := by
  induction regs with
  | nil => trivial
  | cons i rest ih =>
    exact ⟨ih, trivial, isRegOnlyCode_rename _ _ (splitScratchToLimb_isRegOnlyCode r d i)⟩

/-- Packing `regs` updates `MultiRel` via `updateFromLanes` in `packSteps d regs.length` steps,
preserving memory and every caller-facing lane. -/
theorem packSelectedRegs_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) (regs : List (Fin r)) {src : Data r}
    {x : Data (multiRegs r d + r)} (hxb : x.Bounded w₂)
    (hrel : MultiRel r d base S w₁ w₂ src (x.comap (Fin.castAdd r)))
    (hfit : ∀ i ∈ regs, Fits w₁ (x.regs (lane r d i))) :
    ∃ y, ExecWithin w₂ (packSelectedRegs r d regs) x y (packSteps d regs.length) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧ (∀ j, y.regs (lane r d j) = x.regs (lane r d j)) ∧
      MultiRel r d base S w₁ w₂ (updateFromLanes r d regs x.regs src)
        (y.comap (Fin.castAdd r)) := by
  induction regs with
  | nil => exact ⟨x, Cslib.Program.ExecWithin.skip, hxb, rfl, fun _ => rfl, hrel⟩
  | cons i rest ih =>
    obtain ⟨u, hu, hub, hum, hul, hru⟩ := ih fun j hj => hfit j (List.mem_cons_of_mem _ hj)
    let slot4 := Fin.castAdd r (multiScratch r d ⟨4, by wram_omega⟩)
    let u₁ := u.set slot4 (x.regs (lane r d i))
    have hc : ExecWithin (B := .exact) w₂ (.op (.copy slot4 (lane r d i))) u u₁ 1 := by
      simpa [u₁, hul i] using ExecWithin.copy (B := .exact) (w := w₂) (x := u)
        (d := slot4) (s := lane r d i)
    have hru₁ : MultiRel r d base S w₁ w₂ (updateFromLanes r d rest x.regs src)
        (u₁.comap (Fin.castAdd r)) := multiRel_frame_ge hru ((hc.bounded hub).comap _)
      (fun j hj => Function.update_of_ne (by fin_index [slot4, multiScratch]) _ _) rfl
    obtain ⟨v, hv, hrv, hvm⟩ := splitScratchToLimb_exec hw₂ hcap hru₁ i (by simp [u₁, slot4])
      (hfit i List.mem_cons_self)
    have hinj := Fin.castAdd_injective (multiRegs r d) r
    have hall : ExecWithin w₂ (packSelectedRegs r d (i :: rest)) x (v.extend (Fin.castAdd r) u₁)
        (packSteps d (i :: rest).length) := (hu.seq (hc.seq (hv.rename hinj))).mono
      (by simp only [packSteps, List.length_cons, Nat.succ_mul]; omega)
    have hsrc_eq : (updateFromLanes r d rest x.regs src).set i (x.regs (lane r d i)) =
        updateFromLanes r d (i :: rest) x.regs src := by
      ext j
      · by_cases hji : j = i <;> simp [hji, updateFromLanes]
      · rfl
    refine ⟨v.extend (Fin.castAdd r) u₁, hall, hall.bounded hxb, hvm.trans hum, fun j => ?_, ?_⟩
    · rw [Data.extend_regs_of_forall_ne _ _ _ fun _ => by fin_index [lane]]
      exact (Function.update_of_ne (by fin_index [slot4, lane, multiRegs, multiScratch,
        multiScratchCount]) _ _).trans (hul j)
    · simpa only [Data.comap_extend hinj, hsrc_eq] using hrv

private def unpackOneLane (r d : ℕ) (i : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq ((copyToScratch r d i 9 (by omega)).rename (Fin.castAdd r)) <|
  .seq ((assembleLimbsCode d).rename (Fin.castAdd r ∘ scratchEmbed r d (d + 9) (by omega))) <|
  .op (.copy (lane r d i) (Fin.castAdd r (multiScratch r d ⟨5, by wram_omega⟩)))

/-- Unpack the listed `d`-limb logical registers into their caller-facing single-word lanes
`lane r d i`, saturating values `≥ 2 ^ w₂` to `2 ^ w₂ - 1`. -/
def unpackSelectedRegs (r d : ℕ) : List (Fin r) → Code .exact (multiRegs r d + r)
  | [] => .skip
  | i :: rest => .seq (unpackSelectedRegs r d rest) (unpackOneLane r d i)

/-- `unpackSelectedRegs` executes only register instructions (no memory accesses or `rand`). -/
theorem unpackSelectedRegs_isRegOnlyCode (r d : ℕ) (regs : List (Fin r)) :
    IsRegOnlyCode (unpackSelectedRegs r d regs) := by
  induction regs with
  | nil => trivial
  | cons i rest ih =>
    exact ⟨ih, isRegOnlyCode_rename _ _ (copyToScratch_isRegOnlyCode r d i 9 (by omega)),
      isRegOnlyCode_rename _ _ (assembleLimbsCode_isRegOnlyCode d), trivial⟩

private theorem unpackOneLane_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (i : Fin r)
    {src : Data r} {u : Data (multiRegs r d + r)} (hub : u.Bounded w₂)
    (hru : MultiRel r d base S w₁ w₂ src (u.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (unpackOneLane r d i) u y (10 * d + 17) ∧
      y.Bounded w₂ ∧ y.mem = u.mem ∧
      MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
      y.regs (lane r d i) = min (src.regs i) (2 ^ w₂ - 1) ∧
      ∀ j ≠ i, y.regs (lane r d j) = u.regs (lane r d j) := by
  have hinj := Fin.castAdd_injective (multiRegs r d) r
  obtain ⟨v, hv, hvm, hvmap, hvfr⟩ := copyToScratch_exec (w₂ := w₂) (L := 0) (off := 9) (by omega) i
    (u.comap (Fin.castAdd r))
  let u₁ := v.extend (Fin.castAdd r) u
  let fA := Fin.castAdd r ∘ scratchEmbed r d (d + 9) (by omega)
  have hfA := hinj.comp (scratchEmbed_injective r d (d + 9) (by omega))
  have hma : (assembleIn d).map (u₁.comap fA).regs =
      (multiLimbList r d i).map (u.comap (Fin.castAdd r)).regs := by
    rw [← hvmap]
    exact List.ext_getElem (by simp [assembleIn, registers]) fun m hm _ => by
      have hm' : m < d := by simpa [assembleIn, registers] using hm
      simp only [assembleIn, registers, List.getElem_map, List.getElem_ofFn, Data.comap_regs, fA,
        Function.comp_apply, u₁, Data.extend]
      exact (hinj.extend_apply v.regs u.regs _).trans
        (congrArg v.regs (by fin_index))
  obtain ⟨z, hz, _, _, hzout, hzm, _⟩ :=
    assembleLimbsCode_exec hw₂ (u₁.comap fA) (bounded_of_map_eq hma (hru.limbs_bounded i))
  let u₂ := z.extend fA u₁
  have hu₂_5 : u₂.regs (Fin.castAdd r (multiScratch r d ⟨5, by wram_omega⟩)) =
      min (src.regs i) (2 ^ w₂ - 1) := by
    have h := hfA.extend_apply z.regs u₁.regs (assembleOut d)
    exact (h.trans hzout).trans (congrArg (min · (2 ^ w₂ - 1))
      ((congrArg (Nat.ofDigits (radix w₂)) hma).trans (hru.reg_eq i)))
  let y := u₂.set (lane r d i) (min (src.regs i) (2 ^ w₂ - 1))
  have hcp : ExecWithin (B := .exact) w₂
      (.op (.copy (lane r d i) (Fin.castAdd r (multiScratch r d ⟨5, by wram_omega⟩)))) u₂ y 1 := by
    dsimp only [y]
    rw [← hu₂_5]
    exact ExecWithin.copy
  have hall : ExecWithin w₂ (unpackOneLane r d i) u y (10 * d + 17) :=
    ((hv.toExecWithin.rename hinj).seq ((hz.rename hfA).seq hcp)).mono (by omega)
  have hlow : ∀ j : Fin (multiRegs r d), j.val < r * d + 2 →
      y.regs (Fin.castAdd r j) = u.regs (Fin.castAdd r j) := fun j hj => by
    simp only [y, Data.set_regs,
      Function.update_of_ne (by fin_index [lane] : Fin.castAdd r j ≠ lane r d i)]
    rw [Data.extend_regs_of_forall_ne _ _ _ fun _ =>
        by fin_index [fA, Function.comp, scratchEmbed, multiScratch],
      Data.extend_regs_of_eq hinj _ _ j _ rfl, hvfr j (.inl (by omega))]
    rfl
  refine ⟨y, hall, hall.bounded hub, hzm.trans hvm,
    multiRel_frame_ge hru ((hall.bounded hub).comap _) hlow (hzm.trans hvm), by simp [y],
    fun j hne => ?_⟩
  simp only [y, Data.set_regs,
    Function.update_of_ne (by fin_index [lane] : lane r d j ≠ lane r d i)]
  rw [Data.extend_regs_of_forall_ne _ _ _ fun _ =>
      by fin_index [fA, Function.comp, lane, multiRegs, multiScratchCount],
    Data.extend_regs_of_forall_ne _ _ _ fun _ => by fin_index [lane]]

/-- Unpacking `regs` preserves `MultiRel`, memory, and lanes outside `regs`, and sets `lane r d i`
to `min (src.regs i) (2 ^ w₂ - 1)` for every `i ∈ regs`. -/
theorem unpackSelectedRegs_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (regs : List (Fin r))
    {src : Data r} {x : Data (multiRegs r d + r)} (hxb : x.Bounded w₂)
    (hrel : MultiRel r d base S w₁ w₂ src (x.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (unpackSelectedRegs r d regs) x y (unpackSteps d regs.length) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧
      MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
      (∀ i ∈ regs, y.regs (lane r d i) = min (src.regs i) (2 ^ w₂ - 1)) ∧
      (∀ j ∉ regs, y.regs (lane r d j) = x.regs (lane r d j)) := by
  induction regs with
  | nil =>
    exact ⟨x, Cslib.Program.ExecWithin.skip, hxb, rfl, hrel, (fun _ h => nomatch h),
      fun _ _ => rfl⟩
  | cons i rest ih =>
    obtain ⟨u, hu, hub, hum, hru, huin, huout⟩ := ih
    obtain ⟨y, hy, hyb, hym, hry, hyi, hyl⟩ := unpackOneLane_exec hw₂ i hub hru
    have hstep : ExecWithin w₂ (unpackSelectedRegs r d (i :: rest)) x y
        (unpackSteps d (i :: rest).length) :=
      (hu.seq hy).mono (by
        simp only [unpackSteps, List.length_cons, Nat.succ_mul]
        omega)
    refine ⟨y, hstep, hyb,
      hym.trans hum, hry, fun j hj => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hrest
      · exact hyi
      · by_cases hji : j = i
        · exact hji ▸ hyi
        · exact (hyl j hji).trans (huin j hrest)
    · simp only [List.mem_cons, not_or] at hj
      exact (hyl j hj.1).trans (huout j hj.2)

/-! ### Shared lane calling-convention adapters -/

/-- Lift a source register input mask to the caller-facing upper lanes of `multiRegs r d + r`. -/
@[expose] def laneInput (r d : ℕ) (input : Fin r → Bool) (q : Fin (multiRegs r d + r)) : Bool :=
  if h : multiRegs r d ≤ q.val then input ⟨q.val - multiRegs r d, by omega⟩ else false

/-- Lift a source argument encoder to the caller-facing upper lanes (`0` elsewhere). -/
@[expose] def laneEncode {O : Type*} (r d : ℕ) (encode : O → Fin r → ℕ)
    (o : O) (q : Fin (multiRegs r d + r)) : ℕ :=
  if h : multiRegs r d ≤ q.val then encode o ⟨q.val - multiRegs r d, by omega⟩ else 0

/-- Lift an inline argument-matching predicate to the caller-facing upper lanes. -/
@[expose] def laneArgMatch {O : Type*} (r d w₁ : ℕ) (input : Fin r → Bool)
    (encode : O → Fin r → ℕ) (argMatch : O → (Fin r → ℕ) → Prop)
    (o : O) (regs : Fin (multiRegs r d + r) → ℕ) : Prop :=
  (∀ rv : Fin r → ℕ, (∀ i, input i = true → rv i = regs (lane r d i)) → argMatch o rv) ∧
  (∀ i, input i = true → Fits w₁ (regs (lane r d i)) ∨ regs (lane r d i) = encode o i)

/-- Decode operation observations from the unpacked single-word lanes listed in `outRegs`. -/
@[expose] def laneDecode {O : Type*} {Result : O → Type*} (r d : ℕ) (outRegs : List (Fin r))
    (decode : (o : O) → (Fin r → ℕ) → Option (Result o))
    (o : O) (regs : Fin (multiRegs r d + r) → ℕ) : Option (Result o) :=
  decode o fun i => if i ∈ outRegs then regs (lane r d i) else 0

@[simp]
theorem laneInput_castAdd (r d : ℕ) (input : Fin r → Bool) (j : Fin (multiRegs r d)) :
    laneInput r d input (Fin.castAdd r j) = false := by
  simp [laneInput, show ¬multiRegs r d ≤ j.val by omega]

@[simp]
theorem laneInput_lane (r d : ℕ) (input : Fin r → Bool) (i : Fin r) :
    laneInput r d input (lane r d i) = input i := by
  simp [laneInput, lane]

@[simp]
theorem laneEncode_lane {O : Type*} (r d : ℕ) (encode : O → Fin r → ℕ) (o : O) (i : Fin r) :
    laneEncode r d encode o (lane r d i) = encode o i := by
  simp [laneEncode, lane]

theorem laneEncode_fit {O : Type*} {r d w₂ : ℕ} {input : Fin r → Bool} {encode : O → Fin r → ℕ}
    {o : O} (hfit : ∀ i, input i = true → Fits w₂ (encode o i)) {q : Fin (multiRegs r d + r)}
    (hq : laneInput r d input q = true) : Fits w₂ (laneEncode r d encode o q) := by
  unfold laneInput at hq
  split_ifs at hq with h
  · simpa [laneEncode, h] using hfit ⟨q.val - multiRegs r d, by omega⟩ hq

theorem laneEncode_matches {O : Type*} {r d w₁ : ℕ} {input : Fin r → Bool}
    {encode : O → Fin r → ℕ} {argMatch : O → (Fin r → ℕ) → Prop}
    (henc : ∀ (o : O) (regs : Fin r → ℕ),
      argMatch o (fun i => if input i then encode o i else regs i))
    (o : O) (regs : Fin (multiRegs r d + r) → ℕ) :
    laneArgMatch r d w₁ input encode argMatch o
      (fun q => if laneInput r d input q = true then laneEncode r d encode o q else regs q) := by
  refine ⟨fun rv hrv => ?_, fun i hi => Or.inr (by simp [hi])⟩
  have heq : rv = fun i => if input i then encode o i else rv i := funext fun i => by
    cases hi : input i <;> simp [hi, hrv]
  exact heq ▸ henc o rv

theorem laneArgMatch_fits {O : Type*} {r d w₁ : ℕ} {input : Fin r → Bool} {encode : O → Fin r → ℕ}
    {argMatch : O → (Fin r → ℕ) → Prop} {o : O} {regs : Fin (multiRegs r d + r) → ℕ}
    (harg : laneArgMatch r d w₁ input encode argMatch o regs)
    (hfit : ∀ i, input i = true → Fits w₁ (encode o i)) {inRegs : List (Fin r)}
    (honly : ∀ i ∈ inRegs, input i = true) :
    ∀ i ∈ inRegs, Fits w₁ (regs (lane r d i)) := fun i hi =>
  (harg.2 i (honly i hi)).elim id fun heq => heq ▸ hfit i (honly i hi)

theorem laneArgMatch_update {O : Type*} {r d w₁ : ℕ} {input : Fin r → Bool}
    {encode : O → Fin r → ℕ} {argMatch : O → (Fin r → ℕ) → Prop} {o : O}
    {regs : Fin (multiRegs r d + r) → ℕ} (harg : laneArgMatch r d w₁ input encode argMatch o regs)
    {inRegs : List (Fin r)} (hcov : ∀ i, input i = true → i ∈ inRegs) (src : Data r) :
    argMatch o (updateFromLanes r d inRegs regs src).regs :=
  harg.1 _ fun i hi => by simp [updateFromLanes, hcov i hi]

theorem laneDecode_eq {O : Type*} {Result : O → Type*} {r d w₂ : ℕ} {outRegs : List (Fin r)}
    {decode : (o : O) → (Fin r → ℕ) → Option (Result o)}
    (hout_cov : ∀ o (r₁ r₂ : Fin r → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) → decode o r₁ = decode o r₂)
    {o : O} {phys : Fin (multiRegs r d + r) → ℕ} {virt : Fin r → ℕ}
    (hmatch : ∀ i ∈ outRegs, phys (lane r d i) = min (virt i) (2 ^ w₂ - 1))
    (hfit : ∀ i ∈ outRegs, Fits w₂ (virt i)) :
    laneDecode r d outRegs decode o phys = decode o virt :=
  hout_cov o _ _ fun i hi => by
    simp [hi, hmatch i hi, Nat.min_eq_left (Nat.le_sub_one_of_lt (hfit i hi))]

/-- Preparing caller-facing lanes preserves `Bounded w₂` and `MultiRel`, and packing `inRegs`
afterwards matches `src.prepare input (encode o)`. -/
theorem prepare_lane_spec {O : Type*} {r d base S w₁ w₂ : ℕ} {input : Fin r → Bool}
    {encode : O → Fin r → ℕ} {inRegs : List (Fin r)} (hin_cov : ∀ i, input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, input i = true) {src : Data r} {z : Data (multiRegs r d + r)}
    (o : O) (hzb : z.Bounded w₂) (hrel : MultiRel r d base S w₁ w₂ src (z.comap (Fin.castAdd r)))
    (hfit : ∀ i, input i = true → Fits w₂ (encode o i)) :
    let z' := z.prepare (laneInput r d input) (laneEncode r d encode o)
    z'.Bounded w₂ ∧ MultiRel r d base S w₁ w₂ src (z'.comap (Fin.castAdd r)) ∧
      updateFromLanes r d inRegs z'.regs src = src.prepare input (encode o) := by
  have hpb : (z.prepare (laneInput r d input) (laneEncode r d encode o)).Bounded w₂ :=
    ⟨fun q => by
      dsimp only [Data.prepare]
      split_ifs with hq
      · exact laneEncode_fit hfit hq
      · exact hzb.1 q, hzb.2⟩
  refine ⟨hpb, multiRel_frame_ge hrel (hpb.comap _) (fun j _ => by
    simp [Data.prepare, laneInput_castAdd]) rfl, ?_⟩
  rw [updateFromLanes_eq_prepare hin_cov hin_only]
  ext j
  · cases hj : input j <;> simp [Data.prepare, laneInput_lane, laneEncode_lane, hj]
  · rfl

/-- Updating only `inRegs ⊆ {i | input i = true}` with `w₁`-fitting lane values leaves non-input
registers untouched and preserves `Data.Bounded w₁`. -/
theorem updateFromLanes_frame_bounded {r d w₁ : ℕ} {input : Fin r → Bool} {inRegs : List (Fin r)}
    (hin_only : ∀ i ∈ inRegs, input i = true) {phys : Fin (multiRegs r d + r) → ℕ} {src : Data r}
    (hfit_in : ∀ i ∈ inRegs, Fits w₁ (phys (lane r d i))) (hsrc : src.Bounded w₁) :
    (∀ i, input i = false → (updateFromLanes r d inRegs phys src).regs i = src.regs i) ∧
      (updateFromLanes r d inRegs phys src).Bounded w₁ :=
  ⟨fun _ hi => updateFromLanes_of_not_mem fun hm => by simpa [hi] using hin_only _ hm,
    ⟨fun i => by dsimp only [updateFromLanes]; split_ifs with hi; exacts [hfit_in i hi, hsrc.1 i],
      hsrc.2⟩⟩

/-! ### Shared fixed-memory representation and subroutine initialization gadgets -/

/-- Fixed-memory representation invariant induced on `Data (multiRegs r d + r)` by `MultiRel` and
`fixedDecode`. -/
@[expose] def fixedRep {State : Type u} (r d base S w₁ w₂ : ℕ) (rep : State → Data r → Prop)
    (s : State) (z : Data (multiRegs r d + r)) : Prop :=
  z.Bounded w₂ ∧
  MultiRel r d base S w₁ w₂ (fixedDecode r d base S w₁ w₂ z) (z.comap (Fin.castAdd r)) ∧
  rep s (fixedDecode r d base S w₁ w₂ z)

theorem fixedDecode_congr {r d base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    {input : Fin r → Bool} {z z' : Data (multiRegs r d + r)}
    (hreg : ∀ q, laneInput r d input q = false → z'.regs q = z.regs q)
    (hmem : ∀ a ∈ (Block.mk base (packedWords S w₁ w₂)).footprint, z'.mem a = z.mem a) :
    fixedDecode r d base S w₁ w₂ z' = fixedDecode r d base S w₁ w₂ z := by
  ext i
  · exact value_congr fun j _ => hreg (Fin.castAdd r j) (laneInput_castAdd r d input j)
  · dsimp only [fixedDecode]
    split_ifs with hi
    · exact readWord_congr hw₂ (fun a hlo hhi =>
        hmem a (by simp only [Block.mem_footprint, Block.Owns]; omega)) hi
    · rfl

theorem fixedRep_supported {State : Type u} {r d base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    {input : Fin r → Bool} {rep : State → Data r → Prop} {s : State}
    {z z' : Data (multiRegs r d + r)}
    (hreg : ∀ q, laneInput r d input q = false → z'.regs q = z.regs q)
    (hmem : ∀ a ∈ (Block.mk base (packedWords S w₁ w₂)).footprint, z'.mem a = z.mem a)
    (hb' : z'.Bounded w₂) (hr : fixedRep r d base S w₁ w₂ rep s z) :
    fixedRep r d base S w₁ w₂ rep s z' := by
  have hd := fixedDecode_congr (S := S) (w₁ := w₁) (w₂ := w₂) hw₂ hreg hmem
  have hm := hr.2.1
  have hrq : ∀ j : Fin (multiRegs r d), z'.regs (Fin.castAdd r j) = z.regs (Fin.castAdd r j) :=
    fun j => hreg _ (laneInput_castAdd r d input j)
  refine ⟨hb', ⟨hb'.comap _, hd ▸ hm.src_regs_lt, (hrq _).trans hm.base_eq,
    (hrq _).trans hm.width_eq, fun i j hj => by
      simpa only [Data.comap_regs, hrq j] using hm.limbs_bounded i j hj,
    fun i => (value_congr fun j _ => hrq j).trans (hd ▸ hm.reg_eq i),
    hd ▸ hm.packed.congr hw₂ fun a hlo hhi =>
      (hmem a (by simp only [Block.mem_footprint, Block.Owns]; omega)).symm⟩, hd ▸ hr.2.2⟩

/-- Persistent base-address register for fixed-memory adjusted subroutines. -/
abbrev subBaseReg (r d : ℕ) : Fin (multiRegs r d + r) := Fin.castAdd r (multiBaseReg r d)

/-- Initialization frontier register for fixed-memory adjusted subroutines. -/
abbrev subFrontierReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨0, by wram_omega⟩)

/-- Loop cursor register used by `zeroFillCode` in fixed-memory adjusted subroutines. -/
abbrev subCurReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨1, by wram_omega⟩)

/-- Zero scratch register used by `zeroFillCode` in fixed-memory adjusted subroutines. -/
abbrev subZeroReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨2, by wram_omega⟩)

/-- One scratch register used by `zeroFillCode` in fixed-memory adjusted subroutines. -/
abbrev subOneReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨3, by wram_omega⟩)

private abbrev subSpanTmp (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨4, by wram_omega⟩)

theorem subClear_nodup (r d : ℕ) :
    [subCurReg r d, subZeroReg r d, subOneReg r d, subBaseReg r d, subFrontierReg r d].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    fin_index [subCurReg, subZeroReg, subOneReg, subBaseReg, subFrontierReg, multiBaseReg,
      multiScratch]

theorem subParams_not_clear {r d k_init : ℕ} (initParams : Fin k_init → Fin r) (j : Fin k_init) :
    lane r d (initParams j) ∉ [subCurReg r d, subZeroReg r d, subOneReg r d] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_⟩ <;>
    fin_index [lane, subCurReg, subZeroReg, subOneReg, multiScratch, multiRegs, multiScratchCount]

private theorem eval_exactAdd {n w₂ : ℕ} {d i j : Fin n} {x : Data n}
    (hfit : Fits w₂ (x.regs i + x.regs j)) :
    (Op.exactBin .add d i j).eval w₂ x = some (x.set d (x.regs i + x.regs j)) := by
  simp only [Op.eval_exactBin, BinOp.evalExact, Option.bind_some]
  exact Data.put_of_fits hfit

theorem subIncCur_eval {r d w₂ : ℕ} {x : Data (multiRegs r d + r)}
    (h1 : x.regs (subOneReg r d) = 1) (hfit : Fits w₂ (x.regs (subCurReg r d) + 1)) :
    (Op.exactBin .add (subCurReg r d) (subCurReg r d) (subOneReg r d)).eval w₂ x =
      some (x.set (subCurReg r d) (x.regs (subCurReg r d) + 1)) := by
  simpa only [h1] using eval_exactAdd (d := subCurReg r d) (i := subCurReg r d) (j := subOneReg r d)
    (x := x) (by rwa [h1])

/-- Instruction bound for `setFrontierFromBase`. -/
abbrev setFrontierSteps (packedSpace : ℕ) : ℕ := 3 * (Nat.log 2 packedSpace + 1) + 1

/-- Instruction bound for `fixedAllocSpan` and `fixedAllocSpanPhys`. -/
abbrev spanSteps (packedSpace : ℕ) : ℕ := 3 * (Nat.log 2 packedSpace + 1) + 2

/-- Instruction bound for `fixedInitPrefix`. -/
abbrev initPrefixSteps (r d k_init w₁ srcBase space : ℕ) : ℕ :=
  r * d + 3 * (Nat.log 2 w₁ + 1) + (3 * (Nat.log 2 srcBase + 1) + 3 * d + 7) +
    (3 * (Nat.log 2 (srcBase + space) + 1) + 3 * d + 7) + packSteps d k_init

/-- Total deterministic setup overhead outside `compileCode isExact C P.initSetup`. -/
abbrev detSetupOverhead (r C k_init w₁ w₂ srcBase space : ℕ) : ℕ :=
  initPrefixSteps r (3 * C) k_init w₁ srcBase space + detBodyOverhead r C w₁ w₂ +
    setFrontierSteps (packedWords (space + srcBase) w₁ w₂)

private def loadConstToLimb (r d : ℕ) (dst : Fin r) (v : ℕ) : Code .exact (multiRegs r d + r) :=
  .seq (loadWordConstCode (subSpanTmp r d) (subFrontierReg r d) v)
    ((splitScratchToLimb r d dst).rename (Fin.castAdd r))

private theorem loadConstToLimb_isRegOnlyCode (r d : ℕ) (dst : Fin r) (v : ℕ) :
    IsRegOnlyCode (loadConstToLimb r d dst v) :=
  ⟨loadWordConstCode_isRegOnlyCode _ _ v,
    isRegOnlyCode_rename _ _ (splitScratchToLimb_isRegOnlyCode r d dst)⟩

private theorem loadConstToLimb_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) (dst : Fin r) (v : ℕ) (hv₁ : Fits w₁ v) (hv₂ : Fits w₂ v)
    {src : Data r} {x : Data (multiRegs r d + r)} (hxb : x.Bounded w₂)
    (hrel : MultiRel r d base S w₁ w₂ src (x.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (loadConstToLimb r d dst v) x y (3 * (Nat.log 2 v + 1) + 3 * d + 7) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧ (∀ j, y.regs (lane r d j) = x.regs (lane r d j)) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) (y.comap (Fin.castAdd r)) := by
  obtain ⟨u, hu, hu4, hum, hufr⟩ := loadWordConstCode_exec (dst := subSpanTmp r d)
    (tmp := subFrontierReg r d) (by fin_index [subSpanTmp, subFrontierReg, multiScratch]) v hv₂ x
  have hru : MultiRel r d base S w₁ w₂ src (u.comap (Fin.castAdd r)) := multiRel_frame_ge hrel
    ((hu.bounded hxb).comap _) (fun j hj => hufr _
      (by fin_index [subSpanTmp, multiScratch]) (by fin_index [subFrontierReg, multiScratch])) hum
  obtain ⟨z, hz, hrz, hzm⟩ := splitScratchToLimb_exec hw₂ hcap hru dst hu4 hv₁
  have hinj := Fin.castAdd_injective (multiRegs r d) r
  have hall : ExecWithin w₂ (loadConstToLimb r d dst v) x (z.extend (Fin.castAdd r) u)
      (3 * (Nat.log 2 v + 1) + 3 * d + 7) := (hu.seq (hz.rename hinj)).mono (by omega)
  refine ⟨z.extend (Fin.castAdd r) u, hall, hall.bounded hxb, hzm.trans hum, fun j => ?_, ?_⟩
  · rw [Data.extend_regs_of_forall_ne _ _ _ fun _ => by fin_index [lane]]
    exact hufr _ (by fin_index [lane, subSpanTmp, multiRegs, multiScratch, multiScratchCount])
      (by fin_index [lane, subFrontierReg, multiRegs, multiScratch, multiScratchCount])
  · rwa [Data.comap_extend hinj]

private def addConstFrom {n : ℕ} (dst src tmp scratch : Fin n) (c : ℕ) : Code .exact n :=
  .seq (loadWordConstCode tmp scratch c) (.op (.exactBin .add dst src tmp))

private theorem addConstFrom_exec {n w₂ base c : ℕ} {dst src tmp scratch : Fin n}
    (hnd : [dst, src, tmp, scratch].Nodup) (hfit : Fits w₂ (base + c)) {x : Data n}
    (hsrc : x.regs src = base) :
    ∃ y, ExecWithin w₂ (addConstFrom dst src tmp scratch c) x y (setFrontierSteps c) ∧
      y.mem = x.mem ∧ y.regs dst = base + c ∧
      ∀ q, q ∉ [dst, tmp, scratch] → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨u, hu, hutmp, hum, hufr⟩ := loadWordConstCode_exec (w := w₂) hnd.2.2.1 c (by fits) x
  have husrc : u.regs src = base := (hufr src hnd.2.1.1 hnd.2.1.2).trans hsrc
  let y := u.set dst (base + c)
  have hev := eval_exactAdd (d := dst) (i := src) (j := tmp) (x := u)
    (by rw [husrc, hutmp]; exact hfit)
  rw [husrc, hutmp] at hev
  have hadd : ExecWithin w₂ (.op (.exactBin .add dst src tmp)) u y 1 := (Exec.op hev).within
  refine ⟨y, hu.seq hadd, hum, by simp [y], fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  exact (Function.update_of_ne hq.1 _ _).trans (hufr q hq.2.1 hq.2.2)

/-- Write-free fixed-parameter `allocSpan` core materializing the compile-time constant
`packedSpace` via `loadWordConstCode` (AST size and step bound `spanSteps packedSpace` grow as
`Θ(log packedSpace)`). -/
def allocSpanCore {n : ℕ} (pBase pFrontier pTmp pScratch : Fin n) (packedSpace : ℕ) :
    Code .exact n :=
  .seq (.op (.copy pBase pFrontier)) (addConstFrom pFrontier pBase pTmp pScratch packedSpace)

/-- Execute `allocSpanCore`, setting `pBase = base` and `pFrontier = base + packedSpace` while
preserving memory and all registers outside `[pBase, pFrontier, pTmp, pScratch]`. -/
theorem allocSpanCore_exec {n w₂ base packedSpace : ℕ}
    {pBase pFrontier pTmp pScratch : Fin n} (hnd : [pBase, pFrontier, pTmp, pScratch].Nodup)
    (hfit : Fits w₂ (base + packedSpace)) {x : Data n} (hfr : x.regs pFrontier = base) :
    ∃ y, ExecWithin w₂ (allocSpanCore pBase pFrontier pTmp pScratch packedSpace) x y
        (spanSteps packedSpace) ∧
      y.mem = x.mem ∧ y.regs pBase = base ∧ y.regs pFrontier = base + packedSpace ∧
      ∀ q, q ∉ [pBase, pFrontier, pTmp, pScratch] → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hnd' : [pFrontier, pBase, pTmp, pScratch].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨Ne.symm hnd.1.1, hnd.2.1.1, hnd.2.1.2⟩, ⟨hnd.1.2.1, hnd.1.2.2⟩, hnd.2.2.1⟩
  let x₁ := x.set pBase base
  have h1 : ExecWithin (B := .exact) w₂ (.op (.copy pBase pFrontier)) x x₁ 1 := by
    simpa [x₁, hfr] using ExecWithin.copy (B := .exact) (w := w₂) (x := x)
      (d := pBase) (s := pFrontier)
  obtain ⟨y, h2, hm, hf, hrest⟩ := addConstFrom_exec hnd' hfit (x := x₁) (by simp [x₁])
  refine ⟨y, (h1.seq h2).mono (by simp only [spanSteps, setFrontierSteps]; omega), hm,
    (hrest pBase (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2])).trans (by simp [x₁]), hf,
    fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  exact (hrest q (by simp [hq.2.1, hq.2.2.1, hq.2.2.2])).trans (Function.update_of_ne hq.1 _ _)

/-- Write-free fixed-parameter `allocSpan` reserving the compile-time constant `packedSpace` via
`loadWordConstCode` (AST size and `spanSteps packedSpace` scale as `Θ(log packedSpace)`). -/
def fixedAllocSpan (r d packedSpace : ℕ) : Code .exact (multiRegs r d + r) :=
  allocSpanCore (subBaseReg r d) (subFrontierReg r d) (subSpanTmp r d) (subCurReg r d) packedSpace

/-- Execute `fixedAllocSpan`, preserving memory and all caller-facing parameter lanes. -/
theorem fixedAllocSpan_exec {r d k_init w₂ base packedSpace : ℕ}
    (initParams : Fin k_init → Fin r) {params : Fin k_init → ℕ}
    (hfit : Fits w₂ (base + packedSpace)) {x : Data (multiRegs r d + r)}
    (hfr : x.regs (subFrontierReg r d) = base)
    (hpar : ∀ j, x.regs (lane r d (initParams j)) = params j) :
    ∃ x₁, ExecWithin w₂ (fixedAllocSpan r d packedSpace) x x₁ (spanSteps packedSpace) ∧
      x₁.mem = x.mem ∧ x₁.regs (subBaseReg r d) = base ∧
      x₁.regs (subFrontierReg r d) = base + packedSpace ∧
      ∀ j, x₁.regs (lane r d (initParams j)) = params j := by
  have hnd : [subBaseReg r d, subFrontierReg r d, subSpanTmp r d, subCurReg r d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      fin_index [subBaseReg, subFrontierReg, subSpanTmp, subCurReg, multiBaseReg, multiScratch]
  obtain ⟨y, hy, hm, hb, hf, hrest⟩ := allocSpanCore_exec hnd hfit hfr
  refine ⟨y, hy, hm, hb, hf, fun j => (hrest _ ?_).trans (hpar j)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    fin_index [lane, subBaseReg, subFrontierReg, subSpanTmp, subCurReg, multiBaseReg, multiScratch,
      multiRegs, multiScratchCount]

/-- Compute `subFrontierReg ← subBaseReg + packedSpace` for the compile-time constant `packedSpace`
via `loadWordConstCode` without disturbing `MultiRel` or memory. -/
def setFrontierFromBase (r d packedSpace : ℕ) : Code .exact (multiRegs r d + r) :=
  addConstFrom (subFrontierReg r d) (subBaseReg r d) (subSpanTmp r d) (subCurReg r d) packedSpace

/-- `setFrontierFromBase` executes only register instructions. -/
theorem setFrontierFromBase_isRegOnlyCode (r d packedSpace : ℕ) :
    IsRegOnlyCode (setFrontierFromBase r d packedSpace) :=
  ⟨loadWordConstCode_isRegOnlyCode _ _ packedSpace, trivial⟩

/-- Execute `setFrontierFromBase`, setting `subFrontierReg = base + packedSpace` while preserving
`MultiRel`, `Bounded w₂`, and memory. -/
theorem setFrontierFromBase_exec {r d base S w₁ w₂ packedSpace : ℕ}
    (hfit : Fits w₂ (base + packedSpace)) {src : Data r} {x : Data (multiRegs r d + r)}
    (hxb : x.Bounded w₂) (hrel : MultiRel r d base S w₁ w₂ src (x.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (setFrontierFromBase r d packedSpace) x y (setFrontierSteps packedSpace) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧ y.regs (subFrontierReg r d) = base + packedSpace ∧
      MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) := by
  have hnd : [subFrontierReg r d, subBaseReg r d, subSpanTmp r d, subCurReg r d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      fin_index [subBaseReg, subFrontierReg, subSpanTmp, subCurReg, multiBaseReg, multiScratch]
  obtain ⟨y, hy, hm, hfr, hrest⟩ := addConstFrom_exec hnd hfit hrel.base_eq
  refine ⟨y, hy, hy.bounded hxb, hm, hfr,
    multiRel_frame_ge hrel ((hy.bounded hxb).comap _) (fun j hj => hrest _ ?_) hm⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_⟩ <;> fin_index [subFrontierReg, subSpanTmp, subCurReg, multiScratch]

/-- Fixed-parameter register-only prefix materializing the compile-time constants `w₁`, `srcBase`,
and `srcBase + space` via `loadWordConstCode` (AST size and step bound scale as
`Θ(log(space + srcBase) + log w₁)`), zeroing all logical limbs, and packing `initParams`. -/
def fixedInitPrefix (r d k_init w₁ srcBase space : ℕ) (baseReg frontierReg : Fin r)
    (initParams : Fin k_init → Fin r) : Code .exact (multiRegs r d + r) :=
  .seq (clearCode (List.ofFn (Fin.castLE (show r * d ≤ multiRegs r d + r by wram_omega)))) <|
  .seq (loadWordConstCode (Fin.castAdd r (multiWidthReg r d)) (subCurReg r d) w₁) <|
  .seq (loadConstToLimb r d baseReg srcBase) <|
  .seq (loadConstToLimb r d frontierReg (srcBase + space)) <|
  packSelectedRegs r d (List.ofFn initParams)

/-- `fixedInitPrefix` performs only register instructions. -/
theorem fixedInitPrefix_isRegOnlyCode (r d k_init w₁ srcBase space : ℕ)
    (baseReg frontierReg : Fin r) (initParams : Fin k_init → Fin r) :
    IsRegOnlyCode (fixedInitPrefix r d k_init w₁ srcBase space baseReg frontierReg initParams) :=
  ⟨isRegOnly_clearCode _, loadWordConstCode_isRegOnlyCode _ _ w₁,
    loadConstToLimb_isRegOnlyCode r d baseReg srcBase,
    loadConstToLimb_isRegOnlyCode r d frontierReg (srcBase + space),
    packSelectedRegs_isRegOnlyCode r d _⟩

/-- Execute `fixedInitPrefix` on zeroed packed memory `[base, base + packedWords S w₁ w₂)`, yielding
a `MultiRel`-related logical setup state `xVirt` with `xVirt.mem = fun _ => 0`. -/
theorem fixedInitPrefix_exec {B : Basis} {r d k_init base srcBase space w₁ w₂ : ℕ}
    (P : SubroutineCode B r k_init) {params : Fin k_init → ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) (hw₁_fit : Fits w₂ w₁) (hS_fit_w₁ : Fits w₁ (space + srcBase))
    (hfit_end : Fits w₂ (base + packedWords (space + srcBase) w₁ w₂))
    (hbf : P.baseReg ≠ P.frontierReg) (hparams_w₁ : ∀ j, Fits w₁ (params j))
    (hpar_base : ∀ j, P.initParams j = P.baseReg → params j = srcBase)
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = srcBase + space)
    {x₂ : Data (multiRegs r d + r)}
    (hx₂ : x₂.Bounded w₂) (hb₂ : x₂.regs (subBaseReg r d) = base)
    (hpar₂ : ∀ j, x₂.regs (lane r d (P.initParams j)) = params j)
    (hz₂ : ∀ a ∈ (Block.mk base (packedWords (space + srcBase) w₁ w₂)).footprint, x₂.mem a = 0) :
    ∃ u xVirt,
      ExecWithin w₂ (fixedInitPrefix r d k_init w₁ srcBase space P.baseReg P.frontierReg
        P.initParams) x₂ u (initPrefixSteps r d k_init w₁ srcBase space) ∧
      u.Bounded w₂ ∧ u.mem = x₂.mem ∧
      MultiRel r d base (space + srcBase) w₁ w₂ xVirt (u.comap (Fin.castAdd r)) ∧
      xVirt.Bounded w₁ ∧ xVirt.regs P.baseReg = srcBase ∧
      xVirt.regs P.frontierReg = srcBase + space ∧ (∀ j, xVirt.regs (P.initParams j) = params j) ∧
      xVirt.mem = fun _ => 0 := by
  have hS_fit_w₂ := fits_src_of_packed (by omega) hS_fit_w₁ hfit_end
  have hsb₁ : Fits w₁ srcBase := by fits
  have hsb₂ : Fits w₂ srcBase := by fits
  let clearDs : List (Fin (multiRegs r d + r)) :=
    List.ofFn (Fin.castLE (show r * d ≤ multiRegs r d + r by wram_omega))
  obtain ⟨u₁, h1, hz₁, hm₁, hp₁⟩ := exec_clearCode (w := w₂) clearDs x₂
  have hz₁_lt : ∀ i : Fin (multiRegs r d + r), i.val < r * d → u₁.regs i = 0 := fun i hi =>
    hz₁ i (List.mem_ofFn.mpr ⟨⟨i.val, hi⟩, Fin.ext rfl⟩)
  have hp₁_ge : ∀ i : Fin (multiRegs r d + r), r * d ≤ i.val → u₁.regs i = x₂.regs i := fun i hi =>
    hp₁ i fun hm => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
      exact absurd k.isLt (Nat.not_lt.mpr hi)
  obtain ⟨u₂, h2, hw₂_eq, hm₂, hfr₂⟩ := loadWordConstCode_exec
    (dst := Fin.castAdd r (multiWidthReg r d)) (tmp := subCurReg r d)
    (by fin_index [multiWidthReg, subCurReg, multiScratch]) w₁ hw₁_fit u₁
  have h0_rel : MultiRel r d base (space + srcBase) w₁ w₂
      ⟨fun _ => 0, fun _ => 0⟩ (u₂.comap (Fin.castAdd r)) := by
    have hlimb_z : ∀ i : Fin r, ∀ j ∈ multiLimbList r d i, u₂.regs (Fin.castAdd r j) = 0 := by
      intro i j hj
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      have hlt := multiLimb_lt r d i k
      exact (hfr₂ _ (by fin_index [multiWidthReg]) (by fin_index [subCurReg, multiScratch])).trans
        (hz₁_lt _ (by simpa using hlt))
    refine ⟨(h2.bounded (h1.bounded hx₂)).comap _, fun _ => fits_zero w₁,
      (hfr₂ _ (by fin_index [subBaseReg, multiBaseReg, multiWidthReg])
        (by fin_index [subBaseReg, multiBaseReg, subCurReg, multiScratch])).trans
        ((hp₁_ge _ (by simp [multiBaseReg])).trans hb₂),
      hw₂_eq, fun i j hj => by simpa [hlimb_z i j hj] using Nat.zero_lt_of_lt (one_lt_radix hw₂),
      fun i => value_eq_zero_of_forall fun j hj => hlimb_z i j hj,
      packedMem_zero (by omega) fun a hlo hhi =>
        (congrFun (hm₂.trans hm₁) a).trans
          (hz₂ a (by simp only [Block.mem_footprint, Block.Owns]; omega))⟩
  obtain ⟨u₃, h3, hb₃, hm₃, hl₃, hr₃⟩ := loadConstToLimb_exec hw₂ hcap P.baseReg srcBase hsb₁ hsb₂
    (h2.bounded (h1.bounded hx₂)) h0_rel
  obtain ⟨u₄, h4, hb₄, hm₄, hl₄, hr₄⟩ := loadConstToLimb_exec hw₂ hcap P.frontierReg
    (srcBase + space) (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) hb₃ hr₃
  have hl₄_par : ∀ j, u₄.regs (lane r d (P.initParams j)) = params j := fun j =>
    (hl₄ _).trans ((hl₃ _).trans ((hfr₂ _
      (by fin_index [lane, multiWidthReg, multiRegs, multiScratchCount])
      (by fin_index [lane, subCurReg, multiScratch, multiRegs, multiScratchCount])).trans
      ((hp₁_ge _ (by dsimp [lane]; wram_omega)).trans (hpar₂ j))))
  obtain ⟨u, h5, hbu, hmu, _, hru⟩ := packSelectedRegs_exec hw₂ hcap (List.ofFn P.initParams) hb₄
    hr₄ fun i hi => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      rw [hl₄_par j]
      exact hparams_w₁ j
  have hsteps : ExecWithin w₂ (fixedInitPrefix r d k_init w₁ srcBase space P.baseReg P.frontierReg
      P.initParams) x₂ u (initPrefixSteps r d k_init w₁ srcBase space) :=
    (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono (by
      simp only [clearDs, initPrefixSteps, List.length_ofFn]
      omega)
  refine ⟨u, _, hsteps, hbu, hmu.trans (hm₄.trans (hm₃.trans (hm₂.trans hm₁))), hru,
    ⟨fun i => ?_, fun _ => fits_zero w₁⟩, ?_, ?_, fun j => ?_, rfl⟩
  · dsimp only [updateFromLanes]
    split_ifs with hi
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      rw [hl₄_par j]
      exact hparams_w₁ j
    · by_cases hf : i = P.frontierReg
      · subst hf
        simpa [Nat.add_comm] using hS_fit_w₁
      · by_cases hb : i = P.baseReg
        · subst hb
          simpa [hf] using hsb₁
        · simp [hf, hb]
  · dsimp only [updateFromLanes]
    split_ifs with hi
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hi
      rw [← hj, hl₄_par j]
      exact hpar_base j hj
    · simp [Data.set, hbf]
  · dsimp only [updateFromLanes]
    split_ifs with hi
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hi
      rw [← hj, hl₄_par j]
      exact hpar_frontier j hj
    · simp [Data.set]
  · simp [updateFromLanes, hl₄_par j]

/-- Recover `laneArgMatch` once every lane listed in `inRegs` carries `laneEncode`. -/
theorem laneArgMatch_of_inRegs {O : Type*} {r_ds d w₁ : ℕ} {input : Fin r_ds → Bool}
    {encode : O → Fin r_ds → ℕ} {argMatch : O → (Fin r_ds → ℕ) → Prop}
    (henc : ∀ o (regs : Fin r_ds → ℕ), argMatch o (fun i => if input i then encode o i else regs i))
    {inRegs : List (Fin r_ds)} (hin_cov : ∀ i, input i = true → i ∈ inRegs)
    (o : O) (rv : Fin (multiRegs r_ds d + r_ds) → ℕ)
    (hrv : ∀ i ∈ inRegs, rv (lane r_ds d i) = laneEncode r_ds d encode o (lane r_ds d i)) :
    laneArgMatch r_ds d w₁ input encode argMatch o rv := by
  have hi_eq : ∀ i, input i = true → rv (lane r_ds d i) = encode o i := fun i hi =>
    (hrv i (hin_cov i hi)).trans (laneEncode_lane r_ds d encode o i)
  refine ⟨fun r' hr' => ?_, fun i hi => Or.inr (hi_eq i hi)⟩
  exact (show r' = fun i => if input i then encode o i else r' i from
    funext fun i => by cases hi : input i <;> simp [hi, hr', hi_eq]) ▸ henc o r'

/-! ### Shared parameterized body and subroutine builders -/

/-- Pack `inRegs` from caller-facing lanes, run `compile c` on `multiRegs r d + r` registers, and
unpack `outRegs` back into caller-facing lanes. Uniform in `(w₁, w₂, srcBase, base, space)` when
`compile` is uniform. -/
@[expose] def wrapBidirBodyWith {B : Basis} {r : ℕ} (d : ℕ)
    (compile : Code B r → Code .exact (multiRegs r d + r))
    (inRegs outRegs : List (Fin r)) (c : Code B r) : Code .exact (multiRegs r d + r) :=
  .seq (packSelectedRegs r d inRegs) (.seq (compile c) (unpackSelectedRegs r d outRegs))

/-- Build the fixed-parameter `(w₁, w₂, srcBase, space)` `initSetup` body modulo `(d, compile)`.
Materializes `w₁`, `srcBase`, `srcBase + space`, and `packedWords (space + srcBase) w₁ w₂` at
compile time via `loadWordConstCode` (so AST size and runtime overhead scale as
`Θ(log(space + srcBase) + log w₁)`). Uniform runtime `initSetup` lifting is tracked on `#13297`.
-/
@[expose] def fixedInitSetupWith {B : Basis} {r_ds k_init : ℕ} (d w₁ w₂ srcBase space : ℕ)
    (compile : Code B r_ds → Code .exact (multiRegs r_ds d + r_ds))
    (baseReg frontierReg : Fin r_ds) (initParams : Fin k_init → Fin r_ds)
    (initSetup : Code B r_ds) : Code .exact (multiRegs r_ds d + r_ds) :=
  .seq (fixedInitPrefix r_ds d k_init w₁ srcBase space baseReg frontierReg initParams)
    (.seq (compile initSetup)
      (setFrontierFromBase r_ds d (packedWords (space + srcBase) w₁ w₂)))

/-- Build a fixed-parameter `(w₁, w₂, srcBase, space)` adjusted `SubroutineCode` modulo
`(d, compile)`. Its operation `code` is uniform whenever `compile` is independent of
`(w₁, w₂, srcBase, base, space)`, whereas `allocSpan` and `initSetup` specialize to
`(w₁, w₂, srcBase, space)` at compile time, ignore `P.allocSpan`, and materialize
`packedWords (space + srcBase) w₁ w₂`, `w₁`, `srcBase`, and `srcBase + space` via
`loadWordConstCode` (AST sizes scaling as `Θ(log(space + srcBase) + log w₁)`). Uniform runtime
`allocSpan`/`initSetup` lifting is tracked on `#13297`. -/
@[expose] def adjustSubroutineCodeWith {B : Basis} {r_ds k_init : ℕ} (d w₁ w₂ srcBase space : ℕ)
    (compile : Code B r_ds → Code .exact (multiRegs r_ds d + r_ds))
    (P : SubroutineCode B r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (multiRegs r_ds d + r_ds) k_init where
  allocSpan := fixedAllocSpan r_ds d (packedWords (space + srcBase) w₁ w₂)
  initSetup := fixedInitSetupWith d w₁ w₂ srcBase space compile P.baseReg P.frontierReg
    P.initParams P.initSetup
  code := wrapBidirBodyWith d compile inRegs outRegs P.code
  frontierReg := subFrontierReg r_ds d
  baseReg := subBaseReg r_ds d
  initParams j := lane r_ds d (P.initParams j)
  curReg := subCurReg r_ds d
  zeroReg := subZeroReg r_ds d
  oneReg := subOneReg r_ds d
  incCur := .exactBin .add (subCurReg r_ds d) (subCurReg r_ds d) (subOneReg r_ds d)
  input := laneInput r_ds d P.input
  output := lane r_ds d P.output

/-! ## §2. Deterministic body wrapper, `DynamicProgram`, and `DynamicCertificate` -/

/-- Pack `inRegs` from caller-facing lanes, run `compileCode isExact C c`, and unpack `outRegs`
back into caller-facing lanes (uniform in `(w₁, w₂, srcBase, base, space)`). -/
@[expose] def wrapBidirBody (isExact : Bool) (C : ℕ) {r : ℕ} (inRegs outRegs : List (Fin r))
    (c : Code (wordBasis isExact) r) : Code .exact (bidirRegs r C) :=
  wrapBidirBodyWith (3 * C) (compileCode isExact C) inRegs outRegs c

/-- Frontier-bounded deterministic simulation of `wrapBidirBody` across both `w₁ ≤ w₂` and
`w₂ < w₁ ≤ C * w₂` under tight frontier `base + packedWords S w₁ w₂`. -/
theorem wrapBidirBody_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (inRegs outRegs : List (Fin r)) {c : Code (wordBasis isExact) r} {src src' : Data r}
    {tgt : Data (bidirRegs r C)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (hfit_in : ∀ i ∈ inRegs, Fits w₁ (tgt.regs (lane r (3 * C) i)))
    (h : ExecBoundedExact w₁ S c (updateFromLanes r (3 * C) inRegs tgt.regs src) src' n) :
    let L := base + packedWords S w₁ w₂
    let T := detStepFactor C w₁ w₂ (maxConstBits c) * n + detBodyOverhead r C w₁ w₂ +
      ioOverhead (3 * C) inRegs.length outRegs.length
    ∃ y, ExecBounded w₂ L (wrapBidirBody isExact C inRegs outRegs c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      (∀ i ∈ outRegs, y.regs (lane r (3 * C) i) = min (src'.regs i) (2 ^ w₂ - 1)) ∧
      Modifies (Block.mk base (packedWords S w₁ w₂)).footprint tgt.mem y.mem := by
  let L := base + packedWords S w₁ w₂
  have hcap := two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)
  obtain ⟨u, hu, hub, hum, _, hru⟩ := packSelectedRegs_exec hw₂ hcap inRegs htb hrel hfit_in
  obtain ⟨v, hv, hvb, hrv, hmv⟩ := compileCode_execBounded hw₂ hC hfit hub hru h
  obtain ⟨y, hy, hyb, hym, hry, hyout, _⟩ := unpackSelectedRegs_exec hw₂ outRegs hvb hrv
  have h1 := ExecBounded.of_execWithin_regOnly (L := L) (packSelectedRegs_isRegOnlyCode _ _ _) hu
  have h3 := ExecBounded.of_execWithin_regOnly (L := L) (unpackSelectedRegs_isRegOnlyCode _ _ _) hy
  have hall : ExecBounded w₂ L (wrapBidirBody isExact C inRegs outRegs c) tgt y
      (detStepFactor C w₁ w₂ (maxConstBits c) * n + detBodyOverhead r C w₁ w₂ +
        ioOverhead (3 * C) inRegs.length outRegs.length) :=
    (h1.seq (hv.seq h3)).mono (by
      simp only [detStepFactor, detBodyOverhead, ioOverhead]
      split_ifs <;> omega)
  obtain ⟨m, hm, hex⟩ := hall
  exact ⟨y, ⟨m, hm, hex⟩, hyb, hry, hyout, modifies_packed
    (fun a ha => (congrFun hym a).trans ((hmv a ha).trans (congrFun hum a)))
    (fun a ha => hex.mem_eq_of_ge ha)⟩

/-- Lift an exact-basis `DynamicProgram` to `Basis.standard`. -/
@[expose] def dynamicProgramToStandard {S : PFunctor.{v, 0}} {r : ℕ}
    (P : DynamicProgram S r .exact) : DynamicProgram S r .standard where
  code := P.code.mapSimulates .exactStandard
  output := P.output
  input := P.input
  encode := P.encode
  resultBank := P.resultBank
  resultType := P.resultType
  resultType_eq := P.resultType_eq

/-- Compile a standalone `DynamicProgram S r (wordBasis isExact)` onto `bidirRegs r C` registers
over `Basis.exact`, routing `inRegs` and `outRegs` through the upper single-word lanes. -/
@[expose] def adjustDynamicProgram (isExact : Bool) (C : ℕ) {S : PFunctor.{v, 0}} {r : ℕ}
    (P : DynamicProgram S r (wordBasis isExact)) (inRegs outRegs : List (Fin r)) :
    DynamicProgram S (bidirRegs r C) .exact where
  code := wrapBidirBody isExact C inRegs outRegs P.code
  output := lane r (3 * C) P.output
  input := laneInput r (3 * C) P.input
  encode := laneEncode r (3 * C) P.encode
  resultBank t := lane r (3 * C) (P.resultBank t)
  resultType := P.resultType
  resultType_eq := P.resultType_eq

/-- Pack the first `k` logical words of `srcMem` into `[base, base + packedWords S w₁ w₂)`,
zeroing any unused bits in that span and preserving `bgMem` outside it. -/
@[expose] def packMemPrefix (base S w₁ w₂ : ℕ) (srcMem bgMem : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun a => if base ≤ a ∧ a < base + packedWords S w₁ w₂ then 0 else bgMem a
  | k + 1 => writeWord base w₁ w₂ (packMemPrefix base S w₁ w₂ srcMem bgMem k) k (srcMem k)

/-- Packing the first `k ≤ S` `w₁`-bit words of `srcMem` yields a valid `PackedMem` image zeroed
on `[k, S)`, keeps all `w₂`-bit memory words bounded, and preserves `bgMem` outside
`[base, base + packedWords S w₁ w₂)`. -/
theorem packMemPrefix_spec {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) {srcMem bgMem : ℕ → ℕ}
    (hsrc : ∀ i < S, Fits w₁ (srcMem i)) (hbg : ∀ a, Fits w₂ (bgMem a)) :
    ∀ k ≤ S,
      PackedMem base S w₁ w₂ (fun i => if i < k then srcMem i else 0)
          (packMemPrefix base S w₁ w₂ srcMem bgMem k) ∧
        (∀ a, Fits w₂ (packMemPrefix base S w₁ w₂ srcMem bgMem k a)) ∧
        (∀ a, a < base ∨ base + packedWords S w₁ w₂ ≤ a →
          packMemPrefix base S w₁ w₂ srcMem bgMem k a = bgMem a)
  | 0, _ =>
    ⟨packedMem_zero hw₂ fun a h1 h2 => by simp [packMemPrefix, h1, h2],
      fun a => by dsimp only [packMemPrefix]; split_ifs; exacts [fits_zero w₂, hbg a],
      fun a ha => by dsimp only [packMemPrefix]; rw [ite_eq_right_iff]; intro h; omega⟩
  | k + 1, hk => by
    obtain ⟨hp, hb, hout⟩ := packMemPrefix_spec (base := base) hw₂ hsrc hbg k (by omega)
    have hupd : Function.update (fun i => if i < k then srcMem i else 0) k (srcMem k) =
        fun i => if i < k + 1 then srcMem i else 0 := funext fun i => by
      by_cases hik : i = k
      · subst hik; simp
      · update_simp; split_ifs <;> first | rfl | omega
    exact ⟨hupd ▸ hp.write hw₂ hk (hsrc k hk),
      fun a => writeWord_lt_two_pow hw₂ k (srcMem k) (hb a),
      fun a ha => (writeWord_outside hw₂ _ hk _ ha).trans (hout a ha)⟩

/-- Build a canonical initial `Data (multiRegs r d + r)` representing `x₀ : Data r` on active
prefix `[0, S)` at target base `base` and logical width `w₁`, preserving `bgMem` outside
`[base, base + packedWords S w₁ w₂)`. -/
def initBidirData (r d base S w₁ w₂ : ℕ) (x₀ : Data r) (bgMem : ℕ → ℕ := fun _ => 0) :
    Data (multiRegs r d + r) where
  regs q :=
    if h : q.val < r * d then
      have hd : 0 < d := Nat.pos_of_ne_zero fun hz => by simp [hz] at h
      (x₀.regs ⟨q.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm r d ▸ h)⟩ /
        radix w₂ ^ (q.val % d)) % radix w₂
    else if q.val = r * d then base
    else if q.val = r * d + 1 then w₁
    else 0
  mem := packMemPrefix base S w₁ w₂ x₀.mem bgMem S

/-- `initBidirData` satisfies `Data.Bounded w₂` and `MultiRel` once `base`, `w₁`, and `bgMem` fit
in `w₂` bits and `2 ^ w₁ ≤ radix w₂ ^ d`. -/
theorem initBidirData_multiRel {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) (hbase : Fits w₂ base) (hw₁_fit : Fits w₂ w₁)
    {x₀ : Data r} (hx₀ : x₀.Bounded w₁) {bgMem : ℕ → ℕ} (hbg : ∀ a, Fits w₂ (bgMem a)) :
    let z₀ := initBidirData r d base S w₁ w₂ x₀ bgMem
    z₀.Bounded w₂ ∧ MultiRel r d base S w₁ w₂ x₀ (z₀.comap (Fin.castAdd r)) ∧
      ∀ a, a < base ∨ base + packedWords S w₁ w₂ ≤ a → z₀.mem a = bgMem a := by
  obtain ⟨hp, hmb, hout⟩ := packMemPrefix_spec (by omega) (fun i _ => hx₀.2 i) hbg S le_rfl
  have hrad : 0 < radix w₂ := Nat.zero_lt_of_lt (one_lt_radix hw₂)
  have hrb : ∀ q, Fits w₂ ((initBidirData r d base S w₁ w₂ x₀ bgMem).regs q) := fun q => by
    dsimp only [initBidirData]
    split_ifs
    · exact lt_trans (Nat.mod_lt _ hrad) (Nat.pow_lt_pow_right (by omega) (by omega))
    · exact hbase
    · exact hw₁_fit
    · exact fits_zero w₂
  have hdig : ∀ (i : Fin r) (k : Fin d),
      (initBidirData r d base S w₁ w₂ x₀ bgMem).regs (Fin.castAdd r (multiLimb r d i k)) =
        (x₀.regs i / radix w₂ ^ k.val) % radix w₂ := fun i k => by
    have ⟨hdiv, hmod⟩ := multiLimb_div_mod r d i k
    simp [initBidirData, multiLimb, multiLimb_lt r d i k, hdiv, hmod]
  refine ⟨⟨hrb, hmb⟩, ⟨⟨fun _ => hrb _, hmb⟩, hx₀.1, by simp [initBidirData, multiBaseReg],
    by simp [initBidirData, multiWidthReg], fun i j hj => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      simpa only [Data.comap_regs, hdig i k] using Nat.mod_lt _ hrad,
    fun i => by
      obtain ⟨cs, hcs, hval⟩ := Nat.exists_ofDigits_ofFn (lt_of_lt_of_le (hx₀.1 i) hcap)
      simp only [value, multiLimbList, List.map_ofFn, Function.comp_def, Data.comap_regs, hdig]
      simpa only [funext fun k => hval ▸ Nat.ofDigits_ofFn_div_mod cs hcs k] using hval,
    ⟨fun i hi => by
      simpa only [initBidirData, Data.comap_mem, hi, ↓reduceIte] using hp.read_eq i hi,
      hp.mem_lt, hp.trailing⟩⟩, hout⟩

/-- Representation invariant induced on `Data (bidirRegs r C)` for `adjustDynamicCertificate`. -/
@[expose] def bidirDynamicRep {D : StateTransitionSpec.{u, 0, 0}} {r : ℕ}
    (C base S w₁ w₂ : ℕ) (rep : D.State → Data r → Prop) (s : D.State)
    (z : Data (bidirRegs r C)) : Prop :=
  z.Bounded w₂ ∧ ∃ x, rep s x ∧ MultiRel r (3 * C) base S w₁ w₂ x (z.comap (Fin.castAdd r))

/-- `initBidirData` satisfies `bidirDynamicRep` whenever `x₀` satisfies `rep s₀`. -/
theorem initBidirData_rep {D : StateTransitionSpec.{u, 0, 0}} {r C base S w₁ w₂ : ℕ}
    {rep : D.State → Data r → Prop} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hbase : Fits w₂ base) (hw₁_fit : Fits w₂ w₁) {s₀ : D.State} {x₀ : Data r}
    (hx₀ : x₀.Bounded w₁) (hr : rep s₀ x₀) {bgMem : ℕ → ℕ} (hbg : ∀ a, Fits w₂ (bgMem a)) :
    bidirDynamicRep C base S w₁ w₂ rep s₀ (initBidirData r (3 * C) base S w₁ w₂ x₀ bgMem) :=
  let h := initBidirData_multiRel hw₂ (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC))
    hbase hw₁_fit hx₀ hbg
  ⟨h.1, x₀, hr, h.2.1⟩

section DynamicCert

variable {D : StateTransitionSpec.{u, 0, 0}} {r C base S w₁ w₂ : ℕ} {P : DynamicProgram D r}
  (cert : DynamicCertificate P w₁) (inRegs outRegs : List (Fin r))
  (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
  (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
  (hin_only : ∀ i ∈ inRegs, P.input i = true)
  (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (P.encode o i))
  (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
  (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
    Exec w₁ P.code (P.prepare o x) y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
  (haccess : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
    Exec w₁ P.code (P.prepare o x) y n → ExecBoundedExact w₁ S P.code (P.prepare o x) y n)

include cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂ haccess

/-- Tight frontier-bounded single-step execution theorem backing `adjustDynamicCertificate`. -/
theorem adjustDynamicCertificate_step_execBounded
    {s : D.State} {z : Data (bidirRegs r C)} {x y : Data r} {n : ℕ} (o : D.Op)
    (hzb : z.Bounded w₂) (hx : cert.rep s x)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ x (z.comap (Fin.castAdd r))) (hv : D.valid s o)
    (hex : Exec w₁ P.code (P.prepare o x) y n) {a : D.Result o}
    (hdec : P.decode o y.regs = some a) :
    let P' := dynamicProgramToStandard (adjustDynamicProgram false C P inRegs outRegs)
    ∃ z' n', n' ≤ detStepFactor C w₁ w₂ (maxConstBits P.code) * n + detBodyOverhead r C w₁ w₂ +
        ioOverhead (3 * C) inRegs.length outRegs.length ∧
      ExecBoundedExact w₂ (base + packedWords S w₁ w₂) P'.code (P'.prepare o z) z' n' ∧
      P'.decode o z'.regs = some a ∧ z'.Bounded w₂ ∧
      MultiRel r (3 * C) base S w₁ w₂ y (z'.comap (Fin.castAdd r)) := by
  let P' := dynamicProgramToStandard (adjustDynamicProgram false C P inRegs outRegs)
  obtain ⟨hpb, hprel, hprep_eq⟩ := prepare_lane_spec hin_cov hin_only o hzb hrel (hin_fit_w₂ o hv)
  obtain ⟨z', ⟨n', hn', hrun⟩, hz'b, hz'rel, hz'out, _⟩ :=
    wrapBidirBody_execBounded (isExact := false)
    hw₂ hC hfit inRegs outRegs hpb hprel
    (fun i hi => by
      have hp := hin_only i hi
      simpa [DynamicProgram.prepare, Data.prepare, P', dynamicProgramToStandard,
        adjustDynamicProgram, hp] using cert.arguments_fit o hv i hp)
    (by rw [hprep_eq]; exact haccess o hx hv hex)
  have hfit_y := hout_fit_w₂ o hx hv hex
  refine ⟨z', n', hn', hrun.mapSimulates .exactStandard, ?_, hz'b, hz'rel⟩
  have hcongr : (P.resultType o).decode (z'.regs ∘ P'.resultBank) 0 =
      (P.resultType o).decode (y.regs ∘ P.resultBank) 0 := ResultType.decode_congr fun t _ ht => by
    have hm := hout_cov o t (by omega)
    simpa [P', dynamicProgramToStandard, adjustDynamicProgram, hz'out _ hm] using
      Nat.min_eq_left (Nat.le_sub_one_of_lt (hfit_y _ hm))
  exact (congrArg (Option.map _) hcongr).trans hdec

/-- Lift a standalone `DynamicCertificate P w₁` bidirectionally to width `w₂` (`2 ≤ w₂`,
`w₁ ≤ C * w₂`; `Fits w₂ w₁` is required to construct an initial `bidirDynamicRep` via
`initBidirData_rep`) over `bidirRegs r C` registers, packing `[0, S)` into
`[base, base + packedWords S w₁ w₂)` given the caller-supplied `ExecBoundedExact w₁ S` access
bound `haccess` and `Fits w₂` bounds on single-word lane inputs and outputs. -/
@[expose] def adjustDynamicCertificate :
    DynamicCertificate
      (dynamicProgramToStandard (adjustDynamicProgram false C P inRegs outRegs)) w₂ where
  rep := bidirDynamicRep C base S w₁ w₂ cert.rep
  bounded hr := hr.1
  arguments_fit o hv _ hq := laneEncode_fit (hin_fit_w₂ o hv) hq
  execute o hr hv := by
    obtain ⟨hzb, x, hx, hrel⟩ := hr
    obtain ⟨y, s', a, n, hex, hstep, hdec, hrep'⟩ := cert.execute o hx hv
    obtain ⟨z', n', _, hrun, hdec', hz'b, hz'rel⟩ :=
      adjustDynamicCertificate_step_execBounded cert inRegs outRegs hw₂ hC hfit hin_cov hin_only
        hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel hv hex hdec
    exact ⟨z', s', a, n', hrun.toExec, hstep, hdec', hz'b, y, hrep', hz'rel⟩

section Bounds

variable {cert} {inRegs outRegs} {hw₂} {hC} {hfit} {hin_cov} {hin_only} {hin_fit_w₂} {hout_cov}
  {hout_fit_w₂} {haccess}

/-- Transport a native `DataStructure.Amortized` bound through `adjustDynamicCertificate`. -/
theorem adjustDynamicCertificate_amortized
    {potential : D.State → Data r → ℕ} {charge : D.State → D.Op → ℕ}
    (hpot_sup : ∀ s x₁ x₂, x₁.regs = x₂.regs → (∀ a < S, x₁.mem a = x₂.mem a) →
      potential s x₁ = potential s x₂)
    (A : DataStructure.Amortized cert.impl DynamicProgram.OperationTrace.instructions
      potential charge) :
    let F := detStepFactor C w₁ w₂ (maxConstBits P.code)
    let ov := detBodyOverhead r C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length
    DataStructure.Amortized
      (adjustDynamicCertificate cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂
        hout_cov hout_fit_w₂ haccess).impl
      DynamicProgram.OperationTrace.instructions
      (fun s z => F * potential s (fixedDecode r (3 * C) base S w₁ w₂ z))
      (fun s o => F * charge s o + ov) where
  step {s z o a z' trace} hr hv he := by
    obtain ⟨hzb, x, hx, hrel⟩ := hr
    obtain ⟨y, _, a₀, n, hex, _, hdec, _⟩ := cert.execute o hx hv
    obtain ⟨ts, hts⟩ := hex.exists_trace
    obtain ⟨s', hstep, hrep', hpot⟩ := A.step hx hv (trace := ⟨n + 1, ts⟩)
      ⟨P.prepare_bounded (cert.bounded hx) (cert.arguments_fit o hv), n, hts, hdec, rfl⟩
    obtain ⟨z₀, n', hn', hrun, hdec', hz'b, hz'rel⟩ :=
      adjustDynamicCertificate_step_execBounded cert inRegs outRegs hw₂ hC hfit hin_cov hin_only
        hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel hv hex hdec
    obtain ⟨rfl, hinst⟩ := he.eq_of_exec hrun.toExec
    obtain ⟨_, _, _, ha_tr, _⟩ := he
    obtain rfl : a = a₀ := Option.some.inj (ha_tr.symm.trans hdec')
    have hpx := hpot_sup s (fixedDecode r (3 * C) base S w₁ w₂ z) x
      (funext hrel.reg_eq) (fun k hk => by
        simpa only [fixedDecode, Data.comap_mem, hk, ↓reduceIte] using hrel.packed.read_eq k hk)
    have hpy := hpot_sup s' (fixedDecode r (3 * C) base S w₁ w₂ z') y
      (funext hz'rel.reg_eq) (fun k hk => by
        simpa only [fixedDecode, Data.comap_mem, hk, ↓reduceIte] using hz'rel.packed.read_eq k hk)
    have hF : 1 ≤ detStepFactor C w₁ w₂ (maxConstBits P.code) := one_le_detStepFactor ..
    refine ⟨s', hstep, ⟨hz'b, y, hrep', hz'rel⟩, ?_⟩
    rw [hinst, hpx, hpy]
    nlinarith

/-- Transport a worst-case native `DataStructure.Bound` through `adjustDynamicCertificate`. -/
theorem adjustDynamicCertificate_bound
    {charge : D.State → D.Op → ℕ}
    (Bnd : DataStructure.Bound cert.impl DynamicProgram.OperationTrace.instructions charge) :
    DataStructure.Bound
      (adjustDynamicCertificate cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂
        hout_cov hout_fit_w₂ haccess).impl
      DynamicProgram.OperationTrace.instructions
      (fun s o => detStepFactor C w₁ w₂ (maxConstBits P.code) * charge s o +
        (detBodyOverhead r C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length)) := by
  have hA := adjustDynamicCertificate_amortized (hw₂ := hw₂) (hC := hC) (hfit := hfit)
    (hin_cov := hin_cov) (hin_only := hin_only) (hin_fit_w₂ := hin_fit_w₂) (hout_cov := hout_cov)
    (hout_fit_w₂ := hout_fit_w₂) (haccess := haccess) (potential := fun _ _ => 0)
    (fun _ _ _ _ _ => rfl) ⟨fun hr hv he => by
      obtain ⟨s', hstep, hr'⟩ := cert.impl.correct hr hv he
      exact ⟨s', hstep, hr', by simpa using Bnd hr hv he⟩⟩
  intro s z o a z' trace hr hv he
  obtain ⟨_, _, _, hle⟩ := hA.step hr hv he
  simpa using hle

end Bounds

end DynamicCert

/-! ## §3. Fixed-parameter deterministic `SubroutineCode` and `StateTransitionImpl` -/

/-- Build the fixed-parameter `(w₁, w₂, srcBase, space)` compiled `initSetup` body for a
deterministic adjusted subroutine. Materializes `w₁`, `srcBase`, `srcBase + space`, and
`packedWords (space + srcBase) w₁ w₂` via `loadWordConstCode` (AST size and step overhead scale as
`Θ(log(space + srcBase) + log w₁)`). Uniform runtime `initSetup` lifting is tracked on `#13297`.
-/
@[expose] def fixedInitSetup (isExact : Bool) (C w₁ w₂ srcBase space : ℕ) {r_ds k_init : ℕ}
    (baseReg frontierReg : Fin r_ds) (initParams : Fin k_init → Fin r_ds)
    (initSetup : Code (wordBasis isExact) r_ds) : Code .exact (bidirRegs r_ds C) :=
  fixedInitSetupWith (3 * C) w₁ w₂ srcBase space (compileCode isExact C) baseReg frontierReg
    initParams initSetup

/-- Fixed-parameter `(w₁, w₂, srcBase, space)` deterministic wrapper compiling
`P : SubroutineCode (wordBasis isExact) r_ds k_init` onto `bidirRegs r_ds C` registers over
`Basis.exact`, packing `[0, space + srcBase)` tightly into `packedWords (space + srcBase) w₁ w₂`
words. Its operation `code` is uniform (independent of `(w₁, w₂, srcBase, base, space)`), whereas
`allocSpan` and `initSetup` take `(w₁, w₂, srcBase, space)` at compile time, ignore `P.allocSpan`,
and materialize `packedWords (space + srcBase) w₁ w₂`, `w₁`, `srcBase`, and `srcBase + space` via
`loadWordConstCode` (so `allocSpan` and `initSetup` AST sizes and `spanTime`/`setupTime` scale as
`Θ(log(space + srcBase) + log w₁)`). Uniform runtime `allocSpan`/`initSetup` lifting is tracked on
`#13297`. -/
@[expose] def adjustSubroutineCode (isExact : Bool) (C w₁ w₂ srcBase space : ℕ) {r_ds k_init : ℕ}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (bidirRegs r_ds C) k_init :=
  adjustSubroutineCodeWith (3 * C) w₁ w₂ srcBase space (compileCode isExact C) P inRegs outRegs

/-- Tight frontier-bounded setup execution theorem backing `adjustStateTransition`. -/
theorem adjustStateTransition_setup_execBounded {isExact : Bool}
    {C r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ srcBase params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_end : Fits w₂ (base + packedWords (cert.space + srcBase) w₁ w₂))
    (hparams_w₁ : ∀ j, Fits w₁ (params j))
    (hpar_base : ∀ j, P.initParams j = P.baseReg → params j = srcBase)
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = srcBase + cert.space)
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase →
      x₁.regs P.frontierReg = srcBase + cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk srcBase cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ (cert.space + srcBase) P.initSetup x₁ y n)
    {x₂ : Data (bidirRegs r_ds C)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * C)) = base)
    (hpar₂ : ∀ j, x₂.regs (lane r_ds (3 * C) (P.initParams j)) = params j)
    (hz₂ : ∀ a ∈ (Block.mk base (packedWords (cert.space + srcBase) w₁ w₂)).footprint,
      x₂.mem a = 0) :
    let S := cert.space + srcBase
    let F := detStepFactor C w₁ w₂ (maxConstBits P.code)
    let P' := adjustSubroutineCode isExact C w₁ w₂ srcBase cert.space P inRegs outRegs
    ∃ zOut, ExecBounded w₂ (base + packedWords S w₁ w₂) P'.initSetup x₂ zOut
        (detStepFactor C w₁ w₂ (maxConstBits P.initSetup) * cert.setupTime +
          detSetupOverhead r_ds C k_init w₁ w₂ srcBase cert.space) ∧
      zOut.regs (subFrontierReg r_ds (3 * C)) = base + packedWords S w₁ w₂ ∧
      fixedRep r_ds (3 * C) base S w₁ w₂ cert.rep s₀ zOut ∧
      F * cert.potential (fixedDecode r_ds (3 * C) base S w₁ w₂ zOut) ≤ F * cert.initPotential ∧
      Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x₂.mem zOut.mem := by
  let S := cert.space + srcBase
  let L := base + packedWords S w₁ w₂
  have hcap := two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)
  have hbf : P.baseReg ≠ P.frontierReg := by
    have hcl := cert.clear_nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hcl
    exact hcl.2.2.2.1
  obtain ⟨u, xV, hpre, hub, hum, hru, hxVb, hxVb_r, hxVf_r, hxVp_r, hxVm⟩ :=
    fixedInitPrefix_exec P hw₂ hcap hw₁_fit hS_fit_w₁ hfit_end hbf hparams_w₁ hpar_base
      hpar_frontier hx₂ hb₂ hpar₂ hz₂
  have hxVz : ∀ a ∈ (Block.mk srcBase cert.space).footprint, xV.mem a = 0 :=
    fun _ _ => congrFun hxVm _
  obtain ⟨y, ⟨ns, hns, hse⟩, _, hy_rep, hy_pot, hmod_s⟩ :=
    cert.setup_exec hxVb hxVb_r hxVf_r hxVp_r hxVz
  obtain ⟨v, hv, hvb, hrv, hmv⟩ := compileCode_execBounded hw₂ hC hfit_end.le hub hru
    (hsetup_acc hxVb hxVb_r hxVf_r hxVp_r hxVz hse)
  obtain ⟨zOut, hsuf, hzb, hzm, hzfr, hrz⟩ := setFrontierFromBase_exec hfit_end hvb hrv
  have h1 := ExecBounded.of_execWithin_regOnly (L := L)
    (fixedInitPrefix_isRegOnlyCode _ _ _ _ _ _ _ _ _) hpre
  have h3 := ExecBounded.of_execWithin_regOnly (L := L)
    (setFrontierFromBase_isRegOnlyCode _ _ _) hsuf
  have hall : ExecBounded w₂ L
      (adjustSubroutineCode isExact C w₁ w₂ srcBase cert.space P inRegs outRegs).initSetup x₂ zOut
      (detStepFactor C w₁ w₂ (maxConstBits P.initSetup) * cert.setupTime +
        detSetupOverhead r_ds C k_init w₁ w₂ srcBase cert.space) :=
    (h1.seq (hv.seq h3)).mono (by
      simp only [detStepFactor, detBodyOverhead, detSetupOverhead]
      split_ifs <;> nlinarith)
  have hdec_y : fixedDecode r_ds (3 * C) base S w₁ w₂ zOut = y := fixedDecode_eq hrz fun a ha =>
    (hmod_s a (by simp only [Block.mem_footprint, Block.Owns]; omega)).trans (congrFun hxVm a)
  obtain ⟨m, hm, hex⟩ := hall
  exact ⟨zOut, ⟨m, hm, hex⟩, hzfr, ⟨hzb, hdec_y ▸ hrz, hdec_y ▸ hy_rep⟩,
    hdec_y ▸ Nat.mul_le_mul_left _ hy_pot, modifies_packed
      (fun a ha => (congrFun hzm a).trans ((hmv a ha).trans (congrFun hum a)))
      (fun a ha => hex.mem_eq_of_ge ha)⟩

/-- Tight frontier-bounded single-step execution theorem backing `adjustStateTransition`. -/
theorem adjustStateTransition_step_execBounded {isExact : Bool}
    {C r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ srcBase params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : base + packedWords (cert.space + srcBase) w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (hstep_acc : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ExecBoundedExact w₁ (cert.space + srcBase) P.code x y n)
    {s : D.State} {z : Data (bidirRegs r_ds C)} (o : D.Op)
    (hr : fixedRep r_ds (3 * C) base (cert.space + srcBase) w₁ w₂ cert.rep s z)
    (hv : D.valid s o)
    (harg : laneArgMatch r_ds (3 * C) w₁ P.input cert.encode cert.argMatch o z.regs) :
    let S := cert.space + srcBase
    let F := detStepFactor C w₁ w₂ (maxConstBits P.code)
    let ov := detBodyOverhead r_ds C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length
    let P' := adjustSubroutineCode isExact C w₁ w₂ srcBase cert.space P inRegs outRegs
    ∃ z' s' a n', ExecBoundedExact w₂ (base + packedWords S w₁ w₂) P'.code z z' n' ∧
      D.step s o s' a ∧ laneDecode r_ds (3 * C) outRegs cert.decode o z'.regs = some a ∧
      fixedRep r_ds (3 * C) base S w₁ w₂ cert.rep s' z' ∧
      Modifies (Block.mk base (packedWords S w₁ w₂)).footprint z.mem z'.mem ∧
      n' + F * cert.potential (fixedDecode r_ds (3 * C) base S w₁ w₂ z') ≤
        F * cert.charge s o + ov +
          F * cert.potential (fixedDecode r_ds (3 * C) base S w₁ w₂ z) := by
  let S := cert.space + srcBase
  let src := fixedDecode r_ds (3 * C) base S w₁ w₂ z
  let xIn := updateFromLanes r_ds (3 * C) inRegs z.regs src
  have hfit_in := laneArgMatch_fits harg (cert.arguments_fit o hv) hin_only
  obtain ⟨hxIn_reg, hxIn_bdd⟩ :=
    updateFromLanes_frame_bounded hin_only hfit_in (cert.bounded hr.2.2)
  have hxIn_rep := cert.rep_supported hxIn_reg (fun _ _ => rfl) hxIn_bdd hr.2.2
  have hxIn_pot := cert.potential_supported hxIn_reg (fun _ _ => rfl) hr.2.2
  have hxIn_arg := laneArgMatch_update harg hin_cov src
  obtain ⟨y, s', a, n, hex, hstep, hdec, hrep', hmod, hpot⟩ := cert.step_exec o hxIn_rep hv hxIn_arg
  obtain ⟨z', ⟨n', hn', hrun⟩, hz'b, hz'rel, hz'out, hmod'⟩ := wrapBidirBody_execBounded hw₂ hC
    hfit_end inRegs outRegs hr.1 hr.2.1 hfit_in (hstep_acc o hxIn_rep hv hxIn_arg hex)
  have hdec_y : fixedDecode r_ds (3 * C) base S w₁ w₂ z' = y := fixedDecode_eq hz'rel fun k hk =>
    (hmod k (by simp only [Block.mem_footprint, Block.Owns]; omega)).trans
      (by simp [updateFromLanes, fixedDecode, show ¬k < cert.space + srcBase by omega])
  refine ⟨z', s', a, n', hrun, hstep,
    (laneDecode_eq hout_cov hz'out (hout_fit_w₂ o hxIn_rep hv hxIn_arg hex)).trans hdec,
    ⟨hz'b, hdec_y ▸ hz'rel, hdec_y ▸ hrep'⟩, hmod', ?_⟩
  rw [hdec_y, ← hxIn_pot]
  nlinarith [one_le_detStepFactor C w₁ w₂ (maxConstBits P.code)]

/-- Fixed-parameter `(w₁, w₂, srcBase, cert.space)` deterministic wrapper lifting a
`StateTransitionImpl` bidirectionally from `w₁` to `w₂` (`2 ≤ w₂`, `w₁ ≤ C * w₂`, `Fits w₂ w₁`)
over `Basis.exact`, with tight packed capacity `packedWords (cert.space + srcBase) w₁ w₂`
(definitionally `packedWords cert.space w₁ w₂` when `srcBase = 0`), given caller-supplied
`ExecBoundedExact w₁ (cert.space + srcBase)` access bounds `hsetup_acc` and `hstep_acc` and
`Fits w₂` bounds on single-word lane inputs and outputs. Its operation `code` is uniform
(independent of `(w₁, w₂, srcBase, base, cert.space)`), whereas `allocSpan` and `initSetup` take
`(w₁, w₂, srcBase, cert.space)` at compile time, ignore `P.allocSpan`, and materialize
`packedWords (cert.space + srcBase) w₁ w₂`, `w₁`, `srcBase`, and `srcBase + cert.space` via
`loadWordConstCode` (so their AST sizes and `spanTime`/`setupTime` scale as
`Θ(log(cert.space + srcBase) + log w₁)`). Uniform runtime `allocSpan`/`initSetup` lifting is
tracked on `#13297`. Use `.toStandard` to lift to `Basis.standard`. -/
@[expose] def adjustStateTransition {isExact : Bool} {C r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ srcBase params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_end : Fits w₂ (base + packedWords (cert.space + srcBase) w₁ w₂))
    (hparams_w₁ : ∀ j, Fits w₁ (params j))
    (hpar_base : ∀ j, P.initParams j = P.baseReg → params j = srcBase)
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = srcBase + cert.space)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase →
      x₁.regs P.frontierReg = srcBase + cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk srcBase cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ (cert.space + srcBase) P.initSetup x₁ y n)
    (hstep_acc : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ExecBoundedExact w₁ (cert.space + srcBase) P.code x y n) :
    StateTransitionImpl
      (adjustSubroutineCode isExact C w₁ w₂ srcBase cert.space P inRegs outRegs)
      D w₂ base params s₀ where
  space := packedWords (cert.space + srcBase) w₁ w₂
  spanTime := spanSteps (packedWords (cert.space + srcBase) w₁ w₂)
  setupTime := detStepFactor C w₁ w₂ (maxConstBits P.initSetup) * cert.setupTime +
    detSetupOverhead r_ds C k_init w₁ w₂ srcBase cert.space
  initPotential := detStepFactor C w₁ w₂ (maxConstBits P.code) * cert.initPotential
  charge s o := detStepFactor C w₁ w₂ (maxConstBits P.code) * cert.charge s o +
    (detBodyOverhead r_ds C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length)
  rep := fixedRep r_ds (3 * C) base (cert.space + srcBase) w₁ w₂ cert.rep
  potential z := detStepFactor C w₁ w₂ (maxConstBits P.code) *
    cert.potential (fixedDecode r_ds (3 * C) base (cert.space + srcBase) w₁ w₂ z)
  encode := laneEncode r_ds (3 * C) cert.encode
  argMatch := laneArgMatch r_ds (3 * C) w₁ P.input cert.encode cert.argMatch
  decode := laneDecode r_ds (3 * C) outRegs cert.decode
  bounded hr := hr.1
  arguments_fit o hv _ hq := laneEncode_fit (hin_fit_w₂ o hv) hq
  encode_matches := laneEncode_matches cert.encode_matches
  rep_supported := fixedRep_supported (by omega)
  potential_supported hreg hmem _ :=
    congrArg (fun d => detStepFactor C w₁ w₂ (maxConstBits P.code) * cert.potential d)
      (fixedDecode_congr (by omega) hreg hmem)
  clear_nodup := subClear_nodup r_ds (3 * C)
  params_not_clear := subParams_not_clear P.initParams
  incCur_eval := subIncCur_eval
  span_exec _ hfr hpar := fixedAllocSpan_exec P.initParams hfit_end hfr hpar
  setup_exec hx₂ hb₂ _ hpar₂ hz₂ := by
    obtain ⟨zOut, he, hfr, hrep, hpot, hmod⟩ := adjustStateTransition_setup_execBounded cert inRegs
      outRegs hw₂ hC hw₁_fit hS_fit_w₁ hfit_end hparams_w₁ hpar_base hpar_frontier hsetup_acc hx₂
      hb₂ hpar₂ hz₂
    exact ⟨zOut, he.toExecWithin, hfr, hrep, hpot, hmod⟩
  step_exec o hr hv harg := by
    obtain ⟨z', s', a, n', he, hstep, hdec, hrep, hmod, hpot⟩ :=
      adjustStateTransition_step_execBounded cert inRegs outRegs hw₂ hC hfit_end.le hin_cov hin_only
        hout_cov hout_fit_w₂ hstep_acc o hr hv harg
    exact ⟨z', s', a, n', he.toExec, hstep, hdec, hrep, hmod, hpot⟩

end Cslib.DataStructure.WordRAM.WordSize

end
