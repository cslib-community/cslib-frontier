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
public import CslibFrontier.DataStructure.WordRAM.RegisterReduce

import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.WramOmega

/-!
# Bidirectional Word-Size Adjustment for Fixed-Memory Word-RAM Data Structures

This file lifts the deterministic bidirectional word-size compiler in
`CslibFrontier.Computability.WordRAM.WordSize.Compile` (`wordBasis isExact` → `Basis.exact`,
valid across both growing `w₁ ≤ w₂` and shrinking `w₂ < w₁ ≤ C * w₂` for `2 ≤ w₂`) to fixed-memory
Word-RAM data-structure interfaces while packing `S` logical `w₁`-bit words tightly into
`packedWords S w₁ w₂ = (S * w₁ + w₂ - 1) / w₂` contiguous `w₂`-bit words:

1. **Shared single-word lane bridge (`lane`, `packSelectedRegs`, `unpackSelectedRegs`,
   `loadConstToLimb`, `fixedAllocSpan`, `fixedInitPrefix`, `setFrontierFromBase`):** Reuses the
   upper `r` registers `Fin.natAdd (multiRegs r d) i` of `multiRegs r d + r` as caller-facing
   single-word I/O and initialization-parameter lanes, leaving the multi-limb logical registers,
   base register, and logical-width register in the persistent prefix `[0, r * d + 2)`. Inputs and
   outputs transported across those lanes fit in `min w₁ w₂` bits; `unpackSelectedRegs` writes
   `min (src.regs i) (2 ^ w₂ - 1)` (matching `src.regs i` whenever `Fits w₂ (src.regs i)`).
   Shared initialization helpers also back the randomized fixed-memory and resizable wrappers.
2. **Standalone `DynamicProgram` and `DynamicCertificate` (`adjustDynamicProgram`,
   `dynamicProgramToStandard`, `initBidirData`, `adjustDynamicCertificate`,
   `adjustDynamicCertificate_amortized`, `adjustDynamicCertificate_bound`):** Keeps register count
   `bidirRegs r C`, packs source memory prefix `[0, S)` into `[base, base + packedWords S w₁ w₂)`,
   and lifts native amortized and worst-case instruction bounds with step factor
   `detStepFactor C w₁ w₂ (maxConstBits P.code)` (constant for fixed `C` and `maxConstBits P.code`)
   plus per-call dispatch and lane-conversion overhead `detBodyOverhead r C w₁ w₂ +
   ioOverhead (3 * C) inRegs.length outRegs.length`.
3. **Fixed-memory deterministic `SubroutineCode` and `StateTransitionImpl` (`adjustSubroutineCode`,
   `adjustStateTransition`):** Reports tight capacity `packedWords (cert.space + srcBase) w₁ w₂`
   (definitionally `packedWords cert.space w₁ w₂` when `srcBase = 0`, zero trailing slack words
   beyond ceiling division), initializes `w₁` once inside `initSetup` so the runtime calling
   convention adds no width-parameter register, and keeps `code` independent of `w₁`, `w₂`,
   `srcBase`, `base`, and `space`.
4. **Combined word-size and register-count reduction (`liftSubroutineLayout`, `fixedAllocSpanPhys`,
   `adjustAndReduceDynamicCertificate`, `adjustAndReduceStateTransition`):** Composes directly with
   `Cslib.DataStructure.WordRAM.RegisterReduce.reduceDynamicCertificate` (yielding
   `physRegs inRegs.length outRegs.length = max 3 (1 + max k_in k_out)` physical registers with one
   persistent register `physBase`) and `RegisterReduce.reduceStateTransitionBlock` (collapsing
   persistent register state to `L.pBase` at capacity
   `packedWords (cert.space + srcBase) w₁ w₂ + (bidirRegs r_ds C + 1)`).

## Main definitions

* `Cslib.DataStructure.WordRAM.WordSize.lane`, `packSelectedRegs`, `unpackSelectedRegs`,
  `fixedDecode`, `fixedRep`, `initBidirData`, `laneInput`, `laneEncode`, `laneArgMatch`,
  `laneDecode`: shared bidirectional multi-limb/lane representation and register-only I/O bridge.
* `Cslib.DataStructure.WordRAM.WordSize.fixedAllocSpan`, `fixedInitPrefix`,
  `setFrontierFromBase`, `fixedAllocSpanPhys`, `liftSubroutineLayout`: shared fixed-memory
  subroutine initialization and layout-lifting helpers.
* `Cslib.DataStructure.WordRAM.WordSize.adjustDynamicProgram`, `dynamicProgramToStandard`,
  `bidirDynamicRep`, `adjustDynamicCertificate`, `adjustAndReduceDynamicCertificate`: fixed-memory
  `DynamicProgram` and `DynamicCertificate` wrappers and register-reduction composition.
* `Cslib.DataStructure.WordRAM.WordSize.adjustSubroutineCode`, `adjustStateTransition`,
  `adjustAndReduceStateTransition`: fixed-memory deterministic `SubroutineCode` and
  `StateTransitionImpl` wrappers and register-reduction composition.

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

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.RegisterReduce
open Cslib.WordRAM.Multiword (radix value Bounded value_congr value_eq_zero_of_forall one_lt_radix
  radix_fits)
open Cslib.WordRAM.Multiword.Schoolbook (registers)
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.WordRAM.RegisterReduce (InitParamsCompat SubroutineLayout
  base_ne_frontier_of_clear_nodup physRegs reduceDynamicProgram reduceDynamicCertificate
  reduceSubroutineCode reduceStateTransitionBlock)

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

/-- Deterministic step dilation is always at least `1`. -/
theorem one_le_detStepFactor (C w₁ w₂ maxBits : ℕ) : 1 ≤ detStepFactor C w₁ w₂ maxBits := by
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

/-- Word-boundedness of `fixedDecode` from `MultiRel`. -/
theorem fixedDecode_bounded {r d base S w₁ w₂ : ℕ} {src : Data r} {z : Data (multiRegs r d + r)}
    (hrel : MultiRel r d base S w₁ w₂ src (z.comap (Fin.castAdd r))) :
    (fixedDecode r d base S w₁ w₂ z).Bounded w₁ := by
  refine ⟨fun i => by simpa only [fixedDecode, hrel.reg_eq i] using hrel.src_regs_lt i, fun a => ?_⟩
  dsimp only [fixedDecode]
  split_ifs
  · exact readWord_lt base w₁ w₂ z.mem a
  · exact fits_zero w₁

/-- `MultiRel` is preserved when registers in `[0, r * d + 2)` and memory are unchanged. -/
theorem multiRel_frame_low {r d base S w₁ w₂ : ℕ} {src : Data r} {x y : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (hyb : y.Bounded w₂)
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

/-- Every packed prefix length fits in `w₂` once `S` fits in `w₁` and the packed end fits in `w₂`.
-/
theorem fits_src_of_packed {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hSw₁ : Fits w₁ S)
    (hfit : Fits w₂ (base + packedWords S w₁ w₂)) : Fits w₂ S := by
  rcases le_or_gt w₁ w₂ with hle | hgt
  · exact hSw₁.mono hle
  · exact hfit.of_le ((le_packedWords_of_le hw₂ hgt.le).trans (Nat.le_add_left _ _))

/-- Reconstruct `v % β ^ d` from its `d` little-endian quotient/remainder digits in base `β`. -/
theorem ofDigits_div_mod {β : ℕ} (hβ : 0 < β) :
    ∀ (d v : ℕ), Nat.ofDigits β (List.ofFn fun k : Fin d => (v / β ^ k.val) % β) = v % β ^ d
  | 0, _ => by simp [Nat.mod_one]
  | d + 1, v => by
    simp only [List.ofFn_succ, Fin.val_zero, pow_zero, Nat.div_one, Nat.ofDigits_cons,
      Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, ofDigits_div_mod hβ d (v / β)]
    rw [Nat.mod_mul]

/-- Extract digit `k` from a `β`-bounded little-endian digit list. -/
theorem getElem_eq_div_mod_of_ofDigits {β : ℕ} :
    ∀ {ds : List ℕ}, (∀ x ∈ ds, x < β) → ∀ {k : ℕ} (hk : k < ds.length),
      ds[k] = (Nat.ofDigits β ds / β ^ k) % β
  | [], _, _, hk => by cases hk
  | a :: tl, hbd, 0, _ => by
    have ha : a < β := hbd a List.mem_cons_self
    simp [Nat.ofDigits_cons, Nat.mul_comm β, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  | a :: tl, hbd, k + 1, hk => by
    have ha : a < β := hbd a List.mem_cons_self
    have hβ : 0 < β := Nat.zero_lt_of_lt ha
    rw [List.getElem_cons_succ, getElem_eq_div_mod_of_ofDigits
      (fun x hx => hbd x (List.mem_cons_of_mem _ hx)) (Nat.lt_of_succ_lt_succ hk)]
    simp [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ hβ, Nat.div_eq_of_lt ha]

private theorem value_of_map_eq {r₁ r₂ β : ℕ} {x₁ : Data r₁} {x₂ : Data r₂}
    {ds₁ : List (Fin r₁)} {ds₂ : List (Fin r₂)} (h : ds₁.map x₁.regs = ds₂.map x₂.regs) :
    value β x₁ ds₁ = value β x₂ ds₂ :=
  congrArg (Nat.ofDigits β) h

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
  have hrel_u : MultiRel r d base S w₁ w₂ src u := multiRel_frame_low hrel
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
    rw [value_of_map_eq hmap, hzval]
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
        (u₁.comap (Fin.castAdd r)) := multiRel_frame_low hru ((hc.bounded hub).comap _)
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
    rwa [hzout, value_of_map_eq hma, hru.reg_eq i] at h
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
    multiRel_frame_low hru ((hall.bounded hub).comap _) hlow (hzm.trans hvm), by simp [y],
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

theorem fixedPotential_supported {State : Type u} {r d base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    {input : Fin r → Bool} (scale : ℕ) {potential : Data r → ℕ}
    {z z' : Data (multiRegs r d + r)}
    (hreg : ∀ q, laneInput r d input q = false → z'.regs q = z.regs q)
    (hmem : ∀ a ∈ (Block.mk base (packedWords S w₁ w₂)).footprint, z'.mem a = z.mem a)
    (_ : State) :
    scale * potential (fixedDecode r d base S w₁ w₂ z') =
      scale * potential (fixedDecode r d base S w₁ w₂ z) := by
  rw [fixedDecode_congr hw₂ hreg hmem]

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

/-- Scratch temporary register used by `fixedAllocSpan` and `setFrontierFromBase`. -/
abbrev subSpanTmp (r d : ℕ) : Fin (multiRegs r d + r) :=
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

theorem subInitParamsCompat {B : Basis} {r d k_init srcBase space base packedSpace : ℕ}
    {P : SubroutineCode B r k_init} {params : Fin k_init → ℕ}
    (hcompat : InitParamsCompat P srcBase space params)
    {P' : SubroutineCode .exact (multiRegs r d + r) k_init}
    (hb : P'.baseReg = subBaseReg r d) (hf : P'.frontierReg = subFrontierReg r d)
    (hp : P'.initParams = fun j => lane r d (P.initParams j)) :
    InitParamsCompat P' base packedSpace params := by
  refine ⟨fun j₁ j₂ h => hcompat.1 j₁ j₂ ?_, fun j h => ?_, fun j h => ?_⟩
  · rw [hp] at h
    exact Fin.natAdd_injective r (multiRegs r d) h
  · rw [hp, hb] at h
    fin_index [lane, subBaseReg, multiBaseReg, multiRegs, multiScratchCount]
  · rw [hp, hf] at h
    fin_index [lane, subFrontierReg, multiScratch, multiRegs, multiScratchCount]

theorem subIncCur_eval {r d w₂ : ℕ} {x : Data (multiRegs r d + r)}
    (h1 : x.regs (subOneReg r d) = 1) (hfit : Fits w₂ (x.regs (subCurReg r d) + 1)) :
    (addOp exactAdditiveSimExact (subCurReg r d) (subCurReg r d) (subOneReg r d)).eval w₂ x =
      some (x.set (subCurReg r d) (x.regs (subCurReg r d) + 1)) := by
  rw [← h1] at hfit
  have h := eval_addOp exactAdditiveSimExact (subCurReg r d) (subCurReg r d) (subOneReg r d) x hfit
  rwa [h1] at h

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

/-- Clear registers `0, …, k - 1` inside `Fin n` to `0`. -/
def clearPrefixCode (n : ℕ) : (k : ℕ) → k ≤ n → Code .exact n
  | 0, _ => .skip
  | k + 1, hk => .seq (clearPrefixCode n k (by omega)) (.op (.const ⟨k, hk⟩ 0))

/-- `clearPrefixCode` performs only register instructions. -/
theorem clearPrefixCode_isRegOnlyCode (n k : ℕ) (hk : k ≤ n) :
    IsRegOnlyCode (clearPrefixCode n k hk) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih _, trivial⟩

/-- `clearPrefixCode n k hk` zeroes every register `< k` in `k` steps, preserving memory and all
registers `≥ k`. -/
theorem clearPrefixCode_exec {n w₂ : ℕ} (k : ℕ) (hk : k ≤ n) (x : Data n) :
    ∃ y, ExecWithin w₂ (clearPrefixCode n k hk) x y k ∧ y.mem = x.mem ∧
      (∀ i : Fin n, i.val < k → y.regs i = 0) ∧
      (∀ i : Fin n, k ≤ i.val → y.regs i = x.regs i) := by
  induction k with
  | zero => exact ⟨x, Cslib.Program.ExecWithin.skip, rfl, fun _ h => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, hum, huz, hup⟩ := ih (by omega)
    refine ⟨u.set ⟨k, hk⟩ 0, hu.seq (ExecWithin.const (fits_zero w₂)), hum, fun i hi => ?_,
      fun i hi => ?_⟩
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
      · have hieq : i = ⟨k, hk⟩ := Fin.ext h
        simp [hieq]
      · exact (Function.update_of_ne (by fin_index) _ _).trans (huz i h)
    · exact (Function.update_of_ne (by fin_index) _ _).trans (hup i (by omega))

/-- Write a word-fitting constant `v` into the `d` little-endian limbs of logical register `dst`. -/
def loadConstToLimb (r d : ℕ) (dst : Fin r) (v : ℕ) : Code .exact (multiRegs r d + r) :=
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
  have hru : MultiRel r d base S w₁ w₂ src (u.comap (Fin.castAdd r)) := multiRel_frame_low hrel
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
  .seq (loadWordConstCode tmp scratch c) (.op (addOp exactAdditiveSimExact dst src tmp))

private theorem addConstFrom_exec {n w₂ base c : ℕ} {dst src tmp scratch : Fin n}
    (hnd : [dst, src, tmp, scratch].Nodup) (hfit : Fits w₂ (base + c)) {x : Data n}
    (hsrc : x.regs src = base) :
    ∃ y, ExecWithin w₂ (addConstFrom dst src tmp scratch c) x y (setFrontierSteps c) ∧
      y.mem = x.mem ∧ y.regs dst = base + c ∧
      ∀ q, q ∉ [dst, tmp, scratch] → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨u, hu, hutmp, hum, hufr⟩ := loadWordConstCode_exec hnd.2.2.1 c
    (hfit.of_le (Nat.le_add_left _ _)) x
  have husrc : u.regs src = base := (hufr src hnd.2.1.1 hnd.2.1.2).trans hsrc
  let y := u.set dst (base + c)
  have hev := eval_addOp exactAdditiveSimExact dst src tmp u (by rw [husrc, hutmp]; exact hfit)
  rw [husrc, hutmp] at hev
  have hadd : ExecWithin w₂ (.op (addOp exactAdditiveSimExact dst src tmp)) u y 1 :=
    (Exec.op hev).within
  refine ⟨y, hu.seq hadd, hum, by simp [y], fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  exact (Function.update_of_ne hq.1 _ _).trans (hufr q hq.2.1 hq.2.2)

private def allocSpanCore {n : ℕ} (pBase pFrontier pTmp pScratch : Fin n) (packedSpace : ℕ) :
    Code .exact n :=
  .seq (.op (.copy pBase pFrontier)) (addConstFrom pFrontier pBase pTmp pScratch packedSpace)

private theorem allocSpanCore_exec {n w₂ base packedSpace : ℕ}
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

/-- Write-free `allocSpan` reserving `packedSpace` contiguous `w₂`-bit words. -/
def fixedAllocSpan (r d packedSpace : ℕ) : Code .exact (multiRegs r d + r) :=
  allocSpanCore (subBaseReg r d) (subFrontierReg r d) (subSpanTmp r d) (subCurReg r d) packedSpace

/-- Write-free `allocSpan` for a `SubroutineLayout` when chaining register reduction. -/
def fixedAllocSpanPhys {r_virt k_init r_phys : ℕ} (L : SubroutineLayout r_virt k_init r_phys)
    (packedSpace : ℕ) : Code .exact r_phys :=
  allocSpanCore L.pBase L.pFrontier L.p0 L.p1 packedSpace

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

/-- Execute `fixedAllocSpanPhys` on any `SubroutineLayout` whose `initPhys` agrees with `base` if it
aliases `L.pBase`. -/
theorem fixedAllocSpanPhys_exec {r_virt k_init r_phys w₂ base packedSpace : ℕ}
    (L : SubroutineLayout r_virt k_init r_phys) {params : Fin k_init → ℕ}
    (hfit : Fits w₂ (base + packedSpace))
    (hpar_base : ∀ j, L.initPhys j = L.pBase → params j = base)
    {x : Data r_phys} (hfr : x.regs L.pFrontier = base)
    (hpar : ∀ j, x.regs (L.initPhys j) = params j) :
    ∃ x₁, ExecWithin w₂ (fixedAllocSpanPhys L packedSpace) x x₁ (spanSteps packedSpace) ∧
      x₁.mem = x.mem ∧ x₁.regs L.pBase = base ∧ x₁.regs L.pFrontier = base + packedSpace ∧
      ∀ j, x₁.regs (L.initPhys j) = params j := by
  have hcl := L.clear_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hcl
  have hnd : [L.pBase, L.pFrontier, L.p0, L.p1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hcl.2.2.2.1, Ne.symm hcl.2.1.2.1, Ne.symm hcl.2.2.1.1⟩,
      ⟨Ne.symm hcl.2.1.2.2, Ne.symm hcl.2.2.1.2⟩, hcl.2.1.1⟩
  obtain ⟨y, hy, hm, hb, hf, hrest⟩ := allocSpanCore_exec hnd hfit hfr
  refine ⟨y, hy, hm, hb, hf, fun j => ?_⟩
  by_cases hjb : L.initPhys j = L.pBase
  · rw [hjb, hb, hpar_base j hjb]
  · refine (hrest _ ?_).trans (hpar j)
    have hnc := L.params_not_clear j
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnc ⊢
    exact ⟨hjb, L.params_not_frontier j, hnc.2.1, hnc.2.2⟩

/-- Compute `subFrontierReg ← subBaseReg + packedSpace` without disturbing `MultiRel` or memory. -/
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
    multiRel_frame_low hrel ((hy.bounded hxb).comap _) (fun j hj => hrest _ ?_) hm⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_⟩ <;> fin_index [subFrontierReg, subSpanTmp, subCurReg, multiScratch]

/-- Register-only prefix initializing `multiWidthReg := w₁`, zeroing all logical limbs, loading
`srcBase` and `srcBase + space` into `baseReg` and `frontierReg`, and packing `initParams`. -/
def fixedInitPrefix (r d k_init w₁ srcBase space : ℕ) (baseReg frontierReg : Fin r)
    (initParams : Fin k_init → Fin r) : Code .exact (multiRegs r d + r) :=
  .seq (clearPrefixCode (multiRegs r d + r) (r * d) (by wram_omega)) <|
  .seq (loadWordConstCode (Fin.castAdd r (multiWidthReg r d)) (subCurReg r d) w₁) <|
  .seq (loadConstToLimb r d baseReg srcBase) <|
  .seq (loadConstToLimb r d frontierReg (srcBase + space)) <|
  packSelectedRegs r d (List.ofFn initParams)

/-- `fixedInitPrefix` performs only register instructions. -/
theorem fixedInitPrefix_isRegOnlyCode (r d k_init w₁ srcBase space : ℕ)
    (baseReg frontierReg : Fin r) (initParams : Fin k_init → Fin r) :
    IsRegOnlyCode (fixedInitPrefix r d k_init w₁ srcBase space baseReg frontierReg initParams) :=
  ⟨clearPrefixCode_isRegOnlyCode _ _ _, loadWordConstCode_isRegOnlyCode _ _ w₁,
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
    (hcompat : InitParamsCompat P srcBase space params) {x₂ : Data (multiRegs r d + r)}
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
  have hsb₁ : Fits w₁ srcBase := hS_fit_w₁.of_le (by omega)
  have hsb₂ : Fits w₂ srcBase := hS_fit_w₂.of_le (by omega)
  obtain ⟨u₁, h1, hm₁, hz₁, hp₁⟩ := clearPrefixCode_exec (w₂ := w₂) (r * d) (by wram_omega) x₂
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
        (hz₁ _ (by simpa using hlt))
    refine ⟨(h2.bounded (h1.bounded hx₂)).comap _, fun _ => fits_zero w₁,
      (hfr₂ _ (by fin_index [subBaseReg, multiBaseReg, multiWidthReg])
        (by fin_index [subBaseReg, multiBaseReg, subCurReg, multiScratch])).trans
        ((hp₁ _ (by simp [multiBaseReg])).trans hb₂),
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
      ((hp₁ _ (by dsimp [lane]; wram_omega)).trans (hpar₂ j))))
  obtain ⟨u, h5, hbu, hmu, _, hru⟩ := packSelectedRegs_exec hw₂ hcap (List.ofFn P.initParams) hb₄
    hr₄ fun i hi => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      rw [hl₄_par j]
      exact hparams_w₁ j
  have hsteps : ExecWithin w₂ (fixedInitPrefix r d k_init w₁ srcBase space P.baseReg P.frontierReg
      P.initParams) x₂ u (initPrefixSteps r d k_init w₁ srcBase space) :=
    (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono (by
      simp only [initPrefixSteps, List.length_ofFn]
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
      exact hcompat.2.1 j hj
    · simp [Data.set, hbf]
  · dsimp only [updateFromLanes]
    split_ifs with hi
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hi
      rw [← hj, hl₄_par j]
      exact hcompat.2.2 j hj
    · simp [Data.set]
  · simp [updateFromLanes, hl₄_par j]

/-- Lift a source-indexed `SubroutineLayout r_ds k_init r_phys` to the upper single-word lanes of
`multiRegs r_ds d + r_ds`. -/
@[expose] def liftSubroutineLayout {r_ds k_init r_phys : ℕ} (d : ℕ)
    (L : SubroutineLayout r_ds k_init r_phys) :
    SubroutineLayout (multiRegs r_ds d + r_ds) k_init r_phys where
  p0 := L.p0
  p1 := L.p1
  pBase := L.pBase
  pFrontier := L.pFrontier
  pCur := L.pCur
  initPhys := L.initPhys
  inPairs := L.inPairs.map fun p => (p.1, lane r_ds d p.2)
  outPairs := L.outPairs.map fun p => (lane r_ds d p.1, p.2)
  output := L.output
  clear_nodup := L.clear_nodup
  params_not_clear := L.params_not_clear
  params_not_frontier := L.params_not_frontier
  in_src_nodup := by simpa only [List.map_map, Function.comp_def] using L.in_src_nodup
  in_dst_nodup := by
    simpa only [List.map_map, Function.comp_def] using
      L.in_dst_nodup.map (Fin.natAdd_injective r_ds (multiRegs r_ds d))
  in_ne_base p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact L.in_ne_base q hq
  out_nodup := by simpa only [List.map_map, Function.comp_def] using L.out_nodup
  out_ne_base p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact L.out_ne_base q hq

/-! ## §2. Deterministic body wrapper, `DynamicProgram`, and `DynamicCertificate` -/

/-- Pack `inRegs` from caller-facing lanes, run `compileCode isExact C c`, and unpack `outRegs`
back into caller-facing lanes. -/
def wrapBidirBody (isExact : Bool) (C : ℕ) {r : ℕ} (inRegs outRegs : List (Fin r))
    (c : Code (wordBasis isExact) r) : Code .exact (bidirRegs r C) :=
  .seq (packSelectedRegs r (3 * C) inRegs)
    (.seq (compileCode isExact C c) (unpackSelectedRegs r (3 * C) outRegs))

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

/-- Build a canonical initial `Data (multiRegs r d + r)` representing `x₀ : Data r` on active
prefix `[0, S)` at target base `base` and logical width `w₁`, preserving `bgMem` outside
`[base, base + packedWords S w₁ w₂)`. -/
@[expose] def initBidirData (r d base S w₁ w₂ : ℕ) (x₀ : Data r) (bgMem : ℕ → ℕ := fun _ => 0) :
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
  have hmem : ∀ k ≤ S,
      PackedMem base S w₁ w₂ (fun i => if i < k then x₀.mem i else 0)
        (packMemPrefix base S w₁ w₂ x₀.mem bgMem k) ∧
      (∀ a, Fits w₂ (packMemPrefix base S w₁ w₂ x₀.mem bgMem k a)) ∧
      (∀ a, a < base ∨ base + packedWords S w₁ w₂ ≤ a →
        packMemPrefix base S w₁ w₂ x₀.mem bgMem k a = bgMem a) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨packedMem_zero (by omega) (fun a h1 h2 => by simp [packMemPrefix, h1, h2]),
        fun a => by
          dsimp [packMemPrefix]
          split_ifs
          · exact fits_zero w₂
          · exact hbg a,
        fun a ha => by
          dsimp [packMemPrefix]
          rw [ite_eq_right_iff]
          intro h
          omega⟩
    | succ k ih =>
      obtain ⟨hp, hb, hout⟩ := ih (by omega)
      have hupd : Function.update (fun i => if i < k then x₀.mem i else 0) k (x₀.mem k) =
          fun i => if i < k + 1 then x₀.mem i else 0 := funext fun i => by
        by_cases hik : i = k
        · subst hik
          simp
        · rw [Function.update_of_ne hik]
          split_ifs
          · rfl
          · omega
          · omega
          · rfl
      exact ⟨hupd ▸ hp.write (by omega) hk (hx₀.2 k),
        fun a => writeWord_lt_two_pow (by omega) k (x₀.mem k) (hb a),
        fun a ha => (writeWord_outside (by omega) _ hk _ ha).trans (hout a ha)⟩
  obtain ⟨hp, hmb, hout⟩ := hmem S le_rfl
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
    have hd : 0 < d := Nat.zero_lt_of_lt k.isLt
    have hlt := multiLimb_lt r d i k
    have hdiv : (i.val * d + k.val) / d = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt k.isLt,
        Nat.zero_add]
    have hmod : (i.val * d + k.val) % d = k.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    simp [initBidirData, multiLimb, hlt, hdiv, hmod]
  refine ⟨⟨hrb, hmb⟩, ⟨⟨fun _ => hrb _, hmb⟩, hx₀.1, by simp [initBidirData, multiBaseReg],
    by simp [initBidirData, multiWidthReg], fun i j hj => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      simpa only [Data.comap_regs, hdig i k] using Nat.mod_lt _ hrad,
    fun i => by
      simp only [value, multiLimbList, List.map_ofFn, Function.comp_def, Data.comap_regs, hdig]
      exact (ofDigits_div_mod hrad d (x₀.regs i)).trans
        (Nat.mod_eq_of_lt (lt_of_lt_of_le (hx₀.1 i) hcap)),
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

private theorem resultType_decode_congr {f : ResultType} {b₁ b₂ : ℕ → ℕ} {start : ℕ}
    (h : ∀ t, start ≤ t → t < start + f.words → b₁ t = b₂ t) :
    f.decode b₁ start = f.decode b₂ start := by
  induction f generalizing start with
  | nat | bool | fin _ => simp only [ResultType.decode, h start le_rfl (by simp [ResultType.words])]
  | unit => rfl
  | option a ih =>
    have h0 : b₁ start = b₂ start := h start le_rfl (by simp [ResultType.words])
    have ha := ih (start := start + 1) fun t h1 h2 =>
      h t (by omega) (by simp only [ResultType.words]; omega)
    simp only [ResultType.decode, h0, ha]
  | prod a b iha ihb =>
    have ha := iha (start := start) fun t h1 h2 =>
      h t h1 (by simp only [ResultType.words]; omega)
    have hb := ihb (start := start + a.words) fun t h1 h2 =>
      h t (by omega) (by simp only [ResultType.words]; omega)
    simp only [ResultType.decode, ha, hb]

private theorem dynamicStep_exec {D : StateTransitionSpec.{u, 0, 0}} {r C base S w₁ w₂ : ℕ}
    {P : DynamicProgram D r} (cert : DynamicCertificate P w₁)
    (inRegs outRegs : List (Fin r)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (P.encode o i))
    (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
    (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (haccess : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ExecBoundedExact w₁ S P.code (P.prepare o x) y n)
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
  have hpb : (P'.prepare o z).Bounded w₂ := P'.prepare_bounded hzb fun _ hq =>
    laneEncode_fit (hin_fit_w₂ o hv) hq
  have hprel : MultiRel r (3 * C) base S w₁ w₂ x ((P'.prepare o z).comap (Fin.castAdd r)) :=
    multiRel_frame_low hrel (hpb.comap _)
      (fun j _ => P'.prepare_regs_of_not_input (laneInput_castAdd r (3 * C) P.input j) o z) rfl
  have hprep_eq : updateFromLanes r (3 * C) inRegs (P'.prepare o z).regs x = P.prepare o x := by
    rw [updateFromLanes_eq_prepare hin_cov hin_only]
    ext j
    · cases hj : P.input j <;>
        simp [DynamicProgram.prepare, P', dynamicProgramToStandard, adjustDynamicProgram, hj]
    · rfl
  obtain ⟨z', ⟨n', hn', hrun⟩, hz'b, hz'rel, hz'out, _⟩ :=
    wrapBidirBody_execBounded (isExact := false)
    hw₂ hC hfit inRegs outRegs hpb hprel
    (fun i hi => by
      have hp := hin_only i hi
      simpa [DynamicProgram.prepare, P', dynamicProgramToStandard, adjustDynamicProgram, hp] using
        cert.arguments_fit o hv i hp)
    (hprep_eq ▸ haccess o hx hv hex)
  have hfit_y := hout_fit_w₂ o hx hv hex
  refine ⟨z', n', hn', hrun.mapSimulates .exactStandard, ?_, hz'b, hz'rel⟩
  have hcongr : (P.resultType o).decode (z'.regs ∘ P'.resultBank) 0 =
      (P.resultType o).decode (y.regs ∘ P.resultBank) 0 := resultType_decode_congr fun t _ ht => by
    have hm := hout_cov o t (by omega)
    simpa [P', dynamicProgramToStandard, adjustDynamicProgram, hz'out _ hm] using
      Nat.min_eq_left (Nat.le_sub_one_of_lt (hfit_y _ hm))
  exact (congrArg (Option.map _) hcongr).trans hdec

/-- Lift a standalone `DynamicCertificate P w₁` bidirectionally to width `w₂` (`2 ≤ w₂`,
`w₁ ≤ C * w₂`) over `bidirRegs r C` registers, packing `[0, S)` into
`[base, base + packedWords S w₁ w₂)`. -/
@[expose] def adjustDynamicCertificate {D : StateTransitionSpec.{u, 0, 0}} {r C base S w₁ w₂ : ℕ}
    {P : DynamicProgram D r} (cert : DynamicCertificate P w₁)
    (inRegs outRegs : List (Fin r)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (P.encode o i))
    (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
    (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (haccess : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ExecBoundedExact w₁ S P.code (P.prepare o x) y n) :
    DynamicCertificate
      (dynamicProgramToStandard (adjustDynamicProgram false C P inRegs outRegs)) w₂ where
  rep := bidirDynamicRep C base S w₁ w₂ cert.rep
  bounded hr := hr.1
  arguments_fit o hv _ hq := laneEncode_fit (hin_fit_w₂ o hv) hq
  execute o hr hv := by
    obtain ⟨hzb, x, hx, hrel⟩ := hr
    obtain ⟨y, s', a, n, hex, hstep, hdec, hrep'⟩ := cert.execute o hx hv
    obtain ⟨z', n', _, hrun, hdec', hz'b, hz'rel⟩ := dynamicStep_exec cert inRegs outRegs hw₂ hC
      hfit hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel hv hex hdec
    exact ⟨z', s', a, n', hrun.toExec, hstep, hdec', hz'b, y, hrep', hz'rel⟩

/-- Transport a native `DataStructure.Amortized` bound through `adjustDynamicCertificate`. -/
theorem adjustDynamicCertificate_amortized {D : StateTransitionSpec.{u, 0, 0}}
    {r C base S w₁ w₂ : ℕ} {P : DynamicProgram D r} {cert : DynamicCertificate P w₁}
    {inRegs outRegs : List (Fin r)} {hw₂ : 2 ≤ w₂} {hC : w₁ ≤ C * w₂}
    {hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂}
    {hin_cov : ∀ i, P.input i = true → i ∈ inRegs}
    {hin_only : ∀ i ∈ inRegs, P.input i = true}
    {hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (P.encode o i)}
    {hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs}
    {hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i)}
    {haccess : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ExecBoundedExact w₁ S P.code (P.prepare o x) y n}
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
    obtain ⟨z₀, n', hn', hrun, hdec', hz'b, hz'rel⟩ := dynamicStep_exec cert inRegs outRegs hw₂ hC
      hfit hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel hv hex hdec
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
theorem adjustDynamicCertificate_bound {D : StateTransitionSpec.{u, 0, 0}}
    {r C base S w₁ w₂ : ℕ} {P : DynamicProgram D r} {cert : DynamicCertificate P w₁}
    {inRegs outRegs : List (Fin r)} {hw₂ : 2 ≤ w₂} {hC : w₁ ≤ C * w₂}
    {hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂}
    {hin_cov : ∀ i, P.input i = true → i ∈ inRegs}
    {hin_only : ∀ i ∈ inRegs, P.input i = true}
    {hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (P.encode o i)}
    {hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs}
    {hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i)}
    {haccess : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ExecBoundedExact w₁ S P.code (P.prepare o x) y n}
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

/-- Compose bidirectional word-size adjustment with `RegisterReduce.reduceDynamicCertificate`,
yielding `physRegs inRegs.length outRegs.length = max 3 (1 + max k_in k_out)` physical registers
with a single persistent register `physBase`. -/
abbrev adjustAndReduceDynamicCertificate {D : StateTransitionSpec.{u, 0, 0}}
    {r C base S w₁ w₂ : ℕ} {P : DynamicProgram D r} (cert : DynamicCertificate P w₁)
    (subWidth : Bool) (inRegs outRegs : List (Fin r))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (P.encode o i))
    (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
    (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (haccess : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ExecBoundedExact w₁ S P.code (P.prepare o x) y n)
    (hlay : FitsLayout (bidirRegs r C) (targetWidth subWidth w₂) base 1 (bidirRegs r C + 1)
      (base + packedWords S w₁ w₂)) :=
  reduceDynamicCertificate
    (adjustDynamicCertificate cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂
      hout_cov hout_fit_w₂ haccess)
    subWidth (inRegs.map (lane r (3 * C))) (outRegs.map (lane r (3 * C)))
    (fun q hq => by
      dsimp only [adjustDynamicCertificate, dynamicProgramToStandard, adjustDynamicProgram,
        laneInput] at hq
      split_ifs at hq with h
      · exact List.mem_map.mpr ⟨⟨q.val - multiRegs r (3 * C), by omega⟩, hin_cov _ hq,
          Fin.ext (by dsimp [lane]; omega)⟩)
    (fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [dynamicProgramToStandard, adjustDynamicProgram] using hin_only i hi)
    (fun o t ht => List.mem_map.mpr ⟨P.resultBank t, hout_cov o t ht, rfl⟩)
    hlay
    (fun {s z} o {z' n'} hr hv hex' => by
      obtain ⟨hzb, x, hx, hrel⟩ := hr
      obtain ⟨y, _, _, n, hex, _, hdec, _⟩ := cert.execute o hx hv
      obtain ⟨z₀, n₀, _, hrun, _, _, _⟩ := dynamicStep_exec cert inRegs outRegs hw₂ hC hfit hin_cov
        hin_only hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel hv hex hdec
      obtain ⟨rfl, rfl⟩ := hex'.unique hrun.toExec
      exact hrun)

/-! ## §3. Fixed-memory deterministic `SubroutineCode` and `StateTransitionImpl` -/

/-- Build the compiled `initSetup` body for a fixed-memory deterministic adjusted subroutine. -/
def fixedInitSetup (isExact : Bool) (C w₁ w₂ srcBase space : ℕ) {r_ds k_init : ℕ}
    (baseReg frontierReg : Fin r_ds) (initParams : Fin k_init → Fin r_ds)
    (initSetup : Code (wordBasis isExact) r_ds) : Code .exact (bidirRegs r_ds C) :=
  .seq (fixedInitPrefix r_ds (3 * C) k_init w₁ srcBase space baseReg frontierReg initParams)
    (.seq (compileCode isExact C initSetup)
      (setFrontierFromBase r_ds (3 * C) (packedWords (space + srcBase) w₁ w₂)))

/-- Compile a fixed-memory `SubroutineCode (wordBasis isExact) r_ds k_init` onto `bidirRegs r_ds C`
registers over `Basis.exact`, packing `[0, space + srcBase)` tightly into
`packedWords (space + srcBase) w₁ w₂` words and initializing `w₁` once inside `initSetup`. -/
@[expose] def adjustSubroutineCode (isExact : Bool) (C w₁ w₂ srcBase space : ℕ) {r_ds k_init : ℕ}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (bidirRegs r_ds C) k_init where
  allocSpan := fixedAllocSpan r_ds (3 * C) (packedWords (space + srcBase) w₁ w₂)
  initSetup := fixedInitSetup isExact C w₁ w₂ srcBase space P.baseReg P.frontierReg P.initParams
    P.initSetup
  code := wrapBidirBody isExact C inRegs outRegs P.code
  frontierReg := subFrontierReg r_ds (3 * C)
  baseReg := subBaseReg r_ds (3 * C)
  initParams j := lane r_ds (3 * C) (P.initParams j)
  curReg := subCurReg r_ds (3 * C)
  zeroReg := subZeroReg r_ds (3 * C)
  oneReg := subOneReg r_ds (3 * C)
  incCur := addOp exactAdditiveSimExact (subCurReg r_ds (3 * C)) (subCurReg r_ds (3 * C))
    (subOneReg r_ds (3 * C))
  input := laneInput r_ds (3 * C) P.input
  output := lane r_ds (3 * C) P.output

/-- Bounded-access simulation of `initSetup` for `adjustStateTransition`. -/
theorem detSub_setup_execBounded {isExact : Bool} {C r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ srcBase params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_end : Fits w₂ (base + packedWords (cert.space + srcBase) w₁ w₂))
    (hparams_w₁ : ∀ j, Fits w₁ (params j)) (hcompat : InitParamsCompat P srcBase cert.space params)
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
  obtain ⟨u, xV, hpre, hub, hum, hru, hxVb, hxVb_r, hxVf_r, hxVp_r, hxVm⟩ :=
    fixedInitPrefix_exec P hw₂ hcap hw₁_fit hS_fit_w₁ hfit_end
      (base_ne_frontier_of_clear_nodup cert.clear_nodup) hparams_w₁ hcompat hx₂ hb₂ hpar₂ hz₂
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

/-- Bounded-access simulation of `code` for `adjustStateTransition`. -/
theorem detSub_step_execBounded {isExact : Bool} {C r_ds k_init base srcBase w₁ w₂ : ℕ}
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
  have hxIn_reg : ∀ i, P.input i = false → xIn.regs i = src.regs i := fun i hi =>
    updateFromLanes_of_not_mem fun hm => by simpa [hi] using hin_only i hm
  have hxIn_bdd : xIn.Bounded w₁ := ⟨fun i => by
    dsimp only [xIn, updateFromLanes]
    split_ifs with hi
    · exact hfit_in i hi
    · exact (cert.bounded hr.2.2).1 i, (cert.bounded hr.2.2).2⟩
  have hxIn_rep := cert.rep_supported hxIn_reg (fun _ _ => rfl) hxIn_bdd hr.2.2
  have hxIn_pot := cert.potential_supported hxIn_reg (fun _ _ => rfl) hr.2.2
  have hxIn_arg := laneArgMatch_update harg hin_cov src
  obtain ⟨y, s', a, n, hex, hstep, hdec, hrep', hmod, hpot⟩ := cert.step_exec o hxIn_rep hv hxIn_arg
  obtain ⟨z', ⟨n', hn', hrun⟩, hz'b, hz'rel, hz'out, hmod'⟩ := wrapBidirBody_execBounded hw₂ hC
    hfit_end inRegs outRegs hr.1 hr.2.1 hfit_in (hstep_acc o hxIn_rep hv hxIn_arg hex)
  have hdec_y : fixedDecode r_ds (3 * C) base S w₁ w₂ z' = y := fixedDecode_eq hz'rel fun k hk =>
    (hmod k (by simp only [Block.mem_footprint, Block.Owns]; omega)).trans
      (by simp [xIn, updateFromLanes, src, fixedDecode, show ¬k < S by omega])
  refine ⟨z', s', a, n', hrun, hstep,
    (laneDecode_eq hout_cov hz'out (hout_fit_w₂ o hxIn_rep hv hxIn_arg hex)).trans hdec,
    ⟨hz'b, hdec_y ▸ hz'rel, hdec_y ▸ hrep'⟩, hmod', ?_⟩
  have hF := Nat.mul_le_mul_left (detStepFactor C w₁ w₂ (maxConstBits P.code)) hpot
  simp only [Nat.mul_add] at hF
  rw [hdec_y, ← hxIn_pot]
  omega

/-- Lift a fixed-memory deterministic `StateTransitionImpl` bidirectionally from `w₁` to `w₂`
(`2 ≤ w₂`, `w₁ ≤ C * w₂`) over `Basis.exact`, with tight packed capacity
`packedWords (cert.space + srcBase) w₁ w₂` (definitionally `packedWords cert.space w₁ w₂` when
`srcBase = 0`). Use `.toStandard` to lift to `Basis.standard`. -/
@[expose] def adjustStateTransition {isExact : Bool} {C r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ srcBase params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_end : Fits w₂ (base + packedWords (cert.space + srcBase) w₁ w₂))
    (hparams_w₁ : ∀ j, Fits w₁ (params j)) (hcompat : InitParamsCompat P srcBase cert.space params)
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
  potential_supported {s _ _} hreg hmem _ := fixedPotential_supported (by omega) _ hreg hmem s
  clear_nodup := subClear_nodup r_ds (3 * C)
  params_not_clear := subParams_not_clear P.initParams
  incCur_eval := subIncCur_eval
  span_exec _ hfr hpar := fixedAllocSpan_exec P.initParams hfit_end hfr hpar
  setup_exec hx₂ hb₂ _ hpar₂ hz₂ :=
    let ⟨zOut, he, hfr, hrep, hpot, hmod⟩ := detSub_setup_execBounded cert inRegs outRegs hw₂ hC
      hw₁_fit hS_fit_w₁ hfit_end hparams_w₁ hcompat hsetup_acc hx₂ hb₂ hpar₂ hz₂
    ⟨zOut, he.toExecWithin, hfr, hrep, hpot, hmod⟩
  step_exec o hr hv harg :=
    let ⟨z', s', a, n', he, hstep, hdec, hrep, hmod, hpot⟩ := detSub_step_execBounded cert inRegs
      outRegs hw₂ hC hfit_end.le hin_cov hin_only hout_cov hout_fit_w₂ hstep_acc o hr hv harg
    ⟨z', s', a, n', he.toExec, hstep, hdec, hrep, hmod, hpot⟩

/-- Compose bidirectional word-size adjustment with `RegisterReduce.reduceStateTransitionBlock` on a
source-indexed `SubroutineLayout r_ds k_init r_phys`, collapsing persistent register state to the
single register `L.pBase` at target capacity
`packedWords (cert.space + srcBase) w₁ w₂ + (bidirRegs r_ds C + 1)`. -/
abbrev adjustAndReduceStateTransition {isExact : Bool}
    {C r_ds k_init r_phys base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ srcBase params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hw₁_fit : Fits w₂ w₁) (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_total : Fits w₂ (base + (packedWords (cert.space + srcBase) w₁ w₂ +
      (bidirRegs r_ds C + 1))))
    (hparams_w₁ : ∀ j, Fits w₁ (params j))
    (hpar_base : ∀ j, L.initPhys j = L.pBase → params j = base)
    (hcompat : InitParamsCompat P srcBase cert.space params)
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ∀ p ∈ L.outPairs, Fits w₂ (y.regs p.1))
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase →
      x₁.regs P.frontierReg = srcBase + cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk srcBase cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ (cert.space + srcBase) P.initSetup x₁ y n)
    (hstep_acc : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ExecBoundedExact w₁ (cert.space + srcBase) P.code x y n) :=
  let inRegs := L.inPairs.map Prod.snd
  let outRegs := L.outPairs.map Prod.fst
  let packed := packedWords (cert.space + srcBase) w₁ w₂
  let hfit_end : Fits w₂ (base + packed) := hfit_total.of_le (by omega)
  let hin_cov' : ∀ i, P.input i = true → i ∈ inRegs := fun i hi =>
    let ⟨p, hp, hpe⟩ := hin_cov i hi; hpe ▸ List.mem_map_of_mem hp
  let hin_only' : ∀ i ∈ inRegs, P.input i = true := fun _ hi =>
    let ⟨p, hp, hpe⟩ := List.mem_map.mp hi; hpe ▸ hin_only p hp
  let hout_cov' : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂ := fun o _ _ h =>
    hout_cov o _ _ fun p hp => h p.1 (List.mem_map_of_mem hp)
  let hout_fit' : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i) :=
    fun {_ _} o {_ _} hr hv ha he _ hi =>
      let ⟨p, hp, hpe⟩ := List.mem_map.mp hi
      hpe ▸ hout_fit_w₂ o hr hv ha he p hp
  reduceStateTransitionBlock exactAdditiveSimExact arity_le_two_exact
    (adjustStateTransition cert inRegs outRegs hw₂ hC hw₁_fit hS_fit_w₁ hfit_end hparams_w₁ hcompat
      hin_cov' hin_only' hin_fit_w₂ hout_cov' hout_fit' hsetup_acc hstep_acc)
    (liftSubroutineLayout (3 * C) L) (fixedAllocSpanPhys (liftSubroutineLayout (3 * C) L) packed)
    (fun o rv hrv =>
      have hi_eq : ∀ i, P.input i = true → rv (lane r_ds (3 * C) i) = cert.encode o i := fun i hi =>
        let ⟨p, hp, hpe⟩ := hin_cov i hi
        hpe ▸ (hrv (p.1, lane r_ds (3 * C) p.2) (List.mem_map_of_mem hp)).trans
          (by simp [adjustStateTransition])
      ⟨fun r' hr' => (show r' = fun i => if P.input i then cert.encode o i else r' i from
          funext fun i => by cases hi : P.input i <;> simp [hi, hr', hi_eq]) ▸
          cert.encode_matches o r',
        fun i hi => Or.inr (hi_eq i hi)⟩)
    (fun _ hp => let ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      by simpa [← hqe, adjustSubroutineCode] using hin_only q hq)
    (fun o _ _ h => hout_cov o _ _ fun p hp => by
      have hm : p.1 ∈ outRegs := List.mem_map_of_mem hp
      simpa [hm] using h (lane r_ds (3 * C) p.1, p.2) (List.mem_map_of_mem hp))
    (subInitParamsCompat hcompat rfl rfl rfl)
    hfit_total
    (fun _ hfr hpar => fixedAllocSpanPhys_exec (liftSubroutineLayout (3 * C) L) hfit_end hpar_base
      hfr hpar)
    (fun hx₂ hb₂ _ hpar₂ hz₂ hex => by
      obtain ⟨_, ⟨_, _, hrun⟩, _, _, _, _⟩ := detSub_setup_execBounded cert inRegs outRegs hw₂ hC
        hw₁_fit hS_fit_w₁ hfit_end hparams_w₁ hcompat hsetup_acc hx₂ hb₂ hpar₂ hz₂
      obtain ⟨rfl, rfl⟩ := hex.unique hrun.toExec
      exact hrun)
    (fun {_ _} o {_ _} hr hv harg hex => by
      obtain ⟨_, _, _, _, hrun, _, _, _, _, _⟩ := detSub_step_execBounded cert inRegs outRegs hw₂ hC
        hfit_end.le hin_cov' hin_only' hout_cov' hout_fit' hstep_acc o hr hv harg
      obtain ⟨rfl, rfl⟩ := hex.unique hrun.toExec
      exact hrun)

end Cslib.DataStructure.WordRAM.WordSize

end
