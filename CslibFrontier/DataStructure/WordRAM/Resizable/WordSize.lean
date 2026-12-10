/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Standalone
public import CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable
public import CslibFrontier.DataStructure.WordRAM.WordSize
public import CslibFrontier.DataStructure.WordRAM.WordSizeRand
public import CslibFrontier.DataStructure.WordRAM.Resizable.StateTransition
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.StateTransition
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.ObliviousSequence
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.SuppCases

/-!
# Resizable Word RAM Data-Structure Word-Size Adjustment

Bidirectional word-size adjustment wrappers for data structures on the word-granular **Resizable
Word RAM** (`Cslib.WordRAM.Resizable`), mapping source word width `w₁` to any target width `w₂`
with `2 ≤ w₂` and `w₁ ≤ C * w₂` while tightly packing every logical prefix `[0, S)` into
`packedWords S w₁ w₂ = (S * w₁ + w₂ - 1) / w₂` contiguous `w₂`-bit words starting at `base`
(zero trailing slack words beyond ceiling division) and preserving caller memory `[0, base)`.

1. **Deterministic subroutines and state-transition implementations (`adjustRSubroutineCode`,
   `adjustRStateTransition`):** wraps rand-free `Resizable.SubroutineCode (wordBasis isExact) r_ds`
   and `Resizable.StateTransitionImpl` (starting at `srcBase = 0`) using `compileRCode` onto
   `rBidirRegs r_ds C = bidirRegs r_ds C + 3` registers over `Basis.exact` (compose with
   `Resizable.StateTransitionImpl.toStandard` for `Basis.standard`). Persistent multi-limb state,
   `base`, `w₁`, and the logical frontier stay in the dedicated multi-limb slots, caller-facing
   single-word initialization parameters, inputs, and outputs reuse the upper `r_ds` bidirectional
   lanes, and non-kept registers are zeroed after unpacking `outRegs` so demonic `.grow` residue
   never violates the unique post-state contract `RDemonicExec ... (· = y)`. Per-step dilation
   depends on `C` and `rMaxConstBits`, and per-call overhead depends on `r_ds`, `C`,
   `inRegs.length`, and `outRegs.length` (plus `Nat.log 2 base` and `Nat.log 2 w₁` in `initCode`).
2. **Randomized adaptive-adversary flat-program lifting (`adjustRRandStateTransition_seq_program`,
   `adjustRObliviousSequence_seq_program`):** raw adversary-independent `ExecRCodeDist` cannot hold
   in general for `compileRCodeRand` across `.grow` because newly grown adversary-chosen words can
   survive in dead scratch registers. Instead, this module lifts multi-operation executions of
   `Resizable.Randomized.StateTransitionImpl` and `Resizable.Randomized.ObliviousSequenceImpl`
   directly to the compiled flat `RProgram`s produced by `compileRCodeRand isExact C a` under
   arbitrary adaptive growth adversaries, preserving exact limiting halting probabilities modulo
   `rBidirHaltedFiber`, caller memory `[0, base)`, tight resting and peak frontiers
   `base + packedWords S w₁ w₂`, seed-marginal bounds, `S.Contract ops`, and width-uniform expected
   step dilation (with factors depending on `C`, `a`, `r_ds`, and `rMaxConstBits`).

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rDetStepFactor`,
  `Cslib.DataStructure.WordRAM.Resizable.WordSize.rDetBodyOverhead`,
  `Cslib.DataStructure.WordRAM.Resizable.WordSize.rDetInitOverhead`: step dilation and additive
  overhead constants for deterministic resizable wrapping.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.adjustRSubroutineCode`,
  `Cslib.DataStructure.WordRAM.Resizable.WordSize.adjustRStateTransition`: deterministic
  bidirectional word-size wrapper for `Resizable.SubroutineCode` and
  `Resizable.StateTransitionImpl`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rRandStepFactor`,
  `Cslib.DataStructure.WordRAM.Resizable.WordSize.rRandBodyOverhead`,
  `Cslib.DataStructure.WordRAM.Resizable.WordSize.FiberExecRProgramDist`,
  `Cslib.DataStructure.WordRAM.Resizable.WordSize.FiberStateSteps`,
  `Cslib.DataStructure.WordRAM.Resizable.WordSize.FiberOblivSteps`: adaptive-adversary flat
  `RProgram` execution predicates modulo `rBidirHaltedFiber`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rInitMultiData`,
  `Cslib.DataStructure.WordRAM.Resizable.WordSize.rPrepareMulti`,
  `Cslib.DataStructure.WordRAM.Resizable.WordSize.rRandDecode`: multi-limb state initialization,
  operation-input preparation, and decoding helpers for `rRandBidirRegs`.

## Main results

* `Cslib.DataStructure.WordRAM.Resizable.WordSize.packedMem_unique`: uniqueness of active packed
  backing words under `PackedMem`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rInitMultiData_rel`: initial `RMultiRel` witness
  for `rInitMultiData`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.adjustRRandStateTransition_seq_program`:
  end-to-end adaptive-adversary flat-`RProgram` sequence lifting for
  `Resizable.Randomized.StateTransitionImpl`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.adjustRObliviousSequence_seq_program`:
  end-to-end adaptive-adversary flat-`RProgram` sequence lifting for
  `Resizable.Randomized.ObliviousSequenceImpl`, preserving `S.Contract ops`.
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.Resizable.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Multiword Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.WordRAM.WordSize
open Cslib.DataStructure.WordRAM.Resizable Cslib.DataStructure.SeedCoupled

universe u v z

/-! ## Shared Register Layout, Decoding, and Packed-Memory Uniqueness -/

/-- Persistent register holding the packed suffix base address `base` in `rBidirRegs r cap`. -/
abbrev rBaseReg (r cap : ℕ) : Fin (rBidirRegs r cap) :=
  Fin.castAdd 3 (Fin.castAdd r (multiBaseReg r (3 * cap)))

/-- Persistent register holding the logical source width `w₁` in `rBidirRegs r cap`. -/
abbrev rWidthReg (r cap : ℕ) : Fin (rBidirRegs r cap) :=
  Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r (3 * cap)))

/-- Persistent register holding the logical word frontier `S` in `rBidirRegs r cap`. -/
abbrev rSizeReg (r cap : ℕ) : Fin (rBidirRegs r cap) :=
  ⟨bidirRegs r cap, by dsimp [rBidirRegs]; omega⟩

/-- Caller-facing single-word lane corresponding to source register `i : Fin r`. -/
abbrev rLane (r cap : ℕ) (i : Fin r) : Fin (rBidirRegs r cap) :=
  Fin.castAdd 3 (lane r (3 * cap) i)

/-- Embedding of source register indices into caller-facing single-word lanes. -/
@[expose] def rLaneEmb (r cap : ℕ) : Fin r ↪ Fin (rBidirRegs r cap) where
  toFun := rLane r cap
  inj' _ _ h := Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp [rLane, lane] at hv
    omega)

private theorem rBidirMultiMap_castAdd (r cap : ℕ) (j : Fin (multiRegs r (3 * cap))) :
    rBidirMultiMap r cap (Fin.castAdd 1 j) = Fin.castAdd 3 (Fin.castAdd r j) := by
  apply Fin.ext
  simp [rBidirMultiMap, j.isLt]

private theorem rBidirMultiMap_size (r cap : ℕ) :
    rBidirMultiMap r cap (rMultiSizeReg r (3 * cap)) = rSizeReg r cap := by
  apply Fin.ext
  dsimp [rBidirMultiMap, rMultiSizeReg, rSizeReg, bidirRegs]
  split_ifs
  · omega
  · rfl

private theorem two_pow_le_radix_three_mul {w₁ w₂ cap : ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : w₁ ≤ cap * w₂) : 2 ^ w₁ ≤ radix w₂ ^ (3 * cap) := by
  dsimp only [radix]
  rw [← Nat.pow_mul]
  have hw : w₂ ≤ 3 * (w₂ / 2) := by omega
  exact Nat.pow_le_pow_right (by omega) (by nlinarith)

private theorem packedMem_zero_prefix (base w₁ w₂ : ℕ) (src mem : ℕ → ℕ) :
    PackedMem base 0 w₁ w₂ src mem where
  read_eq _ hi := absurd hi (Nat.not_lt_zero _)
  mem_lt _ hlo hhi := by
    rw [packedWords_zero] at hhi
    omega
  trailing _ _ hhi := by
    rw [packedWords_zero] at hhi
    omega

/-- Two `PackedMem` representations of the same active slice agree word-for-word on
`[base, base + packedWords S w₁ w₂)`. -/
theorem packedMem_unique {base S w₁ w₂ : ℕ} {src m₁ m₂ : ℕ → ℕ} (hw₂ : 0 < w₂)
    (h₁ : PackedMem base S w₁ w₂ src m₁) (h₂ : PackedMem base S w₁ w₂ src m₂)
    {a : ℕ} (hlo : base ≤ a) (hhi : a < base + packedWords S w₁ w₂) : m₁ a = m₂ a := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < w₂
  · have hpos_lt : (a - base) * w₂ + b < packedWords S w₁ w₂ * w₂ := by
      calc (a - base) * w₂ + b < (a - base) * w₂ + w₂ := Nat.add_lt_add_left hb _
        _ = (a - base + 1) * w₂ := (Nat.succ_mul _ _).symm
        _ ≤ packedWords S w₁ w₂ * w₂ := Nat.mul_le_mul_right w₂ (by omega)
    have hdiv : ((a - base) * w₂ + b) / w₂ = a - base := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hw₂, Nat.div_eq_of_lt hb,
        Nat.zero_add]
    have hmod : ((a - base) * w₂ + b) % w₂ = b := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hr : ∀ m, readBit base w₂ m ((a - base) * w₂ + b) = (m a).testBit b := fun m => by
      rw [readBit_eq_testBit hw₂, hdiv, hmod, Nat.add_sub_cancel' hlo]
    rw [← hr m₁, ← hr m₂]
    by_cases hp : (a - base) * w₂ + b < S * w₁
    · have hw₁ : 0 < w₁ := by
        rcases Nat.eq_zero_or_pos w₁ with rfl | h
        · simp at hp
        · exact h
      have hi : ((a - base) * w₂ + b) / w₁ < S :=
        Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hp)
      have hk : ((a - base) * w₂ + b) % w₁ < w₁ := Nat.mod_lt _ hw₁
      have heq : ((a - base) * w₂ + b) / w₁ * w₁ + ((a - base) * w₂ + b) % w₁ =
          (a - base) * w₂ + b := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod _ _
      have htb : ∀ m, readBit base w₂ m ((a - base) * w₂ + b) =
          (readWord base w₁ w₂ m (((a - base) * w₂ + b) / w₁)).testBit
            (((a - base) * w₂ + b) % w₁) := fun m => by
        simp only [testBit_readWord, hk, heq, decide_true, Bool.true_and]
      rw [htb m₁, htb m₂, h₁.read_eq _ hi, h₂.read_eq _ hi]
    · rw [h₁.trailing _ (Nat.not_lt.mp hp) hpos_lt, h₂.trailing _ (Nat.not_lt.mp hp) hpos_lt]
  · have hpow : 2 ^ w₂ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (h₁.mem_lt a hlo hhi) hpow),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (h₂.mem_lt a hlo hhi) hpow)]

/-- Decode the logical resizable machine state stored in the multi-limb registers, logical frontier
register `rSizeReg r cap`, and packed suffix `[base, base + packedWords S w₁ w₂)`. -/
@[expose] def rDecode (r cap base w₁ w₂ : ℕ) (z : RData (rBidirRegs r cap)) : RData r where
  regs i := value (radix w₂) (z.toData.comap (Fin.castAdd 3 ∘ Fin.castAdd r))
    (multiLimbList r (3 * cap) i)
  mem k := if k < z.regs (rSizeReg r cap) then readWord base w₁ w₂ z.mem k else 0
  frontier := z.regs (rSizeReg r cap)

private theorem rData_comap_castAdd (r cap : ℕ) (z : RData (rBidirRegs r cap)) :
    (z.comap (rBidirMultiMap r cap)).toData.comap (Fin.castAdd 1) =
      z.toData.comap (Fin.castAdd 3 ∘ Fin.castAdd r) := by
  cases z
  ext j
  · exact congrArg _ (rBidirMultiMap_castAdd r cap j)
  · rfl

private theorem rDecode_eq {r cap base w₁ w₂ : ℕ} {src : RData r} {z : RData (rBidirRegs r cap)}
    (hrel : RMultiRel r (3 * cap) base w₁ w₂ src (z.comap (rBidirMultiMap r cap))) :
    rDecode r cap base w₁ w₂ z = src := by
  have hsz : z.regs (rSizeReg r cap) = src.frontier := by
    have h := hrel.size_eq
    simpa only [RData.comap, Function.comp_apply, rBidirMultiMap_size] using h
  have hd := hrel.data_rel
  rw [rData_comap_castAdd] at hd
  cases src with
  | mk sregs smem sfr =>
    simp only [rDecode, hsz]
    congr 1
    · funext i
      exact hd.reg_eq i
    · funext k
      split_ifs with hk
      · exact hd.packed.read_eq k hk
      · exact (hrel.src_bounded.zero_above (by dsimp; omega)).symm

private theorem rDecode_congr {r cap base w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    {z z' : RData (rBidirRegs r cap)}
    (hlow : ∀ j : Fin (multiRegs r (3 * cap)),
      z'.regs (Fin.castAdd 3 (Fin.castAdd r j)) = z.regs (Fin.castAdd 3 (Fin.castAdd r j)))
    (hsz : z'.regs (rSizeReg r cap) = z.regs (rSizeReg r cap))
    (hmem : ∀ a, base ≤ a → a < base + packedWords (z.regs (rSizeReg r cap)) w₁ w₂ →
      z'.mem a = z.mem a) :
    rDecode r cap base w₁ w₂ z' = rDecode r cap base w₁ w₂ z := by
  simp only [rDecode, hsz]
  congr 1
  · funext i
    exact value_congr fun j _ => hlow j
  · funext k
    split_ifs with hk
    · exact readWord_congr hw₂ hmem hk
    · rfl

private theorem rMultiRel_frame_low {r cap base w₁ w₂ : ℕ} {src : RData r}
    {z z' : RData (rBidirRegs r cap)}
    (hrel : RMultiRel r (3 * cap) base w₁ w₂ src (z.comap (rBidirMultiMap r cap)))
    (hz'b : z'.Bounded w₂)
    (hlow : ∀ j : Fin (multiRegs r (3 * cap)), j.val < r * (3 * cap) + 2 →
      z'.regs (Fin.castAdd 3 (Fin.castAdd r j)) = z.regs (Fin.castAdd 3 (Fin.castAdd r j)))
    (hsz : z'.regs (rSizeReg r cap) = z.regs (rSizeReg r cap))
    (hfr : z'.frontier = z.frontier) (hmem : z'.mem = z.mem) :
    RMultiRel r (3 * cap) base w₁ w₂ src (z'.comap (rBidirMultiMap r cap)) := by
  have hd := hrel.data_rel
  rw [rData_comap_castAdd] at hd
  refine ⟨hrel.src_bounded, hz'b.comap _, ?_, hfr.trans hrel.frontier_eq, ?_⟩
  · rw [rData_comap_castAdd]
    exact multiRel_frame_low hd (hz'b.1.comap _) hlow hmem
  · simpa only [RData.comap, Function.comp_apply, rBidirMultiMap_size, hsz] using hrel.size_eq

private theorem rMultiRel_congr_mem {r cap base w₁ w₂ : ℕ} (hw₂ : 0 < w₂) {src : RData r}
    {z z' : RData (rBidirRegs r cap)}
    (hrel : RMultiRel r (3 * cap) base w₁ w₂ src (z.comap (rBidirMultiMap r cap)))
    (hz'b : z'.Bounded w₂)
    (hlow : ∀ j : Fin (multiRegs r (3 * cap)),
      z'.regs (Fin.castAdd 3 (Fin.castAdd r j)) = z.regs (Fin.castAdd 3 (Fin.castAdd r j)))
    (hsz : z'.regs (rSizeReg r cap) = z.regs (rSizeReg r cap))
    (hfr : z'.frontier = z.frontier)
    (hmem : ∀ a, base ≤ a → a < base + packedWords src.frontier w₁ w₂ → z'.mem a = z.mem a) :
    RMultiRel r (3 * cap) base w₁ w₂ src (z'.comap (rBidirMultiMap r cap)) := by
  have hd := hrel.data_rel
  rw [rData_comap_castAdd] at hd
  refine ⟨hrel.src_bounded, hz'b.comap _, ?_, hfr.trans hrel.frontier_eq, ?_⟩
  · rw [rData_comap_castAdd]
    refine ⟨hz'b.1.comap _, hd.src_regs_lt, (hlow _).trans hd.base_eq,
      (hlow _).trans hd.width_eq, fun i j hj => ?_,
      fun i => (value_congr fun j _ => hlow j).trans (hd.reg_eq i),
      hd.packed.congr hw₂ fun a hlo hhi => (hmem a hlo hhi).symm⟩
    simpa only [Data.comap_regs, Function.comp_apply, RData.toData_regs, hlow j] using
      hd.limbs_bounded i j hj
  · simpa only [RData.comap, Function.comp_apply, rBidirMultiMap_size, hsz] using hrel.size_eq

/-! ## Section 1: Deterministic Resizable `SubroutineCode` and `StateTransitionImpl` -/

/-- Per-source-step instruction dilation of deterministic `compileRCode`. -/
abbrev rDetStepFactor (C w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then rSingleStepFactor else multiStepFactor C maxBits

/-- Per-call runtime-dispatch, lane I/O, and canonical register-clearing overhead of
`adjustRSubroutineCode`. -/
abbrev rDetBodyOverhead (r C w₁ w₂ k_in k_out : ℕ) : ℕ :=
  (if w₁ ≤ w₂ then r * (13 * (3 * C) + 25) + 3 else 2) +
    ioOverhead (3 * C) k_in k_out + rBidirRegs r C

/-- Instruction count of the initialization setup prefix writing `base`, `w₁`, logical frontier `0`,
and packed `initParams`. -/
abbrev rDetInitPrefixSteps (r C k_init base w₁ : ℕ) : ℕ :=
  r * (3 * C) + 3 * (Nat.log 2 base + 1) + 3 * (Nat.log 2 w₁ + 1) + 1 + packSteps (3 * C) k_init

/-- Additive initialization instruction overhead of `adjustRSubroutineCode`. -/
abbrev rDetInitOverhead (r C k_init base w₁ w₂ : ℕ) : ℕ :=
  rDetInitPrefixSteps r C k_init base w₁ +
    (if w₁ ≤ w₂ then r * (13 * (3 * C) + 25) + 3 else 2) + rBidirRegs r C

private def liftBidirR {r C : ℕ} (c : Code .exact (bidirRegs r C)) :
    RCode .exact (rBidirRegs r C) :=
  RCode.ofCode (c.rename (Fin.castAdd 3))

private theorem liftBidirR_exec {r C w₂ L_peak T : ℕ} {c : Code .exact (bidirRegs r C)}
    {x : RData (rBidirRegs r C)} {y : Data (bidirRegs r C)}
    (hL : x.frontier ≤ L_peak) (hc : IsRegOnlyCode c)
    (hx : ExecWithin w₂ c (x.toData.comap (Fin.castAdd 3)) y T) :
    RDemonicExec w₂ L_peak (liftBidirR c) x T
      (· = ⟨(y.extend (Fin.castAdd 3) x.toData).regs, y.mem, x.frontier⟩) :=
  RDemonicExec.of_execWithin_regOnly hL (isRegOnlyCode_rename _ _ hc)
    (hx.rename (Fin.castAdd_injective (bidirRegs r C) 3))

private theorem evalResizable_fr {B : Basis} {r w : ℕ} {o : Op B r} {x y : RData r}
    (h : evalResizable w o x = some y) : y.frontier = x.frontier := by
  cases o with
  | const d v =>
    simp only [evalResizable, RData.put] at h
    split_ifs at h
    cases h
    rfl
  | copy d s =>
    simp only [evalResizable] at h
    cases h
    rfl
  | alu f d args =>
    simp only [evalResizable, Bind.bind, Option.bind] at h
    cases hi : B.interp w f (x.regs ∘ args) with
    | none => rw [hi] at h; cases h
    | some v =>
      rw [hi] at h
      simp only [RData.put] at h
      split_ifs at h
      cases h
      rfl
  | load d a | store a s =>
    simp only [evalResizable] at h
    split_ifs at h
    cases h
    rfl

private theorem rdemonicExec_post_frontier_le {B : Basis} {r w L_peak T : ℕ} {c : RCode B r}
    {x : RData r} {P : RData r → Prop} (h : RDemonicExec w L_peak c x T P) :
    RDemonicExec w L_peak c x T fun y => P y ∧ y.frontier ≤ L_peak := by
  induction h with
  | skip hL hp => exact .skip hL ⟨hp, hL⟩
  | op hL he hp => exact .op hL he ⟨hp, (evalResizable_fr he).le.trans hL⟩
  | grow hL hf hp => exact .grow hL hf fun m hm => ⟨hp m hm, hL⟩
  | shrink hL hk hp => exact .shrink hL hk ⟨hp, Nat.le_trans (Nat.sub_le _ _) hL⟩
  | rand hL hf hp => exact .rand hL hf fun v hv => ⟨hp v hv, hL⟩
  | seq _ _ ih₁ ih₂ => exact ih₁.seq fun y ⟨hy, _⟩ => ih₂ y hy
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hL hc hp => exact .loop_exit hL hc ⟨hp, hL⟩
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb fun y ⟨hy, _⟩ => ihl y hy
  | loopUntil_exit hL hc hp => exact .loopUntil_exit hL hc ⟨hp, hL⟩
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter hc ihb fun y ⟨hy, _⟩ => ihl y hy
  | mono _ hT hPQ ih => exact .mono ih hT fun y ⟨hp, hf⟩ => ⟨hPQ y hp, hf⟩

private def clearRegsR {n : ℕ} : List (Fin n) → RCode .exact n
  | [] => .skip
  | q :: qs => .seq (clearRegsR qs) (.op (.const q 0))

private theorem clearRegsR_exec {n w₂ L_peak : ℕ} (qs : List (Fin n)) (x : RData n)
    (hL : x.frontier ≤ L_peak) :
    RDemonicExec w₂ L_peak (clearRegsR qs) x qs.length
      (· = ⟨fun q => if q ∈ qs then 0 else x.regs q, x.mem, x.frontier⟩) := by
  induction qs with
  | nil => exact .skip hL rfl
  | cons q qs ih =>
    refine (ih.seq_eq (RDemonicExec.const hL (fits_zero w₂))).mono (by simp) fun z hz => ?_
    subst hz
    simp only [RData.set, RData.mk.injEq, and_true]
    funext i
    by_cases hi : i = q
    · subst hi
      simp
    · simp [hi]

private def isKeptR (r C : ℕ) (outRegs : List (Fin r)) (q : Fin (rBidirRegs r C)) : Bool :=
  decide (q.val < r * (3 * C) + 2 ∨ q.val = bidirRegs r C ∨ ∃ i ∈ outRegs, rLane r C i = q)

private def nonKeptRegsR (r C : ℕ) (outRegs : List (Fin r)) : List (Fin (rBidirRegs r C)) :=
  (List.finRange (rBidirRegs r C)).filter fun q => !isKeptR r C outRegs q

private theorem mem_nonKeptRegsR_iff (r C : ℕ) (outRegs : List (Fin r))
    (q : Fin (rBidirRegs r C)) :
    q ∈ nonKeptRegsR r C outRegs ↔ isKeptR r C outRegs q = false := by
  simp [nonKeptRegsR]

private theorem length_nonKeptRegsR_le (r C : ℕ) (outRegs : List (Fin r)) :
    (nonKeptRegsR r C outRegs).length ≤ rBidirRegs r C :=
  (List.length_filter_le _ _).trans (by simp)

private def canonicalRData (r C base w₁ w₂ : ℕ) (outRegs : List (Fin r))
    (bgMem : ℕ → ℕ) (src : RData r) : RData (rBidirRegs r C) where
  regs q :=
    if h : q.val < r * (3 * C) then
      let i : Fin r := ⟨q.val / (3 * C), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      (src.regs i / radix w₂ ^ (q.val % (3 * C))) % radix w₂
    else if q.val = r * (3 * C) then base
    else if q.val = r * (3 * C) + 1 then w₁
    else if q.val = bidirRegs r C then src.frontier
    else if h₂ : multiRegs r (3 * C) ≤ q.val ∧ q.val < bidirRegs r C then
      let i : Fin r := ⟨q.val - multiRegs r (3 * C), by dsimp [bidirRegs] at h₂; omega⟩
      if i ∈ outRegs then min (src.regs i) (2 ^ w₂ - 1) else 0
    else 0
  mem a :=
    if a < base + packedWords src.frontier w₁ w₂ then
      packMemPrefix base src.frontier w₁ w₂ src.mem bgMem src.frontier a
    else 0
  frontier := base + packedWords src.frontier w₁ w₂

private theorem packMemPrefix_spec (base S w₁ w₂ : ℕ) (hw₂ : 2 ≤ w₂)
    {srcMem bgMem : ℕ → ℕ} (hsrc : ∀ i < S, Fits w₁ (srcMem i))
    (hbg : ∀ a < base, Fits w₂ (bgMem a)) :
    PackedMem base S w₁ w₂ (fun i => if i < S then srcMem i else 0)
        (packMemPrefix base S w₁ w₂ srcMem (fun a => if a < base then bgMem a else 0) S) ∧
      ∀ a < base,
        packMemPrefix base S w₁ w₂ srcMem (fun a => if a < base then bgMem a else 0) S a =
          bgMem a := by
  let bg := fun a => if a < base then bgMem a else 0
  have hbg_all : ∀ a, Fits w₂ (bg a) := fun a => by
    dsimp only [bg]
    split_ifs with ha
    · exact hbg a ha
    · exact fits_zero w₂
  have haux : ∀ k ≤ S,
      PackedMem base S w₁ w₂ (fun i => if i < k then srcMem i else 0)
          (packMemPrefix base S w₁ w₂ srcMem bg k) ∧
        (∀ a, Fits w₂ (packMemPrefix base S w₁ w₂ srcMem bg k a)) ∧
        ∀ a < base, packMemPrefix base S w₁ w₂ srcMem bg k a = bgMem a := fun k => by
    induction k with
    | zero =>
      intro _
      refine ⟨⟨fun i _ => Nat.eq_of_testBit_eq fun b => by
          by_cases hb : b < w₁
          · simp [testBit_readWord, hb, readBit_eq_testBit (by omega : 0 < w₂), packMemPrefix, bg]
          · simp [testBit_readWord, hb],
        fun a hlo hhi => ?_, fun bit _ hhi => ?_⟩,
        fun a => by
          dsimp [packMemPrefix]
          split_ifs
          · exact fits_zero w₂
          · exact hbg_all a,
        fun a ha => by simp [packMemPrefix, bg, ha]⟩
      · simp [packMemPrefix, bg, Nat.not_lt.mpr hlo]
      · rw [readBit_eq_testBit (by omega)]
        simp [packMemPrefix, bg]
    | succ k ih =>
      intro hk
      obtain ⟨hp, hb, hpre⟩ := ih (by omega)
      have hupd : Function.update (fun i => if i < k then srcMem i else 0) k (srcMem k) =
          fun i => if i < k + 1 then srcMem i else 0 := funext fun i => by
        by_cases hik : i = k
        · subst hik
          simp
        · rw [Function.update_of_ne hik]
          split_ifs
          · rfl
          · omega
          · omega
          · rfl
      refine ⟨hupd ▸ hp.write (by omega) hk (hsrc k hk),
        fun a => writeWord_lt_two_pow (by omega) k (srcMem k) (hb a),
        fun a ha => (writeWord_outside (by omega) _ hk _ (Or.inl ha)).trans (hpre a ha)⟩
  obtain ⟨hp, _, hpre⟩ := haux S le_rfl
  exact ⟨hp, hpre⟩

private theorem eq_canonicalRData {r C base w₁ w₂ : ℕ} {outRegs : List (Fin r)}
    {bgMem : ℕ → ℕ} {src : RData r} {y : RData (rBidirRegs r C)} (hw₂ : 2 ≤ w₂)
    (hyb : y.Bounded w₂)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (y.comap (rBidirMultiMap r C)))
    (hbg : ∀ a < base, y.mem a = bgMem a)
    (hout : ∀ i ∈ outRegs, y.regs (rLane r C i) = min (src.regs i) (2 ^ w₂ - 1))
    (hclr : ∀ q, isKeptR r C outRegs q = false → y.regs q = 0) :
    y = canonicalRData r C base w₁ w₂ outRegs (fun a => if a < base then bgMem a else 0) src := by
  have hd := hrel.data_rel
  rw [rData_comap_castAdd] at hd
  have hbg_fit : ∀ a < base, Fits w₂ (bgMem a) := fun a ha => hbg a ha ▸ hyb.mem_fits a
  obtain ⟨hpm, hpre⟩ := packMemPrefix_spec base src.frontier w₁ w₂ hw₂
    (fun i _ => hrel.src_bounded.mem_fits i) hbg_fit
  cases y with
  | mk yregs ymem yfr =>
    have hfr : yfr = base + packedWords src.frontier w₁ w₂ := hrel.frontier_eq
    subst hfr
    simp only [canonicalRData]
    congr 1
    · funext q
      by_cases h1 : q.val < r * (3 * C)
      · have hd_pos : 0 < 3 * C := by
          rcases Nat.eq_zero_or_pos (3 * C) with h0 | hpos
          · simp [h0] at h1
          · exact hpos
        let i : Fin r := ⟨q.val / (3 * C), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        let k : Fin (3 * C) := ⟨q.val % (3 * C), Nat.mod_lt _ hd_pos⟩
        have hq_eq : Fin.castAdd 3 (Fin.castAdd r (multiLimb r (3 * C) i k)) = q := by
          apply Fin.ext
          dsimp [multiLimb, i, k]
          rw [Nat.mul_comm]
          exact Nat.div_add_mod _ _
        have hget := getElem_eq_div_mod_of_ofDigits (β := radix w₂)
          (ds := (multiLimbList r (3 * C) i).map (fun j => yregs (Fin.castAdd 3 (Fin.castAdd r j))))
          (k := k.val) (fun x hx => by
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
            exact hd.limbs_bounded i j hj) (by simp [multiLimbList])
        have hreg := hd.reg_eq i
        simp only [value, multiLimbList, List.map_ofFn] at hreg hget
        simp only [List.getElem_ofFn, k] at hget
        dsimp only [Data.comap, Function.comp_def, RData.toData] at hreg hget
        simp only [h1, ↓reduceDIte]
        conv_lhs => rw [← hq_eq]
        exact hget.trans (by rw [hreg])
      · by_cases h2 : q.val = r * (3 * C)
        · have hq : q = rBaseReg r C := Fin.ext (by simpa [rBaseReg, multiBaseReg] using h2)
          rw [dite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_left_iff.mpr (fun h => absurd h2 h)]
          exact (congrArg yregs hq).trans (by simpa [rBaseReg] using hd.base_eq)
        · by_cases h3 : q.val = r * (3 * C) + 1
          · have hq : q = rWidthReg r C := Fin.ext (by simpa [rWidthReg, multiWidthReg] using h3)
            rw [dite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd h h2),
              ite_eq_left_iff.mpr (fun h => absurd h3 h)]
            exact (congrArg yregs hq).trans (by simpa [rWidthReg] using hd.width_eq)
          · by_cases h4 : q.val = bidirRegs r C
            · have hq : q = rSizeReg r C := Fin.ext (by simpa [rSizeReg] using h4)
              have hsz := hrel.size_eq
              simp only [RData.comap, Function.comp_apply, rBidirMultiMap_size] at hsz
              rw [dite_eq_right_iff.mpr (fun h => absurd h h1),
                ite_eq_right_iff.mpr (fun h => absurd h h2),
                ite_eq_right_iff.mpr (fun h => absurd h h3),
                ite_eq_left_iff.mpr (fun h => absurd h4 h)]
              exact (congrArg yregs hq).trans hsz
            · by_cases h5 : multiRegs r (3 * C) ≤ q.val ∧ q.val < bidirRegs r C
              · let i : Fin r := ⟨q.val - multiRegs r (3 * C), by dsimp [bidirRegs] at h5; omega⟩
                have hq : rLane r C i = q := Fin.ext (by dsimp [rLane, lane, i]; omega)
                simp only [h1, h2, h3, h4, h5, and_self, ↓reduceDIte, ↓reduceIte]
                by_cases hi : i ∈ outRegs
                · simp only [i, hi, ↓reduceIte]
                  exact (congrArg yregs hq.symm).trans (hout i hi)
                · simp only [i, hi, ↓reduceIte]
                  refine hclr q (decide_eq_false ?_)
                  rintro (ha | ha | ⟨j, hj, hjeq⟩)
                  · dsimp [multiRegs] at h5
                    omega
                  · omega
                  · have : j = i := (rLaneEmb r C).injective (hjeq.trans hq.symm)
                    exact hi (this ▸ hj)
              · simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte]
                refine hclr q (decide_eq_false ?_)
                rintro (ha | ha | ⟨j, _, hjeq⟩)
                · omega
                · omega
                · have hjv := congrArg Fin.val hjeq
                  dsimp [rLane, lane] at hjv
                  have hbd : bidirRegs r C = multiRegs r (3 * C) + r := rfl
                  omega
    · funext a
      by_cases hlt : a < base + packedWords src.frontier w₁ w₂
      · simp only [hlt, ↓reduceIte]
        by_cases hlo : a < base
        · exact (hbg a hlo).trans (hpre a hlo).symm
        · have hpm' : PackedMem base src.frontier w₁ w₂ src.mem _ :=
            ⟨fun i hi => by simpa [hi] using hpm.read_eq i hi, hpm.mem_lt, hpm.trailing⟩
          exact packedMem_unique (by omega) hd.packed hpm' (by omega) hlt
      · simp only [hlt, ↓reduceIte]
        exact hyb.zero_above (Nat.not_lt.mp hlt)

private def rLoadConst (r C : ℕ) (dst : Fin (bidirRegs r C)) (v : ℕ) :
    RCode .exact (rBidirRegs r C) :=
  liftBidirR ((loadWordConstCode (0 : Fin 2) 1 v).rename fun i : Fin 2 =>
    match i with
    | 0 => dst
    | 1 => subCurReg r (3 * C))

private theorem rdemonicExec_exists {B : Basis} {r w L_peak T : ℕ} {c : RCode B r}
    {x : RData r} {P : RData r → Prop} (h : RDemonicExec w L_peak c x T P) : ∃ y, P y := by
  induction h with
  | skip _ hp => exact ⟨_, hp⟩
  | op _ _ hp => exact ⟨_, hp⟩
  | grow _ _ hp => exact ⟨_, hp _ (demonicGrow_advGrowMem w (fun _ => 0) _ 1 _)⟩
  | shrink _ _ hp => exact ⟨_, hp⟩
  | rand _ _ hp => exact ⟨_, hp 0 (Nat.zero_le _)⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨y, hy⟩ := ih₁
    exact ih₂ y hy
  | branch_pos _ _ ih => exact ih
  | branch_neg _ _ ih => exact ih
  | loop_exit _ _ hp => exact ⟨_, hp⟩
  | loop_iter _ _ _ ihb ihl =>
    obtain ⟨y, hy⟩ := ihb
    exact ihl y hy
  | loopUntil_exit _ _ hp => exact ⟨_, hp⟩
  | loopUntil_iter _ _ _ ihb ihl =>
    obtain ⟨y, hy⟩ := ihb
    exact ihl y hy
  | mono _ _ hPQ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y, hPQ y hy⟩

private theorem rData_bounded_extend {r C w₂ : ℕ} {x : RData (rBidirRegs r C)}
    {z : Data (bidirRegs r C)} (hx : x.Bounded w₂) (hz : z.Bounded w₂) (hm : z.mem = x.mem) :
    RData.Bounded w₂ ⟨(z.extend (Fin.castAdd 3) x.toData).regs, z.mem, x.frontier⟩ := by
  refine ⟨⟨fun q => ?_, hz.2⟩, hx.2.1, fun a ha => hm ▸ hx.zero_above ha⟩
  by_cases hlt : q.val < bidirRegs r C
  · let q' : Fin (bidirRegs r C) := ⟨q.val, hlt⟩
    dsimp only [RData.toData]
    rw [show q = Fin.castAdd 3 q' from Fin.ext rfl,
      Data.extend_regs_of_eq (Fin.castAdd_injective _ _) _ _ q' _ rfl]
    exact hz.1 q'
  · have hne : ∀ j : Fin (bidirRegs r C), Fin.castAdd 3 j ≠ q := fun j h =>
      hlt (by rw [← h]; exact j.isLt)
    dsimp only [RData.toData]
    rw [Data.extend_regs_of_forall_ne _ _ _ hne]
    exact hx.regs_fits q

private theorem rMultiRel_of_extend {r C base S w₁ w₂ : ℕ} {src : RData r}
    {x : RData (rBidirRegs r C)} {z : Data (bidirRegs r C)} (hsrc : src.Bounded w₁)
    (hx : x.Bounded w₂) (hz : z.Bounded w₂) (hm : z.mem = x.mem)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src.toData (z.comap (Fin.castAdd r)))
    (hfr : x.frontier = base + packedWords src.frontier w₁ w₂)
    (hS : S = src.frontier) (hsz : x.regs (rSizeReg r C) = src.frontier) :
    let u : RData (rBidirRegs r C) := ⟨(z.extend (Fin.castAdd 3) x.toData).regs, z.mem, x.frontier⟩
    u.Bounded w₂ ∧ RMultiRel r (3 * C) base w₁ w₂ src (u.comap (rBidirMultiMap r C)) := by
  subst hS
  have hub := rData_bounded_extend hx hz hm
  refine ⟨hub, hsrc, hub.comap _, ?_, hfr, ?_⟩
  · rw [rData_comap_castAdd]
    have hcm : (⟨(z.extend (Fin.castAdd 3) x.toData).regs, z.mem, x.frontier⟩ :
        RData (rBidirRegs r C)).toData.comap (Fin.castAdd 3 ∘ Fin.castAdd r) =
        z.comap (Fin.castAdd r) := by
      ext j
      · exact (Fin.castAdd_injective _ _).extend_apply z.regs x.regs (Fin.castAdd r j)
      · rfl
    rwa [hcm]
  · simp only [RData.comap, Function.comp_apply, rBidirMultiMap_size]
    rw [Data.extend_regs_of_forall_ne _ _ _ fun j h => by
      have hv := congrArg Fin.val h
      dsimp [rSizeReg] at hv
      exact absurd hv (Nat.ne_of_lt j.isLt)]
    exact hsz

private theorem rLoadConst_exec {r C w₂ L_peak : ℕ} {dst : Fin (bidirRegs r C)} (v : ℕ)
    (hne : dst ≠ subCurReg r (3 * C)) (hv : Fits w₂ v) {x : RData (rBidirRegs r C)}
    (hx : x.Bounded w₂) (hL : x.frontier ≤ L_peak) :
    ∃ y : RData (rBidirRegs r C),
      RDemonicExec w₂ L_peak (rLoadConst r C dst v) x (3 * (Nat.log 2 v + 1)) (· = y) ∧
      y.Bounded w₂ ∧ y.regs (Fin.castAdd 3 dst) = v ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧
      ∀ q, q ≠ Fin.castAdd 3 dst → q ≠ Fin.castAdd 3 (subCurReg r (3 * C)) →
        y.regs q = x.regs q := by
  let emb : Fin 2 → Fin (bidirRegs r C)
    | 0 => dst
    | 1 => subCurReg r (3 * C)
  have hemb : Function.Injective emb := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hne
    · exact absurd h.symm hne
    · rfl
  obtain ⟨z, hz, hzd, hzm, _⟩ := loadWordConstCode_exec (by decide : (0 : Fin 2) ≠ 1) v hv
    ((x.toData.comap (Fin.castAdd 3)).comap emb)
  have hzr := hz.rename hemb
  let u := z.extend emb (x.toData.comap (Fin.castAdd 3))
  let y : RData (rBidirRegs r C) := ⟨(u.extend (Fin.castAdd 3) x.toData).regs, u.mem, x.frontier⟩
  refine ⟨y, liftBidirR_exec hL (isRegOnlyCode_rename _ _ (loadWordConstCode_isRegOnlyCode ..)) hzr,
    rData_bounded_extend hx (hzr.bounded (hx.1.comap _)) hzm, ?_, hzm, rfl,
    fun q hq1 hq2 => ?_⟩
  · have h1 := (Fin.castAdd_injective (bidirRegs r C) 3).extend_apply u.regs x.regs dst
    have h2 := hemb.extend_apply z.regs (x.toData.comap (Fin.castAdd 3)).regs 0
    exact h1.trans (h2.trans hzd)
  · by_cases hlt : q.val < bidirRegs r C
    · let q' : Fin (bidirRegs r C) := ⟨q.val, hlt⟩
      have hqe : q = Fin.castAdd 3 q' := Fin.ext rfl
      dsimp only [y]
      rw [hqe, Data.extend_regs_of_eq (Fin.castAdd_injective _ _) _ _ q' _ rfl]
      refine Data.extend_regs_of_forall_ne _ _ _ fun a => ?_
      fin_cases a
      · exact fun h => hq1 (hqe.trans (congrArg _ h.symm))
      · exact fun h => hq2 (hqe.trans (congrArg _ h.symm))
    · exact Data.extend_regs_of_forall_ne _ _ _ fun j h => hlt (h ▸ j.isLt)

private def rInitPrefixCode (r C k_init base w₁ : ℕ) (initParams : Fin k_init → Fin r) :
    RCode .exact (rBidirRegs r C) :=
  .seq (liftBidirR (clearPrefixCode (bidirRegs r C) (r * (3 * C)) (by
    dsimp [bidirRegs, multiRegs]
    omega))) <|
  .seq (rLoadConst r C (Fin.castAdd r (multiBaseReg r (3 * C))) base) <|
  .seq (rLoadConst r C (Fin.castAdd r (multiWidthReg r (3 * C))) w₁) <|
  .seq (.op (.const (rSizeReg r C) 0)) <|
  liftBidirR (packSelectedRegs r (3 * C) (List.ofFn initParams))

private theorem rInitPrefixCode_exec {r C k_init base w₁ w₂ L_peak : ℕ}
    (initParams : Fin k_init ↪ Fin r) (params : Fin k_init → ℕ)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁) (hbase : Fits w₂ base)
    (hparams_w₁ : ∀ j, Fits w₁ (params j)) {x₀ : RData (rBidirRegs r C)}
    (hx₀ : x₀.Bounded w₂) (hfr₀ : x₀.frontier = base) (hL : base ≤ L_peak)
    (hpar : ∀ j, x₀.regs (rLane r C (initParams j)) = params j) :
    ∃ (u : RData (rBidirRegs r C)) (src₀ : RData r),
      RDemonicExec w₂ L_peak (rInitPrefixCode r C k_init base w₁ initParams) x₀
        (rDetInitPrefixSteps r C k_init base w₁) (· = u) ∧
      u.Bounded w₂ ∧ u.mem = x₀.mem ∧ u.frontier = base ∧
      RMultiRel r (3 * C) base w₁ w₂ src₀ (u.comap (rBidirMultiMap r C)) ∧
      src₀.frontier = 0 ∧ ∀ j, src₀.regs (initParams j) = params j := by
  have hinj := Fin.castAdd_injective (bidirRegs r C) 3
  obtain ⟨z₁, h1, hm₁, hclr₁, hkp₁⟩ := clearPrefixCode_exec (w₂ := w₂) (r * (3 * C))
    (by dsimp [bidirRegs, multiRegs]; omega) (x₀.toData.comap (Fin.castAdd 3))
  let u₁ : RData (rBidirRegs r C) := ⟨(z₁.extend (Fin.castAdd 3) x₀.toData).regs, z₁.mem, base⟩
  have hu₁_bdd : u₁.Bounded w₂ := by
    simpa [u₁, hfr₀] using rData_bounded_extend hx₀ (h1.bounded (hx₀.1.comap _)) hm₁
  have he1 : RDemonicExec (B := .exact) w₂ L_peak
      (liftBidirR (clearPrefixCode (bidirRegs r C) (r * (3 * C))
        (by dsimp [bidirRegs, multiRegs]; omega))) x₀ (r * (3 * C)) (· = u₁) := by
    simpa [u₁, hfr₀] using liftBidirR_exec (hfr₀ ▸ hL) (clearPrefixCode_isRegOnlyCode ..) h1
  obtain ⟨u₂, he2, hu₂_bdd, hb₂, hm₂, hf₂, hr₂⟩ := rLoadConst_exec
    (dst := Fin.castAdd r (multiBaseReg r (3 * C))) base (by fin_index) hbase hu₁_bdd hL
  have hL₂ : u₂.frontier ≤ L_peak := by rw [hf₂]; exact hL
  obtain ⟨u₃, he3, hu₃_bdd, hw₃, hm₃, hf₃, hr₃⟩ := rLoadConst_exec
    (dst := Fin.castAdd r (multiWidthReg r (3 * C))) w₁ (by fin_index) hw₁_fit hu₂_bdd hL₂
  have hL₃ : u₃.frontier ≤ L_peak := by rw [hf₃]; exact hL₂
  let u₄ := u₃.set (rSizeReg r C) 0
  have he4 : RDemonicExec (B := .exact) w₂ L_peak (.op (.const (rSizeReg r C) 0)) u₃ 1 (· = u₄) :=
    RDemonicExec.const hL₃ (fits_zero w₂)
  have hu₄_bdd : u₄.Bounded w₂ := hu₃_bdd.set (fits_zero w₂)
  have hu₁_lt : ∀ j : Fin (bidirRegs r C), j.val < r * (3 * C) →
      u₁.regs (Fin.castAdd 3 j) = 0 := fun j hj =>
    (hinj.extend_apply z₁.regs x₀.regs j).trans (hclr₁ j hj)
  have hu₁_ge : ∀ j : Fin (bidirRegs r C), r * (3 * C) ≤ j.val →
      u₁.regs (Fin.castAdd 3 j) = x₀.regs (Fin.castAdd 3 j) := fun j hj =>
    (hinj.extend_apply z₁.regs x₀.regs j).trans (hkp₁ j hj)
  have hu₄_low : ∀ j : Fin (multiRegs r (3 * C)), j.val < r * (3 * C) →
      u₄.regs (Fin.castAdd 3 (Fin.castAdd r j)) = 0 := fun j hj => by
    dsimp only [u₄, RData.set]
    rw [Function.update_of_ne (by fin_index [rSizeReg, bidirRegs]),
      hr₃ _ (by fin_index) (by fin_index),
      hr₂ _ (by fin_index) (by fin_index)]
    exact hu₁_lt (Fin.castAdd r j) hj
  have hne_sz : ∀ j : Fin (multiRegs r (3 * C)),
      Fin.castAdd 3 (Fin.castAdd r j) ≠ rSizeReg r C := fun j h => by
    have hv := congrArg Fin.val h
    dsimp [rSizeReg, bidirRegs] at hv
    omega
  have hrel₄ : MultiRel r (3 * C) base 0 w₁ w₂ ⟨fun _ => 0, fun _ => 0⟩
      ((u₄.toData.comap (Fin.castAdd 3)).comap (Fin.castAdd r)) := by
    refine ⟨(hu₄_bdd.1.comap _).comap _, fun _ => fits_zero w₁, ?_, ?_, fun i j hj => ?_,
      fun i => value_eq_zero_of_forall fun j hj => ?_, packedMem_zero_prefix ..⟩
    · dsimp only [Data.comap_regs, RData.toData_regs, u₄, RData.set]
      rw [Function.update_of_ne (hne_sz _), hr₃ _ (by fin_index) (by fin_index)]
      exact hb₂
    · dsimp only [Data.comap_regs, RData.toData_regs, u₄, RData.set]
      rw [Function.update_of_ne (hne_sz _)]
      exact hw₃
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      change u₄.regs (Fin.castAdd 3 (Fin.castAdd r (multiLimb r (3 * C) i k))) < radix w₂
      rw [hu₄_low (multiLimb r (3 * C) i k) (multiLimb_lt r (3 * C) i k)]
      exact Nat.zero_lt_of_lt (one_lt_radix hw₂)
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      exact hu₄_low _ (multiLimb_lt r (3 * C) i k)
  have hu₄_par : ∀ j : Fin k_init, u₄.regs (rLane r C (initParams j)) = params j := fun j => by
    have hne : ∀ m : Fin (multiRegs r (3 * C)),
        rLane r C (initParams j) ≠ Fin.castAdd 3 (Fin.castAdd r m) := fun m h => by
      have hv := congrArg Fin.val h
      dsimp [rLane, lane] at hv
      omega
    dsimp only [u₄, RData.set]
    rw [Function.update_of_ne (by fin_index [rLane, lane, rSizeReg, bidirRegs]),
      hr₃ _ (hne _) (hne _), hr₂ _ (hne _) (hne _),
      hu₁_ge (lane r (3 * C) (initParams j)) (by dsimp [lane, multiRegs]; omega)]
    exact hpar j
  obtain ⟨z₅, h5, hz₅b, hm₅, _, hr₅⟩ := packSelectedRegs_exec hw₂
    (two_pow_le_radix_three_mul hw₂ hC) (List.ofFn initParams) (hu₄_bdd.1.comap _) hrel₄
    fun i hi => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      simpa only [Data.comap_regs, RData.toData_regs, hu₄_par j] using hparams_w₁ j
  have huf : u₄.frontier = base := hf₃.trans hf₂
  let u : RData (rBidirRegs r C) := ⟨(z₅.extend (Fin.castAdd 3) u₄.toData).regs, z₅.mem, base⟩
  let srcD := updateFromLanes r (3 * C) (List.ofFn initParams)
    (u₄.toData.comap (Fin.castAdd 3)).regs ⟨fun _ => 0, fun _ => 0⟩
  let src₀ : RData r := ⟨srcD.regs, fun _ => 0, 0⟩
  have h5r := liftBidirR_exec (show u₄.frontier ≤ L_peak from hL₃)
    (packSelectedRegs_isRegOnlyCode r (3 * C) (List.ofFn initParams)) h5
  have hsteps : RDemonicExec w₂ L_peak (rInitPrefixCode r C k_init base w₁ initParams) x₀
      (rDetInitPrefixSteps r C k_init base w₁) (· = u) :=
    (he1.seq_eq (he2.seq_eq (he3.seq_eq (he4.seq_eq (by
      simpa [u, huf, List.length_ofFn] using h5r))))).mono
      (by dsimp [rDetInitPrefixSteps]; omega) fun _ h => h
  have hsrc₀_bdd : src₀.Bounded w₁ := ⟨⟨fun i => by
    dsimp [src₀, srcD, updateFromLanes]
    split_ifs with hi
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      exact hu₄_par j ▸ hparams_w₁ j
    · exact fits_zero w₁, fun _ => fits_zero w₁⟩, fits_zero w₁, fun _ _ => rfl⟩
  obtain ⟨hub, hrel_u⟩ := rMultiRel_of_extend hsrc₀_bdd hu₄_bdd hz₅b hm₅ hr₅
    (by rw [huf, packedWords_zero, Nat.add_zero]) rfl (by simp [u₄, src₀])
  refine ⟨u, src₀, hsteps, by simpa [u, huf] using hub, hm₅.trans (hm₃.trans (hm₂.trans hm₁)), rfl,
    by simpa [u, huf] using hrel_u, rfl, fun j => ?_⟩
  simp [src₀, srcD, updateFromLanes, hu₄_par j]

/-- Compiled initialization routine for `adjustRSubroutineCode`. -/
def rInitCode (isExact : Bool) (C k_init base w₁ : ℕ) {r : ℕ}
    (initParams : Fin k_init → Fin r) (initCode : RCode (wordBasis isExact) r) :
    RCode .exact (rBidirRegs r C) :=
  .seq (rInitPrefixCode r C k_init base w₁ initParams) <|
  .seq (compileRCode isExact C initCode) <|
  clearRegsR (nonKeptRegsR r C [])

/-- Compiled operation body wrapper for `adjustRSubroutineCode`. -/
def wrapRBidirBody (isExact : Bool) (C : ℕ) {r : ℕ} (inRegs outRegs : List (Fin r))
    (c : RCode (wordBasis isExact) r) : RCode .exact (rBidirRegs r C) :=
  .seq (liftBidirR (packSelectedRegs r (3 * C) inRegs)) <|
  .seq (compileRCode isExact C c) <|
  .seq (liftBidirR (unpackSelectedRegs r (3 * C) outRegs)) <|
  clearRegsR (nonKeptRegsR r C outRegs)

/-- Input-register mask over `rBidirRegs r C` marking caller-facing `rLane` argument slots. -/
@[expose] def rLaneInput (r C : ℕ) (input : Fin r → Bool) (q : Fin (rBidirRegs r C)) : Bool :=
  if h : q.val < bidirRegs r C then laneInput r (3 * C) input ⟨q.val, h⟩ else false

/-- Standalone argument encoder over `rBidirRegs r C` placing arguments in caller-facing lanes. -/
@[expose] def rLaneEncode {O : Type*} (r C : ℕ) (encode : O → Fin r → ℕ)
    (o : O) (q : Fin (rBidirRegs r C)) : ℕ :=
  if h : q.val < bidirRegs r C then laneEncode r (3 * C) encode o ⟨q.val, h⟩ else 0

/-- Bidirectionally word-size-adjusted deterministic Resizable Word RAM `SubroutineCode`. -/
@[expose] def adjustRSubroutineCode (isExact : Bool) (C base w₁ : ℕ) {r_ds k_init : ℕ}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (rBidirRegs r_ds C) k_init where
  baseReg := rBaseReg r_ds C
  initParams := P.initParams.trans (rLaneEmb r_ds C)
  input := rLaneInput r_ds C P.input
  input_baseReg_false := by
    have hlt : (rBaseReg r_ds C).val < bidirRegs r_ds C := by
      dsimp [rBaseReg, multiBaseReg, bidirRegs, multiRegs]
      omega
    simp only [rLaneInput, hlt, ↓reduceDIte]
    exact laneInput_castAdd r_ds (3 * C) P.input (multiBaseReg r_ds (3 * C))
  initCode := rInitCode isExact C k_init base w₁ P.initParams P.initCode
  code := wrapRBidirBody isExact C inRegs outRegs P.code

/-- Representation invariant for deterministic `adjustRStateTransition`. -/
@[expose] def rBidirRep {State : Type u} {r C : ℕ} (base w₁ w₂ : ℕ)
    (rep : State → RData r → Prop) (s : State) (z : RData (rBidirRegs r C)) : Prop :=
  z.Bounded w₂ ∧
    RMultiRel r (3 * C) base w₁ w₂ (rDecode r C base w₁ w₂ z) (z.comap (rBidirMultiMap r C)) ∧
    rep s (rDecode r C base w₁ w₂ z)

private theorem clearNonKept_exec {r C base w₁ w₂ L_peak : ℕ} (outRegs : List (Fin r))
    {bgMem : ℕ → ℕ} {src : RData r} {v : RData (rBidirRegs r C)} (hw₂ : 2 ≤ w₂)
    (hvb : v.Bounded w₂) (hvfr : v.frontier ≤ L_peak)
    (hvr : RMultiRel r (3 * C) base w₁ w₂ src (v.comap (rBidirMultiMap r C)))
    (hbg : ∀ a < base, v.mem a = bgMem a)
    (hout : ∀ i ∈ outRegs, v.regs (rLane r C i) = min (src.regs i) (2 ^ w₂ - 1)) :
    let yCan := canonicalRData r C base w₁ w₂ outRegs (fun a => if a < base then bgMem a else 0) src
    RDemonicExec w₂ L_peak (clearRegsR (nonKeptRegsR r C outRegs)) v (rBidirRegs r C) fun z =>
      z = yCan ∧ z.Bounded w₂ ∧
        RMultiRel r (3 * C) base w₁ w₂ src (z.comap (rBidirMultiMap r C)) ∧
        (∀ i ∈ outRegs, z.regs (rLane r C i) = min (src.regs i) (2 ^ w₂ - 1)) ∧
        ∀ a < base, z.mem a = bgMem a := by
  let z : RData (rBidirRegs r C) :=
    ⟨fun q => if q ∈ nonKeptRegsR r C outRegs then 0 else v.regs q, v.mem, v.frontier⟩
  refine (clearRegsR_exec (nonKeptRegsR r C outRegs) v hvfr).mono
    (length_nonKeptRegsR_le r C outRegs) fun z' hz => ?_
  rw [hz]
  have hzb : z.Bounded w₂ := ⟨⟨fun q => by
    dsimp [z]
    split_ifs
    · exact fits_zero w₂
    · exact hvb.regs_fits q, hvb.1.2⟩, hvb.2.1, hvb.2.2⟩
  have hzr : RMultiRel r (3 * C) base w₁ w₂ src (z.comap (rBidirMultiMap r C)) := by
    refine rMultiRel_frame_low hvr hzb (fun j hj => ?_) (by simp [z, mem_nonKeptRegsR_iff, isKeptR])
      rfl rfl
    have hk : isKeptR r C outRegs (Fin.castAdd 3 (Fin.castAdd r j)) = true :=
      decide_eq_true (Or.inl hj)
    simp [z, mem_nonKeptRegsR_iff, hk]
  have hzout : ∀ i ∈ outRegs, z.regs (rLane r C i) = min (src.regs i) (2 ^ w₂ - 1) :=
    fun i hi => by
      have hk : isKeptR r C outRegs (rLane r C i) = true :=
        decide_eq_true (Or.inr (Or.inr ⟨i, hi, rfl⟩))
      simpa [z, mem_nonKeptRegsR_iff, hk] using hout i hi
  exact ⟨eq_canonicalRData hw₂ hzb hzr hbg hzout fun q hq => by
      dsimp only [z]
      exact ite_eq_left_iff.mpr fun hn => absurd ((mem_nonKeptRegsR_iff ..).mpr hq) hn,
    hzb, hzr, hzout, hbg⟩

/-- Bounded-frontier simulation of `initCode` for `adjustRStateTransition`. -/
theorem rDetInit_exec {isExact : Bool} {C r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (hrf_init : P.initCode.IsRandFree) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hw₁_fit : Fits w₂ w₁) (hparams_w₁ : ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : Fits w₁ (cert.spaceBound s₀)) {x₀ : RData (rBidirRegs r_ds C)}
    (hx₀ : x₀.Bounded w₂) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (rLane r_ds C (P.initParams j)) = params j)
    (hfit₀ : Fits w₂ (base + packedWords (cert.spaceBound s₀) w₁ w₂)) :
    let Lp := base + packedWords (cert.spaceBound s₀) w₁ w₂
    let T := rDetStepFactor C w₁ w₂ (rMaxConstBits P.initCode) * cert.initTime +
      rDetInitOverhead r_ds C k_init base w₁ w₂
    ∃ y : RData (rBidirRegs r_ds C),
      RDemonicExec w₂ Lp (rInitCode isExact C k_init base w₁ P.initParams P.initCode) x₀ T
        (· = y) ∧
      rBidirRep base w₁ w₂ cert.rep s₀ y ∧
      rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.potential (rDecode r_ds C base w₁ w₂ y) ≤
        rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.initPotential ∧
      ∀ addr < base, y.mem addr = x₀.mem addr := by
  have hbase : Fits w₂ base := hfit₀.of_le (Nat.le_add_right _ _)
  obtain ⟨u, src₀, hpre, hub, hmu, _, hru, hsfr₀, hspar₀⟩ :=
    rInitPrefixCode_exec P.initParams params hw₂ hC hw₁_fit hbase hparams_w₁ hx₀ hfr₀
      (Nat.le_add_right _ _) hpar
  obtain ⟨ySrc, hyExec, hyRep, hyPot, _⟩ := cert.init_exec hru.src_bounded hsfr₀ hspar₀
    (by simpa using hfit₀_w₁)
  have hcomp := compileRCode_exec (isExact := isExact) (C := C) (base := base)
    (S_peak := cert.spaceBound s₀) hw₂ hC hfit₀ hrf_init hub hru (by simpa using hyExec)
  let bg := fun a => if a < base then x₀.mem a else 0
  let yCan := canonicalRData r_ds C base w₁ w₂ [] bg ySrc
  let T := rDetStepFactor C w₁ w₂ (rMaxConstBits P.initCode) * cert.initTime +
    rDetInitOverhead r_ds C k_init base w₁ w₂
  have hstrong : RDemonicExec w₂ (base + packedWords (cert.spaceBound s₀) w₁ w₂)
      (rInitCode isExact C k_init base w₁ P.initParams P.initCode) x₀ T fun z =>
      z = yCan ∧ z.Bounded w₂ ∧
        RMultiRel r_ds (3 * C) base w₁ w₂ ySrc (z.comap (rBidirMultiMap r_ds C)) ∧
        (∀ i ∈ ([] : List (Fin r_ds)), z.regs (rLane r_ds C i) = min (ySrc.regs i) (2 ^ w₂ - 1)) ∧
        ∀ a < base, z.mem a = x₀.mem a :=
    (hpre.seq_eq ((rdemonicExec_post_frontier_le hcomp).seq fun v hv => by
      obtain ⟨⟨s', hs', hvb, hvr, hvm⟩, hvfr⟩ := hv
      rw [hs'] at hvr
      exact clearNonKept_exec [] hw₂ hvb hvfr hvr (fun a ha => (hvm a ha).trans (congrFun hmu a))
        fun _ h => nomatch h)).mono (by
      dsimp only [T, rDetStepFactor, rDetInitOverhead, rDetInitPrefixSteps]
      split_ifs <;> omega) fun _ h => h
  obtain ⟨z, hz, hzb, hzr, _, hzm⟩ := rdemonicExec_exists hstrong
  have hdec := rDecode_eq hzr
  exact ⟨z, hstrong.mono le_rfl fun _ h => h.1.trans hz.symm, ⟨hzb, hdec ▸ hzr, hdec ▸ hyRep⟩,
    hdec ▸ Nat.mul_le_mul_left _ hyPot, hzm⟩

/-- Bounded-frontier simulation of `code` for `adjustRStateTransition`. -/
theorem rDetStep_exec {isExact : Bool} {C r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hrf_code : P.code.IsRandFree)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      RDemonicExec w₁ (cert.peakSpaceBound s o) P.code x n (· = y) →
      ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (hpeak_w₁ : ∀ {s} (o), D.valid s o → Fits w₁ (cert.peakSpaceBound s o))
    {s : D.State} {z : RData (rBidirRegs r_ds C)} (o : D.Op)
    (hr : rBidirRep base w₁ w₂ cert.rep s z) (hv : D.valid s o)
    (harg : laneArgMatch r_ds (3 * C) w₁ P.input cert.encode cert.argMatch o
      (z.toData.comap (Fin.castAdd 3)).regs)
    (hfit : Fits w₂ (base + packedWords (cert.peakSpaceBound s o) w₁ w₂)) :
    let Lp := base + packedWords (cert.peakSpaceBound s o) w₁ w₂
    let F := rDetStepFactor C w₁ w₂ (rMaxConstBits P.code)
    let ov := rDetBodyOverhead r_ds C w₁ w₂ inRegs.length outRegs.length
    ∃ (y : RData (rBidirRegs r_ds C)) (s' : D.State) (a : D.Result o) (n' : ℕ),
      RDemonicExec w₂ Lp (wrapRBidirBody isExact C inRegs outRegs P.code) z n' (· = y) ∧
      D.step s o s' a ∧
      laneDecode r_ds (3 * C) outRegs cert.decode o (y.toData.comap (Fin.castAdd 3)).regs =
        some a ∧
      rBidirRep base w₁ w₂ cert.rep s' y ∧
      (∀ addr < base, y.mem addr = z.mem addr) ∧
      n' + F * cert.potential (rDecode r_ds C base w₁ w₂ y) ≤
        F * cert.charge s o + ov + F * cert.potential (rDecode r_ds C base w₁ w₂ z) := by
  let src := rDecode r_ds C base w₁ w₂ z
  let xInD := updateFromLanes r_ds (3 * C) inRegs (z.toData.comap (Fin.castAdd 3)).regs src.toData
  let xIn : RData r_ds := ⟨xInD.regs, src.mem, src.frontier⟩
  have hfit_in : ∀ i ∈ inRegs,
      Fits w₁ ((z.toData.comap (Fin.castAdd 3)).regs (lane r_ds (3 * C) i)) :=
    laneArgMatch_fits harg (cert.arguments_fit o hv) hin_only
  have hxIn_bdd : xIn.Bounded w₁ := ⟨⟨fun i => by
    dsimp [xIn, xInD, updateFromLanes]
    split_ifs with hi
    · exact hfit_in i hi
    · exact (cert.bounded hr.2.2).regs_fits i, (cert.bounded hr.2.2).1.2⟩,
    (cert.bounded hr.2.2).2.1, (cert.bounded hr.2.2).2.2⟩
  have hxIn_persist : ∀ i, P.input i = false → xIn.regs i = src.regs i := fun i hi =>
    updateFromLanes_of_not_mem fun hm => by simp [hin_only i hm] at hi
  have hxIn_rep := cert.rep_supported hxIn_persist rfl (fun _ _ _ => rfl) hxIn_bdd hr.2.2
  have hxIn_pot := cert.potential_supported hxIn_persist rfl (fun _ _ _ => rfl) hr.2.2
  have hxIn_arg := laneArgMatch_update harg hin_cov src.toData
  obtain ⟨ySrc, s', a, n, hex, hstep, hdec, hrep', _, hpot⟩ :=
    cert.step_exec o hxIn_rep hv hxIn_arg (by simpa using hpeak_w₁ o hv)
  have hfr_le : z.frontier ≤ base + packedWords (cert.peakSpaceBound s o) w₁ w₂ := by
    have hfr_eq : z.frontier = base + packedWords src.frontier w₁ w₂ := hr.2.1.frontier_eq
    rw [hfr_eq]
    have hsf : src.frontier ≤ cert.peakSpaceBound s o := by simpa [xIn] using hex.frontier_le
    exact Nat.add_le_add_left (packedWords_mono hsf le_rfl) base
  have hdata : MultiRel r_ds (3 * C) base src.frontier w₁ w₂ src.toData
      ((z.toData.comap (Fin.castAdd 3)).comap (Fin.castAdd r_ds)) := by
    have h := hr.2.1.data_rel
    rwa [rData_comap_castAdd] at h
  obtain ⟨pD, hpD, hpDb, hpDm, _, hpDr⟩ := packSelectedRegs_exec hw₂
    (two_pow_le_radix_three_mul hw₂ hC) inRegs (hr.1.1.comap _) hdata hfit_in
  let u : RData (rBidirRegs r_ds C) :=
    ⟨(pD.extend (Fin.castAdd 3) z.toData).regs, pD.mem, z.frontier⟩
  obtain ⟨hub, hru⟩ := rMultiRel_of_extend hxIn_bdd hr.1 hpDb hpDm hpDr hr.2.1.frontier_eq rfl
    (by simpa [RData.comap, Function.comp_apply, rBidirMultiMap_size] using hr.2.1.size_eq)
  have h1 := liftBidirR_exec hfr_le (packSelectedRegs_isRegOnlyCode r_ds (3 * C) inRegs) hpD
  have h2 := compileRCode_exec (isExact := isExact) (C := C) (base := base)
    (S_peak := cert.peakSpaceBound s o) hw₂ hC hfit hrf_code hub hru (by simpa using hex)
  let n' := rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * n +
    rDetBodyOverhead r_ds C w₁ w₂ inRegs.length outRegs.length
  let bg := fun a => if a < base then z.mem a else 0
  let yCan := canonicalRData r_ds C base w₁ w₂ outRegs bg ySrc
  have hstrong : RDemonicExec w₂ (base + packedWords (cert.peakSpaceBound s o) w₁ w₂)
      (wrapRBidirBody isExact C inRegs outRegs P.code) z n' fun y =>
      y = yCan ∧ y.Bounded w₂ ∧
        RMultiRel r_ds (3 * C) base w₁ w₂ ySrc (y.comap (rBidirMultiMap r_ds C)) ∧
        (∀ i ∈ outRegs, y.regs (rLane r_ds C i) = min (ySrc.regs i) (2 ^ w₂ - 1)) ∧
        ∀ a < base, y.mem a = z.mem a :=
    (h1.seq_eq ((rdemonicExec_post_frontier_le h2).seq fun v hv => by
      obtain ⟨⟨t', ht', hvb, hvr, hvm⟩, hvfr⟩ := hv
      rw [ht'] at hvr
      have hvd : MultiRel r_ds (3 * C) base ySrc.frontier w₁ w₂ ySrc.toData
          ((v.toData.comap (Fin.castAdd 3)).comap (Fin.castAdd r_ds)) := by
        have h := hvr.data_rel
        rwa [rData_comap_castAdd] at h
      obtain ⟨qD, hqD, hqDb, hqDm, hqDr, hqOut, _⟩ :=
        unpackSelectedRegs_exec hw₂ outRegs (hvb.1.comap _) hvd
      let wR : RData (rBidirRegs r_ds C) :=
        ⟨(qD.extend (Fin.castAdd 3) v.toData).regs, qD.mem, v.frontier⟩
      obtain ⟨hwb, hwr⟩ := rMultiRel_of_extend hvr.src_bounded hvb hqDb hqDm hqDr
        hvr.frontier_eq rfl
        (by simpa [RData.comap, Function.comp_apply, rBidirMultiMap_size] using hvr.size_eq)
      have hwOut : ∀ i ∈ outRegs, wR.regs (rLane r_ds C i) = min (ySrc.regs i) (2 ^ w₂ - 1) :=
        fun i hi => ((Fin.castAdd_injective _ _).extend_apply qD.regs v.regs _).trans (hqOut i hi)
      have h3 := liftBidirR_exec hvfr (unpackSelectedRegs_isRegOnlyCode r_ds (3 * C) outRegs) hqD
      exact h3.seq_eq
        (clearNonKept_exec outRegs hw₂ hwb hvfr hwr
          (fun a ha => (congrFun hqDm a).trans ((hvm a ha).trans (congrFun hpDm a))) hwOut))).mono
      (by
        dsimp only [n', rDetStepFactor, rDetBodyOverhead, ioOverhead]
        split_ifs <;> omega) fun _ h => h
  obtain ⟨y, hy, hyb, hyr, hyout, hym⟩ := rdemonicExec_exists hstrong
  have hdec_y := rDecode_eq hyr
  have hF := Nat.mul_le_mul_left (rDetStepFactor C w₁ w₂ (rMaxConstBits P.code)) hpot
  simp only [Nat.mul_add] at hF
  refine ⟨y, s', a, n', hstrong.mono le_rfl fun _ h => h.1.trans hy.symm, hstep,
    (laneDecode_eq hout_cov hyout (hout_fit_w₂ o hxIn_rep hv hxIn_arg (by simpa using hex))).trans
      hdec,
    ⟨hyb, hdec_y ▸ hyr, hdec_y ▸ hrep'⟩, hym, ?_⟩
  rw [hdec_y, ← hxIn_pot]
  omega

/-- Congruence helper for `rDecode` under register changes confined to `rLaneInput` slots. -/
theorem rDecode_congr_of_input {r C base w₁ w₂ : ℕ} {input : Fin r → Bool}
    {z z' : RData (rBidirRegs r C)} (hw₂ : 2 ≤ w₂)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ (rDecode r C base w₁ w₂ z)
      (z.comap (rBidirMultiMap r C)))
    (hreg : ∀ q, rLaneInput r C input q = false → z'.regs q = z.regs q)
    (hmem : ∀ a, base ≤ a → a < z.frontier → z'.mem a = z.mem a) :
    rDecode r C base w₁ w₂ z' = rDecode r C base w₁ w₂ z ∧
      (∀ j : Fin (multiRegs r (3 * C)),
        z'.regs (Fin.castAdd 3 (Fin.castAdd r j)) = z.regs (Fin.castAdd 3 (Fin.castAdd r j))) ∧
      z'.regs (rSizeReg r C) = z.regs (rSizeReg r C) ∧
      (∀ a, base ≤ a → a < base + packedWords (rDecode r C base w₁ w₂ z).frontier w₁ w₂ →
        z'.mem a = z.mem a) := by
  have hlow : ∀ j : Fin (multiRegs r (3 * C)),
      z'.regs (Fin.castAdd 3 (Fin.castAdd r j)) = z.regs (Fin.castAdd 3 (Fin.castAdd r j)) :=
    fun j => hreg _ <| by
      have hlt : (Fin.castAdd 3 (Fin.castAdd r j)).val < bidirRegs r C := (Fin.castAdd r j).isLt
      simp only [rLaneInput, hlt, ↓reduceDIte]
      exact laneInput_castAdd r (3 * C) input j
  have hsz := hreg (rSizeReg r C) (by simp [rLaneInput])
  have hmem' : ∀ a, base ≤ a → a < base + packedWords (rDecode r C base w₁ w₂ z).frontier w₁ w₂ →
      z'.mem a = z.mem a := fun a hlo hhi => hmem a hlo (hrel.frontier_eq ▸ hhi)
  exact ⟨rDecode_congr (by omega) hlow hsz hmem', hlow, hsz, hmem'⟩

/-- `rBidirRep` is preserved under register edits restricted to `rLaneInput` slots and memory edits
outside `[base, z.frontier)`. -/
theorem rBidirRep_supported {State : Type u} {r C base w₁ w₂ : ℕ} {input : Fin r → Bool}
    {rep : State → RData r → Prop} {s : State} {z z' : RData (rBidirRegs r C)} (hw₂ : 2 ≤ w₂)
    (hreg : ∀ q, rLaneInput r C input q = false → z'.regs q = z.regs q)
    (hfr : z'.frontier = z.frontier)
    (hmem : ∀ a, base ≤ a → a < z.frontier → z'.mem a = z.mem a)
    (hb' : z'.Bounded w₂) (hr : rBidirRep base w₁ w₂ rep s z) :
    rBidirRep base w₁ w₂ rep s z' ∧ rDecode r C base w₁ w₂ z' = rDecode r C base w₁ w₂ z := by
  have ⟨hd, hlow, hsz, hmem'⟩ := rDecode_congr_of_input hw₂ hr.2.1 hreg hmem
  exact ⟨⟨hb', hd ▸ rMultiRel_congr_mem (by omega) hr.2.1 hb' hlow hsz hfr hmem', hd ▸ hr.2.2⟩, hd⟩

/-- Bidirectionally lift a deterministic Resizable Word RAM `StateTransitionImpl` (starting at
`srcBase = 0`) from width `w₁` to any `w₂` satisfying `2 ≤ w₂` and `w₁ ≤ C * w₂`, achieving tight
packed resting and peak frontiers `base + packedWords S w₁ w₂` over `Basis.exact`. -/
@[expose] def adjustRStateTransition {isExact : Bool} {C r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hrf_init : P.initCode.IsRandFree) (hrf_code : P.code.IsRandFree)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hparams_w₁ : ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : Fits w₁ (cert.spaceBound s₀))
    (hpeak_w₁ : ∀ {s} (o), D.valid s o → Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      RDemonicExec w₁ (cert.peakSpaceBound s o) P.code x n (· = y) →
      ∀ i ∈ outRegs, Fits w₂ (y.regs i)) :
    Resizable.StateTransitionImpl (adjustRSubroutineCode isExact C base w₁ P inRegs outRegs)
      D w₂ base params s₀ where
  spaceBound s := packedWords (cert.spaceBound s) w₁ w₂
  peakSpaceBound s o := packedWords (cert.peakSpaceBound s o) w₁ w₂
  initTime := rDetStepFactor C w₁ w₂ (rMaxConstBits P.initCode) * cert.initTime +
    rDetInitOverhead r_ds C k_init base w₁ w₂
  initPotential := rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.initPotential
  charge s o := rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.charge s o +
    rDetBodyOverhead r_ds C w₁ w₂ inRegs.length outRegs.length
  rep := rBidirRep base w₁ w₂ cert.rep
  potential z := rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) *
    cert.potential (rDecode r_ds C base w₁ w₂ z)
  encode := rLaneEncode r_ds C cert.encode
  argMatch o regs := laneArgMatch r_ds (3 * C) w₁ P.input cert.encode cert.argMatch o
    (regs ∘ Fin.castAdd 3)
  decode o regs := laneDecode r_ds (3 * C) outRegs cert.decode o (regs ∘ Fin.castAdd 3)
  bounded hr := hr.1
  frontier_le hr := by
    obtain ⟨_, hfr, _⟩ := cert.frontier_le hr.2.2
    have hd := hr.2.1.data_rel
    rw [rData_comap_castAdd] at hd
    refine ⟨hr.2.1.frontier_eq ▸ Nat.le_add_right _ _,
      hr.2.1.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (by simpa using hfr) le_rfl) base,
      hd.base_eq⟩
  rep_supported hreg hfr hmem hb' hr := (rBidirRep_supported hw₂ hreg hfr hmem hb' hr).1
  potential_supported hreg _ hmem hr :=
    congrArg (fun d => rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.potential d)
      (rDecode_congr_of_input hw₂ hr.2.1 hreg hmem).1
  arguments_fit o hv q hq := by
    dsimp only [adjustRSubroutineCode, rLaneInput, rLaneEncode] at hq ⊢
    split_ifs at hq ⊢ with hlt
    exact laneEncode_fit (hin_fit_w₂ o hv) hq
  encode_matches o regs := by
    dsimp only [adjustRSubroutineCode]
    convert laneEncode_matches cert.encode_matches o (regs ∘ Fin.castAdd 3) using 1
    funext q
    simp [rLaneInput, rLaneEncode, q.isLt]
  init_exec hx₀ hfr₀ hpar hfit₀ := rDetInit_exec cert hrf_init hw₂ hC hw₁_fit hparams_w₁ hfit₀_w₁
    hx₀ hfr₀ hpar hfit₀
  step_exec o hr hv harg hfit := rDetStep_exec cert inRegs outRegs hrf_code hw₂ hC hin_cov hin_only
    hout_cov hout_fit_w₂ hpeak_w₁ o hr hv harg hfit

/-! ## Section 2: Randomized Resizable Adaptive-Adversary Flat-Program Lifting -/

/-- Per-source-step expected instruction dilation of `compileRCodeRand`. -/
abbrev rRandStepFactor (C a w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then rSingleStepFactor else randMultiStepFactor C a maxBits

/-- Per-call additive expected overhead of flat `(compileRCodeRand isExact C a c).program out`. -/
abbrev rRandBodyOverhead (r C a w₁ w₂ : ℕ) : ℕ :=
  (if w₁ ≤ w₂ then randBidirOverhead r C a else 2) + 1

/-- Decode the logical resizable machine state held inside `RData (rRandBidirRegs r C a)`. -/
abbrev rRandDecode (r C a base w₁ w₂ : ℕ) (z : RData (rRandBidirRegs r C a)) : RData r :=
  rDecode r (oversampleCap C a) base w₁ w₂ z

/-- Canonical initial empty-frontier target state encoding `initParams ↦ params` in multi-limb
form above background memory `bgMem` on `[0, base)`. -/
@[expose] def rInitMultiData {r : ℕ} (C a base w₁ w₂ : ℕ)
    (srcRegs : Fin r → ℕ) (bgMem : ℕ → ℕ := fun _ => 0) : RData (rRandBidirRegs r C a) where
  regs q :=
    let d := 3 * oversampleCap C a
    if h : q.val < r * d then
      let i : Fin r := ⟨q.val / d, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      (srcRegs i / radix w₂ ^ (q.val % d)) % radix w₂
    else if q.val = r * d then base
    else if q.val = r * d + 1 then w₁
    else 0
  mem addr := if addr < base then bgMem addr else 0
  frontier := base

/-- `rInitMultiData` is `w₂`-bounded and satisfies `RMultiRel` for `⟨srcRegs, fun _ => 0, 0⟩`. -/
theorem rInitMultiData_rel {r : ℕ} (C a base w₁ w₂ : ℕ) {srcRegs : Fin r → ℕ} {bgMem : ℕ → ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁) (hbase : Fits w₂ base)
    (hsrc : ∀ i, Fits w₁ (srcRegs i)) (hbg : ∀ addr < base, Fits w₂ (bgMem addr)) :
    let tgt₀ := rInitMultiData C a base w₁ w₂ srcRegs bgMem
    tgt₀.Bounded w₂ ∧
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ ⟨srcRegs, fun _ => 0, 0⟩
        (tgt₀.comap (rBidirMultiMap r (oversampleCap C a))) ∧
      ∀ addr < base, tgt₀.mem addr = bgMem addr := by
  let cap := oversampleCap C a
  let d := 3 * cap
  have hd_pos : 0 < d := by dsimp [d, cap, oversampleCap]; omega
  have hrad : 0 < radix w₂ := Nat.zero_lt_of_lt (one_lt_radix hw₂)
  have hcap : 2 ^ w₁ ≤ radix w₂ ^ d := two_pow_le_radix_three_mul hw₂ (by
    dsimp [cap, oversampleCap]
    calc w₁ ≤ C * w₂ := hC
      _ ≤ (2 * C + a + 1) * w₂ := Nat.mul_le_mul_right w₂ (by omega))
  have hrb : ∀ q, Fits w₂ ((rInitMultiData C a base w₁ w₂ srcRegs bgMem).regs q) := fun q => by
    dsimp only [rInitMultiData]
    split_ifs
    · exact lt_trans (Nat.mod_lt _ hrad)
        (Nat.pow_lt_pow_right (by omega) (Nat.div_lt_self (by omega) (by decide)))
    · exact hbase
    · exact hw₁_fit
    · exact fits_zero w₂
  have hmb : ∀ addr, Fits w₂ ((rInitMultiData C a base w₁ w₂ srcRegs bgMem).mem addr) :=
    fun addr => by
    dsimp only [rInitMultiData]
    split_ifs with h
    · exact hbg addr h
    · exact fits_zero w₂
  have htb : (rInitMultiData C a base w₁ w₂ srcRegs bgMem).Bounded w₂ :=
    ⟨⟨hrb, hmb⟩, hbase, fun addr ha => by
      have hge : base ≤ addr := ha
      simp [rInitMultiData, Nat.not_lt.mpr hge]⟩
  have hdig : ∀ (i : Fin r) (k : Fin (3 * oversampleCap C a)),
      (rInitMultiData C a base w₁ w₂ srcRegs bgMem).regs
          (Fin.castAdd 3 (Fin.castAdd r (multiLimb r (3 * oversampleCap C a) i k))) =
        (srcRegs i / radix w₂ ^ k.val) % radix w₂ := fun i k => by
    have hlt := multiLimb_lt r d i k
    have hdiv : (i.val * d + k.val) / d = i.val := by
      have hk : k.val < d := k.isLt
      rw [Nat.mul_comm i.val d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod : (i.val * d + k.val) % d = k.val := by
      have hk : k.val < d := k.isLt
      rw [Nat.mul_comm i.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    simp [rInitMultiData, multiLimb, d, cap, hlt, hdiv, hmod]
  refine ⟨htb, ⟨⟨⟨hsrc, fun _ => fits_zero w₁⟩, fits_zero w₁, fun _ _ => rfl⟩, htb.comap _, ?_,
    by simp [rInitMultiData, packedWords_zero], by
      have : bidirRegs r cap ≠ r * d ∧ bidirRegs r cap ≠ r * d + 1 ∧ ¬bidirRegs r cap < r * d := by
        dsimp [bidirRegs, multiRegs, d]
        omega
      simp [RData.comap, Function.comp_apply, rBidirMultiMap_size, rSizeReg, rInitMultiData, d, cap,
        this.1, this.2.1, this.2.2]⟩, fun addr ha => by simp [rInitMultiData, ha]⟩
  rw [rData_comap_castAdd]
  refine ⟨htb.1.comap _, hsrc, by simp [rInitMultiData, multiBaseReg],
    by simp [rInitMultiData, multiWidthReg], fun i j hj => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      simpa only [Data.comap_regs, Function.comp_apply, RData.toData_regs, hdig i k]
        using Nat.mod_lt _ hrad, fun i => by
      simp only [value, multiLimbList, List.map_ofFn, Function.comp_def, Data.comap_regs,
        RData.toData_regs, hdig]
      exact (ofDigits_div_mod hrad (3 * oversampleCap C a) (srcRegs i)).trans
        (Nat.mod_eq_of_lt (lt_of_lt_of_le (hsrc i) hcap)),
    packedMem_zero_prefix ..⟩

/-- Uncharged mathematical operation-input replacement overwriting the `3 * oversampleCap C a`
limbs of every `input i = true` source register with the canonical `radix w₂` digits of
`encode o i`, mirroring `SubroutineCode.prepare` on the multi-limb layout. -/
@[expose] def rPrepareMulti {O : Type*} {r : ℕ} (C a w₂ : ℕ) (input : Fin r → Bool)
    (encode : O → Fin r → ℕ) (o : O) (tgt : RData (rRandBidirRegs r C a)) :
    RData (rRandBidirRegs r C a) where
  regs q :=
    let d := 3 * oversampleCap C a
    if h : q.val < r * d then
      let i : Fin r := ⟨q.val / d, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      if input i = true then (encode o i / radix w₂ ^ (q.val % d)) % radix w₂ else tgt.regs q
    else tgt.regs q
  mem := tgt.mem
  frontier := tgt.frontier

private theorem rPrepareMulti_rel {O : Type*} {B : Basis} {r k_init C a base w₁ w₂ : ℕ}
    (P : SubroutineCode B r k_init) {encode : O → Fin r → ℕ} {o : O} {src : RData r}
    {tgt : RData (rRandBidirRegs r C a)} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (htb : tgt.Bounded w₂)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (tgt.comap (rBidirMultiMap r (oversampleCap C a))))
    (hfit : ∀ i, P.input i = true → Fits w₁ (encode o i)) :
    let tgt' := rPrepareMulti C a w₂ P.input encode o tgt
    tgt'.Bounded w₂ ∧
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ (P.prepare encode o src)
        (tgt'.comap (rBidirMultiMap r (oversampleCap C a))) := by
  let cap := oversampleCap C a
  let d := 3 * cap
  have hd_pos : 0 < d := by dsimp [d, cap, oversampleCap]; omega
  have hrad : 0 < radix w₂ := Nat.zero_lt_of_lt (one_lt_radix hw₂)
  have hcap : 2 ^ w₁ ≤ radix w₂ ^ d := two_pow_le_radix_three_mul hw₂ (by
    dsimp [cap, oversampleCap]
    calc w₁ ≤ C * w₂ := hC
      _ ≤ (2 * C + a + 1) * w₂ := Nat.mul_le_mul_right w₂ (by omega))
  have htb' : (rPrepareMulti C a w₂ P.input encode o tgt).Bounded w₂ :=
    ⟨⟨fun q => by
      dsimp [rPrepareMulti]
      split_ifs
      · exact lt_trans (Nat.mod_lt _ hrad)
          (Nat.pow_lt_pow_right (by omega) (Nat.div_lt_self (by omega) (by decide)))
      · exact htb.regs_fits q
      · exact htb.regs_fits q, htb.1.2⟩, htb.2.1, htb.2.2⟩
  have hdig : ∀ (i : Fin r) (k : Fin (3 * oversampleCap C a)),
      (rPrepareMulti C a w₂ P.input encode o tgt).regs
          (Fin.castAdd 3 (Fin.castAdd r (multiLimb r (3 * oversampleCap C a) i k))) =
        if P.input i = true then (encode o i / radix w₂ ^ k.val) % radix w₂
        else tgt.regs (Fin.castAdd 3 (Fin.castAdd r (multiLimb r (3 * oversampleCap C a) i k))) :=
    fun i k => by
      have hlt := multiLimb_lt r d i k
      have hdiv : (i.val * d + k.val) / d = i.val := by
        have hk : k.val < d := k.isLt
        rw [Nat.mul_comm i.val d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hk, Nat.add_zero]
      have hmod : (i.val * d + k.val) % d = k.val := by
        have hk : k.val < d := k.isLt
        rw [Nat.mul_comm i.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      simp [rPrepareMulti, multiLimb, d, cap, hlt, hdiv, hmod]
  have hd := hrel.data_rel
  rw [rData_comap_castAdd] at hd
  refine ⟨htb', P.prepare_bounded hrel.src_bounded hfit, htb'.comap _, ?_, hrel.frontier_eq, ?_⟩
  · rw [rData_comap_castAdd]
    refine ⟨htb'.1.comap _, (P.prepare_bounded hrel.src_bounded hfit).regs_fits,
      by simpa [rPrepareMulti, multiBaseReg, d, cap] using hd.base_eq,
      by simpa [rPrepareMulti, multiWidthReg, d, cap] using hd.width_eq, fun i j hj => ?_,
      fun i => ?_, hd.packed⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      simp only [Data.comap_regs, Function.comp_apply, RData.toData_regs, hdig i k]
      split_ifs
      · exact Nat.mod_lt _ hrad
      · exact hd.limbs_bounded i _ hj
    · by_cases hi : P.input i = true
      · simp only [value, multiLimbList, List.map_ofFn, Function.comp_def, Data.comap_regs,
          RData.toData_regs, SubroutineCode.prepare, SubroutineCode.prepareRegs]
        simp only [hi, ↓reduceIte]
        refine (congrArg (Nat.ofDigits (radix w₂)) (congrArg List.ofFn (funext fun x => ?_))).trans
          ((ofDigits_div_mod hrad (3 * oversampleCap C a) (encode o i)).trans
            (Nat.mod_eq_of_lt (lt_of_lt_of_le (hfit i hi) hcap)))
        exact (hdig i x).trans (ite_eq_left_iff.mpr fun hn => absurd hi hn)
      · have heq : P.prepareRegs encode o src.regs i = src.regs i := by
          simp [SubroutineCode.prepareRegs, hi]
        have hreg := hd.reg_eq i
        dsimp only [SubroutineCode.prepare, RData.toData]
        rw [heq]
        refine (value_congr fun j hj => ?_).trans hreg
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
        dsimp only [Data.comap, RData.toData, Function.comp_apply]
        rw [hdig i k, ite_eq_right_iff.mpr fun h => absurd h hi]
  · have hge : ¬bidirRegs r cap < r * d := by
      dsimp [bidirRegs, multiRegs, d]
      omega
    simpa [RData.comap, rBidirMultiMap_size, rSizeReg, rPrepareMulti, d, cap, hge] using
      hrel.size_eq

/-- Adaptive-adversary flat `RProgram` execution contract matching `compileRCodeRand_program`:
fault-free, peak frontier `≤ base + packedWords S_peak w₁ w₂`, almost surely halting, expected time
`≤ T`, and limiting halting mass on every `rBidirHaltedFiber` equal to `μ y`. -/
@[expose] def FiberExecRProgramDist {B : Basis} {r : ℕ} (C a base w₁ w₂ : ℕ)
    (p : RProgram B (rRandBidirRegs r C a)) (tgt : RData (rRandBidirRegs r C a))
    (μ : PMF (RData r)) (T : ℝ≥0∞) (S_peak : ℕ) : Prop :=
  let Lp := base + packedWords S_peak w₁ w₂
  RDemonicFaultFree w₂ p ⟨0, tgt⟩ ∧
  PeakFrontierLe w₂ Lp p ⟨0, tgt⟩ ∧
  AlmostSurelyHaltsDemonic w₂ p ⟨0, tgt⟩ ∧
  expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T ∧
  ∀ (adv : RAdv (rRandBidirRegs r C a)) (y : RData r),
    (⨆ t : ℕ, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
      (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)) = μ y

private def cfgBounded {r : ℕ} (w : ℕ) : RCfg r → Prop
  | .running s => s.data.Bounded w
  | .halted _ d => d.Bounded w
  | .faulted => True

private theorem stepRandResizable_bounded {B : Basis} {r w : ℕ}
    (advStep : RState r → ℕ → ℕ) (p : RProgram B r) {cfg cfg' : RCfg r}
    (hcfg : cfgBounded w cfg) (hmem : cfg' ∈ (stepRandResizable w advStep p cfg).eval.support) :
    cfgBounded w cfg' := by
  cases cfg with
  | faulted =>
    simp only [stepRandResizable, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    subst hmem
    trivial
  | halted v d =>
    simp only [stepRandResizable, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact hcfg
  | running s =>
    dsimp only [stepRandResizable] at hmem
    cases hp : p[s.pc]? with
    | none =>
      simp only [hp, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
      subst hmem
      trivial
    | some ins =>
      rw [hp] at hmem
      cases ins with
      | op o =>
        cases he : evalResizable w o s.data with
        | none =>
          simp only [he, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
          subst hmem
          trivial
        | some x =>
          simp only [he, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
          subst hmem
          exact hcfg.evalResizable he
      | jump t =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
        subst hmem
        exact hcfg
      | branch c t =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
        subst hmem
        exact hcfg
      | halt i =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
        subst hmem
        exact hcfg
      | rand dst src =>
        by_cases hf : Fits w (s.data.regs src)
        · simp only [hf, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] at hmem
          supp_cases hmem with ⟨k, _, rfl⟩
          exact hcfg.set (lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) hf)
        · simp only [hf, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
          subst hmem
          trivial
      | grow dst =>
        by_cases hf : Fits w (s.data.frontier + 1)
        · simp only [hf, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
          subst hmem
          exact hcfg.grow hf (demonicGrow_advGrowMem w (advStep s) s.data.frontier 1 s.data.mem)
        · simp only [hf, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
          subst hmem
          trivial
      | shrink =>
        by_cases hk : 1 ≤ s.data.frontier
        · simp only [hk, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
          subst hmem
          exact hcfg.shrink hk
        · simp only [hk, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
          subst hmem
          trivial

private theorem evalRandDemonic_halted_bounded {B : Basis} {r w : ℕ}
    (adv : RAdv r) (p : RProgram B r) (t : ℕ) {s : RState r} (hs : s.data.Bounded w)
    {v : ℕ} {d : RData r} (hpos : evalRandDemonic w adv p t s (.halted v d) ≠ 0) :
    d.Bounded w := by
  have hgen : ∀ (t : ℕ) (adv : RAdv r) (cfg cfg' : RCfg r), cfgBounded w cfg →
      cfg' ∈ (runRandResizable w adv p t cfg).eval.support → cfgBounded w cfg' := by
    intro t
    induction t with
    | zero =>
      intro adv cfg cfg' hc hm
      simp only [runRandResizable, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
      exact hm ▸ hc
    | succ t ih =>
      intro adv cfg cfg' hc hm
      simp only [runRandResizable, ProbComp.eval_bind] at hm
      supp_cases hm with ⟨mid, hmid, hrest⟩
      exact ih (adv.shift 1) mid cfg' (stepRandResizable_bounded (adv 0) p hc hmid) hrest
  exact hgen t adv (.running s) (.halted v d) hs ((PMF.mem_support_iff _ _).mpr hpos)

private theorem tsum_halted_eq_of_support {r : ℕ} (g : RCfg r → ℝ≥0∞)
    (hsupp : ∀ cfg, cfg ∉ Set.range (fun q : ℕ × RData r => RCfg.halted q.1 q.2) → g cfg = 0) :
    (∑' q : ℕ × RData r, g (.halted q.1 q.2)) = ∑' cfg, g cfg := by
  have hinj : Function.Injective fun q : ℕ × RData r => RCfg.halted q.1 q.2 := fun _ _ h => by
    injection h with h1 h2
    exact Prod.ext h1 h2
  exact (tsum_eq_tsum_of_ne_zero_bij
    (fun q : Function.support (fun q : ℕ × RData r => g (.halted q.1 q.2)) =>
      RCfg.halted q.val.1 q.val.2)
    (fun _ _ h => Subtype.ext (hinj h))
    (fun cfg hcfg => by
      obtain ⟨q, rfl⟩ : cfg ∈ Set.range (fun q : ℕ × _ => RCfg.halted q.1 q.2) :=
        by_contra fun hn => hcfg (hsupp cfg hn)
      exact ⟨⟨q, hcfg⟩, rfl⟩)
    (fun _ => rfl)).symm

open scoped Classical in
private theorem haltedPair_mass_eq_one {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ}
    (hfib : FiberExecRProgramDist C a base w₁ w₂ p tgt μ T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) :
    let f : ℕ × RData (rRandBidirRegs r C a) → ℝ≥0∞ :=
      fun q => ⨆ t : ℕ, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted q.1 q.2)
    HasSum f 1 ∧
      (∀ q, f q ≠ 0 →
        RMultiRel r (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r C a base w₁ w₂ q.2)
          (q.2.comap (rBidirMultiMap r (oversampleCap C a))) ∧
        ∀ addr < base, q.2.mem addr = tgt.mem addr) ∧
      ∀ y, (∑' q, if rRandDecode r C a base w₁ w₂ q.2 = y then f q else 0) = μ y := by
  let f : ℕ × RData (rRandBidirRegs r C a) → ℝ≥0∞ :=
    fun q => ⨆ t : ℕ, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted q.1 q.2)
  let good : RData (rRandBidirRegs r C a) → Prop := fun d =>
    RMultiRel r (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r C a base w₁ w₂ d)
      (d.comap (rBidirMultiMap r (oversampleCap C a))) ∧
    ∀ addr < base, d.mem addr = tgt.mem addr
  have hmono : ∀ q : ℕ × RData (rRandBidirRegs r C a),
      Monotone fun t => evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted q.1 q.2) := fun q =>
    evalRandDemonic_halted_mono w₂ adv p ⟨0, tgt⟩ q.1 q.2
  have hle_one : (∑' q, f q) ≤ 1 := by
    dsimp only [f]
    rw [ENNReal.tsum_iSup_of_monotone hmono]
    refine iSup_le fun t => ?_
    let hfn := (Set.range fun q : ℕ × RData (rRandBidirRegs r C a) =>
      RCfg.halted q.1 q.2).indicator (evalRandDemonic w₂ adv p t ⟨0, tgt⟩)
    have hbij : (∑' q : ℕ × RData (rRandBidirRegs r C a),
        evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted q.1 q.2)) = ∑' cfg, hfn cfg :=
      (tsum_congr fun q => by simp [hfn]).trans
        (tsum_halted_eq_of_support hfn fun _ hn => Set.indicator_of_notMem hn _)
    exact hbij.le.trans ((tsum_le_tsum (Set.indicator_le_self _ _)).trans (PMF.tsum_coe _).le)
  have hby_y : ∀ y, (∑' q, if good q.2 ∧ rRandDecode r C a base w₁ w₂ q.2 = y then f q else 0) =
      μ y := fun y => by
    rw [← hfib.2.2.2.2 adv y]
    have hstep : ∀ t, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
        (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y) =
        ∑' q : ℕ × RData (rRandBidirRegs r C a),
          if good q.2 ∧ rRandDecode r C a base w₁ w₂ q.2 = y then
            evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted q.1 q.2)
          else 0 := fun t => by
      rw [PMF.toOuterMeasure_apply]
      let g := (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y).indicator
        (evalRandDemonic w₂ adv p t ⟨0, tgt⟩)
      rw [← tsum_halted_eq_of_support g fun cfg hc => Set.indicator_of_notMem
        (fun hm => by obtain ⟨v, d, h, _⟩ := hm; exact hc ⟨(v, d), h.symm⟩) _]
      refine tsum_congr fun q => ?_
      have hiff : RCfg.halted q.1 q.2 ∈ rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y ↔
          good q.2 ∧ rRandDecode r C a base w₁ w₂ q.2 = y := by
        constructor
        · rintro ⟨v, d, heq, hrel, hmem⟩
          injection heq with hv hd
          subst hv
          subst hd
          have hdeq : rRandDecode r C a base w₁ w₂ q.2 = y := rDecode_eq hrel
          exact ⟨⟨hdeq.symm ▸ hrel, hmem⟩, hdeq⟩
        · exact fun hq => ⟨q.1, q.2, rfl, hq.2 ▸ hq.1.1, hq.1.2⟩
      dsimp only [g, Set.indicator]
      by_cases hq : good q.2 ∧ rRandDecode r C a base w₁ w₂ q.2 = y
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hq hn),
          ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr hq) hn)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hq),
          ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hq)]
    simp_rw [hstep]
    rw [← ENNReal.tsum_iSup_of_monotone fun q => by
      split_ifs <;> [exact hmono q; exact monotone_const]]
    exact tsum_congr fun q => by
      split_ifs <;> [rfl; exact (iSup_const (a := (0 : ℝ≥0∞)) (ι := ℕ)).symm]
  have hgood_sum : (∑' q, if good q.2 then f q else 0) = 1 :=
    calc (∑' q, if good q.2 then f q else 0)
        = ∑' q, ∑' y, if good q.2 ∧ rRandDecode r C a base w₁ w₂ q.2 = y then f q else 0 :=
          tsum_congr fun q => by by_cases hg : good q.2 <;> simp [hg]
      _ = ∑' y, ∑' q, if good q.2 ∧ rRandDecode r C a base w₁ w₂ q.2 = y then f q else 0 :=
          tsum_comm
      _ = ∑' y, μ y := tsum_congr hby_y
      _ = 1 := PMF.tsum_coe μ
  have hbad_zero : (∑' q, if ¬good q.2 then f q else 0) = 0 := by
    have hsplit : (∑' q, f q) =
        (∑' q, if good q.2 then f q else 0) + ∑' q, if ¬good q.2 then f q else 0 := by
      rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
      refine tsum_congr fun q => by split_ifs <;> simp
    rw [hgood_sum] at hsplit
    have hle : 1 + (∑' q, if ¬good q.2 then f q else 0) ≤ 1 := hsplit ▸ hle_one
    by_contra hne
    exact not_lt_of_ge hle (ENNReal.lt_add_right ENNReal.one_ne_top hne)
  have htotal : (∑' q, f q) = 1 := le_antisymm hle_one (hgood_sum ▸
    CompleteLattice.summable.tsum_le_tsum (fun q => by split_ifs <;> simp)
      CompleteLattice.summable)
  have hsupp_good : ∀ q, f q ≠ 0 → good q.2 := fun q hne => by
    by_contra hng
    have := tsum_eq_zero_iff.mp hbad_zero q
    simp only [hng, not_false_eq_true, ↓reduceIte] at this
    exact hne this
  refine ⟨CompleteLattice.summable.hasSum_iff.mpr htotal, hsupp_good, fun y => ?_⟩
  rw [← hby_y y]
  refine tsum_congr fun q => ?_
  by_cases hg : good q.2
  · by_cases hdy : rRandDecode r C a base w₁ w₂ q.2 = y
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hdy hn),
        ite_eq_left_iff.mpr (fun hn => absurd ⟨hg, hdy⟩ hn)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hdy),
        ite_eq_right_iff.mpr (fun h => absurd h.2 hdy)]
  · have hfq : f q = 0 := by_contra fun hne => hg (hsupp_good q hne)
    change (if _ then f q else 0) = if _ then f q else 0
    rw [hfq]
    split_ifs <;> rfl

/-- Limiting halted physical-state distribution of `p` under adaptive adversary `adv` for any
`FiberExecRProgramDist` witness. -/
noncomputable def haltedDataPMF {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ}
    (hfib : FiberExecRProgramDist C a base w₁ w₂ p tgt μ T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) : PMF (RData (rRandBidirRegs r C a)) :=
  PMF.map Prod.snd ⟨fun q : ℕ × RData (rRandBidirRegs r C a) =>
      ⨆ t : ℕ, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted q.1 q.2),
    (haltedPair_mass_eq_one hfib adv).1⟩

open scoped Classical in
private theorem haltedDataPMF_spec {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ} (htb : tgt.Bounded w₂)
    (hfib : FiberExecRProgramDist C a base w₁ w₂ p tgt μ T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) :
    (haltedDataPMF hfib adv).map (rRandDecode r C a base w₁ w₂) = μ ∧
      ∀ d ∈ (haltedDataPMF hfib adv).support, d.Bounded w₂ ∧
        RMultiRel r (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r C a base w₁ w₂ d)
          (d.comap (rBidirMultiMap r (oversampleCap C a))) ∧
        ∀ addr < base, d.mem addr = tgt.mem addr := by
  obtain ⟨_, hgood, hmap⟩ := haltedPair_mass_eq_one hfib adv
  refine ⟨?_, fun d hd => ?_⟩
  · ext y
    let p0 : PMF (ℕ × RData (rRandBidirRegs r C a)) :=
      ⟨fun q => ⨆ t : ℕ, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted q.1 q.2),
        (haltedPair_mass_eq_one hfib adv).1⟩
    change (p0.map Prod.snd |>.map (rRandDecode r C a base w₁ w₂)) y = μ y
    rw [PMF.map_comp, PMF.map_apply, ← hmap y]
    exact tsum_congr fun q => by
      by_cases h : rRandDecode r C a base w₁ w₂ q.2 = y
      · simp only [Function.comp_apply, h, ↓reduceIte]
        rfl
      · simp [h, Ne.symm h]
  · obtain ⟨⟨v, d'⟩, hvd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hd
    have hne : (⨆ t : ℕ, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted v d')) ≠ 0 := hvd
    obtain ⟨t, ht⟩ : ∃ t, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted v d') ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (by simp [hall])
    exact ⟨evalRandDemonic_halted_bounded adv p t htb ht, hgood (v, d') hne⟩

private theorem fiber_cast_dist {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ₁ μ₂ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ} (h : μ₁ = μ₂)
    (hf : FiberExecRProgramDist C a base w₁ w₂ p tgt μ₁ T S_peak) :
    FiberExecRProgramDist C a base w₁ w₂ p tgt μ₂ T S_peak :=
  h ▸ hf

private theorem haltedDataPMF_cast {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ₁ μ₂ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ} (h : μ₁ = μ₂)
    (hf : FiberExecRProgramDist C a base w₁ w₂ p tgt μ₁ T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) :
    haltedDataPMF (fiber_cast_dist h hf) adv = haltedDataPMF hf adv := by
  subst h
  rfl

private theorem compileRCodeRand_fiber {isExact : Bool} {r C a base w₁ w₂ S_peak : ℕ}
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : Fits w₂ (base + packedWords S_peak w₁ w₂)) (out : Fin (rRandBidirRegs r C a))
    (htb : tgt.Bounded w₂)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (tgt.comap (rBidirMultiMap r (oversampleCap C a))))
    (hex : ExecRCodeDist w₁ c src μ T S_peak) :
    FiberExecRProgramDist C a base w₁ w₂ ((compileRCodeRand isExact C a c).program out) tgt μ
      ((rRandStepFactor C a w₁ w₂ (rMaxConstBits c) : ℝ≥0∞) * T +
        (rRandBodyOverhead r C a w₁ w₂ : ℝ≥0∞)) S_peak := by
  have hprog := compileRCodeRand_program (isExact := isExact) (C := C) (a := a) (base := base)
    (S_peak := S_peak) hw₂ hC hfit out htb hrel hex
  refine ⟨hprog.1, hprog.2.1, hprog.2.2.1, hprog.2.2.2.1.trans (le_of_eq ?_), hprog.2.2.2.2⟩
  dsimp only [rRandStepFactor, rRandBodyOverhead]
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_assoc]
  · simp only [hle, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc]

private theorem pullbackHalted {B : Basis} {α β : Type*} {r C a base w₁ w₂ S_peak : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ_s : PMF α} {T : ℝ≥0∞} (proj : α → RData r)
    (mk : α → RData (rRandBidirRegs r C a) → β) (dec : β → α)
    (getData : β → RData (rRandBidirRegs r C a))
    (hdec : ∀ x d, proj x = rRandDecode r C a base w₁ w₂ d → dec (mk x d) = x)
    (hdata : ∀ x d, getData (mk x d) = d) (htb : tgt.Bounded w₂)
    (hfib : FiberExecRProgramDist C a base w₁ w₂ p tgt (μ_s.map proj) T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) :
    ∃ ν : PMF β, ν.map dec = μ_s ∧ ν.map getData = haltedDataPMF hfib adv ∧
      ∀ b ∈ ν.support, (getData b).Bounded w₂ ∧
        RMultiRel r (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r C a base w₁ w₂ (getData b))
          ((getData b).comap (rBidirMultiMap r (oversampleCap C a))) ∧
        ∀ addr < base, (getData b).mem addr = tgt.mem addr := by
  obtain ⟨hdmap, hdsupp⟩ := haltedDataPMF_spec htb hfib adv
  let pb := pmfPullback μ_s (haltedDataPMF hfib adv) proj (rRandDecode r C a base w₁ w₂) hdmap
  refine ⟨pb.map fun q => mk q.1 q.2, ?_, ?_, fun b hb => ?_⟩
  · rw [PMF.map_comp, ← pmfPullback_map_fst μ_s (haltedDataPMF hfib adv) proj
      (rRandDecode r C a base w₁ w₂) hdmap]
    exact pmfMap_congr_on pb fun q hq => hdec q.1 q.2 (pmfPullback_support hdmap hq).2.2
  · simpa [PMF.map_comp, Function.comp_def, hdata] using pmfPullback_map_snd μ_s
      (haltedDataPMF hfib adv) proj (rRandDecode r C a base w₁ w₂) hdmap
  · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    rw [hdata]
    exact hdsupp q.2 (pmfPullback_support hdmap hq).2.1

private theorem tsum_affine_cons {α β : Type*} (ν_t : PMF α) (ν : PMF β) (dec : α → β)
    (hmap : ν_t.map dec = ν) (T_st : β → ℝ≥0∞) (F ov T_r : ℝ≥0∞) (len : ℕ) :
    (∑' t, ν_t t * (F * T_st (dec t) + ov)) + (F * T_r + (len : ℝ≥0∞) * ov) =
      F * ((∑' t, ν t * T_st t) + T_r) + ((len + 1 : ℕ) : ℝ≥0∞) * ov := by
  have h1 : (∑' t, ν t * T_st t) = ∑' t, ν_t t * T_st (dec t) := by
    rw [← hmap, Cslib.Probability.PMF.tsum_map_mul]
  simp_rw [mul_add, tsum_add, ← mul_assoc]
  have h2 : (∑' t, ν_t t * F * T_st (dec t)) = F * ∑' t, ν_t t * T_st (dec t) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => by ring
  rw [h1, h2, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Nat.cast_succ, add_mul, one_mul]
  ac_rfl

/-- Multi-operation adaptive-adversary flat-`RProgram` execution relation lifting
`Resizable.Randomized.StateTransitionImpl` modulo `rBidirHaltedFiber`. -/
inductive FiberStateSteps {B B_src : Basis} {r_ds k_init C a w₁ : ℕ} (base w₂ : ℕ)
    {P : SubroutineCode B_src r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (opProg : RProgram B (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a)) :
    ℕ → List D.Op → PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))) →
      PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))) → ℝ≥0∞ →
      ℝ≥0∞ → Prop where
  | nil (idx : ℕ) (ν : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))) :
      FiberStateSteps base w₂ cert opProg advOp idx [] ν ν 0 0
  | cons {idx : ℕ} {o : D.Op} {ops : List D.Op}
      {ν ν_final : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))}
      {μ_step : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)) →
        PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))}
      {T_step : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)) → ℝ≥0∞}
      {T_rest C_rest : ℝ≥0∞} :
      (∀ t ∈ ν.support,
        let tgtIn := rPrepareMulti C a w₂ P.input cert.encode o t.data
        ∃ hfib : FiberExecRProgramDist C a base w₁ w₂ opProg tgtIn
            ((μ_step t).map (rRandDecode r_ds C a base w₁ w₂ ∘ CoupledState.data))
            (T_step t) (cert.peakSpaceBound t.state o),
          (μ_step t).map CoupledState.data = haltedDataPMF hfib (advOp idx tgtIn) ∧
          ∀ q ∈ (μ_step t).support, ∃ res : D.Result o,
            D.step t.state o q.state res ∧
            cert.decode o (rRandDecode r_ds C a base w₁ w₂ q.data).regs = some res ∧
            cert.rep q.seed q.state (rRandDecode r_ds C a base w₁ w₂ q.data) ∧
            ∀ addr < base, q.data.mem addr = t.data.mem addr) →
      FiberStateSteps base w₂ cert opProg advOp (idx + 1) ops (ν.bind μ_step) ν_final
        T_rest C_rest →
      FiberStateSteps base w₂ cert opProg advOp idx (o :: ops) ν ν_final
        ((∑' t, ν t * T_step t) + T_rest)
        ((∑' t, ν t * (cert.charge t.state o : ℝ≥0∞)) + C_rest)

/-- `FiberStateSteps` preserves caller prefix memory `[0, base)`. -/
theorem FiberStateSteps.caller_mem {B B_src : Basis} {r_ds k_init C a w₁ base w₂ : ℕ}
    {P : SubroutineCode B_src r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    {cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀}
    {opProg : RProgram B (rRandBidirRegs r_ds C a)}
    {advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a)}
    {bg : ℕ → ℕ} {idx : ℕ} {ops : List D.Op}
    {ν₁ ν₂ : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))}
    {T₁ C₁ : ℝ≥0∞} (h : FiberStateSteps base w₂ cert opProg advOp idx ops ν₁ ν₂ T₁ C₁)
    (h₀ : ∀ t ∈ ν₁.support, ∀ addr < base, t.data.mem addr = bg addr) :
    ∀ q ∈ ν₂.support, ∀ addr < base, q.data.mem addr = bg addr := by
  induction h with
  | nil _ _ => exact h₀
  | cons hs _ ih =>
    refine ih fun q hq => ?_
    supp_cases hq with ⟨t, ht, hqt⟩
    obtain ⟨_, _, _, _, hcm⟩ := (hs t ht).2.2 q hqt
    exact fun addr ha => (hcm addr ha).trans (h₀ t ht addr ha)

private theorem lift_fiberStateSteps {isExact : Bool} {r_ds k_init C a base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (out : Fin (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {ops : List D.Op} (idx : ℕ)
    {ν_s ν_sf : PMF (CoupledState cert.Seed D.State (RData r_ds))} {T_s C_s : ℝ≥0∞}
    (hsteps : cert.ExecSteps ops ν_s ν_sf T_s C_s)
    {ν_t : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))}
    (hmap : ν_t.map (fun t => ⟨t.seed, t.state, rRandDecode r_ds C a base w₁ w₂ t.data⟩) = ν_s)
    (hsupp : ∀ t ∈ ν_t.support, t.data.Bounded w₂ ∧
      RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ t.data)
        (t.data.comap (rBidirMultiMap r_ds (oversampleCap C a))) ∧
      D.ValidOpSeq t.state ops ∧ PeakFitsOpSeq w₂ base
        (fun s o => packedWords (cert.peakSpaceBound s o) w₁ w₂) t.state ops) :
    let opProg := (compileRCodeRand isExact C a P.code).program out
    let F := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
    let ov := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    ∃ ν_tf, FiberStateSteps base w₂ cert opProg advOp idx ops ν_t ν_tf
        (F * T_s + (ops.length : ℝ≥0∞) * ov) C_s ∧
      ν_tf.map (fun t => ⟨t.seed, t.state, rRandDecode r_ds C a base w₁ w₂ t.data⟩) = ν_sf ∧
      ∀ q ∈ ν_tf.support, q.data.Bounded w₂ ∧
        RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ q.data)
          (q.data.comap (rBidirMultiMap r_ds (oversampleCap C a))) := by
  classical
  let decCS : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)) →
      CoupledState cert.Seed D.State (RData r_ds) :=
    fun t => ⟨t.seed, t.state, rRandDecode r_ds C a base w₁ w₂ t.data⟩
  let opProg := (compileRCodeRand isExact C a P.code).program out
  let F := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
  let ov := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
  induction hsteps generalizing idx ν_t with
  | nil _ =>
    refine ⟨ν_t, ?_, hmap, fun q hq => ⟨(hsupp q hq).1, (hsupp q hq).2.1⟩⟩
    simpa using FiberStateSteps.nil (base := base) (w₂ := w₂) (cert := cert) (opProg := opProg)
      (advOp := advOp) idx ν_t
  | @cons o os ν ν_sf μ_s T_st T_r C_r hst _ ih =>
    have hone : ∀ t : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)),
        t ∈ ν_t.support →
        ∃ (μ_t : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))),
          μ_t.map decCS = μ_s (decCS t) ∧
          let tgtIn := rPrepareMulti C a w₂ P.input cert.encode o t.data
          ∃ hfib : FiberExecRProgramDist C a base w₁ w₂ opProg tgtIn
              ((μ_s (decCS t)).map CoupledState.data) (F * T_st (decCS t) + ov)
              (cert.peakSpaceBound t.state o),
            μ_t.map CoupledState.data = haltedDataPMF hfib (advOp idx tgtIn) ∧
            ∀ q ∈ μ_t.support, q.data.Bounded w₂ ∧
              RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂
                (rRandDecode r_ds C a base w₁ w₂ q.data)
                (q.data.comap (rBidirMultiMap r_ds (oversampleCap C a))) ∧
              ∀ addr < base, q.data.mem addr = t.data.mem addr := fun t ht => by
      obtain ⟨htb, hrel, hv, hpf⟩ := hsupp t ht
      have hts : decCS t ∈ ν.support := hmap ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
      have hprep := rPrepareMulti_rel P hw₂ hC htb hrel (cert.arguments_fit o hv.1)
      have hfib := compileRCodeRand_fiber (isExact := isExact) (C := C) (a := a) (base := base)
        (S_peak := cert.peakSpaceBound t.state o) hw₂ hC hpf.1 out hprep.1 hprep.2
        (by simpa [Resizable.Randomized.StateTransitionImpl.prepare] using (hst (decCS t) hts).1)
      let adv := advOp idx (rPrepareMulti C a w₂ P.input cert.encode o t.data)
      obtain ⟨μ, hmd, hmdata, hmsupp⟩ := pullbackHalted CoupledState.data
        (fun x d => ⟨x.seed, x.state, d⟩) decCS CoupledState.data
        (fun ⟨_, _, _⟩ _ h => by simpa [decCS] using h.symm) (fun _ _ => rfl) hprep.1 hfib adv
      exact ⟨μ, hmd, hfib, hmdata, hmsupp⟩
    let μ_t : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)) →
        PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))) :=
      fun t => if ht : t ∈ ν_t.support then (hone t ht).choose else PMF.pure t
    have hbind : (ν_t.bind μ_t).map decCS = ν.bind μ_s := by
      rw [← hmap, PMF.map_bind, PMF.bind_map]
      ext x
      simp only [PMF.bind_apply]
      refine tsum_congr fun t => ?_
      by_cases ht : t ∈ ν_t.support
      · simp only [μ_t, ht, ↓reduceDIte, (hone t ht).choose_spec.1]
        rfl
      · rw [PMF.mem_support_iff] at ht
        push Not at ht
        simp [ht]
    have hnext_supp : ∀ q ∈ (ν_t.bind μ_t).support, q.data.Bounded w₂ ∧
        RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ q.data)
          (q.data.comap (rBidirMultiMap r_ds (oversampleCap C a))) ∧
        D.ValidOpSeq q.state os ∧ PeakFitsOpSeq w₂ base
          (fun s o => packedWords (cert.peakSpaceBound s o) w₁ w₂) q.state os := by
      intro q hq
      supp_cases hq with ⟨t, ht, hqt⟩
      have hspec := (hone t ht).choose_spec
      simp only [μ_t, ht, ↓reduceDIte] at hqt
      obtain ⟨hqb, hqr, _⟩ := hspec.2.choose_spec.2 q hqt
      have hts : decCS t ∈ ν.support := hmap ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
      have hqs : decCS q ∈ (μ_s (decCS t)).support :=
        hspec.1 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hqt, rfl⟩
      obtain ⟨_, hst_d, _⟩ := (hst (decCS t) hts).2 (decCS q) hqs
      exact ⟨hqb, hqr, (hsupp t ht).2.2.1.2 _ _ hst_d, (hsupp t ht).2.2.2.2 _ _ hst_d⟩
    obtain ⟨ν_tf, hrest, hfmap, hfsupp⟩ := ih (idx + 1) hbind hnext_supp
    have hcons := FiberStateSteps.cons (base := base) (w₂ := w₂) (cert := cert) (opProg := opProg)
      (advOp := advOp)
      (T_step := fun t => F * T_st (decCS t) + ov) (fun t ht => by
        have hspec := (hone t ht).choose_spec
        obtain ⟨hfib, hdm, hqdata⟩ := hspec.2
        have hts : decCS t ∈ ν.support := hmap ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
        have hmu_eq : (μ_t t).map (rRandDecode r_ds C a base w₁ w₂ ∘ CoupledState.data) =
            (μ_s (decCS t)).map CoupledState.data := by
          have h1 : (μ_t t).map decCS = μ_s (decCS t) := by
            rw [show μ_t t = (hone t ht).choose from by simp only [μ_t, ht, ↓reduceDIte]]
            exact hspec.1
          rw [← h1, PMF.map_comp]
          rfl
        refine ⟨fiber_cast_dist hmu_eq.symm hfib, ?_, fun q hq => ?_⟩
        · rw [haltedDataPMF_cast hmu_eq.symm hfib]
          rw [show μ_t t = (hone t ht).choose from by simp only [μ_t, ht, ↓reduceDIte]]
          exact hdm
        simp only [μ_t, ht, ↓reduceDIte] at hq
        have hqs : decCS q ∈ (μ_s (decCS t)).support :=
          hspec.1 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩
        obtain ⟨res, hst_d, hdec, hrep', _⟩ := (hst (decCS t) hts).2 (decCS q) hqs
        exact ⟨res, hst_d, hdec, hrep', (hqdata q hq).2.2⟩) hrest
    have hT_eq := tsum_affine_cons ν_t ν decCS hmap T_st F ov T_r os.length
    have hC_eq : (∑' t, ν_t t * (cert.charge t.state o : ℝ≥0∞)) + C_r =
        (∑' t, ν t * (cert.charge t.state o : ℝ≥0∞)) + C_r := by
      rw [← hmap, Cslib.Probability.PMF.tsum_map_mul ν_t decCS
        fun u => (cert.charge u.state o : ℝ≥0∞)]
    exact ⟨ν_tf, hT_eq ▸ hC_eq ▸ hcons, hfmap, hfsupp⟩

/-- End-to-end adaptive-adversary flat-`RProgram` sequence lifting for
`Resizable.Randomized.StateTransitionImpl` (starting at `srcBase = 0`) modulo `rBidirHaltedFiber`,
preserving tight resting and peak frontiers `base + packedWords S w₁ w₂`, caller prefix `[0, base)`,
single-state seed-marginal bounds, and expected amortized step dilation. -/
theorem adjustRRandStateTransition_seq_program {isExact : Bool} {r_ds k_init C a base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (out : Fin (rRandBidirRegs r_ds C a))
    (advInit : RAdv (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a))
    {src₀ : RData r_ds} {tgt₀ : RData (rRandBidirRegs r_ds C a)} (ops : List D.Op)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (htb₀ : tgt₀.Bounded w₂)
    (hrel₀ : RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ src₀
      (tgt₀.comap (rBidirMultiMap r_ds (oversampleCap C a))))
    (hsfr₀ : src₀.frontier = 0) (hpar₀ : ∀ j, src₀.regs (P.initParams j) = params j)
    (hfit₀_w₁ : Fits w₁ (cert.spaceBound s₀))
    (hfit₀_w₂ : Fits w₂ (base + packedWords (cert.spaceBound s₀) w₁ w₂))
    (hv : D.ValidOpSeq s₀ ops)
    (hpeak_w₁ : PeakFitsOpSeq w₁ 0 cert.peakSpaceBound s₀ ops)
    (hpeak_w₂ : PeakFitsOpSeq w₂ base
      (fun s o => packedWords (cert.peakSpaceBound s o) w₁ w₂) s₀ ops) :
    let initProg := (compileRCodeRand isExact C a P.initCode).program out
    let opProg := (compileRCodeRand isExact C a P.code).program out
    let T_init' := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.initCode) : ℝ≥0∞) * cert.initTime +
      (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    let F_op := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
    let ov_op := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    ∃ (ν₀ : PMF (cert.Seed × RData (rRandBidirRegs r_ds C a)))
      (ν_final : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))))
      (T_ops' C_ops : ℝ≥0∞)
      (hfib₀ : FiberExecRProgramDist C a base w₁ w₂ initProg tgt₀
        (ν₀.map (rRandDecode r_ds C a base w₁ w₂ ∘ Prod.snd)) T_init' (cert.spaceBound s₀)),
      ν₀.map Prod.snd = haltedDataPMF hfib₀ advInit ∧
      (∀ p ∈ ν₀.support, p.2.Bounded w₂ ∧
        cert.rep p.1 s₀ (rRandDecode r_ds C a base w₁ w₂ p.2) ∧
        base ≤ p.2.frontier ∧ p.2.frontier ≤ base + packedWords (cert.spaceBound s₀) w₁ w₂ ∧
        ∀ addr < base, p.2.mem addr = tgt₀.mem addr) ∧
      FiberStateSteps base w₂ cert opProg advOp 0 ops (ν₀.map fun p => ⟨p.1, s₀, p.2⟩) ν_final
        T_ops' C_ops ∧
      (∀ s_fin, (∀ q ∈ ν_final.support, q.state = s_fin) →
        ∀ θ, (ν_final.map CoupledState.seed) θ ≤ cert.seedSlack * cert.seedLaw s_fin θ) ∧
      (∀ q ∈ ν_final.support, q.data.Bounded w₂ ∧
        cert.rep q.seed q.state (rRandDecode r_ds C a base w₁ w₂ q.data) ∧
        base ≤ q.data.frontier ∧
        q.data.frontier ≤ base + packedWords (cert.spaceBound q.state) w₁ w₂ ∧
        ∀ addr < base, q.data.mem addr = tgt₀.mem addr) ∧
      T_init' + T_ops' +
          F_op * ∑' q, ν_final q * (cert.potential q.seed (rRandDecode r_ds C a base w₁ w₂ q.data) :
            ℝ≥0∞) ≤
        T_init' + F_op * ((cert.initPotential : ℝ≥0∞) + C_ops) + (ops.length : ℝ≥0∞) * ov_op := by
  obtain ⟨ν₀_s, he_init, hseed₀_s, hsupp₀_all⟩ := cert.init_exec hrel₀.src_bounded hsfr₀ hpar₀
    (by simpa using hfit₀_w₁)
  obtain ⟨ν_sf, T_ops, C_ops, hsteps, hseed, hrep_f, hamort⟩ := cert.steps_expected_amortized ops
    (ν₀_s.map fun p => ⟨p.1, s₀, p.2⟩)
    (fun _ ht => by supp_cases ht; exact hv)
    (fun _ ht => by supp_cases ht; exact hpeak_w₁)
    (fun s hs θ => by
      obtain ⟨p, hp⟩ := ν₀_s.support_nonempty
      cases hs _ ((PMF.mem_support_map_iff ..).mpr ⟨p, hp, rfl⟩)
      simpa [PMF.map_comp, Function.comp_def] using hseed₀_s θ)
    (fun _ ht => by supp_cases ht with ⟨p, hp, rfl⟩; exact (hsupp₀_all p hp).1)
    (fun _ => ⟨s₀, fun _ ht => by supp_cases ht; rfl⟩)
  have hfib₀ := compileRCodeRand_fiber (isExact := isExact) (C := C) (a := a) (base := base)
    (S_peak := cert.spaceBound s₀) hw₂ hC hfit₀_w₂ out htb₀ hrel₀ (by simpa using he_init)
  obtain ⟨ν₀, hν₀_fst, hν₀_snd, hν₀_raw⟩ := pullbackHalted Prod.snd
    (fun p d => (p.1, d)) (fun p => (p.1, rRandDecode r_ds C a base w₁ w₂ p.2)) Prod.snd
    (fun ⟨_, _⟩ _ h => Prod.ext rfl h.symm) (fun _ _ => rfl) htb₀ hfib₀ advInit
  have hν₀_dec : ν₀.map (rRandDecode r_ds C a base w₁ w₂ ∘ Prod.snd) = ν₀_s.map Prod.snd := by
    simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.snd) hν₀_fst
  have hcs_map : (ν₀.map fun p => (⟨p.1, s₀, p.2⟩ : CoupledState _ _ _)).map
      (fun t => (⟨t.seed, t.state, rRandDecode r_ds C a base w₁ w₂ t.data⟩ : CoupledState _ _ _)) =
      ν₀_s.map fun p => (⟨p.1, s₀, p.2⟩ : CoupledState _ _ _) := by
    conv_rhs => rw [← hν₀_fst]
    simp only [PMF.map_comp]
    rfl
  obtain ⟨ν_final, hsteps_t, hfmap, hfsupp⟩ := lift_fiberStateSteps cert out advOp hw₂ hC 0 hsteps
    hcs_map fun _ ht => by
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      exact ⟨(hν₀_raw p hp).1, (hν₀_raw p hp).2.1, hv, hpeak_w₂⟩
  have hcaller_f := hsteps_t.caller_mem fun _ ht => by
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    exact (hν₀_raw p hp).2.2
  let F_op := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
  let ov_op := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
  refine ⟨ν₀, ν_final, F_op * T_ops + (ops.length : ℝ≥0∞) * ov_op, C_ops,
    fiber_cast_dist hν₀_dec.symm hfib₀,
    hν₀_snd.trans (haltedDataPMF_cast hν₀_dec.symm hfib₀ _).symm,
    fun p hp => ?_, hsteps_t, fun s_fin hsf θ => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨hb, hr, hm⟩ := hν₀_raw p hp
    have hrep := (hsupp₀_all _ (hν₀_fst ▸ (PMF.mem_support_map_iff ..).mpr ⟨p, hp, rfl⟩)).1
    exact ⟨hb, hrep, hr.frontier_eq ▸ Nat.le_add_right _ _, hr.frontier_eq ▸
      Nat.add_le_add_left (packedWords_mono (by simpa using (cert.frontier_le hrep).2.1) le_rfl) _,
      hm⟩
  · have : ν_final.map CoupledState.seed = ν_sf.map CoupledState.seed := by
      rw [← hfmap, PMF.map_comp]
      rfl
    exact this ▸ hseed s_fin (fun _ hq => by
      obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp (hfmap ▸ hq)
      exact hsf t ht) θ
  · obtain ⟨hb, hr⟩ := hfsupp q hq
    have hrep := hrep_f ⟨q.seed, q.state, rRandDecode r_ds C a base w₁ w₂ q.data⟩
      (hfmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)
    exact ⟨hb, hrep, hr.frontier_eq ▸ Nat.le_add_right _ _, hr.frontier_eq ▸
      Nat.add_le_add_left (packedWords_mono (by simpa using (cert.frontier_le hrep).2.1) le_rfl) _,
      hcaller_f q hq⟩
  · have hpot_eq : (∑' q, ν_final q *
        (cert.potential q.seed (rRandDecode r_ds C a base w₁ w₂ q.data) : ℝ≥0∞)) =
        ∑' q, ν_sf q * (cert.potential q.seed q.data : ℝ≥0∞) := by
      have h := Cslib.Probability.PMF.tsum_map_mul ν_final
        (fun t => (⟨t.seed, t.state, rRandDecode r_ds C a base w₁ w₂ t.data⟩ : CoupledState _ _ _))
        (fun u => (cert.potential u.seed u.data : ℝ≥0∞))
      rw [hfmap] at h
      exact h.symm
    have hinit_pot : (∑' t, (ν₀_s.map fun p => (⟨p.1, s₀, p.2⟩ : CoupledState _ _ _)) t *
        (cert.potential t.seed t.data : ℝ≥0∞)) ≤ (cert.initPotential : ℝ≥0∞) := by
      rw [Cslib.Probability.PMF.tsum_map_mul]
      calc (∑' p, ν₀_s p * (cert.potential p.1 p.2 : ℝ≥0∞))
          ≤ ∑' p, ν₀_s p * (cert.initPotential : ℝ≥0∞) := by
            refine tsum_le_tsum fun p => ?_
            by_cases hp : p ∈ ν₀_s.support
            · gcongr
              exact (hsupp₀_all p hp).2.1
            · rw [PMF.mem_support_iff] at hp
              push Not at hp
              simp [hp]
        _ = (cert.initPotential : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hbase_le : T_ops + ∑' q, ν_sf q * (cert.potential q.seed q.data : ℝ≥0∞) ≤
        (cert.initPotential : ℝ≥0∞) + C_ops :=
      calc T_ops + ∑' q, ν_sf q * (cert.potential q.seed q.data : ℝ≥0∞)
          ≤ C_ops + ∑' t, (ν₀_s.map fun p => (⟨p.1, s₀, p.2⟩ : CoupledState _ _ _)) t *
              (cert.potential t.seed t.data : ℝ≥0∞) := hamort
        _ ≤ C_ops + (cert.initPotential : ℝ≥0∞) := by gcongr
        _ = (cert.initPotential : ℝ≥0∞) + C_ops := add_comm _ _
    rw [hpot_eq]
    let T_init' := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.initCode) : ℝ≥0∞) * cert.initTime +
      (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    calc T_init' + (F_op * T_ops + (ops.length : ℝ≥0∞) * ov_op) +
            F_op * ∑' q, ν_sf q * (cert.potential q.seed q.data : ℝ≥0∞)
        = T_init' + F_op * (T_ops + ∑' q, ν_sf q * (cert.potential q.seed q.data : ℝ≥0∞)) +
            (ops.length : ℝ≥0∞) * ov_op := by
          rw [mul_add]
          ac_rfl
      _ ≤ T_init' + F_op * ((cert.initPotential : ℝ≥0∞) + C_ops) + (ops.length : ℝ≥0∞) * ov_op := by
          gcongr

/-- Multi-operation adaptive-adversary flat-`RProgram` execution relation lifting
`Resizable.Randomized.ObliviousSequenceImpl` modulo `rBidirHaltedFiber`. -/
inductive FiberOblivSteps {B B_src : Basis} {r_ds k_init C a : ℕ} (base w₁ w₂ : ℕ)
    (P : SubroutineCode B_src r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (spaceBound : List S.Op → ℕ) (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o))
    (opProg : RProgram B (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a)) :
    ℕ → List S.Op → List S.Op →
      PMF (SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a))) →
      PMF (SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a))) → ℝ≥0∞ → Prop where
  | nil (idx : ℕ) (prefOps : List S.Op)
      (ν : PMF (SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a)))) :
      FiberOblivSteps base w₁ w₂ P S Latent spaceBound peakSpaceBound encode decode opProg advOp
        idx prefOps [] ν ν 0
  | cons {idx : ℕ} {prefOps : List S.Op} {o : S.Op} {ops : List S.Op}
      {ν ν_final : PMF (SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a)))}
      {μ_step : SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a)) →
        PMF (StepOutcome Latent (S.Result o) (RData (rRandBidirRegs r_ds C a)))}
      {T_step : SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a)) → ℝ≥0∞}
      {T_rest : ℝ≥0∞} :
      (∀ t ∈ ν.support,
        let tgtIn := rPrepareMulti C a w₂ P.input encode o t.data
        ∃ hfib : FiberExecRProgramDist C a base w₁ w₂ opProg tgtIn
            ((μ_step t).map (rRandDecode r_ds C a base w₁ w₂ ∘ StepOutcome.data))
            (T_step t) (peakSpaceBound prefOps o),
          (μ_step t).map StepOutcome.data = haltedDataPMF hfib (advOp idx tgtIn) ∧
          ∀ q ∈ (μ_step t).support, q.data.Bounded w₂ ∧
            base ≤ q.data.frontier ∧
            q.data.frontier ≤ base + packedWords (spaceBound (prefOps ++ [o])) w₁ w₂ ∧
            decode o (rRandDecode r_ds C a base w₁ w₂ q.data).regs = some q.result ∧
            ∀ addr < base, q.data.mem addr = t.data.mem addr) →
      FiberOblivSteps base w₁ w₂ P S Latent spaceBound peakSpaceBound encode decode opProg advOp
        (idx + 1) (prefOps ++ [o]) ops (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final
        T_rest →
      FiberOblivSteps base w₁ w₂ P S Latent spaceBound peakSpaceBound encode decode opProg advOp
        idx prefOps (o :: ops) ν ν_final ((∑' t, ν t * T_step t) + T_rest)

private theorem lift_fiberOblivSteps {isExact : Bool} {r_ds k_init C a base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {Latent : Type z}
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (out : Fin (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (idx : ℕ) {prefOps remOps : List S.Op}
    {ν_s ν_sf : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_s : ℝ≥0∞}
    (hsteps : Resizable.Randomized.ExecSteps P S Latent w₁ 0 spaceBound peakSpaceBound encode
      decode prefOps remOps ν_s ν_sf T_s)
    {ν_t : PMF (SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a)))}
    (hmap : ν_t.map (fun t => ⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data, t.transcript⟩) =
      ν_s)
    (hsupp : ∀ t ∈ ν_t.support, t.data.Bounded w₂ ∧
      RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ t.data)
        (t.data.comap (rBidirMultiMap r_ds (oversampleCap C a))))
    (hpeak_w₂ : Resizable.Randomized.ObliviousPeakFits w₂ base
      (fun ps o => packedWords (peakSpaceBound ps o) w₁ w₂) prefOps remOps) :
    let opProg := (compileRCodeRand isExact C a P.code).program out
    let F := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
    let ov := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    ∃ ν_tf, FiberOblivSteps base w₁ w₂ P S Latent spaceBound peakSpaceBound encode decode opProg
        advOp idx prefOps remOps ν_t ν_tf (F * T_s + (remOps.length : ℝ≥0∞) * ov) ∧
      ν_tf.map (fun t => ⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data, t.transcript⟩) = ν_sf ∧
      ∀ q ∈ ν_tf.support, q.data.Bounded w₂ ∧
        RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ q.data)
          (q.data.comap (rBidirMultiMap r_ds (oversampleCap C a))) := by
  classical
  let decSO : SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a)) →
      SeqOutcome Latent S.Result (RData r_ds) :=
    fun t => ⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data, t.transcript⟩
  let opProg := (compileRCodeRand isExact C a P.code).program out
  let F := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
  let ov := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
  induction hsteps generalizing idx ν_t with
  | nil pref _ =>
    refine ⟨ν_t, ?_, hmap, hsupp⟩
    simpa using FiberOblivSteps.nil (base := base) (w₁ := w₁) (w₂ := w₂) (P := P) (S := S)
      (Latent := Latent) (spaceBound := spaceBound) (peakSpaceBound := peakSpaceBound)
      (encode := encode) (decode := decode) (opProg := opProg) (advOp := advOp) idx pref ν_t
  | @cons pref o os ν ν_sf μ_s T_st T_r hst _ ih =>
    let decSt : StepOutcome Latent (S.Result o) (RData (rRandBidirRegs r_ds C a)) →
        StepOutcome Latent (S.Result o) (RData r_ds) :=
      fun q => ⟨q.latent, rRandDecode r_ds C a base w₁ w₂ q.data, q.result⟩
    have hone : ∀ t, t ∈ ν_t.support →
        ∃ (μ_t : PMF (StepOutcome Latent (S.Result o) (RData (rRandBidirRegs r_ds C a)))),
          μ_t.map decSt = μ_s (decSO t) ∧
          let tgtIn := rPrepareMulti C a w₂ P.input encode o t.data
          ∃ hfib : FiberExecRProgramDist C a base w₁ w₂ opProg tgtIn
              ((μ_s (decSO t)).map StepOutcome.data) (F * T_st (decSO t) + ov)
              (peakSpaceBound pref o),
            μ_t.map StepOutcome.data = haltedDataPMF hfib (advOp idx tgtIn) ∧
            ∀ q ∈ μ_t.support, q.data.Bounded w₂ ∧
              RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂
                (rRandDecode r_ds C a base w₁ w₂ q.data)
                (q.data.comap (rBidirMultiMap r_ds (oversampleCap C a))) ∧
              ∀ addr < base, q.data.mem addr = t.data.mem addr := fun t ht => by
      obtain ⟨htb, hrel⟩ := hsupp t ht
      have hts : decSO t ∈ ν.support := hmap ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
      have hprep := rPrepareMulti_rel P hw₂ hC htb hrel (hst (decSO t) hts).2.1
      have hfib := compileRCodeRand_fiber (isExact := isExact) (C := C) (a := a) (base := base)
        (S_peak := peakSpaceBound pref o) hw₂ hC hpeak_w₂.1 out hprep.1 hprep.2
        (by simpa using (hst (decSO t) hts).2.2.2.1)
      let adv := advOp idx (rPrepareMulti C a w₂ P.input encode o t.data)
      obtain ⟨μ, hmd, hmdata, hmsupp⟩ := pullbackHalted StepOutcome.data
        (fun x d => ⟨x.latent, d, x.result⟩) decSt StepOutcome.data
        (fun ⟨_, _, _⟩ _ h => by simpa [decSt] using h.symm) (fun _ _ => rfl) hprep.1 hfib adv
      exact ⟨μ, hmd, hfib, hmdata, hmsupp⟩
    let μ_t : SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a)) →
        PMF (StepOutcome Latent (S.Result o) (RData (rRandBidirRegs r_ds C a))) :=
      fun t => if ht : t ∈ ν_t.support then (hone t ht).choose else
        (μ_s (decSO t)).map fun q => ⟨q.latent, t.data, q.result⟩
    have hbind : (ν_t.bind fun t => (μ_t t).map (t.appendStep o)).map decSO =
        ν.bind fun t => (μ_s t).map (t.appendStep o) := by
      rw [← hmap, PMF.map_bind, PMF.bind_map]
      ext x
      simp only [PMF.bind_apply]
      refine tsum_congr fun t => ?_
      by_cases ht : t ∈ ν_t.support
      · have hcomm : ((μ_t t).map (t.appendStep o)).map decSO =
            (μ_s (decSO t)).map ((decSO t).appendStep o) := by
          have h1 : (μ_t t).map decSt = μ_s (decSO t) := by
            rw [show μ_t t = (hone t ht).choose from by simp only [μ_t, ht, ↓reduceDIte]]
            exact (hone t ht).choose_spec.1
          rw [← h1, PMF.map_comp, PMF.map_comp]
          rfl
        rw [hcomm]
        rfl
      · rw [PMF.mem_support_iff] at ht
        push Not at ht
        simp [ht]
    obtain ⟨ν_tf, hrest, hfmap, hfsupp⟩ := ih (idx + 1) hbind (fun q hq => by
      supp_cases hq with ⟨t, ht, hqt⟩
      obtain ⟨s, hs, rfl⟩ := hqt
      simp only [μ_t, ht, ↓reduceDIte] at hs
      have hqd := (hone t ht).choose_spec.2.choose_spec.2 s hs
      exact ⟨hqd.1, hqd.2.1⟩) hpeak_w₂.2
    have hcons := FiberOblivSteps.cons (base := base) (w₁ := w₁) (w₂ := w₂)
      (T_step := fun t => F * T_st (decSO t) + ov) (fun t ht => by
      have hspec := (hone t ht).choose_spec
      obtain ⟨hfib, hdm, hqd⟩ := hspec.2
      have hts : decSO t ∈ ν.support := hmap ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
      have hmu_eq : (μ_t t).map (rRandDecode r_ds C a base w₁ w₂ ∘ StepOutcome.data) =
          (μ_s (decSO t)).map StepOutcome.data := by
        have h1 : (μ_t t).map decSt = μ_s (decSO t) := by
          rw [show μ_t t = (hone t ht).choose from by simp only [μ_t, ht, ↓reduceDIte]]
          exact hspec.1
        rw [← h1, PMF.map_comp]
        rfl
      refine ⟨fiber_cast_dist hmu_eq.symm hfib, ?_, fun q hq => ?_⟩
      · rw [haltedDataPMF_cast hmu_eq.symm hfib]
        rw [show μ_t t = (hone t ht).choose from by simp only [μ_t, ht, ↓reduceDIte]]
        exact hdm
      simp only [μ_t, ht, ↓reduceDIte] at hq
      have hqs : decSt q ∈ (μ_s (decSO t)).support :=
        hspec.1 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩
      obtain ⟨_, ⟨_, hfr, _⟩, hdec, _⟩ := (hst (decSO t) hts).2.2.2.2 (decSt q) hqs
      obtain ⟨hqb, hqr, hcm⟩ := hqd q hq
      exact ⟨hqb, hqr.frontier_eq ▸ Nat.le_add_right _ _,
        hqr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (by simpa using hfr) le_rfl) base,
        hdec, hcm⟩) hrest
    have hT_eq := tsum_affine_cons ν_t ν decSO hmap T_st F ov T_r os.length
    exact ⟨ν_tf, hT_eq ▸ hcons, hfmap, hfsupp⟩

/-- End-to-end adaptive-adversary flat-`RProgram` sequence lifting for
`Resizable.Randomized.ObliviousSequenceImpl` (starting at `srcBase = 0`) modulo
`rBidirHaltedFiber`, preserving `S.Contract ops` verbatim alongside tight resting/peak frontiers
`base + packedWords S w₁ w₂`, caller prefix `[0, base)`, and expected step dilation. -/
theorem adjustRObliviousSequence_seq_program {isExact : Bool} {r_ds k_init C a base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S w₁ 0 params)
    (out : Fin (rRandBidirRegs r_ds C a))
    (advInit : RAdv (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a))
    {src₀ : RData r_ds} {tgt₀ : RData (rRandBidirRegs r_ds C a)} (ops : List S.Op)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (htb₀ : tgt₀.Bounded w₂)
    (hrel₀ : RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ src₀
      (tgt₀.comap (rBidirMultiMap r_ds (oversampleCap C a))))
    (hsfr₀ : src₀.frontier = 0) (hpar₀ : ∀ j, src₀.regs (P.initParams j) = params j)
    (hfit₀_w₁ : Fits w₁ (cert.spaceBound []))
    (hfit₀_w₂ : Fits w₂ (base + packedWords (cert.spaceBound []) w₁ w₂))
    (hv : S.ValidOpSeq ops)
    (hpeak_w₁ : Resizable.Randomized.ObliviousPeakFits w₁ 0 cert.peakSpaceBound [] ops)
    (hpeak_w₂ : Resizable.Randomized.ObliviousPeakFits w₂ base
      (fun ps o => packedWords (cert.peakSpaceBound ps o) w₁ w₂) [] ops) :
    let initProg := (compileRCodeRand isExact C a P.initCode).program out
    let opProg := (compileRCodeRand isExact C a P.code).program out
    let T_init' := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.initCode) : ℝ≥0∞) * cert.initTime +
      (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    let F_op := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
    let ov_op := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    ∃ (ν₀ : PMF (LatentState cert.Latent (RData (rRandBidirRegs r_ds C a))))
      (ν_final : PMF (SeqOutcome cert.Latent S.Result (RData (rRandBidirRegs r_ds C a))))
      (T_ops' : ℝ≥0∞)
      (hfib₀ : FiberExecRProgramDist C a base w₁ w₂ initProg tgt₀
        (ν₀.map (rRandDecode r_ds C a base w₁ w₂ ∘ LatentState.data)) T_init'
        (cert.spaceBound [])),
      ν₀.map LatentState.data = haltedDataPMF hfib₀ advInit ∧
      (∀ t ∈ ν₀.support, t.data.Bounded w₂ ∧
        ∀ addr < base, t.data.mem addr = tgt₀.mem addr) ∧
      FiberOblivSteps base w₁ w₂ P S cert.Latent cert.spaceBound cert.peakSpaceBound cert.encode
        cert.decode opProg advOp 0 [] ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops' ∧
      (∀ t ∈ ν_final.support, t.data.Bounded w₂ ∧
        base ≤ t.data.frontier ∧
        t.data.frontier ≤ base + packedWords (cert.spaceBound ops) w₁ w₂ ∧
        ∀ addr < base, t.data.mem addr = tgt₀.mem addr) ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_init' + T_ops' ≤
        T_init' + F_op * ((cert.initPotential : ℝ≥0∞) + (cert.totalCharge ops : ℝ≥0∞)) +
          (ops.length : ℝ≥0∞) * ov_op := by
  obtain ⟨ν₀_s, he_init, hinv₀, _⟩ := cert.init_exec hrel₀.src_bounded hsfr₀ hpar₀
    (by simpa using hfit₀_w₁)
  obtain ⟨ν_sf, T_ops, hsteps, hcontract, hcost⟩ := cert.steps_exec ops ν₀_s hv hpeak_w₁ hinv₀
  have hfib₀ := compileRCodeRand_fiber (isExact := isExact) (C := C) (a := a) (base := base)
    (S_peak := cert.spaceBound []) hw₂ hC hfit₀_w₂ out htb₀ hrel₀ (by simpa using he_init)
  obtain ⟨ν₀, hν₀_fst, hν₀_snd, hν₀_supp⟩ := pullbackHalted LatentState.data
    (fun p d => (⟨p.latent, d⟩ : LatentState cert.Latent _))
    (fun t => (⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data⟩ : LatentState cert.Latent _))
    LatentState.data (fun ⟨_, _⟩ _ h => by simpa using h.symm) (fun _ _ => rfl) htb₀ hfib₀ advInit
  have hν₀_dec : ν₀.map (rRandDecode r_ds C a base w₁ w₂ ∘ LatentState.data) =
      ν₀_s.map LatentState.data := by
    simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map LatentState.data) hν₀_fst
  have hso_map : (ν₀.map SeqOutcome.ofLatentState).map
      (fun t : SeqOutcome cert.Latent S.Result (RData (rRandBidirRegs r_ds C a)) =>
        (⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data, t.transcript⟩ :
          SeqOutcome cert.Latent S.Result (RData r_ds))) =
      ν₀_s.map SeqOutcome.ofLatentState := by
    conv_rhs => rw [← hν₀_fst]
    simp only [PMF.map_comp]
    rfl
  obtain ⟨ν_final, hsteps_t, hfmap, hfsupp⟩ := lift_fiberOblivSteps out advOp hw₂ hC 0 hsteps
    hso_map (fun t ht => by
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      exact ⟨(hν₀_supp u hu).1, (hν₀_supp u hu).2.1⟩) hpeak_w₂
  have hfr_src := hsteps.frontier_le fun t ht => by
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    exact cert.frontier_le hinv₀ u hu
  have hcaller_f : ∀ t ∈ ν_final.support, ∀ addr < base, t.data.mem addr = tgt₀.mem addr := by
    have haux : ∀ {idx pref rem ν₁ ν₂ T₁}, FiberOblivSteps base w₁ w₂ P S cert.Latent
        cert.spaceBound
        cert.peakSpaceBound cert.encode cert.decode
        ((compileRCodeRand isExact C a P.code).program out) advOp idx pref rem ν₁ ν₂ T₁ →
        (∀ t ∈ ν₁.support, ∀ addr < base, t.data.mem addr = tgt₀.mem addr) →
        ∀ t ∈ ν₂.support, ∀ addr < base, t.data.mem addr = tgt₀.mem addr := by
      intro idx pref rem ν₁ ν₂ T₁ h h₀
      induction h with
      | nil _ _ _ => exact h₀
      | cons hs _ ih =>
        refine ih fun t ht => ?_
        supp_cases ht with ⟨u, hu, hut⟩
        obtain ⟨s, hs', rfl⟩ := hut
        exact fun addr ha => ((hs u hu).2.2 s hs').2.2.2.2 addr ha |>.trans (h₀ u hu addr ha)
    exact haux hsteps_t fun t ht => by
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      exact (hν₀_supp u hu).2.2
  have htr : ν_final.map SeqOutcome.transcript = ν_sf.map SeqOutcome.transcript := by
    rw [← hfmap, PMF.map_comp]
    rfl
  let F_op := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
  let ov_op := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
  refine ⟨ν₀, ν_final, F_op * T_ops + (ops.length : ℝ≥0∞) * ov_op,
    fiber_cast_dist hν₀_dec.symm hfib₀,
    hν₀_snd.trans (haltedDataPMF_cast hν₀_dec.symm hfib₀ _).symm,
    fun t ht => ⟨(hν₀_supp t ht).1, (hν₀_supp t ht).2.2⟩, hsteps_t,
    fun t ht => ?_, htr ▸ hcontract, ?_⟩
  · obtain ⟨hb, hr⟩ := hfsupp t ht
    have hts : (⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data, t.transcript⟩ :
        SeqOutcome _ _ _) ∈ ν_sf.support := hfmap ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
    have hfr := (hfr_src _ hts).2.1
    exact ⟨hb, hr.frontier_eq ▸ Nat.le_add_right _ _,
      hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (by simpa using hfr) le_rfl) base,
      hcaller_f t ht⟩
  · rw [← add_assoc]
    gcongr
    exact hcost

end Cslib.DataStructure.WordRAM.Resizable.WordSize
