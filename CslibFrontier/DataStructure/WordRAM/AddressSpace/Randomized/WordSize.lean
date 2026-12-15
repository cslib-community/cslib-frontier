/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Randomized
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequence
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.WordSize

/-!
# Randomized word-size adjustment for three-address-space data structures

This module lifts randomized three-address-space word-RAM data-structure certificates
(`Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl` and
`Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequenceImpl`) running at uniform CPU
and port width `w₁` over `wordBasis isExact` (either `Basis.exact` or `Basis.standard`) to uniform
exact-basis certificates running at target CPU and port width `w₂`, with `3 ≤ w₂` (implied by the
`4`-word initialization header fit), and with `w₁ ≤ C * w₂` and `Fits w₂ w₁` whenever `w₂ < w₁`.
Compose with `.toStandard` to target `Basis.standard`.

A single computable `DSCode` (`adjustRandDSCode isExact C a P`) reuses `initStateHeaderCode`,
`wrapFromInit`, the port layout (`stateBase`, `opReadState`, `inputBase`), and the packed adapters
(`packInput`, `packState`, `unpackState`) at capacity `oversampleCap C a`, dispatching at runtime on
`w₂ < w₁` between `compileMultiRand` (for any oversampling parameter `a : ℕ`) and `compileSingle`,
independent of `w₁`, `w₂`, and the certificate. In both resize modes the adjusted `initFrontier` is
`packedWords cert.initFrontier w₁ w₂` (preserving `initFrontier = 0` for empty-start `.full`
certificates). When `rm = .full`, `initCode` first grows one zero-initialized `.state` cell (`2`
steps, accounted for in `adjustCallOverhead .full true`), while `initPeak`, `spaceBound`, and
`peakSpaceBound` include `stateBase rm`.

Instantiating `adjust_init_sim` and `adjust_op_sim` with `compileMultiRandSubprogSim` yields one
shared `DSSim` certificate (`adjustRandDSSim`) carrying per-step bound `asSingleStepFactor` and
retry bound `0` when `w₁ ≤ w₂`, and per-step bound `asMultiRandStepFactor C a (asMaxConstBits ·)`
and retry-probability bound `asMultiRandRetryProb a w₂` when `w₂ < w₁`. Because
`asMultiRandRetryProb a w₂ ≤ 1 / 2`, the expected per-source-step dilation `c / (1 - q)` is bounded
above by the computable integer `adjustRandStepFactor`. Applying `DSSim.liftRand` and
`DSSim.liftObliv` then produces `adjustRandStateTransition` and `adjustObliviousSequence` for all
expected times in `ℝ≥0∞` (including `⊤`), with lossless transfer of full-width `w₁`-bit inputs and
outputs.

The simulation witness `adjustRandDSSim` and both certificate reductions are `noncomputable` because
their retry-probability and `initTime` fields use `ℝ≥0∞` operations. The compiled program
`adjustRandDSCode` and step-factor upper bound `adjustRandStepFactor` are computable. This module is
original library infrastructure and does not formalize a cited theorem.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustRandStepFactor`: computable upper bound
  on the expected per-source-step instruction dilation of `adjustRandDSCode`.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustRandDSCode`: computable uniform
  word-size-adjusted randomized `DSCode` dispatching at runtime between `compileMultiRand` and
  `compileSingle`.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustRandDSSim`: `DSSim` certificate backing
  `adjustRandDSCode` with retry-probability bound `0` when `w₁ ≤ w₂` and
  `asMultiRandRetryProb a w₂` when `w₂ < w₁`.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustRandStateTransition`:
  universe-polymorphic `Randomized.StateTransitionImpl` reduction from width `w₁` to width `w₂` via
  `adjustRandDSSim` and `DSSim.liftRand`, parametric in `rm : ResizeMode`, `isExact : Bool`, `C`,
  and `a`.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustObliviousSequence`:
  universe-polymorphic `Randomized.ObliviousSequenceImpl` reduction from width `w₁` to width `w₂`
  via `adjustRandDSSim` and `DSSim.liftObliv`, parametric in `rm : ResizeMode`, `isExact : Bool`,
  `C`, and `a`.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.WordSize

open scoped ENNReal
open Cslib.WordRAM (AddressSpaceStore Fits ResizeMode)
open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.WordSize
open Cslib.WordRAM.WordSize.AddressSpace
open Cslib.DataStructure (ObliviousSequenceSpec StateTransitionSpec)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Randomized (ObliviousPeakFits)

universe u v z

/-! ## Step-factor bound and uniform randomized wrapper -/

/-- Computable upper bound on the expected per-source-step instruction dilation of
`adjustRandDSCode`: `asSingleStepFactor` when `w₁ ≤ w₂`, and `2 * asMultiRandStepFactor C a maxBits`
when `w₂ < w₁` (using `asMultiRandRetryProb a w₂ ≤ 1 / 2` to bound `1 / (1 - q) ≤ 2`). -/
@[expose] def adjustRandStepFactor (C a w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then asSingleStepFactor else 2 * asMultiRandStepFactor C a maxBits

/-- Compile a `DSCode` over `wordBasis isExact` into a uniform exact-basis `DSCode` dispatching at
runtime on `w₂ < w₁` between `compileMultiRand` (at capacity `oversampleCap C a`, with
`3 * oversampleCap C a` limbs per source register) and `compileSingle`. When `rm = .full`,
`initCode` first grows one zero-initialized `.state` cell so callers start with
`packedWords initFrontier w₁ w₂` cells. Independent of `w₁`, `w₂`, and any implementation
certificate. -/
def adjustRandDSCode (isExact : Bool) (C a : ℕ) {rm : ResizeMode} {r : ℕ}
    (P : DSCode rm (wordBasis isExact) r) :
    DSCode rm .exact (adjustRegs r (oversampleCap C a)) where
  initCode :=
    .seq (initStateHeaderCode rm
        (fun _ => Nat.le_trans (Nat.le_add_left 2 (r + 15)) (le_max_left _ _))) <|
      wrapFromInit rm true
        (compileSingle isExact portIdx (callBase rm true) P.initCode)
        (compileMultiRand isExact C a portIdx (callBase rm true) P.initCode)
  opCode := wrapFromInit rm (opReadState rm)
    (compileSingle isExact portIdx (callBase rm (opReadState rm)) P.opCode)
    (compileMultiRand isExact C a portIdx (callBase rm (opReadState rm)) P.opCode)

/-! ## Shared `DSSim` certificate -/

private theorem randRetryProb_lt_one (a w₁ w₂ : ℕ) :
    (if w₁ ≤ w₂ then (0 : ℝ≥0∞) else asMultiRandRetryProb a w₂) < 1 := by
  split_ifs
  · exact zero_lt_one
  · exact asMultiRandRetryProb_lt_one a w₂

private theorem div_one_sub_le_adjustRandStepFactor (C a w₁ w₂ maxBits : ℕ) :
    ((if w₁ ≤ w₂ then asSingleStepFactor else asMultiRandStepFactor C a maxBits : ℕ) : ℝ≥0∞) /
      (1 - if w₁ ≤ w₂ then 0 else asMultiRandRetryProb a w₂) ≤
      (adjustRandStepFactor C a w₁ w₂ maxBits : ℝ≥0∞) := by
  unfold adjustRandStepFactor
  split_ifs
  · simp
  · have hq : asMultiRandRetryProb a w₂ ≤ (2 : ℝ≥0∞)⁻¹ :=
      (min_le_left _ _).trans_eq (one_div _)
    have hhalf : (2 : ℝ≥0∞)⁻¹ ≤ 1 - asMultiRandRetryProb a w₂ :=
      ENNReal.one_sub_inv_two ▸ tsub_le_tsub_left hq 1
    calc (asMultiRandStepFactor C a maxBits : ℝ≥0∞) / (1 - asMultiRandRetryProb a w₂)
        ≤ (asMultiRandStepFactor C a maxBits : ℝ≥0∞) / 2⁻¹ :=
          ENNReal.div_le_div_left hhalf _
      _ = ((2 * asMultiRandStepFactor C a maxBits : ℕ) : ℝ≥0∞) := by
          rw [div_eq_mul_inv, inv_inv, mul_comm, Nat.cast_mul, Nat.cast_ofNat]

private theorem compileMultiRand_armSim {isExact : Bool} {rm : ResizeMode} {readState : Bool}
    {C a r w₁ w₂ : ℕ}
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) (wordBasis isExact) r}
    {src : AddressSpaceStore ThreeAddressSpacePort}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    MultiArmSim readState w₁ w₂ c
      (compileMultiRand isExact C a portIdx (callBase rm readState) c)
      src (asMultiRandStepFactor C a (asMaxConstBits c)) (asMultiRandRetryProb a w₂) :=
  fun hdrOf {_ _} hp {_} hu =>
    ⟨compileMultiRandSubprogSim portIdx_injective (callBase rm readState) hdrOf (fun _ => 0)
        hw₂ hC hp,
      le_rfl, le_rfl, rfl, fun _ => id, fun _ _ => le_rfl, fun _ _ => id,
      CodeMacro.Sound.blockRel_entry _ hu⟩

/-- `DSSim` certificate lifting `P` from uniform width `w₁` over `wordBasis isExact` to uniform
width `w₂` over `Basis.exact` via `adjustRandDSCode isExact C a P`, parametric in `rm : ResizeMode`,
`isExact : Bool`, `C`, and oversampling parameter `a : ℕ`.

Uses `stateInv := PackedStateInv rm w₁ w₂ initFr₁`, `decodeState := unpackState rm w₁ w₂ initFr₁`,
`spaceMap := fun s => stateBase rm + packedWords s w₁ w₂`, `initFr₂ := packedWords initFr₁ w₁ w₂`,
`initPk₂ := stateBase rm + packedWords initPk₁ w₁ w₂`, additive overheads
`ovInit := adjustCallOverhead rm true` and `ovOp := adjustCallOverhead rm (opReadState rm)`,
per-step bounds `asSingleStepFactor` (when `w₁ ≤ w₂`) or
`asMultiRandStepFactor C a (asMaxConstBits ·)` (when `w₂ < w₁`), and retry-probability bounds
`qInit = qOp = if w₁ ≤ w₂ then 0 else asMultiRandRetryProb a w₂`. -/
@[expose] noncomputable def adjustRandDSSim {isExact : Bool} {rm : ResizeMode}
    {C a r w₁ w₂ : ℕ}
    (P : DSCode rm (wordBasis isExact) r)
    (outW₁ initFr₁ initPk₁ initOutLen₁ : ℕ) (initIn₁ : Cslib.WordRAM.AddressSpace)
    (hC : w₂ < w₁ → w₁ ≤ C * w₂)
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hinitIn_width : initIn₁.width = w₁)
    (hout_width : outW₁ = w₁)
    (hinitIn_fit : PackedPortFits (inputBase true) w₁ w₂ initIn₁.frontier)
    (hinitOut_fit : Fits w₂ (stateBase rm + packedWords initPk₁ w₁ w₂) →
      PackedPortFits 0 w₁ w₂ initOutLen₁) :
    DSSim w₁ w₂ w₁ w₂ outW₁ w₂ P (adjustRandDSCode isExact C a P)
      initFr₁ initPk₁ initOutLen₁ initIn₁ where
  spaceMap s := stateBase rm + packedWords s w₁ w₂
  spaceMap_mono _ _ h := Nat.add_le_add_left (packedWords_mono h le_rfl) _
  initFr₂ := packedWords initFr₁ w₁ w₂
  initPk₂ := stateBase rm + packedWords initPk₁ w₁ w₂
  initIn₂ := packInput true w₁ w₂ initOutLen₁ initFr₁ initIn₁
  initIn₂_bounded _ := packInput_bounded (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
  mapOpIn inp L := packInput (opReadState rm) w₁ w₂ L initFr₁ inp
  mapOpIn_bounded _ := packInput_bounded (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
  outLenMap L := packedWords L w₁ w₂
  decodeOut L := unpackAddressSpace 0 w₁ w₂ L
  stateInv := PackedStateInv rm w₁ w₂ initFr₁
  decodeState := unpackState rm w₁ w₂ initFr₁
  state_bounded h _ _ :=
    ⟨h.bounded (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit)),
      congrArg Cslib.WordRAM.AddressSpace.width h.2⟩
  state_frontier_le h := (congrArg Cslib.WordRAM.AddressSpace.frontier h.2).le
  cInit :=
    if w₁ ≤ w₂ then asSingleStepFactor
    else asMultiRandStepFactor C a (asMaxConstBits P.initCode)
  ovInit := adjustCallOverhead rm true
  qInit := if w₁ ≤ w₂ then 0 else asMultiRandRetryProb a w₂
  qInit_lt_one := by exact randRetryProb_lt_one a w₁ w₂
  cOp :=
    if w₁ ≤ w₂ then asSingleStepFactor
    else asMultiRandStepFactor C a (asMaxConstBits P.opCode)
  ovOp := adjustCallOverhead rm (opReadState rm)
  qOp := if w₁ ≤ w₂ then 0 else asMultiRandRetryProb a w₂
  qOp_lt_one := by exact randRetryProb_lt_one a w₁ w₂
  opCallOk _ inp₁ outL₁ _ :=
    inp₁.width = w₁ ∧
      PackedPortFits (inputBase (opReadState rm)) w₁ w₂ inp₁.frontier ∧
      PackedPortFits 0 w₁ w₂ outL₁
  init_sim hinb hfr hfit₂ hfit₁ := by
    exact adjust_init_sim hw₁_fit hinitIn_width hout_width hinitIn_fit (hinitOut_fit hfit₂)
      hinb hfr hfit₂ (fun hlt => lt_of_le_of_lt hfr (hfit₁.mono hlt.le)) fun hlt =>
        compileMultiRand_armSim (Nat.le_of_lt (two_lt_of_initIn_fit hinitIn_fit)) (hC hlt)
  op_sim hinv _ _ hfr hinb hok hfit₂ _ := by
    obtain ⟨hinw, hin_fit, hout_fit⟩ := hok
    exact adjust_op_sim hw₁_fit hout_width hinv hfr hinb hinw hin_fit hout_fit hfit₂ fun hlt =>
      compileMultiRand_armSim (Nat.le_of_lt (two_lt_of_initIn_fit hinitIn_fit)) (hC hlt)

/-! ## Randomized certificate reductions -/

/-- Lift a randomized seed-coupled three-address-space `Randomized.StateTransitionImpl` at uniform
width `w₁` over `wordBasis isExact` to width `w₂` over `Basis.exact` using the uniform compiled pair
`adjustRandDSCode isExact C a P`, via `adjustRandDSSim` and `DSSim.liftRand`, parametric in
`rm : ResizeMode`, `isExact : Bool`, `C`, and oversampling parameter `a : ℕ`.

Preserves `Seed`, `seedLaw`, `seedSlack`, and `singleState`, scales `initTime`, `initPotential`,
`potential`, and `charge` by `adjustRandStepFactor` (plus `adjustCallOverhead rm true` for
`initTime` and `adjustCallOverhead rm (opReadState rm)` for `charge`), and holds for all expected
times in `ℝ≥0∞` (including `⊤`). The lifted representation invariant pairs
`PackedStateInv rm w₁ w₂ cert.initFrontier st'` with
`cert.rep θ s (unpackState rm w₁ w₂ cert.initFrontier st')`. The `4`-word initialization header
requirement `hinitIn_fit` implies `3 ≤ w₂`, and `cert.initFrontier` is arbitrary. In both modes
`initFrontier` is `packedWords cert.initFrontier w₁ w₂` (preserving `initFrontier = 0` when
`cert.initFrontier = 0`). On `.full`, `initCode` grows one zero-initialized `.state` cell, while
`initPeak`, `spaceBound`, and `peakSpaceBound` include `stateBase rm`. Both `hC` and `hw₁_fit` are
guarded by `w₂ < w₁`, and both `hfit₀_w₁` and `hpeak_w₁` are guarded by `w₁ < w₂` and the
corresponding packed target peak fit. -/
@[expose] noncomputable def adjustRandStateTransition {isExact : Bool} {rm : ResizeMode}
    {C a r w₁ w₂ : ℕ} {P : DSCode rm (wordBasis isExact) r}
    {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ w₁ s₀)
    (hC : w₂ < w₁ → w₁ ≤ C * w₂)
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hinitIn_width : cert.initInput.width = w₁)
    (hout_width : cert.outWidth = w₁)
    (henc_width : ∀ {s} (o : D.Op), D.valid s o → (cert.encodeOp o).width = w₁)
    (hinitIn_fit : PackedPortFits (inputBase true) w₁ w₂ cert.initInput.frontier)
    (hinitOut_fit : Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      PackedPortFits 0 w₁ w₂ cert.initOutLen)
    (hfit₀_w₁ : w₁ < w₂ → Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      Fits w₁ cert.initPeak)
    (hopIn_fit : ∀ {s} (o : D.Op), D.valid s o →
      Fits w₂ (stateBase rm + packedWords (cert.peakSpaceBound s o) w₁ w₂) →
      PackedPortFits (inputBase (opReadState rm)) w₁ w₂ (cert.encodeOp o).frontier)
    (hopOut_fit : ∀ {s} (o : D.Op), D.valid s o →
      Fits w₂ (stateBase rm + packedWords (cert.peakSpaceBound s o) w₁ w₂) →
      PackedPortFits 0 w₁ w₂ (cert.outLen o))
    (hpeak_w₁ : w₁ < w₂ → ∀ {θ s st} (o : D.Op), cert.rep θ s st → D.valid s o →
      Fits w₂ (stateBase rm + packedWords (cert.peakSpaceBound s o) w₁ w₂) →
      Fits w₁ (cert.peakSpaceBound s o)) :
    Randomized.StateTransitionImpl (adjustRandDSCode isExact C a P) D w₂ w₂ s₀ :=
  (adjustRandDSSim P cert.outWidth cert.initFrontier cert.initPeak cert.initOutLen cert.initInput
    hC hw₁_fit hinitIn_width hout_width hinitIn_fit hinitOut_fit).liftRand cert
    (adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.initCode))
    (adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.opCode))
    (by exact div_one_sub_le_adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.initCode))
    (by exact div_one_sub_le_adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.opCode))
    (fun hfit₀ => (fits_src_and_tgt (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
      hfit₀ (fun hlt => hfit₀_w₁ hlt hfit₀)).1)
    (fun _ _ _ o hrep hv hfit _ =>
      ⟨(fits_src_and_tgt (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
          hfit (fun hlt => hpeak_w₁ hlt o hrep hv hfit)).1,
        fun _ _ => ⟨henc_width o hv, hopIn_fit o hv hfit, hopOut_fit o hv hfit⟩⟩)

/-- Lift a randomized three-address-space `Randomized.ObliviousSequenceImpl` at uniform width `w₁`
over `wordBasis isExact` to width `w₂` over `Basis.exact` using the uniform compiled pair
`adjustRandDSCode isExact C a P`, via `adjustRandDSSim` and `DSSim.liftObliv`, parametric in
`rm : ResizeMode`, `isExact : Bool`, `C`, and oversampling parameter `a : ℕ`.

Preserves `Latent` and `S.Contract`, scales `initTime`, `initPotential`, and `charge` by
`adjustRandStepFactor` (plus `adjustCallOverhead rm true` for `initTime` and
`adjustCallOverhead rm (opReadState rm)` for `charge`), and sets `initInv ν'` to require
`PackedStateInv rm w₁ w₂ cert.initFrontier t.data` for every `t ∈ ν'.support` together with
`cert.initInv` on `ν'.map fun t => ⟨t.latent, unpackState rm w₁ w₂ cert.initFrontier t.data⟩`.
Holds for all expected times in `ℝ≥0∞` (including `⊤`). The `4`-word initialization header
requirement `hinitIn_fit` implies `3 ≤ w₂`, and `cert.initFrontier` is arbitrary. In both modes
`initFrontier` is `packedWords cert.initFrontier w₁ w₂` (preserving `initFrontier = 0` when
`cert.initFrontier = 0`), while `initPeak`, `spaceBound`, and `peakSpaceBound` include
`stateBase rm`. The premises `hC`, `hw₁_fit`, `hfit₀_w₁`, `hopIn_fit`, `hopOut_fit`, and `hpeak_w₁`
carry the same regime and packed-peak guards as `adjustRandStateTransition`. -/
@[expose] noncomputable def adjustObliviousSequence {isExact : Bool} {rm : ResizeMode}
    {C a r w₁ w₂ : ℕ} {P : DSCode rm (wordBasis isExact) r}
    {S : ObliviousSequenceSpec.{u, v}}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S w₁ w₁)
    (hC : w₂ < w₁ → w₁ ≤ C * w₂)
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hinitIn_width : cert.initInput.width = w₁)
    (hout_width : cert.outWidth = w₁)
    (henc_width : ∀ {ops : List S.Op}, S.ValidOpSeq ops → ∀ o ∈ ops, (cert.encodeOp o).width = w₁)
    (hinitIn_fit : PackedPortFits (inputBase true) w₁ w₂ cert.initInput.frontier)
    (hinitOut_fit : Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      PackedPortFits 0 w₁ w₂ cert.initOutLen)
    (hfit₀_w₁ : w₁ < w₂ → Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      Fits w₁ cert.initPeak)
    (hopIn_fit : ∀ {ops : List S.Op}, S.ValidOpSeq ops →
      ObliviousPeakFits w₂
        (fun pref o => stateBase rm + packedWords (cert.peakSpaceBound pref o) w₁ w₂) [] ops →
      ∀ o ∈ ops, PackedPortFits (inputBase (opReadState rm)) w₁ w₂ (cert.encodeOp o).frontier)
    (hopOut_fit : ∀ {ops : List S.Op}, S.ValidOpSeq ops →
      ObliviousPeakFits w₂
        (fun pref o => stateBase rm + packedWords (cert.peakSpaceBound pref o) w₁ w₂) [] ops →
      ∀ o ∈ ops, PackedPortFits 0 w₁ w₂ (cert.outLen o))
    (hpeak_w₁ : w₁ < w₂ → ∀ {ops : List S.Op}, S.ValidOpSeq ops →
      ObliviousPeakFits w₂
        (fun pref o => stateBase rm + packedWords (cert.peakSpaceBound pref o) w₁ w₂) [] ops →
      ObliviousPeakFits w₁ cert.peakSpaceBound [] ops) :
    Randomized.ObliviousSequenceImpl.{u, v, z} (adjustRandDSCode isExact C a P) S w₂ w₂ :=
  (adjustRandDSSim P cert.outWidth cert.initFrontier cert.initPeak cert.initOutLen cert.initInput
    hC hw₁_fit hinitIn_width hout_width hinitIn_fit hinitOut_fit).liftObliv cert
    (adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.initCode))
    (adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.opCode))
    (by exact div_one_sub_le_adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.initCode))
    (by exact div_one_sub_le_adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.opCode))
    (fun hfit₀ => (fits_src_and_tgt (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
      hfit₀ (fun hlt => hfit₀_w₁ hlt hfit₀)).1)
    (fun _ hv hfit =>
      ⟨(lt_or_ge w₁ w₂).elim (fun hlt => hpeak_w₁ hlt hv hfit) fun hge =>
          hfit.of_imp fun _ _ hf =>
            (fits_src_and_tgt (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
              hf (fun hlt => absurd hlt (Nat.not_lt.mpr hge))).1,
        fun _ o _ hpref _ _ _ _ _ =>
          let ho := hpref.subset (List.mem_append_right _ (List.mem_singleton_self o))
          ⟨henc_width hv o ho, hopIn_fit hv hfit o ho, hopOut_fit hv hfit o ho⟩⟩)

end Cslib.DataStructure.WordRAM.AddressSpace.WordSize

end
