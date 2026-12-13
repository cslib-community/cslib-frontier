/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable
public import CslibFrontier.DataStructure.WordRAM.Resizable.WordSize
public import CslibFrontier.DataStructure.WordRAM.Resizable.WordSizeRegisterReduce
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.StateTransition
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.ObliviousSequence

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized Resizable Word RAM Data-Structure Word-Size Adjustment

Drop-in bidirectional word-size adjustment for randomized data structures on the word-granular
**Resizable Word RAM** (`Cslib.WordRAM.Resizable`), mapping source word width `w₁` to any target
width `w₂` with `2 ≤ w₂`, `w₁ ≤ C * w₂`, and `Fits w₂ w₁` (`w₁ < 2 ^ w₂`, implicit for non-vacuity)
while tightly packing every logical prefix `[0, S)` into
`packedWords S w₁ w₂ = (S * w₁ + w₂ - 1) / w₂` contiguous `w₂`-bit words starting at `base` (zero
trailing slack words) and preserving caller memory `[0, base)`.

1. **Trailing-parameter binding (`Resizable.Randomized.StateTransitionImpl.bindLastInitParam`,
   `Resizable.Randomized.ObliviousSequenceImpl.bindLastInitParam`):** Basis-parametric combinators
   eliminating `Fin.last k_init` via any register-only 2-register initializer rule (such as
   `doubleWidthInit`), reusing `rBindLastInitParam_prefix` from `Resizable.WordSize`.
2. **Uniform compiled `SubroutineCode` (`rRandInitCode`, `wrapRRandBidirBody`,
   `adjustRRandSubroutineCode`, `adjustRRandSubroutineCodeBaseZero`):** Independent of
   `(w₁, w₂, base)`, reading `w₁` from the trailing runtime initialization parameter
   `rWidthReg r_ds (oversampleCap C a)` (`Fin.snoc params w₁`), reusing `rInitPrefixCode` (with
   2-step `.grow`/`.shrink` base probing for general `base` under `1 ≤ spaceBound`, or 1-step
   `const 0` for `base = 0` without that guard), `packSelectedRegs`, `compileRCodeRand`, and
   `unpackSelectedRegs`.
3. **Drop-in randomized certificates (`adjustRRandStateTransitionWith`,
   `adjustRRandStateTransition`, `adjustRRandStateTransitionBaseZero`,
   `adjustRObliviousSequenceWith`, `adjustRObliviousSequence`,
   `adjustRObliviousSequenceBaseZero`):** Lift arbitrary `Resizable.Randomized.StateTransitionImpl`
   and `Resizable.Randomized.ObliviousSequenceImpl` certificates (starting at `srcBase = 0`)
   directly via `compileRCodeRand_execRCodeDist` — supporting full `ExecRCodeDist`
   including `.grow`, `.shrink`, `.rand`, `RCode.loopUntil`, and unbounded `loop_geometric` retry
   loops (with no finite-depth restriction and no flat-program fiber wrappers). Because
   `compileRCodeRand_execRCodeDist` targets canonical scratch-cleared `rBidirEncode` states and
   `unpackSelectedRegs` is deterministic, both initialization and operation steps push source
   distributions forward directly by `PMF.map`, preserving `Seed`, `seedLaw`, `seedSlack`,
   `singleState`, `Latent`, and `S.Contract` verbatim (and leaving `.toStandard`,
   `seq_expected_amortized`, `seq_expected`, `seq_toExecRProgramDist`, and
   `not_execProgramSteps_halt` directly usable).
   - **Regime-guarded width fits:** `hparams_w₁`, `hfit₀_w₁`, and `hpeak_w₁` are guarded by
     `w₁ < w₂ →` (derived from packed `w₂`-fits and `x₀.Bounded w₂` whenever `w₂ ≤ w₁`);
     `hin_fit_w₂` and `hout_sat_w₂` are guarded by `w₂ < w₁ →`. The saturation-preservation premise
     `hout_sat_w₂` strictly weakens a per-register `Fits w₂` bound on `outRegs`, matching
     `unpackSelectedRegs` saturation and covering total decoders (such as nonzero-to-`Bool`) as
     well as per-operation unused `outRegs` lanes (analogous to `WordSizeRand.saturatingDecode`).
4. **Base-zero register-count reduction chaining (`reduceRRandLaneBaseZero`,
   `reduceROblivLaneBaseZero`, `adjustAndReduceRRandStateTransitionBaseZero`,
   `adjustAndReduceRRandStateTransitionBaseZeroWithWidthRule`,
   `adjustAndReduceRObliviousSequenceBaseZero`,
   `adjustAndReduceRObliviousSequenceBaseZeroWithWidthRule`):** Composes the base-zero wrappers
   (and their `bindLastInitParam` specializations using `scratch := rBaseReg`) with
   `reduceResizableRandStateTransitionBaseZero` and `reduceResizableObliviousSequenceBaseZero`,
   shifting resting and peak frontiers by `+ (rRandBidirRegs r_ds C a + 1)`. General-`base`
   chaining (awaiting `compileRCode_execAbove`) is tracked on `#13297`.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.Randomized.StateTransitionImpl.bindLastInitParam`,
  `Cslib.DataStructure.WordRAM.Resizable.Randomized.ObliviousSequenceImpl.bindLastInitParam`:
  basis-parametric trailing initialization-parameter binding combinators.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rRandStepFactor`, `rRandBodyOverhead`,
  `rRandInitOverhead`, `rRandDecode`: expected step dilation, additive overhead constants, and
  canonical state decoder.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rRandInitCode`, `wrapRRandBidirBody`,
  `adjustRRandSubroutineCode`, `adjustRRandSubroutineCodeBaseZero`: uniform compiled randomized
  subroutine wrappers (general `base` and `base = 0`).
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.adjustRRandStateTransitionWith`,
  `adjustRRandStateTransition`, `adjustRRandStateTransitionBaseZero`: drop-in bidirectional
  wrappers for `Resizable.Randomized.StateTransitionImpl`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.adjustRObliviousSequenceWith`,
  `adjustRObliviousSequence`, `adjustRObliviousSequenceBaseZero`: drop-in bidirectional wrappers
  for `Resizable.Randomized.ObliviousSequenceImpl`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.reduceRRandLaneBaseZero`,
  `reduceROblivLaneBaseZero`, `adjustAndReduceRRandStateTransitionBaseZero`,
  `adjustAndReduceRRandStateTransitionBaseZeroWithWidthRule`,
  `adjustAndReduceRObliviousSequenceBaseZero`,
  `adjustAndReduceRObliviousSequenceBaseZeroWithWidthRule`: base-zero combined word-size and
  register-count reduction wrappers (with and without a 2-register width rule).
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.Resizable.Randomized

open Cslib.WordRAM Cslib.WordRAM.Resizable Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable

universe u v z

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of a randomized resizable
`StateTransitionImpl` via a register-only 2-register initializer rule `initRule`, preserving
`Seed`, `seedLaw`, `seedSlack`, `singleState`, `spaceBound`, `peakSpaceBound`, `charge`, `rep`,
and `code`. -/
@[expose] noncomputable def StateTransitionImpl.bindLastInitParam
    {B : Basis} {r_ds k_init w base v T_init : ℕ}
    {P : SubroutineCode B r_ds (k_init + 1)} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (C : StateTransitionImpl P D w base (Fin.snoc params v) s₀)
    (scratch : Fin r_ds) (initRule : Code B 2) (hreg : IsRegOnlyCode initRule)
    (hscratch : ∀ j, P.initParams j ≠ scratch)
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.regs 0 = v) :
    StateTransitionImpl (P.bindLastInitParam scratch initRule) D w base params s₀ where
  Seed := C.Seed
  seedLaw := C.seedLaw
  seedSlack := C.seedSlack
  seedSlack_ne_top := C.seedSlack_ne_top
  spaceBound := C.spaceBound
  peakSpaceBound := C.peakSpaceBound
  initTime := (T_init : ℝ≥0∞) + C.initTime
  initPotential := C.initPotential
  charge := C.charge
  rep := C.rep
  potential := C.potential
  encode := C.encode
  argMatch := C.argMatch
  decode := C.decode
  singleState := C.singleState
  bounded := C.bounded
  frontier_le := C.frontier_le
  rep_supported := C.rep_supported
  potential_supported := C.potential_supported
  arguments_fit := C.arguments_fit
  encode_matches := C.encode_matches
  init_exec {x₀} hx₀ hfr₀ hpar hfit₀ := by
    obtain ⟨r', hpre, hr'b, hfr', hm', hpar'⟩ :=
      rBindLastInitParam_prefix hreg hscratch hinit hx₀ hfr₀ (Nat.le_add_right _ _) hpar
    obtain ⟨ν₀, he, hseed, hsupp⟩ := C.init_exec hr'b hfr' hpar' hfit₀
    exact ⟨ν₀, (ExecRCodeDist.of_demonicExec hpre).seq_pure he, hseed, fun p hp =>
      let ⟨hr, hpot, hmem⟩ := hsupp p hp
      ⟨hr, hpot, fun a ha => (hmem a ha).trans (congrFun hm' a)⟩⟩
  step_exec := C.step_exec

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of a randomized resizable
`ObliviousSequenceImpl` via a register-only 2-register initializer rule `initRule`, preserving
`Latent`, `spaceBound`, `peakSpaceBound`, `initPotential`, `charge`, `initInv`, and `code`. -/
@[expose] noncomputable def ObliviousSequenceImpl.bindLastInitParam
    {B : Basis} {r_ds k_init w base v T_init : ℕ}
    {P : SubroutineCode B r_ds (k_init + 1)} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ}
    (C : ObliviousSequenceImpl.{u, v, z} P S w base (Fin.snoc params v))
    (scratch : Fin r_ds) (initRule : Code B 2) (hreg : IsRegOnlyCode initRule)
    (hscratch : ∀ j, P.initParams j ≠ scratch)
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.regs 0 = v) :
    ObliviousSequenceImpl.{u, v, z} (P.bindLastInitParam scratch initRule) S w base params where
  Latent := C.Latent
  spaceBound := C.spaceBound
  peakSpaceBound := C.peakSpaceBound
  initTime := (T_init : ℝ≥0∞) + C.initTime
  initPotential := C.initPotential
  charge := C.charge
  initInv := C.initInv
  encode := C.encode
  decode := C.decode
  bounded := C.bounded
  frontier_le := C.frontier_le
  init_exec {x₀} hx₀ hfr₀ hpar hfit₀ := by
    obtain ⟨r', hpre, hr'b, hfr', hm', hpar'⟩ :=
      rBindLastInitParam_prefix hreg hscratch hinit hx₀ hfr₀ (Nat.le_add_right _ _) hpar
    obtain ⟨ν₀, he, hinv, hmem⟩ := C.init_exec hr'b hfr' hpar' hfit₀
    exact ⟨ν₀, (ExecRCodeDist.of_demonicExec hpre).seq_pure he, hinv, fun t ht a ha =>
      (hmem t ht a ha).trans (congrFun hm' a)⟩
  steps_exec := C.steps_exec

end Cslib.DataStructure.WordRAM.Resizable.Randomized

namespace Cslib.DataStructure.WordRAM.Resizable.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Resizable
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact arity_le_two_exact)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.WordSize
open Cslib.DataStructure.WordRAM.Resizable Cslib.DataStructure.SeedCoupled
open Cslib.Probability.PMF (tsum_mul_affine tsum_map_mul tsum_mul_congr_support)

universe u v z

/-! ## Constants and Uniform Compiled `SubroutineCode` -/

/-- Per-source-step expected instruction dilation of `compileRCodeRand`. -/
abbrev rRandStepFactor (C a w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then rSingleStepFactor else rRandMultiStepFactor C a maxBits

/-- Per-call runtime-dispatch and lane I/O overhead of `adjustRRandSubroutineCode`. -/
abbrev rRandBodyOverhead (r C a w₁ w₂ k_in k_out : ℕ) : ℕ :=
  rDetBodyOverhead r (oversampleCap C a) w₁ w₂ k_in k_out

/-- Additive initialization overhead of `adjustRRandSubroutineCode` (`baseZero = false`) and
`adjustRRandSubroutineCodeBaseZero` (`baseZero = true`), independent of `base`. -/
abbrev rRandInitOverhead (r C a k_init w₁ w₂ : ℕ) (baseZero : Bool := false) : ℕ :=
  rDetInitOverhead r (oversampleCap C a) k_init w₁ w₂ baseZero

/-- Decode the logical resizable machine state held inside `RData (rRandBidirRegs r C a)`. -/
abbrev rRandDecode (r C a base w₁ w₂ : ℕ) (z : RData (rRandBidirRegs r C a)) : RData r :=
  rDecode r (oversampleCap C a) base w₁ w₂ z

/-- Uniform compiled randomized initialization routine for `adjustRRandSubroutineCode`
(`baseZero = false`, recording `base` in `2` steps via `.grow`/`.shrink`) and
`adjustRRandSubroutineCodeBaseZero` (`baseZero = true`, writing `0` in `1` step via `const`),
reading `w₁` from `rWidthReg r (oversampleCap C a)`. -/
def rRandInitCode (baseZero isExact : Bool) (C a k_init : ℕ) {r : ℕ}
    (initParams : Fin k_init → Fin r) (initCode : RCode (wordBasis isExact) r) :
    RCode .exact (rRandBidirRegs r C a) :=
  .seq (rInitPrefixCode baseZero r (oversampleCap C a) k_init initParams)
    (compileRCodeRand isExact C a initCode)

/-- Uniform compiled randomized operation body wrapper for `adjustRRandSubroutineCode`: packs
`inRegs` from caller-facing lanes, executes `compileRCodeRand isExact C a c` (clearing all
non-persistent scratch registers on exit), and unpacks `outRegs`. -/
def wrapRRandBidirBody (isExact : Bool) (C a : ℕ) {r : ℕ} (inRegs outRegs : List (Fin r))
    (c : RCode (wordBasis isExact) r) : RCode .exact (rRandBidirRegs r C a) :=
  let cap := oversampleCap C a
  .seq (liftBidirR (packSelectedRegs r (3 * cap) inRegs)) <|
  .seq (compileRCodeRand isExact C a c)
    (liftBidirR (unpackSelectedRegs r (3 * cap) outRegs))

/-- Uniform bidirectionally word-size-adjusted randomized Resizable Word RAM `SubroutineCode` for
arbitrary `base`, completely independent of `(w₁, w₂, base)`. Reads `w₁` from its trailing
initialization parameter `rWidthReg r_ds (oversampleCap C a)` and probes `base` in `2` steps via
`.grow`/`.shrink`. Compose with `Resizable.SubroutineCode.bindLastInitParam` to drop `w₁`. -/
@[expose] def adjustRRandSubroutineCode (isExact : Bool) (C a : ℕ) {r_ds k_init : ℕ}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (rRandBidirRegs r_ds C a) (k_init + 1) :=
  { adjustRSubroutineCode isExact (oversampleCap C a) P inRegs outRegs with
    initCode := rRandInitCode false isExact C a k_init P.initParams P.initCode
    code := wrapRRandBidirBody isExact C a inRegs outRegs P.code }

/-- Uniform base-zero variant of `adjustRRandSubroutineCode`, writing `0` into `rBaseReg` in `1`
step via `const` instead of probing `base` with `.grow`/`.shrink`. -/
@[expose] def adjustRRandSubroutineCodeBaseZero (isExact : Bool) (C a : ℕ) {r_ds k_init : ℕ}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (rRandBidirRegs r_ds C a) (k_init + 1) :=
  { adjustRRandSubroutineCode isExact C a P inRegs outRegs with
    initCode := rRandInitCode true isExact C a k_init P.initParams P.initCode }

/-! ## Shared Initialization and Body Lifting Helpers -/

private def rBidirValid (r cap base w₁ w₂ : ℕ) (v : RData (rBidirRegs r cap)) : Prop :=
  v.Bounded w₂ ∧
    RMultiRel r (3 * cap) base w₁ w₂ (rDecode r cap base w₁ w₂ v)
      (v.comap (rBidirMultiMap r cap))

open Classical in
private noncomputable def rUnpackExit {r cap base w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (outRegs : List (Fin r)) (v : RData (rBidirRegs r cap)) : RData (rBidirRegs r cap) :=
  if h : rBidirValid r cap base w₁ w₂ v then
    let qD := (unpackSelectedRegs_exec hw₂ outRegs (h.1.1.comap _)
      (rData_comap_castAdd r cap v ▸ h.2.data_rel)).choose
    ⟨(qD.extend (Fin.castAdd 3) v.toData).regs, qD.mem, v.frontier⟩
  else v

private theorem rUnpackExit_spec {r cap base w₁ w₂ L_peak : ℕ} (hw₂ : 2 ≤ w₂)
    (outRegs : List (Fin r)) {v : RData (rBidirRegs r cap)} (hv : rBidirValid r cap base w₁ w₂ v)
    (hL : v.frontier ≤ L_peak) :
    let y := rUnpackExit (base := base) (w₁ := w₁) hw₂ outRegs v
    RDemonicExec w₂ L_peak (liftBidirR (unpackSelectedRegs r (3 * cap) outRegs)) v
      (unpackSteps (3 * cap) outRegs.length) (· = y) ∧
    y.Bounded w₂ ∧
    RMultiRel r (3 * cap) base w₁ w₂ (rDecode r cap base w₁ w₂ v)
      (y.comap (rBidirMultiMap r cap)) ∧
    y.mem = v.mem ∧
    ∀ i ∈ outRegs,
      y.regs (rLane r cap i) = min ((rDecode r cap base w₁ w₂ v).regs i) (2 ^ w₂ - 1) := by
  classical
  have hex := unpackSelectedRegs_exec hw₂ outRegs (hv.1.1.comap _)
    (rData_comap_castAdd r cap v ▸ hv.2.data_rel)
  obtain ⟨hqD, hqDb, hqDm, hqDr, hqOut, _⟩ := hex.choose_spec
  obtain ⟨hyb, hyr⟩ := rMultiRel_of_extend hv.2.src_bounded hv.1 hqDb hqDm hqDr hv.2.frontier_eq
    (by simpa [RData.comap, rBidirMultiMap_size] using hv.2.size_eq)
  have hy_eq : rUnpackExit (base := base) (w₁ := w₁) hw₂ outRegs v =
      ⟨(hex.choose.extend (Fin.castAdd 3) v.toData).regs, hex.choose.mem, v.frontier⟩ := by
    simp only [rUnpackExit, hv, ↓reduceDIte]
  refine ⟨hy_eq ▸ liftBidirR_exec hL (unpackSelectedRegs_isRegOnlyCode r (3 * cap) outRegs) hqD,
    hy_eq ▸ hyb, hy_eq ▸ hyr, hy_eq ▸ hqDm, fun i hi => ?_⟩
  rw [hy_eq]
  exact ((Fin.castAdd_injective _ _).extend_apply hex.choose.regs v.regs _).trans (hqOut i hi)

private theorem rRandInit_exec {α : Type*} {baseZero isExact : Bool}
    {C a r_ds k_init base w₁ w₂ S₀ : ℕ}
    (initParams : Fin k_init ↪ Fin r_ds) (params : Fin k_init → ℕ)
    (initCode : RCode (wordBasis isExact) r_ds) (proj : α → RData r_ds)
    (P_inv : PMF α → Prop) {T_init : ℝ≥0∞}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hbase : if baseZero then base = 0 else 1 ≤ S₀)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ S₀)
    (hinit : ∀ {src₀ : RData r_ds}, src₀.Bounded w₁ → src₀.frontier = 0 →
      (∀ j, src₀.regs (initParams j) = params j) → Fits w₁ S₀ →
      ∃ ν : PMF α, ExecRCodeDist w₁ initCode src₀ (ν.map proj) T_init S₀ ∧ P_inv ν)
    {x₀ : RData (rRandBidirRegs r_ds C a)} (hx₀ : x₀.Bounded w₂) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (rUniformInitParams (oversampleCap C a) initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j)
    (hfit₀ : Fits w₂ (base + packedWords S₀ w₁ w₂)) :
    let cap := oversampleCap C a
    let enc := rBidirEncode r_ds cap base w₁ w₂ x₀.mem
    ∃ ν : PMF α,
      ExecRCodeDist w₂ (rRandInitCode baseZero isExact C a k_init initParams initCode) x₀
        ((ν.map proj).map enc)
        ((rRandStepFactor C a w₁ w₂ (rMaxConstBits initCode) : ℝ≥0∞) * T_init +
          (rRandInitOverhead r_ds C a k_init w₁ w₂ baseZero : ℝ≥0∞))
        (base + packedWords S₀ w₁ w₂) ∧
      P_inv ν ∧
      ∀ q ∈ ν.support,
        let e := enc (proj q)
        e.Bounded w₂ ∧
          RMultiRel r_ds (3 * cap) base w₁ w₂ (proj q) (e.comap (rBidirMultiMap r_ds cap)) ∧
          rDecode r_ds cap base w₁ w₂ e = proj q ∧
          ∀ addr < base, e.mem addr = x₀.mem addr := by
  let cap := oversampleCap C a
  have hfit₀' := fits_src_of_packed_guard (by omega) hfit₀ hfit₀_w₁
  have hbase' := rBaseProbe_bounds hw₂ hbase hfit₀_w₁ hfit₀
  obtain ⟨u, src₀, hpre, _, hmu, _, hru, hsfr₀, hspar₀⟩ :=
    rInitPrefixCode_exec initParams params hw₂ (cap_mul_le (a := a) hC) hparams_w₁ hx₀ hfr₀
      hbase' hpar
  obtain ⟨ν, hyExec, hinv⟩ := hinit hru.src_bounded hsfr₀ hspar₀ hfit₀'
  have hcomp := compileRCodeRand_execRCodeDist (isExact := isExact) (C := C) (a := a) hw₂ hC
    hfit₀ hru hyExec
  rw [hmu] at hcomp
  have hw₁ : Fits w₂ w₁ := hru.data_rel.width_eq ▸ hru.tgt_bounded.regs_fits _
  have hbg : ∀ j < base, Fits w₂ (x₀.mem j) := fun j _ => hx₀.mem_fits j
  refine ⟨ν, ((ExecRCodeDist.of_demonicExec hpre).seq_pure hcomp).mono (le_of_eq (by
      dsimp only [rRandStepFactor, rRandInitOverhead, rDetInitOverhead]
      split_ifs <;> simp only [Nat.cast_add] <;> ring)), hinv, fun q hq => ?_⟩
  have hqm : proj q ∈ (ν.map proj).support := (PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩
  have hfy := hfit₀.of_le
    (Nat.add_le_add_left (packedWords_mono (hyExec.post_frontier_le _ hqm) le_rfl) base)
  obtain ⟨heb, her, _, hem⟩ := rBidirEncode_spec hw₂ (cap_mul_le (a := a) hC) hw₁ hbg
    (hyExec.post_bounded hru.src_bounded _ hqm) hfy
  exact ⟨heb, her, rDecode_eq her, hem⟩

private theorem rRandBody_exec {isExact : Bool} {C a r base S_peak w₁ w₂ : ℕ}
    (inRegs outRegs : List (Fin r)) {c : RCode (wordBasis isExact) r}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    {src : RData r} {z : RData (rRandBidirRegs r C a)} (hzb : z.Bounded w₂)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (z.comap (rBidirMultiMap r (oversampleCap C a))))
    (hfit_in : ∀ i ∈ inRegs,
      Fits w₁ ((z.toData.comap (Fin.castAdd 3)).regs (lane r (3 * oversampleCap C a) i)))
    (hxIn_bdd : RData.Bounded w₁
      ⟨(updateFromLanes r (3 * oversampleCap C a) inRegs
          (z.toData.comap (Fin.castAdd 3)).regs src.toData).regs,
        src.mem, src.frontier⟩)
    (hfit : Fits w₂ (base + packedWords S_peak w₁ w₂)) {μ : PMF (RData r)} {T : ℝ≥0∞}
    (hex : ExecRCodeDist w₁ c
      ⟨(updateFromLanes r (3 * oversampleCap C a) inRegs
          (z.toData.comap (Fin.castAdd 3)).regs src.toData).regs,
        src.mem, src.frontier⟩
      μ T S_peak) :
    let cap := oversampleCap C a
    let exit := fun y => rUnpackExit (base := base) (w₁ := w₁) hw₂ outRegs
      (rBidirEncode r cap base w₁ w₂ z.mem y)
    ExecRCodeDist w₂ (wrapRRandBidirBody isExact C a inRegs outRegs c) z (μ.map exit)
      ((rRandStepFactor C a w₁ w₂ (rMaxConstBits c) : ℝ≥0∞) * T +
        (rRandBodyOverhead r C a w₁ w₂ inRegs.length outRegs.length : ℝ≥0∞))
      (base + packedWords S_peak w₁ w₂) ∧
    ∀ y ∈ μ.support,
      let z' := exit y
      z'.Bounded w₂ ∧
        RMultiRel r (3 * cap) base w₁ w₂ y (z'.comap (rBidirMultiMap r cap)) ∧
        rDecode r cap base w₁ w₂ z' = y ∧
        (∀ i ∈ outRegs, z'.regs (rLane r cap i) = min (y.regs i) (2 ^ w₂ - 1)) ∧
        ∀ addr < base, z'.mem addr = z.mem addr := by
  let cap := oversampleCap C a
  let enc := rBidirEncode r cap base w₁ w₂ z.mem
  have hfr_le := (packed_frontier_bounds (S := S_peak) hrel hex.frontier_le).2
  obtain ⟨u, h1, _, hpDm, hru⟩ :=
    rPackLanes_exec inRegs hw₂ (cap_mul_le (a := a) hC) hzb hrel hfr_le hfit_in hxIn_bdd
  have h2 := compileRCodeRand_execRCodeDist (isExact := isExact) (C := C) (a := a) hw₂ hC
    hfit hru hex
  rw [hpDm] at h2
  have hw₁ : Fits w₂ w₁ := hrel.data_rel.width_eq ▸ hrel.tgt_bounded.regs_fits _
  have hbg : ∀ j < base, Fits w₂ (z.mem j) := fun j _ => hzb.mem_fits j
  have hspec : ∀ y ∈ μ.support,
      rBidirValid r cap base w₁ w₂ (enc y) ∧ rDecode r cap base w₁ w₂ (enc y) = y ∧
        (enc y).frontier ≤ base + packedWords S_peak w₁ w₂ ∧
        ∀ addr < base, (enc y).mem addr = z.mem addr := by
    intro y hy
    have hfl : base + packedWords y.frontier w₁ w₂ ≤ base + packedWords S_peak w₁ w₂ :=
      Nat.add_le_add_left (packedWords_mono (hex.post_frontier_le y hy) le_rfl) base
    obtain ⟨hvb, hvr, _, hvm⟩ := rBidirEncode_spec hw₂ (cap_mul_le (a := a) hC) hw₁ hbg
      (hex.post_bounded hxIn_bdd y hy) (hfit.of_le hfl)
    have hdec := rDecode_eq hvr
    exact ⟨⟨hvb, by rw [hdec]; exact hvr⟩, hdec, hvr.frontier_eq ▸ hfl, hvm⟩
  have h23 := h2.seq_const
    (μ₂ := fun v => PMF.pure (rUnpackExit (base := base) (w₁ := w₁) hw₂ outRegs v))
    (B₂ := (unpackSteps (3 * cap) outRegs.length : ℝ≥0∞))
    (fun v hv => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
      exact ExecRCodeDist.of_demonicExec
        (rUnpackExit_spec hw₂ outRegs (hspec y hy).1 (hspec y hy).2.2.1).1)
    fun _ _ => le_rfl
  refine ⟨((ExecRCodeDist.of_demonicExec h1).seq_pure h23).congr_dist (by rw [PMF.bind_map]; rfl)
    (le_of_eq (by
      dsimp only [rRandStepFactor, rRandBodyOverhead, rDetBodyOverhead, ioOverhead]
      split_ifs <;> simp only [Nat.cast_add] <;> ring)), fun y hy => ?_⟩
  obtain ⟨hv, hdec, hfl, hvm⟩ := hspec y hy
  obtain ⟨_, hyb, hyr, hym, hyout⟩ := rUnpackExit_spec hw₂ outRegs hv hfl
  rw [hdec] at hyr hyout
  exact ⟨hyb, hyr, rDecode_eq hyr, hyout, fun a ha => (congrFun hym a).trans (hvm a ha)⟩

private theorem laneDecode_sat_eq {O : Type*} {Result : O → Type*} {r cap w₁ w₂ : ℕ}
    {outRegs : List (Fin r)} {decode : (o : O) → (Fin r → ℕ) → Option (Result o)} {o : O}
    {phys : Fin (bidirRegs r cap) → ℕ} {virt : Fin r → ℕ} {res : Result o}
    (hmatch : ∀ i ∈ outRegs, phys (lane r (3 * cap) i) = min (virt i) (2 ^ w₂ - 1))
    (hvirt : ∀ i, Fits w₁ (virt i)) (hdec : decode o virt = some res)
    (hout_cov : ∀ r₁ r₂, (∀ i ∈ outRegs, r₁ i = r₂ i) → decode o r₁ = decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ →
      decode o (fun i => if i ∈ outRegs then min (virt i) (2 ^ w₂ - 1) else 0) = some res) :
    laneDecode r (3 * cap) outRegs decode o phys = some res := by
  rcases le_or_gt w₁ w₂ with hle | hlt
  · exact (laneDecode_eq (O := Unit) (Result := fun _ => Result o) (decode := fun _ => decode o)
      (fun _ => hout_cov) (o := ()) hmatch fun i _ => (hvirt i).mono hle).trans hdec
  · refine (congrArg (decode o) (funext fun i => ?_)).trans (hout_sat_w₂ hlt)
    split_ifs with hi
    · exact hmatch i hi
    · rfl

/-! ## Uniform `Resizable.Randomized.StateTransitionImpl` -/

private theorem rRandState_amort_le {Seed State : Type*} {r cap base w₁ w₂ F ov : ℕ}
    (potential : Seed → RData r → ℕ) (charge : State → ℕ)
    (lower : CoupledState Seed State (RData (rBidirRegs r cap)) →
      CoupledState Seed State (RData r))
    (exitOf : RData (rBidirRegs r cap) → RData r → RData (rBidirRegs r cap))
    (ν' : PMF (CoupledState Seed State (RData (rBidirRegs r cap))))
    (μ_step : CoupledState Seed State (RData r) → PMF (CoupledState Seed State (RData r)))
    (T_step : CoupledState Seed State (RData r) → ℝ≥0∞)
    (hpot_in : ∀ t' ∈ ν'.support,
      potential (lower t').seed (lower t').data =
        potential t'.seed (rDecode r cap base w₁ w₂ t'.data))
    (hdec_out : ∀ t' ∈ ν'.support, ∀ q ∈ (μ_step (lower t')).support,
      rDecode r cap base w₁ w₂ (exitOf t'.data q.data) = q.data)
    (hstate : ∀ t', (lower t').state = t'.state)
    (hamort : (∑' t, (ν'.map lower) t *
        (T_step t + ∑' q, μ_step t q * (potential q.seed q.data : ℝ≥0∞))) ≤
      ∑' t, (ν'.map lower) t * ((charge t.state : ℝ≥0∞) + (potential t.seed t.data : ℝ≥0∞))) :
    let μ' (t' : CoupledState Seed State (RData (rBidirRegs r cap))) :
        PMF (CoupledState Seed State (RData (rBidirRegs r cap))) :=
      (μ_step (lower t')).map fun q => ⟨q.seed, q.state, exitOf t'.data q.data⟩
    (∑' t', ν' t' * (((F : ℝ≥0∞) * T_step (lower t') + (ov : ℝ≥0∞)) +
        ∑' q', μ' t' q' *
          ((F * potential q'.seed (rDecode r cap base w₁ w₂ q'.data) : ℕ) : ℝ≥0∞))) ≤
      ∑' t', ν' t' * (((F * charge t'.state + ov : ℕ) : ℝ≥0∞) +
        ((F * potential t'.seed (rDecode r cap base w₁ w₂ t'.data) : ℕ) : ℝ≥0∞)) := by
  have hstep_eq := tsum_mul_congr_support ν' fun t' ht' => by
    have ha := tsum_mul_affine (μ_step (lower t'))
      (fun q => (potential q.seed q.data : ℝ≥0∞)) (F : ℝ≥0∞) 0
    simp only [add_zero] at ha
    have h1 : (∑' q', ((μ_step (lower t')).map fun q =>
          (⟨q.seed, q.state, exitOf t'.data q.data⟩ :
            CoupledState Seed State (RData (rBidirRegs r cap)))) q' *
          ((F * potential q'.seed (rDecode r cap base w₁ w₂ q'.data) : ℕ) : ℝ≥0∞)) =
        (F : ℝ≥0∞) * ∑' q, μ_step (lower t') q * (potential q.seed q.data : ℝ≥0∞) :=
      (tsum_map_mul ..).trans <| (tsum_mul_congr_support (μ_step (lower t')) fun q hq => by
        rw [hdec_out t' ht' q hq, Nat.cast_mul]).trans ha
    exact (congrArg _ h1).trans ((add_right_comm ((F : ℝ≥0∞) * T_step (lower t')) _ _).trans
      (congrArg (· + (ov : ℝ≥0∞)) (mul_add ..).symm))
  change (∑' t', ν' t' * (((F : ℝ≥0∞) * T_step (lower t') + (ov : ℝ≥0∞)) + _)) ≤ _
  rw [hstep_eq, tsum_mul_affine ν' _ (F : ℝ≥0∞) (ov : ℝ≥0∞),
    ← tsum_map_mul (p := ν') (g := lower)
      (k := fun t => T_step t + ∑' q, μ_step t q * (potential q.seed q.data : ℝ≥0∞))]
  refine (add_le_add_left (mul_le_mul_right hamort (F : ℝ≥0∞)) (ov : ℝ≥0∞)).trans_eq ?_
  rw [tsum_map_mul (p := ν') (g := lower), ← tsum_mul_affine]
  exact tsum_mul_congr_support ν' fun t' ht' => by
    simp only [hpot_in t' ht', hstate t', Nat.cast_add, Nat.cast_mul]
    ring

private theorem rRandState_step_exec {isExact : Bool} {C a r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hpeak_w₁ : w₁ < w₂ → ∀ {θ s x} (o), cert.rep θ s x → D.valid s o →
      Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {θ s x} (o) {μ T θ' s' y a_res},
      cert.rep θ s x → D.valid s o → cert.argMatch o x.regs →
      ExecRCodeDist w₁ P.code x μ T (cert.peakSpaceBound s o) → y ∈ μ.support →
      D.step s o s' a_res → cert.decode o y.regs = some a_res → cert.rep θ' s' y →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) = some a_res)
    (o : D.Op) (ν' : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))))
    (hsingle : cert.singleState → ∃ s, ∀ t' ∈ ν'.support, t'.state = s)
    (hseed : ∀ s, (∀ t' ∈ ν'.support, t'.state = s) →
      ∀ θ, (ν'.map CoupledState.seed) θ ≤ cert.seedSlack * cert.seedLaw s θ)
    (hsupp : ∀ t' ∈ ν'.support, D.valid t'.state o ∧
      rBidirRep base w₁ w₂ (cert.rep t'.seed) t'.state t'.data ∧
      laneArgMatch r_ds (3 * oversampleCap C a) w₁ P.input cert.encode cert.argMatch o
        (t'.data.toData.comap (Fin.castAdd 3)).regs ∧
      Fits w₂ (base + packedWords (cert.peakSpaceBound t'.state o) w₁ w₂)) :
    let cap := oversampleCap C a
    let F := rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code)
    let ov := rRandBodyOverhead r_ds C a w₁ w₂ inRegs.length outRegs.length
    ∃ (μ' : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)) →
        PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))))
      (T' : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)) → ℝ≥0∞),
      (∀ t' ∈ ν'.support,
        ExecRCodeDist w₂ (wrapRRandBidirBody isExact C a inRegs outRegs P.code) t'.data
          ((μ' t').map CoupledState.data) (T' t')
          (base + packedWords (cert.peakSpaceBound t'.state o) w₁ w₂) ∧
        ∀ q' ∈ (μ' t').support, ∃ res : D.Result o,
          D.step t'.state o q'.state res ∧
          laneDecode r_ds (3 * cap) outRegs cert.decode o (q'.data.regs ∘ Fin.castAdd 3) =
            some res ∧
          rBidirRep base w₁ w₂ (cert.rep q'.seed) q'.state q'.data ∧
          ∀ addr < base, q'.data.mem addr = t'.data.mem addr) ∧
      (∀ s', (∀ q' ∈ (ν'.bind μ').support, q'.state = s') →
        ∀ θ', ((ν'.bind μ').map CoupledState.seed) θ' ≤ cert.seedSlack * cert.seedLaw s' θ') ∧
      (cert.singleState → ∃ s', ∀ q' ∈ (ν'.bind μ').support, q'.state = s') ∧
      (∑' t', ν' t' * (T' t' + ∑' q', μ' t' q' *
          ((F * cert.potential q'.seed (rDecode r_ds cap base w₁ w₂ q'.data) : ℕ) : ℝ≥0∞))) ≤
        ∑' t', ν' t' * (((F * cert.charge t'.state o + ov : ℕ) : ℝ≥0∞) +
          ((F * cert.potential t'.seed (rDecode r_ds cap base w₁ w₂ t'.data) : ℕ) : ℝ≥0∞)) := by
  let cap := oversampleCap C a
  let lower (t' : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))) :
      CoupledState cert.Seed D.State (RData r_ds) :=
    let src := rDecode r_ds cap base w₁ w₂ t'.data
    ⟨t'.seed, t'.state, ⟨(updateFromLanes r_ds (3 * cap) inRegs
      (t'.data.toData.comap (Fin.castAdd 3)).regs src.toData).regs, src.mem, src.frontier⟩⟩
  have hlow {t'} (ht' : t' ∈ ν'.support) :=
    let ⟨hv, hr, harg, hfit⟩ := hsupp t' ht'
    let hfi := laneArgMatch_fits harg (cert.arguments_fit o hv) hin_only
    let ⟨hp, hd⟩ := updateFromLanes_frame_bounded hin_only hfi (cert.bounded hr.2.2).1
    let hb : (lower t').data.Bounded w₁ :=
      ⟨hd, (cert.bounded hr.2.2).2.1, (cert.bounded hr.2.2).2.2⟩
    And.intro hv <| And.intro
      (cert.rep_supported (x := rDecode r_ds cap base w₁ w₂ t'.data) (x' := (lower t').data)
        hp rfl (fun _ _ _ => rfl) hb hr.2.2) <|
    And.intro (laneArgMatch_update harg hin_cov (rDecode r_ds cap base w₁ w₂ t'.data).toData) <|
    And.intro (fits_src_of_packed_guard (by omega) hfit fun hlt => hpeak_w₁ hlt o hr.2.2 hv) <|
    And.intro hfi <| And.intro hb <|
      cert.potential_supported (x := rDecode r_ds cap base w₁ w₂ t'.data)
        (x' := (lower t').data) hp rfl (fun _ _ _ => rfl) hr.2.2
  have hmem_low {t'} (ht' : t' ∈ ν'.support) :=
    (PMF.mem_support_map_iff (p := ν') (f := lower) (b := lower t')).mpr ⟨t', ht', rfl⟩
  obtain ⟨μ_step, T_step, hstep, hseed', hsingle', hamort⟩ := cert.step_exec o (ν'.map lower)
    (fun hs => let ⟨s, h⟩ := hsingle hs
      ⟨s, fun _ ht => by supp_cases ht with ⟨t', ht', rfl⟩; exact h t' ht'⟩)
    (fun s hs θ =>
      (show (ν'.map lower).map CoupledState.seed = ν'.map CoupledState.seed by
        rw [PMF.map_comp]; rfl) ▸
      hseed s (fun t' ht' => hs _ (hmem_low ht')) θ)
    (fun _ ht => by
      supp_cases ht with ⟨t', ht', rfl⟩
      let ⟨hv, hr, ha, hf, _⟩ := hlow ht'
      exact ⟨hv, hr, ha, by simpa using hf⟩)
  let exitOf (z : RData (rRandBidirRegs r_ds C a)) (y : RData r_ds) :=
    rUnpackExit (base := base) (w₁ := w₁) hw₂ outRegs (rBidirEncode r_ds cap base w₁ w₂ z.mem y)
  let hbody {t'} (ht' : t' ∈ ν'.support) :=
    rRandBody_exec (isExact := isExact) (C := C) (a := a) inRegs outRegs hw₂ hC (hsupp t' ht').2.1.1
      (hsupp t' ht').2.1.2.1 (hlow ht').2.2.2.2.1 (hlow ht').2.2.2.2.2.1 (hsupp t' ht').2.2.2
      (by simpa using (hstep _ (hmem_low ht')).1)
  refine ⟨fun t' => (μ_step (lower t')).map fun q =>
      (⟨q.seed, q.state, exitOf t'.data q.data⟩ :
        CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))),
    fun t' => (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞) * T_step (lower t') +
      (rRandBodyOverhead r_ds C a w₁ w₂ inRegs.length outRegs.length : ℝ≥0∞),
    fun t' ht' => ⟨by simpa [PMF.map_comp, Function.comp_def, exitOf] using (hbody ht').1,
      fun q' hq' => by
        obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq'
        have hqm := (PMF.mem_support_map_iff (p := μ_step (lower t')) (f := CoupledState.data)
          (b := q.data)).mpr ⟨q, hq, rfl⟩
        obtain ⟨res, hst, hdec, hrep_q, _⟩ := (hstep _ (hmem_low ht')).2 q hq
        obtain ⟨hyb, hyr, hdy, hyout, hym⟩ := (hbody ht').2 q.data hqm
        let ⟨hv, hri, hai, _⟩ := hlow ht'
        exact ⟨res, hst, laneDecode_sat_eq hyout (cert.bounded hrep_q).regs_fits hdec (hout_cov o)
          (fun hlt => hout_sat_w₂ hlt o hri hv hai (by simpa using (hstep _ (hmem_low ht')).1)
            hqm hst hdec hrep_q),
          ⟨hyb, by dsimp only [exitOf]; rw [hdy]; exact hyr,
            by dsimp only [exitOf]; rw [hdy]; exact hrep_q⟩, hym⟩⟩,
    fun s' hs' θ' => by
      simpa [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] using
        hseed' s' (fun q hq => by
          obtain ⟨t, ht, hqt⟩ := (PMF.mem_support_bind_iff ..).mp hq
          obtain ⟨t', ht', rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
          exact hs' _ ((PMF.mem_support_bind_iff ..).mpr
            ⟨t', ht', (PMF.mem_support_map_iff ..).mpr ⟨q, hqt, rfl⟩⟩)) θ',
    fun hs => let ⟨s', h⟩ := hsingle' hs
      ⟨s', fun q' hq' => by
        obtain ⟨t', ht', hqt'⟩ := (PMF.mem_support_bind_iff ..).mp hq'
        obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).mp hqt'
        exact h q ((PMF.mem_support_bind_iff ..).mpr ⟨lower t', hmem_low ht', hq⟩)⟩,
    rRandState_amort_le cert.potential (fun s => cert.charge s o) lower exitOf ν' μ_step T_step
      (fun _ ht' => (hlow ht').2.2.2.2.2.2)
      (fun _ ht' q hq =>
        ((hbody ht').2 q.data ((PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)).2.2.1)
      (fun _ => rfl) hamort⟩

section AdjustRRandStateTransition

variable {isExact : Bool} {C a r_ds k_init base w₁ w₂ : ℕ}
  {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}

/-- Shared `baseZero`-indexed drop-in uniform wrapper lifting a randomized Resizable Word RAM
`StateTransitionImpl` (starting at `srcBase = 0`) bidirectionally from width `w₁` to `w₂`
(`2 ≤ w₂`, `w₁ ≤ C * w₂`, arbitrary oversampling exponent `a : ℕ`) over `Basis.exact`,
specializing to `adjustRRandStateTransition` (`baseZero = false`, requiring
`1 ≤ cert.spaceBound s₀`) and `adjustRRandStateTransitionBaseZero` (`baseZero = true`, requiring
`base = 0`). `Fits w₂ w₁` is implicit for non-vacuity. Lifts full `ExecRCodeDist` directly with
no finite-depth restriction, preserving `Seed`, `seedLaw`, `seedSlack`, and `singleState`
verbatim. -/
@[expose] noncomputable def adjustRRandStateTransitionWith (baseZero : Bool)
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hbase : if baseZero then base = 0 else 1 ≤ cert.spaceBound s₀)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀))
    (hpeak_w₁ : w₁ < w₂ → ∀ {θ s x} (o), cert.rep θ s x → D.valid s o →
      Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {θ s x} (o) {μ T θ' s' y a_res},
      cert.rep θ s x → D.valid s o → cert.argMatch o x.regs →
      ExecRCodeDist w₁ P.code x μ T (cert.peakSpaceBound s o) → y ∈ μ.support →
      D.step s o s' a_res → cert.decode o y.regs = some a_res → cert.rep θ' s' y →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) =
        some a_res) :
    Resizable.Randomized.StateTransitionImpl
      (if baseZero then adjustRRandSubroutineCodeBaseZero isExact C a P inRegs outRegs
        else adjustRRandSubroutineCode isExact C a P inRegs outRegs)
      D w₂ base (Fin.snoc params w₁) s₀ where
  Seed := cert.Seed
  seedLaw := cert.seedLaw
  seedSlack := cert.seedSlack
  seedSlack_ne_top := cert.seedSlack_ne_top
  spaceBound s := packedWords (cert.spaceBound s) w₁ w₂
  peakSpaceBound s o := packedWords (cert.peakSpaceBound s o) w₁ w₂
  initTime := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.initCode) : ℝ≥0∞) * cert.initTime +
    (rRandInitOverhead r_ds C a k_init w₁ w₂ baseZero : ℝ≥0∞)
  initPotential := rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) * cert.initPotential
  charge s o := rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) * cert.charge s o +
    rRandBodyOverhead r_ds C a w₁ w₂ inRegs.length outRegs.length
  rep θ := rBidirRep base w₁ w₂ (cert.rep θ)
  potential θ z := rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) *
    cert.potential θ (rRandDecode r_ds C a base w₁ w₂ z)
  encode := rLaneEncode r_ds (oversampleCap C a) cert.encode
  argMatch o regs := laneArgMatch r_ds (3 * oversampleCap C a) w₁ P.input cert.encode cert.argMatch
    o (regs ∘ Fin.castAdd 3)
  decode o regs := laneDecode r_ds (3 * oversampleCap C a) outRegs cert.decode o
    (regs ∘ Fin.castAdd 3)
  singleState := cert.singleState
  bounded hr := hr.1
  frontier_le hr := by
    obtain ⟨_, hfr, _⟩ := cert.frontier_le hr.2.2
    have hd := rData_comap_castAdd r_ds (oversampleCap C a) _ ▸ hr.2.1.data_rel
    obtain ⟨hlo, hhi⟩ := packed_frontier_bounds (S := cert.spaceBound _) hr.2.1 (by simpa using hfr)
    cases baseZero <;> exact ⟨hlo, hhi, hd.base_eq⟩
  rep_supported hreg hfr hmem hb' hr := by
    cases baseZero <;>
      · obtain ⟨hd, hlow, hsz, hmem'⟩ := rDecode_congr_of_input (by omega) hr.2.1 hreg hmem
        exact ⟨hb', hd ▸ rMultiRel_congr_mem (by omega) hr.2.1 hb' hlow hsz hfr hmem', hd ▸ hr.2.2⟩
  potential_supported hreg _ hmem hr := by
    cases baseZero <;>
      · dsimp only [rRandDecode]
        rw [(rDecode_congr_of_input (by omega) hr.2.1 hreg hmem).1]
  arguments_fit o hv _ hq := by
    cases baseZero <;>
      exact rLane_arguments_fit (cert.arguments_fit o hv) (fun h => hin_fit_w₂ h o hv) hq
  encode_matches o regs := by
    cases baseZero <;> exact rLane_encode_matches cert.encode_matches o regs
  init_exec {x₀} hx₀ hfr₀ hpar hfit₀ := by
    let cap := oversampleCap C a
    have hpar' : ∀ j, x₀.regs (rUniformInitParams cap P.initParams j) =
        Fin.snoc (α := fun _ => ℕ) params w₁ j := by
      cases baseZero <;> exact hpar
    obtain ⟨ν, hex, ⟨hseed, hsp⟩, henc⟩ := rRandInit_exec (baseZero := baseZero) P.initParams params
      P.initCode Prod.snd
      (fun ν => (∀ θ, (ν.map Prod.fst) θ ≤ cert.seedSlack * cert.seedLaw s₀ θ) ∧
        ∀ p ∈ ν.support, cert.rep p.1 s₀ p.2 ∧ cert.potential p.1 p.2 ≤ cert.initPotential)
      hw₂ hC hbase hparams_w₁ hfit₀_w₁
      (fun hxb hfr hp hf => let ⟨ν, he, hs, hq⟩ := cert.init_exec hxb hfr hp (by simpa using hf)
        ⟨ν, by simpa using he, hs, fun p hp' => ⟨(hq p hp').1, (hq p hp').2.1⟩⟩)
      hx₀ hfr₀ hpar' hfit₀
    refine ⟨ν.map fun p => (p.1, rBidirEncode r_ds cap base w₁ w₂ x₀.mem p.2), ?_,
      by simpa only [PMF.map_comp, Function.comp_def] using hseed, fun q hq => ?_⟩
    · cases baseZero <;> simpa only [PMF.map_comp, Function.comp_def, Bool.false_eq_true,
        ↓reduceIte, adjustRRandSubroutineCodeBaseZero, adjustRRandSubroutineCode] using hex
    · supp_cases hq with ⟨p, hp, rfl⟩
      obtain ⟨heb, her, hdec, hem⟩ := henc p hp
      obtain ⟨hr, hpot⟩ := hsp p hp
      exact ⟨⟨heb, by dsimp only; rw [hdec]; exact her, by dsimp only; rw [hdec]; exact hr⟩,
        by dsimp only [rRandDecode]; rw [hdec]; exact Nat.mul_le_mul_left _ hpot, hem⟩
  step_exec o ν' hsingle hseed hsupp := by
    cases baseZero <;> exact rRandState_step_exec cert inRegs outRegs hw₂ hC hpeak_w₁ hin_cov
      hin_only hout_cov hout_sat_w₂ o ν' hsingle hseed hsupp

/-- Drop-in uniform bidirectional wrapper lifting a `Resizable.Randomized.StateTransitionImpl`
(at `srcBase = 0`) from width `w₁` to `w₂` (`2 ≤ w₂`, `w₁ ≤ C * w₂`, oversampling exponent `a`)
at arbitrary `base`, achieving tight resting and peak frontiers `base + packedWords S w₁ w₂` over
`Basis.exact` with full `ExecRCodeDist` support (including unbounded `loop_geometric` retry loops).
`initCode` reads `w₁` from `rWidthReg` (`Fin.snoc params w₁`) and discovers `base` in `2` steps via
`.grow`/`.shrink` under `hpos : 1 ≤ cert.spaceBound s₀`; use `adjustRRandStateTransitionBaseZero`
for `base = 0` without `hpos`. `Fits w₂ w₁` is implicit for non-vacuity. Compose with
`Resizable.Randomized.StateTransitionImpl.bindLastInitParam` to bind `w₁` via a 2-register width
rule, and with `.toStandard` for `Basis.standard`. -/
noncomputable abbrev adjustRRandStateTransition
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hpos : 1 ≤ cert.spaceBound s₀)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀))
    (hpeak_w₁ : w₁ < w₂ → ∀ {θ s x} (o), cert.rep θ s x → D.valid s o →
      Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {θ s x} (o) {μ T θ' s' y a_res},
      cert.rep θ s x → D.valid s o → cert.argMatch o x.regs →
      ExecRCodeDist w₁ P.code x μ T (cert.peakSpaceBound s o) → y ∈ μ.support →
      D.step s o s' a_res → cert.decode o y.regs = some a_res → cert.rep θ' s' y →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) =
        some a_res) :
    Resizable.Randomized.StateTransitionImpl
      (adjustRRandSubroutineCode isExact C a P inRegs outRegs)
      D w₂ base (Fin.snoc params w₁) s₀ :=
  adjustRRandStateTransitionWith (base := base) false cert inRegs outRegs hw₂ hC hpos
    hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov hout_sat_w₂

/-- Base-zero counterpart of `adjustRRandStateTransition` targeting
`adjustRRandSubroutineCodeBaseZero`, writing `0` into `rBaseReg` via `const` and dropping
`1 ≤ cert.spaceBound s₀`. `Fits w₂ w₁` is implicit for non-vacuity. -/
noncomputable abbrev adjustRRandStateTransitionBaseZero
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀))
    (hpeak_w₁ : w₁ < w₂ → ∀ {θ s x} (o), cert.rep θ s x → D.valid s o →
      Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {θ s x} (o) {μ T θ' s' y a_res},
      cert.rep θ s x → D.valid s o → cert.argMatch o x.regs →
      ExecRCodeDist w₁ P.code x μ T (cert.peakSpaceBound s o) → y ∈ μ.support →
      D.step s o s' a_res → cert.decode o y.regs = some a_res → cert.rep θ' s' y →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) =
        some a_res) :
    Resizable.Randomized.StateTransitionImpl
      (adjustRRandSubroutineCodeBaseZero isExact C a P inRegs outRegs)
      D w₂ 0 (Fin.snoc params w₁) s₀ :=
  adjustRRandStateTransitionWith (base := 0) true cert inRegs outRegs hw₂ hC rfl
    hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov hout_sat_w₂

end AdjustRRandStateTransition

/-! ## Uniform `Resizable.Randomized.ObliviousSequenceImpl` -/

private theorem obliviousPeakFits_of_packed {Op : Type u} {base w₁ w₂ : ℕ}
    {peak : List Op → Op → ℕ} {pref ops : List Op} (hw₂ : 2 ≤ w₂)
    (h : Randomized.ObliviousPeakFits w₂ base (fun p o => packedWords (peak p o) w₁ w₂) pref ops)
    (hg : w₁ < w₂ → Randomized.ObliviousPeakFits w₁ 0 peak pref ops) :
    Randomized.ObliviousPeakFits w₁ 0 peak pref ops := by
  induction ops generalizing pref with
  | nil => trivial
  | cons o os ih =>
    refine ⟨?_, ih h.2 fun hlt => (hg hlt).2⟩
    simpa using fits_src_of_packed_guard (by omega) h.1 fun hlt => by simpa using (hg hlt).1

private theorem rObliv_prepare_rel {isExact : Bool} {C a r_ds k_init base w₁ w₂ : ℕ}
    {O : Type u} (P : SubroutineCode (wordBasis isExact) r_ds k_init)
    (inRegs outRegs : List (Fin r_ds)) (encode : O → Fin r_ds → ℕ) (o : O)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hfit₁ : ∀ i, P.input i = true → Fits w₁ (encode o i))
    (hfit₂ : w₂ < w₁ → ∀ i, P.input i = true → Fits w₂ (encode o i))
    {z : RData (rRandBidirRegs r_ds C a)} (hz : rBidirValid r_ds (oversampleCap C a) base w₁ w₂ z) :
    let cap := oversampleCap C a
    let P' := adjustRRandSubroutineCode isExact C a P inRegs outRegs
    let zP := P'.prepare (rLaneEncode r_ds cap encode) o z
    let src := rDecode r_ds cap base w₁ w₂ z
    (∀ q, P'.input q = true → Fits w₂ (rLaneEncode r_ds cap encode o q)) ∧
    zP.Bounded w₂ ∧
    RMultiRel r_ds (3 * cap) base w₁ w₂ src (zP.comap (rBidirMultiMap r_ds cap)) ∧
    (∀ i ∈ inRegs, Fits w₁ ((zP.toData.comap (Fin.castAdd 3)).regs (lane r_ds (3 * cap) i))) ∧
    ⟨(updateFromLanes r_ds (3 * cap) inRegs (zP.toData.comap (Fin.castAdd 3)).regs src.toData).regs,
      src.mem, src.frontier⟩ = P.prepare encode o src := by
  let cap := oversampleCap C a
  let P' := adjustRRandSubroutineCode isExact C a P inRegs outRegs
  let zLo := (z.toData.comap (Fin.castAdd 3)).prepare (laneInput r_ds (3 * cap) P.input)
    (laneEncode r_ds (3 * cap) encode o)
  have hcm : (P'.prepare (rLaneEncode r_ds cap encode) o z).toData.comap (Fin.castAdd 3) = zLo := by
    ext q
    · simp [SubroutineCode.prepare, SubroutineCode.prepareRegs, Data.prepare, P',
        adjustRRandSubroutineCode, adjustRSubroutineCode, rLaneInput, rLaneEncode, q.isLt, zLo, cap]
    · rfl
  obtain ⟨_, hrelLo, hupd⟩ := prepare_lane_spec hin_cov hin_only o (hz.1.1.comap _)
    (rData_comap_castAdd r_ds cap z ▸ hz.2.data_rel) fun i hi =>
      (le_or_gt w₁ w₂).elim (fun h => (hfit₁ i hi).mono h) fun h => hfit₂ h i hi
  have hfl : ∀ q, P'.input q = true → Fits w₂ (rLaneEncode r_ds cap encode o q) :=
    fun _ hq => rLane_arguments_fit hfit₁ hfit₂ hq
  have hpb : (P'.prepare (rLaneEncode r_ds cap encode) o z).Bounded w₂ :=
    P'.prepare_bounded hz.1 hfl
  have hrelP : RMultiRel r_ds (3 * cap) base w₁ w₂ (rDecode r_ds cap base w₁ w₂ z)
      ((P'.prepare (rLaneEncode r_ds cap encode) o z).comap (rBidirMultiMap r_ds cap)) :=
    ⟨hz.2.src_bounded, hpb.comap _, by
      rw [rData_comap_castAdd]
      exact (congrArg (Data.comap (Fin.castAdd r_ds)) hcm).symm ▸ hrelLo, hz.2.frontier_eq, by
      simpa [RData.comap, rBidirMultiMap_size, SubroutineCode.prepare, SubroutineCode.prepareRegs,
        P', adjustRRandSubroutineCode, adjustRSubroutineCode, rLaneInput, cap] using hz.2.size_eq⟩
  refine ⟨hfl, hpb, hrelP, fun i hi => ?_, by rw [hcm, hupd]; rfl⟩
  rw [hcm]
  simpa [Data.prepare, zLo, laneInput, laneEncode, lane, hin_only i hi, cap] using
    hfit₁ i (hin_only i hi)

private theorem rObliv_steps_exec {isExact : Bool} {C a r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {Latent : Type z}
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ} {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      decode o r₁ = decode o r₂)
    {ops prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (hin_fit_w₂ : w₂ < w₁ → ∀ o ∈ ops, ∀ i, P.input i = true → Fits w₂ (encode o i))
    (hout_sat_w₂ : w₂ < w₁ → ∀ {tr} {o : S.Op} {r : S.Result o} {y : RData r_ds},
      tr ∈ (ν_final.map SeqOutcome.transcript).support → ⟨o, r⟩ ∈ tr →
      y.Bounded w₁ → decode o y.regs = some r →
      decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) = some r)
    (hsub : ∀ o ∈ remOps, o ∈ ops)
    (hpeak : Randomized.ObliviousPeakFits w₂ base
      (fun p o => packedWords (peakSpaceBound p o) w₁ w₂) prefOps remOps)
    (hex : Randomized.ExecSteps P S Latent w₁ 0 spaceBound peakSpaceBound encode decode
      prefOps remOps ν ν_final T_ops)
    {ν' : PMF (SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a)))}
    (hmap : ν'.map (fun t' => (⟨t'.latent, rDecode r_ds (oversampleCap C a) base w₁ w₂ t'.data,
      t'.transcript⟩ : SeqOutcome Latent S.Result (RData r_ds))) = ν)
    (hsupp' : ∀ t' ∈ ν'.support, rBidirValid r_ds (oversampleCap C a) base w₁ w₂ t'.data) :
    let cap := oversampleCap C a
    let ov := rRandBodyOverhead r_ds C a w₁ w₂ inRegs.length outRegs.length
    ∃ ν_final',
      Randomized.ExecSteps (adjustRRandSubroutineCode isExact C a P inRegs outRegs) S Latent w₂ base
        (fun p => packedWords (spaceBound p) w₁ w₂)
        (fun p o => packedWords (peakSpaceBound p o) w₁ w₂)
        (rLaneEncode r_ds cap encode)
        (fun o regs => laneDecode r_ds (3 * cap) outRegs decode o (regs ∘ Fin.castAdd 3))
        prefOps remOps ν' ν_final'
        ((rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞) * T_ops +
          ((remOps.length * ov : ℕ) : ℝ≥0∞)) ∧
      ν_final'.map SeqOutcome.transcript = ν_final.map SeqOutcome.transcript := by
  let cap := oversampleCap C a
  let F := rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code)
  let ov := rRandBodyOverhead r_ds C a w₁ w₂ inRegs.length outRegs.length
  let lowerS (t' : SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a))) :=
    (⟨t'.latent, rDecode r_ds cap base w₁ w₂ t'.data, t'.transcript⟩ :
      SeqOutcome Latent S.Result (RData r_ds))
  induction hex generalizing ν' with
  | nil _ =>
    exact ⟨ν', by simpa using Randomized.ExecSteps.nil _ ν', by rw [← hmap, PMF.map_comp]; rfl⟩
  | @cons pref o rest ν_cur ν_end μ_step T_step T_rest hstep hrest ih =>
    let exitOf (z : RData (rRandBidirRegs r_ds C a)) (y : RData r_ds) :=
      rUnpackExit (base := base) (w₁ := w₁) hw₂ outRegs (rBidirEncode r_ds cap base w₁ w₂ z.mem y)
    let μ' t' := (μ_step (lowerS t')).map fun q =>
      (⟨q.latent, exitOf t'.data q.data, q.result⟩ : StepOutcome ..)
    have hts {t'} (ht' : t' ∈ ν'.support) :=
      hstep (lowerS t') (hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
    have hprep {t'} (ht' : t' ∈ ν'.support) := rObliv_prepare_rel (isExact := isExact) (C := C)
      (a := a) P inRegs outRegs encode o hin_cov hin_only (hts ht').2.1
      (fun hlt => hin_fit_w₂ hlt o (hsub o List.mem_cons_self)) (hsupp' t' ht')
    have hbody {t'} (ht' : t' ∈ ν'.support) :=
      let ⟨_, hpb, hrelP, hfi, hupd⟩ := hprep ht'
      rRandBody_exec (isExact := isExact) (C := C) (a := a) inRegs outRegs hw₂ hC hpb hrelP hfi
        (hupd.symm ▸ (hts ht').2.2.1) hpeak.1 (by simpa [hupd] using (hts ht').2.2.2.1)
    have hq_ok {t'} (ht' : t' ∈ ν'.support) {q} (hq : q ∈ (μ_step (lowerS t')).support) :=
      let ⟨hyb, hyr, hdy, hyout, hym⟩ :=
        (hbody ht').2 q.data ((PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)
      let ⟨hqb, ⟨_, hfr, _⟩, hdec, _⟩ := (hts ht').2.2.2.2 q hq
      let ⟨hlo, hhi⟩ :=
        packed_frontier_bounds (S := spaceBound (pref ++ [o])) hyr (by simpa using hfr)
      And.intro hyb <|
      And.intro (And.intro hlo (And.intro hhi
        (rData_comap_castAdd r_ds cap _ ▸ hyr.data_rel).base_eq)) <|
      And.intro (laneDecode_sat_eq (phys := (exitOf t'.data q.data).regs ∘ Fin.castAdd 3)
        hyout hqb.regs_fits hdec (hout_cov o) fun hlt => by
          obtain ⟨u, hu, hpf⟩ := SeedCoupled.PrefixExecSteps.transcript_prefix hrest <|
            (PMF.mem_support_bind_iff ..).mpr ⟨lowerS t',
              hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩,
              (PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩⟩
          exact hout_sat_w₂ hlt ((PMF.mem_support_map_iff ..).mpr ⟨u, hu, rfl⟩)
            (hpf.subset (List.mem_append.mpr (.inr List.mem_cons_self))) hqb hdec) <|
      And.intro hym <| And.intro (show rDecode r_ds cap base w₁ w₂ (exitOf t'.data q.data) = q.data
        from hdy) hyr
    have hmap' : (ν'.bind fun t' => (μ' t').map (t'.appendStep o)).map lowerS =
        ν_cur.bind fun t => (μ_step t).map (t.appendStep o) := by
      rw [← hmap, PMF.bind_map, PMF.map_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support ν' _ _ fun t' ht' => by
        simp only [Function.comp_apply, PMF.map_comp, μ']
        exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun q hq => by
          dsimp only [Function.comp_apply, lowerS, SeqOutcome.appendStep]
          rw [(hq_ok ht' hq).2.2.2.2.1]
    obtain ⟨νf', hrest', htr⟩ := ih hout_sat_w₂ (fun o' ho' => hsub o' (List.mem_cons_of_mem _ ho'))
      hpeak.2 hmap' fun u hu => by
        supp_cases hu [μ'] with ⟨t', ht', ⟨q', ⟨q, hq, rfl⟩, rfl⟩⟩
        exact ⟨(hq_ok ht' hq).1, by
          dsimp only [SeqOutcome.appendStep]
          rw [(hq_ok ht' hq).2.2.2.2.1]
          exact (hq_ok ht' hq).2.2.2.2.2⟩
    refine ⟨νf', ?_, htr⟩
    convert Randomized.ExecSteps.cons (μ_step := μ')
      (T_step := fun t' => (F : ℝ≥0∞) * T_step (lowerS t') + (ov : ℝ≥0∞))
      (fun t' ht' => ⟨(hsupp' t' ht').1, (hprep ht').1, (hprep ht').2.1,
        by simpa only [μ', PMF.map_comp, Function.comp_def, exitOf, adjustRRandSubroutineCode,
          SubroutineCode.prepare, F, ov] using (hbody ht').1,
        fun q' hq' => by
          supp_cases hq' [μ'] with ⟨q, hq, rfl⟩
          exact let ⟨hyb, hfr, hdec, hym, _⟩ := hq_ok ht' hq; ⟨hyb, hfr, hdec, hym⟩⟩) hrest'
      using 1
    rw [show ∑' t', ν' t' * ((F : ℝ≥0∞) * T_step (lowerS t') + (ov : ℝ≥0∞)) =
      (F : ℝ≥0∞) * (∑' t, ν_cur t * T_step t) + (ov : ℝ≥0∞) by
      simpa only [← hmap, tsum_map_mul, Function.comp_apply] using
        tsum_mul_affine ν' (T_step ∘ lowerS) (F : ℝ≥0∞) (ov : ℝ≥0∞)]
    simp only [F, ov, List.length_cons, Nat.cast_add, Nat.cast_mul]
    ring

section AdjustRObliviousSequence

variable {isExact : Bool} {C a r_ds k_init base w₁ w₂ : ℕ}
  {P : SubroutineCode (wordBasis isExact) r_ds k_init}
  {S : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}

private theorem rObliv_init_exec (baseZero : Bool)
    (cert : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S w₁ 0 params)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hbase : if baseZero then base = 0 else 1 ≤ cert.spaceBound [])
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound []))
    {x₀ : RData (rRandBidirRegs r_ds C a)} (hx₀ : x₀.Bounded w₂) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (rUniformInitParams (oversampleCap C a) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j)
    (hfit₀ : Fits w₂ (base + packedWords (cert.spaceBound []) w₁ w₂)) :
    ∃ ν₀' : PMF (LatentState cert.Latent (RData (rRandBidirRegs r_ds C a))),
      ExecRCodeDist w₂ (rRandInitCode baseZero isExact C a k_init P.initParams P.initCode) x₀
        (ν₀'.map LatentState.data)
        ((rRandStepFactor C a w₁ w₂ (rMaxConstBits P.initCode) : ℝ≥0∞) * cert.initTime +
          (rRandInitOverhead r_ds C a k_init w₁ w₂ baseZero : ℝ≥0∞))
        (base + packedWords (cert.spaceBound []) w₁ w₂) ∧
      ((∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
        RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂
          (rRandDecode r_ds C a base w₁ w₂ t'.data)
          (t'.data.comap (rBidirMultiMap r_ds (oversampleCap C a)))) ∧
        cert.initInv (ν₀'.map fun t' => ⟨t'.latent, rRandDecode r_ds C a base w₁ w₂ t'.data⟩)) ∧
      ∀ t' ∈ ν₀'.support, ∀ addr < base, t'.data.mem addr = x₀.mem addr := by
  let cap := oversampleCap C a
  obtain ⟨ν, hex, hinv, henc⟩ := rRandInit_exec (baseZero := baseZero) P.initParams params
    P.initCode LatentState.data cert.initInv hw₂ hC hbase hparams_w₁ hfit₀_w₁
    (fun hxb hfr hp hf => let ⟨ν, he, hi, _⟩ := cert.init_exec hxb hfr hp (by simpa using hf)
      ⟨ν, by simpa using he, hi⟩)
    hx₀ hfr₀ hpar hfit₀
  refine ⟨ν.map fun t => ⟨t.latent, rBidirEncode r_ds cap base w₁ w₂ x₀.mem t.data⟩,
    by simpa only [PMF.map_comp, Function.comp_def] using hex,
    ⟨fun t' ht' => by
      supp_cases ht' with ⟨t, ht, rfl⟩
      obtain ⟨heb, her, hdec, _⟩ := henc t ht
      exact ⟨heb, by dsimp only [rRandDecode]; rw [hdec]; exact her⟩,
    by
      rw [PMF.map_comp, Cslib.Probability.PMF.map_congr_on_support ν _ id fun t ht => by
        rcases t with ⟨tl, td⟩
        dsimp only [Function.comp_apply, id_eq, rRandDecode]
        rw [(henc _ ht).2.2.1], PMF.map_id]
      exact hinv⟩,
    fun t' ht' => by
      supp_cases ht' with ⟨t, ht, rfl⟩
      exact (henc t ht).2.2.2⟩

/-- Shared `baseZero`-indexed drop-in uniform wrapper lifting a randomized Resizable Word RAM
`ObliviousSequenceImpl` (starting at `srcBase = 0`) bidirectionally from width `w₁` to `w₂`
(`2 ≤ w₂`, `w₁ ≤ C * w₂`, arbitrary oversampling exponent `a : ℕ`) over `Basis.exact`,
specializing to `adjustRObliviousSequence` (`baseZero = false`, requiring `1 ≤ cert.spaceBound []`)
and `adjustRObliviousSequenceBaseZero` (`baseZero = true`, requiring `base = 0`). `Fits w₂ w₁` is
implicit for non-vacuity. Lifts full `ExecRCodeDist` directly with no finite-depth restriction,
preserving `Latent` and `S.Contract` verbatim. -/
@[expose] noncomputable def adjustRObliviousSequenceWith (baseZero : Bool)
    (cert : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S w₁ 0 params)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hbase : if baseZero then base = 0 else 1 ≤ cert.spaceBound [])
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound []))
    (hpeak_w₁ : w₁ < w₂ → ∀ {ops}, S.ValidOpSeq ops →
      Randomized.ObliviousPeakFits w₁ 0 cert.peakSpaceBound [] ops)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {ops}, S.ValidOpSeq ops → ∀ o ∈ ops, ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {ops τ tr} {o : S.Op} {r : S.Result o} {y : RData r_ds},
      S.ValidOpSeq ops → S.Contract ops τ → tr ∈ τ.support → ⟨o, r⟩ ∈ tr →
      y.Bounded w₁ → cert.decode o y.regs = some r →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) = some r) :
    Resizable.Randomized.ObliviousSequenceImpl.{u, v, z}
      (if baseZero then adjustRRandSubroutineCodeBaseZero isExact C a P inRegs outRegs
        else adjustRRandSubroutineCode isExact C a P inRegs outRegs)
      S w₂ base (Fin.snoc params w₁) where
  Latent := cert.Latent
  spaceBound p := packedWords (cert.spaceBound p) w₁ w₂
  peakSpaceBound p o := packedWords (cert.peakSpaceBound p o) w₁ w₂
  initTime := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.initCode) : ℝ≥0∞) * cert.initTime +
    (rRandInitOverhead r_ds C a k_init w₁ w₂ baseZero : ℝ≥0∞)
  initPotential := rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) * cert.initPotential
  charge o := rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) * cert.charge o +
    rRandBodyOverhead r_ds C a w₁ w₂ inRegs.length outRegs.length
  initInv ν₀' :=
    (∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
      RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂
        (rRandDecode r_ds C a base w₁ w₂ t'.data)
        (t'.data.comap (rBidirMultiMap r_ds (oversampleCap C a)))) ∧
      cert.initInv (ν₀'.map fun t' => ⟨t'.latent, rRandDecode r_ds C a base w₁ w₂ t'.data⟩)
  encode := rLaneEncode r_ds (oversampleCap C a) cert.encode
  decode o regs := laneDecode r_ds (3 * oversampleCap C a) outRegs cert.decode o
    (regs ∘ Fin.castAdd 3)
  bounded hinv t' ht' := (hinv.1 t' ht').1
  frontier_le hinv t' ht' := by
    obtain ⟨_, hfr, _⟩ :=
      cert.frontier_le hinv.2 _ ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
    have hr := (hinv.1 t' ht').2
    obtain ⟨hlo, hhi⟩ := packed_frontier_bounds (S := cert.spaceBound []) hr (by simpa using hfr)
    cases baseZero <;>
      exact ⟨hlo, hhi, (rData_comap_castAdd r_ds (oversampleCap C a) _ ▸ hr.data_rel).base_eq⟩
  init_exec hx₀ hfr₀ hpar hfit₀ := by
    cases baseZero <;>
      exact rObliv_init_exec _ cert hw₂ hC hbase hparams_w₁ hfit₀_w₁ hx₀ hfr₀ hpar hfit₀
  steps_exec ops ν₀' hv hpeak hinv' := by
    obtain ⟨νf, T, hex, hc, hT⟩ := cert.steps_exec ops _ hv
      (obliviousPeakFits_of_packed hw₂ hpeak fun hlt => hpeak_w₁ hlt hv) hinv'.2
    obtain ⟨νf', hex', htr⟩ := rObliv_steps_exec (isExact := isExact) (C := C) (a := a) inRegs
      outRegs hw₂ hC hin_cov hin_only hout_cov (fun hlt => hin_fit_w₂ hlt hv)
      (fun hlt => hout_sat_w₂ hlt hv hc) (fun _ h => h) hpeak hex
      (ν' := ν₀'.map SeqOutcome.ofLatentState)
      (by simp [PMF.map_comp, Function.comp_def, SeqOutcome.ofLatentState])
      fun _ ht' => by supp_cases ht'; exact hinv'.1 _ ‹_›
    cases baseZero <;>
      · refine ⟨νf', _, hex', htr ▸ hc, ?_⟩
        rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
          smul_eq_mul]
        simp only [Nat.cast_add, Nat.cast_mul]
        exact (add_le_add_left (mul_le_mul_right hT _) _).trans_eq (by rw [mul_add, add_assoc])

/-- Drop-in uniform bidirectional wrapper lifting a `Resizable.Randomized.ObliviousSequenceImpl`
(at `srcBase = 0`) from width `w₁` to `w₂` (`2 ≤ w₂`, `w₁ ≤ C * w₂`, oversampling exponent `a`)
at arbitrary `base`, preserving `Latent` and `S.Contract` verbatim at tight packed frontiers
`base + packedWords S w₁ w₂` over `Basis.exact` with full `ExecRCodeDist` support. `Fits w₂ w₁` is
implicit for non-vacuity. Requires `hpos : 1 ≤ cert.spaceBound []`; use
`adjustRObliviousSequenceBaseZero` for `base = 0` without `hpos`. Compose with
`Resizable.Randomized.ObliviousSequenceImpl.bindLastInitParam` to bind `w₁` via a 2-register width
rule, and with `.toStandard` for `Basis.standard`. -/
noncomputable abbrev adjustRObliviousSequence
    (cert : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S w₁ 0 params)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hpos : 1 ≤ cert.spaceBound [])
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound []))
    (hpeak_w₁ : w₁ < w₂ → ∀ {ops}, S.ValidOpSeq ops →
      Randomized.ObliviousPeakFits w₁ 0 cert.peakSpaceBound [] ops)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {ops}, S.ValidOpSeq ops → ∀ o ∈ ops, ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {ops τ tr} {o : S.Op} {r : S.Result o} {y : RData r_ds},
      S.ValidOpSeq ops → S.Contract ops τ → tr ∈ τ.support → ⟨o, r⟩ ∈ tr →
      y.Bounded w₁ → cert.decode o y.regs = some r →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) = some r) :
    Resizable.Randomized.ObliviousSequenceImpl.{u, v, z}
      (adjustRRandSubroutineCode isExact C a P inRegs outRegs)
      S w₂ base (Fin.snoc params w₁) :=
  adjustRObliviousSequenceWith (base := base) false cert inRegs outRegs hw₂ hC hpos
    hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov hout_sat_w₂

/-- Base-zero counterpart of `adjustRObliviousSequence` targeting
`adjustRRandSubroutineCodeBaseZero`, writing `0` into `rBaseReg` via `const` and dropping
`1 ≤ cert.spaceBound []`. `Fits w₂ w₁` is implicit for non-vacuity. -/
noncomputable abbrev adjustRObliviousSequenceBaseZero
    (cert : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S w₁ 0 params)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound []))
    (hpeak_w₁ : w₁ < w₂ → ∀ {ops}, S.ValidOpSeq ops →
      Randomized.ObliviousPeakFits w₁ 0 cert.peakSpaceBound [] ops)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {ops}, S.ValidOpSeq ops → ∀ o ∈ ops, ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {ops τ tr} {o : S.Op} {r : S.Result o} {y : RData r_ds},
      S.ValidOpSeq ops → S.Contract ops τ → tr ∈ τ.support → ⟨o, r⟩ ∈ tr →
      y.Bounded w₁ → cert.decode o y.regs = some r →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) = some r) :
    Resizable.Randomized.ObliviousSequenceImpl.{u, v, z}
      (adjustRRandSubroutineCodeBaseZero isExact C a P inRegs outRegs)
      S w₂ 0 (Fin.snoc params w₁) :=
  adjustRObliviousSequenceWith (base := 0) true cert inRegs outRegs hw₂ hC rfl
    hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov hout_sat_w₂

end AdjustRObliviousSequence

/-! ## Base-Zero Register-Count Reduction Chaining -/

/-- Base-zero register-count reduction adapter for any `rLane`-bridged randomized resizable
`StateTransitionImpl` over `rBidirRegs r_ds cap`. -/
noncomputable abbrev reduceRRandLaneBaseZero {cap r_ds k' w₂ : ℕ}
    {Q : SubroutineCode .exact (rBidirRegs r_ds cap) k'} {D : StateTransitionSpec.{u, v, z}}
    {params' : Fin k' → ℕ} {s₀ : D.State}
    (adj : Resizable.Randomized.StateTransitionImpl Q D w₂ 0 params' s₀)
    (input : Fin r_ds → Bool) (decode : (o : D.Op) → (Fin r_ds → ℕ) → Option (D.Result o))
    (inRegs outRegs : List (Fin r_ds)) (hin_nd : inRegs.Nodup)
    (hQ_in : Q.input = rLaneInput r_ds cap input)
    (hadj_dec : adj.decode = fun o regs =>
      laneDecode r_ds (3 * cap) outRegs decode o (regs ∘ Fin.castAdd 3))
    (hin_cov : ∀ i, input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, input i = true) :=
  Resizable.RegisterReduce.reduceResizableRandStateTransitionBaseZero
    exactAdditiveSimExact arity_le_two_exact adj
    (inRegs.map (rLane r_ds cap)) (outRegs.map (rLane r_ds cap))
    (hin_nd.map (rLaneEmb r_ds cap).injective)
    (rLane_argMatch adj.encode_matches inRegs hQ_in hin_cov)
    (fun _ => rLane_input_only hQ_in hin_only)
    (rLane_decode_congr outRegs decode hadj_dec)

/-- Base-zero register-count reduction adapter for any `rLane`-bridged randomized resizable
`ObliviousSequenceImpl` over `rBidirRegs r_ds cap`. -/
noncomputable abbrev reduceROblivLaneBaseZero {cap r_ds k' w₂ : ℕ}
    {Q : SubroutineCode .exact (rBidirRegs r_ds cap) k'}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {params' : Fin k' → ℕ}
    (adj : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} Q S w₂ 0 params')
    (input : Fin r_ds → Bool) (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o))
    (inRegs outRegs : List (Fin r_ds))
    (hQ_in : Q.input = rLaneInput r_ds cap input)
    (hadj_dec : adj.decode = fun o regs =>
      laneDecode r_ds (3 * cap) outRegs decode o (regs ∘ Fin.castAdd 3))
    (hin_cov : ∀ i, input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, input i = true) :=
  Resizable.RegisterReduce.reduceResizableObliviousSequenceBaseZero
    exactAdditiveSimExact arity_le_two_exact adj
    (inRegs.map (rLane r_ds cap)) (outRegs.map (rLane r_ds cap))
    (fun _ hq => rLane_input_cov hin_cov (hQ_in ▸ hq))
    (fun _ => rLane_input_only hQ_in hin_only)
    (rLane_decode_congr outRegs decode hadj_dec)

/-- Compose `adjustRRandStateTransitionBaseZero` with
`reduceResizableRandStateTransitionBaseZero` (`2 ≤ w₂`, `w₁ ≤ C * w₂`), yielding
`resPhysRegs (k_init + 1) inRegs.length outRegs.length` physical registers with resting and peak
frontiers shifted by `+ (rRandBidirRegs r_ds C a + 1)`. General-`base` chaining (awaiting
`compileRCode_execAbove`) is tracked on `#13297`. -/
noncomputable abbrev adjustAndReduceRRandStateTransitionBaseZero
    {isExact : Bool} {C a r_ds k_init w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hin_nd : inRegs.Nodup)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀))
    (hpeak_w₁ : w₁ < w₂ → ∀ {θ s x} (o), cert.rep θ s x → D.valid s o →
      Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {θ s x} (o) {μ T θ' s' y a_res},
      cert.rep θ s x → D.valid s o → cert.argMatch o x.regs →
      ExecRCodeDist w₁ P.code x μ T (cert.peakSpaceBound s o) → y ∈ μ.support →
      D.step s o s' a_res → cert.decode o y.regs = some a_res → cert.rep θ' s' y →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) =
        some a_res) :=
  reduceRRandLaneBaseZero
    (adjustRRandStateTransitionBaseZero (C := C) (a := a) cert inRegs outRegs hw₂ hC
      hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov hout_sat_w₂)
    P.input cert.decode inRegs outRegs hin_nd rfl rfl hin_cov hin_only

/-- Width-rule counterpart of `adjustAndReduceRRandStateTransitionBaseZero`, binding `w₁` via a
register-only 2-register initializer rule `initRule` (using `rBaseReg` as scratch) before
register-count reduction to keep `k_init` initialization parameters and
`resPhysRegs k_init inRegs.length outRegs.length` physical registers. -/
noncomputable abbrev adjustAndReduceRRandStateTransitionBaseZeroWithWidthRule
    {isExact : Bool} {C a r_ds k_init w₁ w₂ T_init : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (initRule : Code .exact 2) (hin_nd : inRegs.Nodup)
    (hreg : IsRegOnlyCode initRule) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hinit : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initRule x y T_init ∧ y.regs 0 = w₁)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀))
    (hpeak_w₁ : w₁ < w₂ → ∀ {θ s x} (o), cert.rep θ s x → D.valid s o →
      Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {θ s x} (o) {μ T θ' s' y a_res},
      cert.rep θ s x → D.valid s o → cert.argMatch o x.regs →
      ExecRCodeDist w₁ P.code x μ T (cert.peakSpaceBound s o) → y ∈ μ.support →
      D.step s o s' a_res → cert.decode o y.regs = some a_res → cert.rep θ' s' y →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) =
        some a_res) :=
  reduceRRandLaneBaseZero
    ((adjustRRandStateTransitionBaseZero (C := C) (a := a) cert inRegs outRegs hw₂ hC
      hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov
      hout_sat_w₂).bindLastInitParam
      (rBaseReg r_ds (oversampleCap C a)) initRule hreg
      (rUniformInitParams_ne_rBaseReg (oversampleCap C a) P.initParams) hinit)
    P.input cert.decode inRegs outRegs hin_nd rfl rfl hin_cov hin_only

/-- Compose `adjustRObliviousSequenceBaseZero` with
`reduceResizableObliviousSequenceBaseZero` (`2 ≤ w₂`, `w₁ ≤ C * w₂`), preserving `Latent` and
`S.Contract` verbatim with `resPhysRegs (k_init + 1) inRegs.length outRegs.length` physical
registers and frontiers shifted by `+ (rRandBidirRegs r_ds C a + 1)`. General-`base` chaining
(awaiting `compileRCode_execAbove`) is tracked on `#13297`. -/
noncomputable abbrev adjustAndReduceRObliviousSequenceBaseZero
    {isExact : Bool} {C a r_ds k_init w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S w₁ 0 params)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound []))
    (hpeak_w₁ : w₁ < w₂ → ∀ {ops}, S.ValidOpSeq ops →
      Randomized.ObliviousPeakFits w₁ 0 cert.peakSpaceBound [] ops)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {ops}, S.ValidOpSeq ops → ∀ o ∈ ops, ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {ops τ tr} {o : S.Op} {r : S.Result o} {y : RData r_ds},
      S.ValidOpSeq ops → S.Contract ops τ → tr ∈ τ.support → ⟨o, r⟩ ∈ tr →
      y.Bounded w₁ → cert.decode o y.regs = some r →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) = some r) :=
  reduceROblivLaneBaseZero
    (adjustRObliviousSequenceBaseZero (C := C) (a := a) cert inRegs outRegs hw₂ hC
      hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov hout_sat_w₂)
    P.input cert.decode inRegs outRegs rfl rfl hin_cov hin_only

/-- Width-rule counterpart of `adjustAndReduceRObliviousSequenceBaseZero`, binding `w₁` via a
register-only 2-register initializer rule `initRule` (using `rBaseReg` as scratch) before
register-count reduction to keep `k_init` initialization parameters and
`resPhysRegs k_init inRegs.length outRegs.length` physical registers. -/
noncomputable abbrev adjustAndReduceRObliviousSequenceBaseZeroWithWidthRule
    {isExact : Bool} {C a r_ds k_init w₁ w₂ T_init : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S w₁ 0 params)
    (inRegs outRegs : List (Fin r_ds)) (initRule : Code .exact 2)
    (hreg : IsRegOnlyCode initRule) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hinit : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initRule x y T_init ∧ y.regs 0 = w₁)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound []))
    (hpeak_w₁ : w₁ < w₂ → ∀ {ops}, S.ValidOpSeq ops →
      Randomized.ObliviousPeakFits w₁ 0 cert.peakSpaceBound [] ops)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {ops}, S.ValidOpSeq ops → ∀ o ∈ ops, ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_sat_w₂ : w₂ < w₁ → ∀ {ops τ tr} {o : S.Op} {r : S.Result o} {y : RData r_ds},
      S.ValidOpSeq ops → S.Contract ops τ → tr ∈ τ.support → ⟨o, r⟩ ∈ tr →
      y.Bounded w₁ → cert.decode o y.regs = some r →
      cert.decode o (fun i => if i ∈ outRegs then min (y.regs i) (2 ^ w₂ - 1) else 0) = some r) :=
  reduceROblivLaneBaseZero
    ((adjustRObliviousSequenceBaseZero (C := C) (a := a) cert inRegs outRegs hw₂ hC
      hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov
      hout_sat_w₂).bindLastInitParam
      (rBaseReg r_ds (oversampleCap C a)) initRule hreg
      (rUniformInitParams_ne_rBaseReg (oversampleCap C a) P.initParams) hinit)
    P.input cert.decode inRegs outRegs rfl rfl hin_cov hin_only

end Cslib.DataStructure.WordRAM.Resizable.WordSize

end
