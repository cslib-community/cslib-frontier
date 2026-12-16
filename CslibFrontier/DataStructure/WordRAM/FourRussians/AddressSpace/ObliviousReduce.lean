/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequence
public import CslibFrontier.DataStructure.WordRAM.FourRussians.AddressSpace.StateTransition
public import CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursor
import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.FourRussians.AlgoCorollaries
import CslibFrontier.DataStructure.WordRAM.FourRussians.AddressSpace.StateTransitionFriendly
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Four-Russians elimination for three-address-space `ObliviousSequenceImpl`

Compiles randomized oblivious-sequence data-structure implementations
(`AddressSpace.Randomized.ObliviousSequenceImpl`) over a `MixedOpFamily` into plain `Basis.standard`
implementations, uniformly over `rm : ResizeMode` (`.fixed` and `.full`) for any persistent `.state`
cell width `stateWidth` (requiring `w ≤ stateWidth` only when initialization fits), and provides an
in-`.state` `DualBankSlot` epoch-swap composition theorem.

Rather than repeating distributional sequence lifting, the three elimination theorems instantiate
`tableBankDSSim` (`FourRussians.AddressSpace.StateTransition`, zero retry probability) and lift it
directly via `DSSim.liftObliv` (`DataStructure.WordRAM.AddressSpace.Sim`) with
`ObliviousPeakFits.of_imp`. `wrapDSCode` stores the table-bank length `L = tableLen rm B Lc Lf` in
`.state[0]`, the table bank in `[1, 1 + L)`, and the source `.state` in `[1 + L, frontier)`.
Resting `spaceBound` and `peakSpaceBound` shift uniformly by `len = 1 + L` (even on `[]`), while
`extra = 1 + (hdrW qTab + BankSpec.extraWords Lc Lf)` (covering the cell-0 length header, the
`hdrW qTab = 4 * qTab + 1` environment header, lookup-table words, and transient evaluation scratch)
enters `wrapInitPeak` only in `.full` mode. The three elimination theorems assert `len ≤ extra`
(equality `len = extra` in `.fixed` mode holds for the internal witness `1 + tableLen .fixed`, not
as an exported conjunct). Each operation begins with the 3-step `concatPrologue` loading `L` from
`.state[0]`, so `C'.charge o = K * C.charge o + 3` while `C'.initPotential = K * C.initPotential`,
and expected-time bounds hold across all of `ℝ≥0∞` (including `⊤`).

For dynamic dual-bank rebuilding, because CPU registers are cleared between `DSCode` calls,
`copyEnvMemCode` copies a `(4 * qTab + 1)`-word `TableBank.env` header inside `.state` from
`shadowEnvBase` to a disjoint `activeEnvBase` using `2` registers (independent of the epoch
implementation's register count `r`) in `4 * (4 * qTab + 1)` pre-`halt` instructions, and
`dualBank_execSteps_swap` composes that flat `CodeExecStore` transition with `C.steps_exec`. All
addresses in `dualBank_execSteps_swap` (`activeEnvBase`, `shadowEnvBase`, and `slot.shadowBase` in
`slot.shadowBank.Rep t.data.mem`) are 0-indexed raw backing-`.state` coordinates. In a `concatBank`
layout where `.state[0]` stores `L` and the table bank occupies `[1, 1 + L)`, table-bank-relative
offsets are shifted by `+ 1` (so the active environment header starts at backing `.state` cell `1`),
and `slot.shadowBase` must likewise be expressed in backing-`.state` coordinates. All results are
original library infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.copyEnvMemCode`: computable 2-register
  unrolled program copying a `(4 * qTab + 1)`-word `TableBank.env` slice inside `.state` from
  `shadowEnvBase` to `activeEnvBase`.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimMixed_obliviousSequence`: mixed
  `(Lc, Lf)` Four-Russians elimination for `ObliviousSequenceImpl`, appending `[Lc, Lf, w]` to
  `initInput` and preserving `¬ReadsWidth` on both `initCode` and `opCode`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimFriendly_space_obliviousSequence`:
  log-width friendly (`Lc = 0`, `Lf = L`) specialization with `O((max M 1) ^ δ)` overhead whenever
  `L ≤ logWidth Cw M`, appending `[0, L, w]` to `initInput`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimFriendly_fullWord_obliviousSequence`:
  full-word (`Lc = 0`, `Lf = w`) specialization under `FullWordFriendly`, leaving `initInput`
  unchanged with no `Fits` bound on `initInput` and preserving `¬ReadsWidth` on `opCode`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.dualBank_execSteps_swap`: copies a
  completed shadow-bank environment in `.state` into a disjoint active-environment region via
  `copyEnvMemCode` and composes directly with `C.steps_exec`.

## Implementation notes

`copyEnvMemCode` is kept non-exposed (matching `wrapDSCode` in
`FourRussians.AddressSpace.StateTransition` and `loadInitParamsCode` in
`FourRussians.AddressSpace.TableBank`). `copyEnvMemCode_not_readsWidth` and `copyEnvMemCode_size`
provide its static width-independence and instruction-count interface alongside
`dualBank_execSteps_swap`. `FourRussians.AddressSpace.StateTransitionFriendly` and
`AlgoCorollaries` are imported privately so `Mathlib.Data.Nat.BitIndices` stays outside this
module's exported import closure, and `StepSimRand` likewise remains outside the exported closure.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians.AddressSpace

open Cslib.WordRAM (Fits fits_zero fits_self logWidth ResizeMode AddressSpaceStore)
open Cslib.WordRAM.FourRussians hiding capMixedCode
open Cslib.WordRAM.AddressSpace
open Cslib.DataStructure (ObliviousSequenceSpec StateTransitionSpec)
open Cslib.DataStructure.SeedCoupled (LatentState SeqOutcome)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Randomized (ObliviousPeakFits latentStatePort)
open scoped ENNReal

universe u v z

private abbrev Store := AddressSpaceStore ThreeAddressSpacePort

/-! ## Mixed, log-width friendly, and full-word elimination theorems -/

/-- **Mixed three-address-space Four-Russians elimination for `ObliviousSequenceImpl`.** Compiles a
uniform `DSCode` over `F.toBasis .standard none none` in either resize mode `rm` (`.fixed` or
`.full`) into plain `Basis.standard`, building lookup tables once at the front of `.state` from the
trailing `[Lc, Lf, w]` words appended to `C.initInput`. Each operation incurs the 3-step
header-loading prologue (`C'.charge o = K * C.charge o + 3`). Requires `Fits C.initInput.width Lc`
and `Fits C.initInput.width w`, plus `w ≤ stateWidth` and `Fits w (C.initInput.frontier + 3)`
whenever `Fits w (wrapInitPeak ...)` holds. Does not require `Fits w Lc`. Expected-time bounds hold
across all of `ℝ≥0∞` (including `⊤`), and the `(extra, build)` bounds hold independently of `Fits`.
-/
theorem elimMixed_obliviousSequence (F : MixedOpFamily) {rm : ResizeMode} {r_ds : ℕ}
    (P : DSCode rm (F.toBasis .standard none none) r_ds) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd : ℕ) (len extra build : ℕ → ℕ → ℕ)
      (P' : DSCode rm .standard (r_ds + rAux)),
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.opCode.ReadsWidth → ¬P'.opCode.ReadsWidth) ∧
      (∀ Lc Lf, len Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w stateWidth Lc Lf : ℕ}
        (C : Randomized.ObliviousSequenceImpl.{u, v, z} (capDSCode Lc Lf P) S w stateWidth),
        (Fits w (wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak) →
          w ≤ stateWidth) →
        max (aMax * Lf) wMin ≤ w →
        Fits C.initInput.width Lc → Fits C.initInput.width w →
        (Fits w (wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak) →
          Fits w (C.initInput.frontier + 3)) →
        ∃ C' : Randomized.ObliviousSequenceImpl.{u, v, z} P' S w stateWidth,
          C'.Latent = C.Latent ∧
          (∀ p, C'.spaceBound p = len Lc Lf + C.spaceBound p) ∧
          (∀ p o, C'.peakSpaceBound p o = len Lc Lf + C.peakSpaceBound p o) ∧
          C'.initFrontier = wrapInitFrontier rm (len Lc Lf) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + (build Lc Lf : ℝ≥0∞) ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ o, C'.charge o = K * C.charge o + 3) ∧
          C'.outWidth = C.outWidth ∧
          C'.initInput = appendWords C.initInput [Lc, Lf, w] ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, _, L, mScr, C_bd, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_ctx rm F hε
  let K := 3 * tableStepFactor qTab nScr K₀
  let loadLc := decide (∃ t, L.B.isCompat t = true)
  refine ⟨subAuxCount qTab mScr + 6, aMax, cMax, wMin, K, C_bd,
    fun Lc Lf => 1 + tableLen rm L.B Lc Lf,
    fun Lc Lf => 1 + (hdrW qTab + L.B.extraWords Lc Lf),
    wrapInitTime rm L.B mScr (if loadLc then 8 else 6) 3,
    wrapDSCode L hmB hmS (loadInitParamsCode .input r_ds qTab mScr loadLc) 3 P,
    wrapDSCode_init_not_readsWidth L hmB hmS 3
      (loadInitParamsCode_not_readsWidth ThreeAddressSpacePort.input r_ds qTab mScr loadLc),
    wrapDSCode_op_not_readsWidth L hmB hmS _ 3, hbd,
    fun C hsw haw' hLc_in hw_in hfit_in => ?_⟩
  obtain ⟨haw, hw0, hprog, hLf_le⟩ := hpar haw'
  exact ⟨(tableBankDSSim (inPad := [_, _, _]) (loadT := if loadLc then 8 else 6) L hmB hmS haw
      (initParams_triple_fits hLf_le hLc_in hw_in)
      (fun _ _ hf => hsw hf) (fun _ _ _ => hw0) (fun _ _ _ => hprog)
      (fun _ _ hf _ => hfit_in hf)
      (fun _ _ hf => mixed_loads_init_params L.B hLf_le (hfit_in hf) hf)).liftObliv C
      (K : ℝ≥0∞) K (by simp [tableBankDSSim, K]) (by simp [tableBankDSSim, K])
      (fun h => by cases rm <;> dsimp only [tableBankDSSim, wrapInitPeak] at h <;> fits)
      (fun _ _ h =>
        ⟨h.of_imp fun _ _ hf => hf.of_le (Nat.le_add_left _ _),
          fun _ _ _ _ _ _ _ _ _ => trivial⟩),
    rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, le_rfl, rfl, fun _ => rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Log-width friendly three-address-space Four-Russians elimination for `ObliviousSequenceImpl`**
(`Lc = 0`, `Lf = L`). Scopes `L ≤ logWidth Cw M` strictly to the `(extra L, build L)` bounds
(independent of `Fits`), guards `w ≤ stateWidth` and `Fits w (C.initInput.frontier + 3)` by
`Fits w (wrapInitPeak ...)`, appends `[0, L, w]` to `C.initInput`, charges `K * C.charge o + 3` per
operation, and preserves `¬ReadsWidth` on both `initCode` and `opCode`. -/
theorem elimFriendly_space_obliviousSequence (F : MixedOpFamily) {rm : ResizeMode} {r_ds : ℕ}
    (P : DSCode rm (F.toBasis .standard none none) r_ds) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd : ℕ) (len extra build : ℕ → ℕ)
      (P' : DSCode rm .standard (r_ds + rAux)),
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.opCode.ReadsWidth → ¬P'.opCode.ReadsWidth) ∧
      (∀ L, len L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w stateWidth L : ℕ}
        (C : Randomized.ObliviousSequenceImpl.{u, v, z} (capDSCode 0 L P) S w stateWidth),
        (Fits w (wrapInitPeak rm (len L) (extra L) C.initFrontier C.initPeak) → w ≤ stateWidth) →
        max (aMax * L) wMin ≤ w →
        Fits C.initInput.width w →
        (Fits w (wrapInitPeak rm (len L) (extra L) C.initFrontier C.initPeak) →
          Fits w (C.initInput.frontier + 3)) →
        ∃ C' : Randomized.ObliviousSequenceImpl.{u, v, z} P' S w stateWidth,
          C'.Latent = C.Latent ∧
          (∀ p, C'.spaceBound p = len L + C.spaceBound p) ∧
          (∀ p o, C'.peakSpaceBound p o = len L + C.peakSpaceBound p o) ∧
          C'.initFrontier = wrapInitFrontier rm (len L) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len L) (extra L) C.initFrontier C.initPeak ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + (build L : ℝ≥0∞) ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ o, C'.charge o = K * C.charge o + 3) ∧
          C'.outWidth = C.outWidth ∧
          C'.initInput = appendWords C.initInput [0, L, w] ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp :=
  let ⟨rAux, aMax, _, wMin, K, C₀, len, extra, build, P', hnw1, hnw2, hbd, helim⟩ :=
    elimMixed_obliviousSequence F P
      (div_pos (lt_min hδ zero_lt_one) (by positivity : (0 : ℝ) < (max Cw 1 : ℕ)))
  ⟨rAux, aMax, wMin, K, 3 * C₀, len 0, extra 0, build 0, P', hnw1, hnw2,
    fun L => (hbd 0 L).1, fun {L _} hL => by
      have h0 := (hbd 0 L).2
      simp only [Nat.mul_zero, pow_zero] at h0
      exact ⟨bound_of_logWidth hδ hL h0.1, bound_of_logWidth hδ hL h0.2⟩,
    fun C hsw haw hw_in hfit => helim C hsw haw (fits_zero _) hw_in hfit⟩

/-- **Full-word (`L = w`) friendly three-address-space Four-Russians elimination for
`ObliviousSequenceImpl`** under `FullWordFriendly`. Leaves `C.initInput` unchanged with no `Fits`
bound on `C.initInput`, guards `w ≤ stateWidth` by `Fits w (wrapInitPeak ...)`, charges
`K * C.charge o + 3` per operation, preserves `¬ReadsWidth` on `opCode` (`initCode` reads `w` via
`loadFullWordParamsCode`), and scopes `w ≤ logWidth Cw M` strictly to the `(extra w, build w)`
bounds. -/
theorem elimFriendly_fullWord_obliviousSequence (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {rm : ResizeMode} {r_ds : ℕ}
    (P : DSCode rm (F.toBasis .standard none none) r_ds) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd : ℕ) (len extra build : ℕ → ℕ)
      (P' : DSCode rm .standard (r_ds + rAux)),
      (¬P.opCode.ReadsWidth → ¬P'.opCode.ReadsWidth) ∧
      (∀ w, len w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w stateWidth : ℕ}
        (C : Randomized.ObliviousSequenceImpl.{u, v, z} (capDSCode 0 w P) S w stateWidth),
        (Fits w (wrapInitPeak rm (len w) (extra w) C.initFrontier C.initPeak) → w ≤ stateWidth) →
        wMin ≤ w →
        ∃ C' : Randomized.ObliviousSequenceImpl.{u, v, z} P' S w stateWidth,
          C'.Latent = C.Latent ∧
          (∀ p, C'.spaceBound p = len w + C.spaceBound p) ∧
          (∀ p o, C'.peakSpaceBound p o = len w + C.peakSpaceBound p o) ∧
          C'.initFrontier = wrapInitFrontier rm (len w) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len w) (extra w) C.initFrontier C.initPeak ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + (build w : ℝ≥0∞) ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ o, C'.charge o = K * C.charge o + 3) ∧
          C'.outWidth = C.outWidth ∧ C'.initInput = C.initInput ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp := by
  obtain ⟨qTab, nScr, K₀, _, L, mScr, C_bd, wMin, hmB, hmS, hlen, hbd, hpar⟩ :=
    exists_fw_ctx rm F hfull Cw hδ
  let K := 3 * tableStepFactor qTab nScr K₀
  refine ⟨subAuxCount qTab mScr + 6, wMin, K, C_bd,
    fun w => 1 + tableLen rm L.B 0 w,
    fun w => 1 + (hdrW qTab + L.B.extraWords 0 w),
    wrapInitTime rm L.B mScr 3 0 0,
    wrapDSCode L hmB hmS (loadFullWordParamsCode rm r_ds qTab mScr) 0 P,
    wrapDSCode_op_not_readsWidth L hmB hmS _ 0, hlen, hbd, fun C hsw hwm => ?_⟩
  obtain ⟨haw, hw0, hprog⟩ := hpar hwm
  exact ⟨(tableBankDSSim (inPad := []) L hmB hmS haw
      (fun _ h => nomatch h) (fun _ _ hf => hsw hf) (fun _ _ _ => hw0) (fun _ _ _ => hprog)
      (fun _ _ _ h => nomatch h)
      (fun _ _ _ => ⟨0, rfl, loadFullWordParamsCode_loads _⟩)).liftObliv C
      (K : ℝ≥0∞) K (by simp [tableBankDSSim, K]) (by simp [tableBankDSSim, K])
      (fun h => by cases rm <;> dsimp only [tableBankDSSim, wrapInitPeak] at h <;> fits)
      (fun _ _ h =>
        ⟨h.of_imp fun _ _ hf => hf.of_le (Nat.le_add_left _ _),
          fun _ _ _ _ _ _ _ _ _ => trivial⟩),
    rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, le_rfl, rfl, fun _ => rfl,
    rfl, appendWords_nil C.initInput_bounded.2, rfl, rfl, rfl, rfl⟩

/-! ## In-`.state` dynamic `DualBankSlot` epoch swap -/

section DualBankSwap

open Cslib.WordRAM.ArrayCopy (copyPrefix copyPrefix_zero copyPrefix_succ copyPrefix_read
  copyPrefix_outside)

private def copyStateWordsCode (rm : ResizeMode) (src dst : ℕ) :
    ℕ → Code (ThreeAddressSpaceSig (.readWrite rm)) .standard 2
  | 0 => .skip
  | k + 1 =>
    .seq (copyStateWordsCode rm src dst k) <|
      .seq (.op (.const 0 (src + k))) <|
      .seq (.op (.load 1 .state 0)) <|
      .seq (.op (.const 0 (dst + k))) <|
      .op (.store .state rfl 0 1)

/-- Computable 2-register program copying a `(4 * qTab + 1)`-word `TableBank.env` header inside
`.state` from `[shadowEnvBase, shadowEnvBase + (4 * qTab + 1))` to
`[activeEnvBase, activeEnvBase + (4 * qTab + 1))` in `4 * (4 * qTab + 1)` pre-`halt` instructions,
leaving `.input` and `.output` untouched. Both base addresses are 0-indexed backing-`.state`
coordinates. -/
def copyEnvMemCode (rm : ResizeMode) (qTab shadowEnvBase activeEnvBase : ℕ) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) .standard 2 :=
  copyStateWordsCode rm shadowEnvBase activeEnvBase (4 * qTab + 1)

/-- `copyEnvMemCode` does not read the CPU register width. -/
theorem copyEnvMemCode_not_readsWidth (rm : ResizeMode)
    (qTab shadowEnvBase activeEnvBase : ℕ) :
    ¬(copyEnvMemCode rm qTab shadowEnvBase activeEnvBase).ReadsWidth := by
  have h : ∀ k, ¬(copyStateWordsCode rm shadowEnvBase activeEnvBase k).ReadsWidth := by
    intro k
    induction k with
    | zero => simp [copyStateWordsCode]
    | succ k ih => simp [copyStateWordsCode, Op.ReadsWidth, ih]
  exact h (4 * qTab + 1)

/-- `copyEnvMemCode` assembles to `4 * (4 * qTab + 1)` flat instructions. -/
theorem copyEnvMemCode_size (rm : ResizeMode) (qTab shadowEnvBase activeEnvBase : ℕ) :
    (copyEnvMemCode rm qTab shadowEnvBase activeEnvBase).size = 4 * (4 * qTab + 1) := by
  have h : ∀ k, (copyStateWordsCode rm shadowEnvBase activeEnvBase k).size = 4 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [copyStateWordsCode, Cslib.Program.Code.size, ih]
      omega
  exact h (4 * qTab + 1)

private theorem copyStateWordsCode_exec {rm : ResizeMode} {w src dst : ℕ}
    (x : Data ThreeAddressSpacePort 2) :
    ∀ k,
      (∀ j < k, Fits w (src + j) ∧ Fits w (dst + j) ∧
        src + j < (x.addressSpaces .state).frontier ∧
        dst + j < (x.addressSpaces .state).frontier ∧
        Fits w ((x.addressSpaces .state).mem (src + j)) ∧
        Fits (x.addressSpaces .state).width ((x.addressSpaces .state).mem (src + j)) ∧
        ¬(dst ≤ src + j ∧ src + j < dst + j)) →
      ∃ y : Data ThreeAddressSpacePort 2,
        CodeExecPeak w (copyStateWordsCode rm src dst k) x
          (fun z pk => z = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) (4 * k) ∧
        y.addressSpaces = Function.update x.addressSpaces .state
          ⟨(x.addressSpaces .state).width, (x.addressSpaces .state).frontier,
            copyPrefix (x.addressSpaces .state).mem src dst k⟩
  | 0, _ =>
    ⟨x, .skip ⟨rfl, fun _ => rfl⟩, by simp [copyPrefix_zero]⟩
  | k + 1, hk => by
    obtain ⟨y, hy, hy_as⟩ := copyStateWordsCode_exec x k fun j hj => hk j (Nat.lt_succ_of_lt hj)
    obtain ⟨hfs, hfd, hls, hld, hvw, hvs, hdis⟩ := hk k (Nat.lt_succ_self k)
    let st := x.addressSpaces .state
    have hy_st : y.addressSpaces .state = ⟨st.width, st.frontier, copyPrefix st.mem src dst k⟩ := by
      simp [hy_as, st]
    have hy_fr (p : ThreeAddressSpacePort) :
        (y.addressSpaces p).frontier = (x.addressSpaces p).frontier := by
      rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [hy_as]
    have hread : (y.addressSpaces .state).mem (src + k) = st.mem (src + k) := by
      rw [hy_st]
      exact copyPrefix_outside hdis
    let y1 := y.set 0 (src + k)
    let y2 := y1.set 1 (st.mem (src + k))
    let y3 := y2.set 0 (dst + k)
    let y4 := y3.write .state (dst + k) (st.mem (src + k))
    have e1 := CodeExecPeak.const (σ := ThreeAddressSpaceSig (.readWrite rm)) (B := .standard)
      (x := y) (d := 0) hfs
    have e2 : CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite rm)) (B := .standard) w
        (.op (.load 1 .state 0)) y1
        (fun z pk => z = y2 ∧ ∀ p, pk p = (y1.addressSpaces p).frontier) 1 := by
      have hl := CodeExecPeak.load (σ := ThreeAddressSpaceSig (.readWrite rm)) (B := .standard)
        (x := y1) (d := 1) (a := 0) (t := .state)
        (show src + k < (y.addressSpaces .state).frontier by rwa [hy_st])
        (show Fits w ((y.addressSpaces .state).mem (src + k)) by rwa [hread])
      simpa only [y1, y2, Data.set_regs, Function.update_self, Data.set_addressSpaces, hread]
        using hl
    have e3 := CodeExecPeak.const (σ := ThreeAddressSpaceSig (.readWrite rm)) (B := .standard)
      (x := y2) (d := 0) hfd
    have e4 := CodeExecPeak.store (σ := ThreeAddressSpaceSig (.readWrite rm)) (B := .standard)
      (w := w) (x := y3) (t := .state) (ht := rfl) (a := 0) (s := 1)
      (show dst + k < (y.addressSpaces .state).frontier by rwa [hy_st])
      (show Fits (y.addressSpaces .state).width (st.mem (src + k)) by rwa [hy_st])
    refine ⟨y4, CodeExecPeak.seq_eq_same hy (fun p => (hy_fr p).ge) <|
      CodeExecPeak.seq_eq_same e1 (fun _ => le_rfl) <|
      CodeExecPeak.seq_eq_same e2 (fun _ => le_rfl) <|
      CodeExecPeak.seq_eq_same e3 (fun _ => le_rfl) <|
      e4.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => (hp p).trans (hy_fr p)⟩) le_rfl, ?_⟩
    simp only [y4, y3, y2, y1, Data.write, Data.setAddressSpace, Data.set_addressSpaces,
      hy_st, hy_as, Function.update_idem, copyPrefix_succ, st]

/-- **In-`.state` dynamic `DualBankSlot` epoch swap.** Copies a completed shadow-bank environment
(`4 * qTab + 1` words) from `shadowEnvBase` to a disjoint `activeEnvBase` inside `.state` using the
2-register `copyEnvMemCode` (`4 * (4 * qTab + 1)` pre-`halt` instructions, matching flat
`CodeExecStore`), preserving `.state` boundedness, cell width `stateWidth`, frontier,
`slot.shadowBank.Rep`, and all cells outside `[activeEnvBase, activeEnvBase + (4 * qTab + 1))`, and
composes directly with `C.steps_exec` for the new epoch (with `T_ops` likewise pre-`halt`).

All coordinates (`activeEnvBase`, `shadowEnvBase`, and `slot.shadowBase` in
`slot.shadowBank.Rep t.data.mem`) are 0-indexed raw backing-`.state` addresses. When `.state` holds
a `concatBank` prefix (`L` at cell `0`, table bank in `[1, 1 + L)`), the active environment starts
at backing cell `1`, and `slot.shadowBase` must include the same `+ 1` shift relative to
table-bank-local offsets (while remaining disjoint from
`[activeEnvBase, activeEnvBase + (4 * qTab + 1))`). Applies to any `slot.wordWidth` and
`stateWidth`: destination-width fit follows from `t.data.Bounded`, while `henv_fit` covers
CPU-register loads when `slot.wordWidth < stateWidth`. -/
theorem dualBank_execSteps_swap {rm : ResizeMode} {qTab r stateWidth L_peak : ℕ}
    (B : BankSpec qTab) (slot : DualBankSlot B) (activeEnvBase shadowEnvBase : ℕ)
    (hdis_env : activeEnvBase + (4 * qTab + 1) ≤ shadowEnvBase ∨
      shadowEnvBase + (4 * qTab + 1) ≤ activeEnvBase)
    (hdis_tab : activeEnvBase + (4 * qTab + 1) ≤ slot.shadowBase ∨
      slot.shadowBase + B.tableWords slot.shadowLc slot.shadowLf ≤ activeEnvBase)
    (hfit_act : Fits slot.wordWidth (activeEnvBase + 4 * qTab))
    (hfit_sh : Fits slot.wordWidth (shadowEnvBase + 4 * qTab))
    (henv_fit : ∀ i : Fin (4 * qTab + 1), Fits slot.wordWidth (slot.shadowBank.env i))
    {P : DSCode rm .standard r} {S : ObliviousSequenceSpec.{u, v}}
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S slot.wordWidth stateWidth)
    (ops : List S.Op) (hv : S.ValidOpSeq ops)
    (hfit : ObliviousPeakFits slot.wordWidth C.peakSpaceBound [] ops)
    (ν_pre : PMF (LatentState C.Latent WordRAM.AddressSpace))
    (hpre : ∀ t ∈ ν_pre.support,
      t.data.Bounded ∧ t.data.width = stateWidth ∧ t.data.frontier ≤ L_peak ∧
      activeEnvBase + (4 * qTab + 1) ≤ t.data.frontier ∧
      shadowEnvBase + (4 * qTab + 1) ≤ t.data.frontier ∧
      (∀ i : Fin (4 * qTab + 1),
        t.data.mem (shadowEnvBase + i.val) = slot.shadowBank.env i) ∧
      slot.shadowBank.Rep t.data.mem)
    (hinv_post : ∀ swapState : WordRAM.AddressSpace → WordRAM.AddressSpace,
      (∀ t ∈ ν_pre.support,
        (swapState t.data).Bounded ∧ (swapState t.data).width = stateWidth ∧
        (swapState t.data).frontier = t.data.frontier ∧
        (∀ i : Fin (4 * qTab + 1),
          (swapState t.data).mem (activeEnvBase + i.val) = slot.shadowBank.env i) ∧
        slot.shadowBank.Rep (swapState t.data).mem ∧
        ∀ a, ¬(activeEnvBase ≤ a ∧ a < activeEnvBase + (4 * qTab + 1)) →
          (swapState t.data).mem a = t.data.mem a) →
      C.initInv (ν_pre.map fun t => ⟨t.latent, swapState t.data⟩)) :
    ∃ (swapState : WordRAM.AddressSpace → WordRAM.AddressSpace)
      (ν_swap : PMF (LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort)))
      (ν_final : PMF (SeqOutcome C.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops : ℝ≥0∞),
      ν_swap = ν_pre.map (fun t =>
        ⟨t.latent, callStore (swapState t.data) (WordRAM.AddressSpace.empty slot.wordWidth)
          C.outWidth 0⟩) ∧
      (∀ t ∈ ν_pre.support,
        Randomized.CodeExecStore slot.wordWidth
          (copyEnvMemCode rm qTab shadowEnvBase activeEnvBase)
          (callStore t.data (WordRAM.AddressSpace.empty slot.wordWidth) C.outWidth 0)
          (threeAddressSpacePeak L_peak 0 0)
          ((4 * (4 * qTab + 1) : ℕ) : ℝ≥0∞)
          (PMF.pure (callStore (swapState t.data)
            (WordRAM.AddressSpace.empty slot.wordWidth) C.outWidth 0)) ∧
        (swapState t.data).Bounded ∧ (swapState t.data).width = stateWidth ∧
        (swapState t.data).frontier = t.data.frontier ∧
        (∀ i : Fin (4 * qTab + 1),
          (swapState t.data).mem (activeEnvBase + i.val) = slot.shadowBank.env i) ∧
        slot.shadowBank.Rep (swapState t.data).mem ∧
        ∀ a, ¬(activeEnvBase ≤ a ∧ a < activeEnvBase + (4 * qTab + 1)) →
          (swapState t.data).mem a = t.data.mem a) ∧
      Randomized.ExecSteps P S C.Latent slot.wordWidth stateWidth C.outWidth
        C.spaceBound C.peakSpaceBound C.encodeOp C.outLen C.decodeOp
        [] ops (ν_swap.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      ((4 * (4 * qTab + 1) : ℕ) : ℝ≥0∞) + T_ops ≤
        ((4 * (4 * qTab + 1) : ℕ) : ℝ≥0∞) + (C.initPotential : ℝ≥0∞) +
          (C.totalCharge ops : ℝ≥0∞) := by
  let swapState (st : WordRAM.AddressSpace) : WordRAM.AddressSpace :=
    ⟨st.width, st.frontier, copyPrefix st.mem shadowEnvBase activeEnvBase (4 * qTab + 1)⟩
  let emp := WordRAM.AddressSpace.empty slot.wordWidth
  let ν_swap : PMF (LatentState C.Latent Store) :=
    ν_pre.map fun t => ⟨t.latent, callStore (swapState t.data) emp C.outWidth 0⟩
  have hprop : ∀ t ∈ ν_pre.support,
      (swapState t.data).Bounded ∧ (swapState t.data).width = stateWidth ∧
      (swapState t.data).frontier = t.data.frontier ∧
      (∀ i : Fin (4 * qTab + 1),
        (swapState t.data).mem (activeEnvBase + i.val) = slot.shadowBank.env i) ∧
      slot.shadowBank.Rep (swapState t.data).mem ∧
      ∀ a, ¬(activeEnvBase ≤ a ∧ a < activeEnvBase + (4 * qTab + 1)) →
        (swapState t.data).mem a = t.data.mem a := by
    intro t ht
    obtain ⟨hbd, hwid, _, hact_le, hsh_le, henv, hrep⟩ := hpre t ht
    refine ⟨⟨fun a ha => ?_,
        fun a (ha : t.data.frontier ≤ a) => (copyPrefix_outside (by omega)).trans (hbd.2 a ha)⟩,
      hwid, rfl, fun i => (copyPrefix_read i.isLt).trans (henv i),
      bank_rep_preserves_outside hrep fun a ha1 ha2 =>
        copyPrefix_outside (by rcases hdis_tab with h | h <;> omega),
      fun _ ha => copyPrefix_outside ha⟩
    dsimp only [swapState, copyPrefix] at ha ⊢
    split_ifs
    · exact hbd.1 _ (by omega)
    · exact hbd.1 a ha
  obtain ⟨ν_final, T_ops, hsteps, hcon, hcost⟩ := C.steps_exec ops ν_swap hv hfit
    (by
      rw [PMF.map_comp]
      exact hinv_post swapState hprop)
  refine ⟨swapState, ν_swap, ν_final, T_ops, rfl, fun t ht => ?_, hsteps, hcon,
    by simpa only [add_assoc, Randomized.ObliviousSequenceImpl.totalCharge] using
      add_le_add le_rfl hcost⟩
  obtain ⟨hbd, _, hfr_le, hact_le, hsh_le, henv, _⟩ := hpre t ht
  obtain ⟨y, hy, hy_as⟩ := copyStateWordsCode_exec (rm := rm) (w := slot.wordWidth)
    (src := shadowEnvBase) (dst := activeEnvBase)
    (Data.init (callStore t.data emp C.outWidth 0)) (4 * qTab + 1) fun j hj =>
      ⟨by fits, by fits, show shadowEnvBase + j < t.data.frontier by omega,
        show activeEnvBase + j < t.data.frontier by omega,
        show Fits slot.wordWidth (t.data.mem (shadowEnvBase + j)) from
          (henv ⟨j, hj⟩).symm ▸ henv_fit ⟨j, hj⟩,
        hbd.1 _ (by omega), by rcases hdis_env with h | h <;> omega⟩
  have hy_eq : y.addressSpaces = callStore (swapState t.data) emp C.outWidth 0 := by
    rw [hy_as]
    funext p
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (fun h : ThreeAddressSpacePort.input = .state => nomatch h) _ _
    · exact Function.update_of_ne (fun h : ThreeAddressSpacePort.output = .state => nomatch h) _ _
  refine ⟨hy_eq ▸ Randomized.CodeExecStore.of_codeExecDist (.of_codeExecPeak
    (hy.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
      rw [hp p]
      rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> first | exact hfr_le | exact le_rfl⟩) le_rfl))
    (PMF.pure_map Data.addressSpaces y),
    hprop t ht⟩

end DualBankSwap

/-! ## Non-vacuity examples -/

section NonVacuity

private theorem toHaltsPeak {rm : ResizeMode} {B : WordRAM.Basis} {r w T : ℕ}
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) B r} {x y : Data ThreeAddressSpacePort r}
    {pkB : ThreeAddressSpacePort → ℕ}
    (h : CodeExecPeak w c x (fun z pk => z = y ∧ ∀ p, pk p ≤ pkB p) T) :
    HaltsPeak w c.program ⟨0, x⟩ (fun store pk => store = y.addressSpaces ∧ ∀ p, pk p ≤ pkB p)
      (T + 1) :=
  h.program_halts.mono (fun _ _ ⟨_, hs, hz, hp⟩ => ⟨hz ▸ hs.symm, hp⟩) le_rfl

private abbrev nvPopSpec (L : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (Result := fun _ : ℕ => ℕ)
    (fun (_ : Unit) (v : ℕ) => ((), v.bitIndices.length))
    (fun _ v => v < 2 ^ L)

private def nvPopRaw (rm : ResizeMode) :
    DSCode rm (popcountFamily.toBasis .standard none none) 3 where
  initCode := .skip
  opCode :=
    .seq (.op (.load 1 .input 0)) <|
    .seq (.op (.const 2 1)) <|
    .seq (.op (.load 2 .input 2)) <|
    .seq (.op (.alu (.inr ⟨0, Nat.zero_lt_one⟩) 1 ![1, 2])) <|
    .op (.store .output rfl 0 1)

private theorem nvPopRaw_not_readsWidth (rm : ResizeMode) :
    ¬(nvPopRaw rm).initCode.ReadsWidth ∧ ¬(nvPopRaw rm).opCode.ReadsWidth := by
  simp [nvPopRaw, Op.ReadsWidth, MixedOpFamily.toBasis, extendBitOps]

private theorem nvPop_step {rm : ResizeMode} {w Lc L v : ℕ} {st : WordRAM.AddressSpace}
    (hw1 : 1 ≤ w) (hLw : L ≤ w) (hfr : st.frontier = 1) (hv : v < 2 ^ L) :
    ∃ y : Data ThreeAddressSpacePort 3,
      CodeExecPeak w (capMixedCode Lc L (nvPopRaw rm).opCode)
        (Data.init (callStore st (WordRAM.AddressSpace.ofList w [L, v]) w 1))
        (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak 1 2 1 p) 5 ∧
      (y.addressSpaces .output).read? 0 = some v.bitIndices.length ∧
      y.addressSpaces .state = st := by
  have hLf : Fits w L := (fits_self w).of_le hLw
  have hvf : Fits w v := Fits.mono hv hLw
  have hpf : Fits w v.bitIndices.length :=
    ((popcountBitOp_le L ⟨v, hv⟩).trans hLw).trans_lt (fits_self w)
  let x₀ : Data ThreeAddressSpacePort 3 :=
    Data.init (callStore st (WordRAM.AddressSpace.ofList w [L, v]) w 1)
  let x1 := x₀.set 1 L
  let x2 := x1.set 2 1
  let x3 := x2.set 2 v
  let x4 := x3.set 1 v.bitIndices.length
  let y := x4.write .output 0 v.bitIndices.length
  have hev := liftSingleOp_eval (σ := ThreeAddressSpaceSig (.readWrite rm))
    (t := .state) (ht := rfl) (L := 0) (x := x3)
    (B := popcountFamily.toBasis .standard (some Lc) (some L))
    (o := .alu (.inr ⟨0, Nat.zero_lt_one⟩) 1 ![1, 2])
    (fun h => nomatch h) (Nat.zero_le _) (fun h => nomatch h) (fun _ h => nomatch h) trivial
    (popcountFamily_op_eval (Lc := Lc) (Lf := L) (d := x3.toWordRAMData .state)
      1 1 2 le_rfl rfl rfl hv hpf)
  rw [Data.embedWordRAM_set, Data.embedWordRAM_toWordRAMData] at hev
  refine ⟨y,
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.load (x := x₀) (d := 1) (a := 0) (t := .input) Nat.zero_lt_two hLf)
      (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.const (x := x1) (d := 2) (WordRAM.fits_one (by omega))) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.load (x := x2) (d := 2) (a := 2) (t := .input) Nat.one_lt_two hvf)
      (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same (CodeExecPeak.op hev ⟨rfl, fun _ => max_self _⟩) (fun _ => le_rfl) <|
    (CodeExecPeak.store (w := w) (x := x4) (t := .output) (ht := rfl) (a := 0) (s := 1)
      Nat.zero_lt_one hpf).mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
        rw [hp p]
        rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> first | exact hfr.le | exact le_rfl⟩) le_rfl,
    WordRAM.AddressSpace.read?_eq_some.mpr
      ⟨Nat.zero_lt_one.trans_eq (Data.write_frontier x4 .output 0 _ .output).symm, by simp [y]⟩,
    Data.write_addressSpaces_ne x4
      (fun h : ThreeAddressSpacePort.state = ThreeAddressSpacePort.output => nomatch h) _ _⟩

private noncomputable def nvPopObliv (rm : ResizeMode) {w stateWidth Lc L : ℕ}
    (hw2 : 2 ≤ w) (hLw : L ≤ w) :
    Randomized.ObliviousSequenceImpl.{0, 0, 0} (capDSCode Lc L (nvPopRaw rm))
      ((nvPopSpec L).toObliviousSequenceSpec ()) w stateWidth :=
  let D : WordRAM.AddressSpace.StateTransitionImpl (capDSCode Lc L (nvPopRaw rm))
      (nvPopSpec L) w stateWidth () :=
    { spaceBound := fun _ => 1
      peakSpaceBound := fun _ _ => 1
      initFrontier := 1
      initPeak := 1
      initTime := 0
      charge := fun _ _ => 5
      rep := fun _ st => st.Bounded ∧ st.width = stateWidth ∧ st.frontier = 1
      initInput := WordRAM.AddressSpace.ofList (w - 1) [1]
      encodeOp := fun v => WordRAM.AddressSpace.ofList w [L, v]
      outLen := fun _ => 1
      decodeOp := fun _ out => out.read? 0
      initInput_bounded := by simp [WordRAM.fits_one (show w - 1 ≠ 0 by omega)]
      encodeOp_bounded := fun _ hv => by simp [(fits_self w).of_le hLw, Fits.mono hv hLw]
      bounded := fun h => ⟨h.1, h.2.1⟩
      frontier_le := fun h => h.2.2.le
      init_exec := fun _ =>
        ⟨_, .halt rfl ⟨rfl, fun p => by rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl⟩,
          ⟨bounded_zeroAddressSpace stateWidth 1, rfl, rfl⟩, le_rfl⟩
      step_exec := fun v hr hv _ =>
        let ⟨y, hex, hdec, hst⟩ := nvPop_step (by omega) hLw hr.2.2 hv
        ⟨y.addressSpaces, (), v.bitIndices.length, 5, toHaltsPeak hex, rfl, hdec,
          hst.symm ▸ hr, le_rfl⟩ }
  D.toRandomized.toObliviousSequenceImpl (fun _ => 1) (fun _ _ => 1) (fun _ => 5)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl)

private theorem fits_pred_self {w : ℕ} (hw : 4 ≤ w) : Fits (w - 1) w := by
  have h : w - 2 < 2 ^ (w - 2) := Nat.lt_two_pow_self
  have hp : 2 ^ (w - 1) = 2 ^ (w - 2) * 2 := by
    rw [← pow_succ, show w - 2 + 1 = w - 1 by omega]
  change w < 2 ^ (w - 1)
  omega

-- `elimMixed_obliviousSequence` on `.fixed` (`Lc = 1, Lf = 4`) with `initInput.width < w` and
-- `w < stateWidth = w + 2`, asserting `¬ReadsWidth`, `charge = K * 5 + 3`, and a live `[11]` run.
private example :
    ∃ (r w K : ℕ) (P' : DSCode .fixed .standard (3 + r))
      (C' : Randomized.ObliviousSequenceImpl.{0, 0, 0} P'
        ((nvPopSpec 4).toObliviousSequenceSpec ()) w (w + 2))
      (ν₀ : PMF (LatentState C'.Latent Store))
      (ν_f : PMF (SeqOutcome C'.Latent (fun _ : ℕ => ℕ) Store)) (T_ops : ℝ≥0∞),
      ¬P'.initCode.ReadsWidth ∧ ¬P'.opCode.ReadsWidth ∧ C'.initInput.width < w ∧
      (∀ o, C'.charge o = K * 5 + 3) ∧
      Randomized.CodeExecStore w P'.initCode C'.initStore C'.initPeakBound C'.initTime
        (ν₀.map LatentState.data) ∧
      Randomized.ExecSteps P' ((nvPopSpec 4).toObliviousSequenceSpec ()) C'.Latent w (w + 2)
        C'.outWidth C'.spaceBound C'.peakSpaceBound C'.encodeOp C'.outLen C'.decodeOp
        [] [11] (ν₀.map SeqOutcome.ofLatentState) ν_f T_ops ∧
      ((nvPopSpec 4).toObliviousSequenceSpec ()).Contract [11] (ν_f.map SeqOutcome.transcript) := by
  have hnw := nvPopRaw_not_readsWidth .fixed
  obtain ⟨r, a, _, wm, K, _, len, ex, _, P', hi, ho, hbd, hel⟩ :=
    elimMixed_obliviousSequence popcountFamily (nvPopRaw .fixed) (ε := 1 / 2) (by norm_num)
  let w := max (a * 4) wm + ex 1 4 + 4
  have hw : Fits w w := fits_self w
  have hw_in : Fits (w - 1) w := fits_pred_self (by omega)
  obtain ⟨C', _, _, hpk, _, hipk, _, _, hch, _, hii, _⟩ :=
    hel (nvPopObliv .fixed (w := w) (stateWidth := w + 2) (Lc := 1) (L := 4)
        (by omega) (by omega))
      (fun _ => by omega) (by omega) (show Fits (w - 1) 1 from WordRAM.fits_one (by omega))
      hw_in (fun _ => show Fits w 4 by fits)
  have hle := (hbd 1 4).1
  obtain ⟨ν₀, ν_f, T_ops, he₀, hst, _, hcon, _⟩ := C'.seq_expected [11]
    (by
      rw [hipk]
      change Fits w (len 1 4 + 1)
      fits)
    ⟨(by decide : 11 < 2 ^ 4), fun _ _ _ => trivial⟩
    ⟨by
      rw [hpk]
      change Fits w (len 1 4 + 1)
      fits, trivial⟩
  exact ⟨r, w, K, P', C', ν₀, ν_f, T_ops, hi hnw.1, ho hnw.2,
    by
      rw [hii]
      exact Nat.sub_lt (by omega) Nat.one_pos,
    hch, he₀, hst, hcon⟩

-- `elimFriendly_space_obliviousSequence` on `.full` (`L = 4 ≤ logWidth 1 16`), asserting the
-- `logWidth` overhead bounds tied to `initPeak`, `initTime`, and `charge`, plus a live run.
private example :
    ∃ (r w K Cbd e b : ℕ) (P' : DSCode .full .standard (3 + r))
      (C' : Randomized.ObliviousSequenceImpl.{0, 0, 0} P'
        ((nvPopSpec 4).toObliviousSequenceSpec ()) w (w + 2))
      (ν₀ : PMF (LatentState C'.Latent Store))
      (ν_f : PMF (SeqOutcome C'.Latent (fun _ : ℕ => ℕ) Store)) (T_ops : ℝ≥0∞),
      ¬P'.initCode.ReadsWidth ∧ ¬P'.opCode.ReadsWidth ∧
      4 ≤ logWidth 1 16 ∧
      (e : ℝ) ≤ (Cbd : ℝ) * (max (16 : ℝ) 1) ^ (1 / 2 : ℝ) ∧
      (b : ℝ) ≤ (Cbd : ℝ) * (max (16 : ℝ) 1) ^ (1 / 2 : ℝ) ∧
      C'.initPeak = 1 + e ∧ C'.initTime ≤ (b : ℝ≥0∞) ∧ (∀ o, C'.charge o = K * 5 + 3) ∧
      Randomized.CodeExecStore w P'.initCode C'.initStore C'.initPeakBound C'.initTime
        (ν₀.map LatentState.data) ∧
      Randomized.ExecSteps P' ((nvPopSpec 4).toObliviousSequenceSpec ()) C'.Latent w (w + 2)
        C'.outWidth C'.spaceBound C'.peakSpaceBound C'.encodeOp C'.outLen C'.decodeOp
        [] [11] (ν₀.map SeqOutcome.ofLatentState) ν_f T_ops ∧
      ((nvPopSpec 4).toObliviousSequenceSpec ()).Contract [11] (ν_f.map SeqOutcome.transcript) := by
  have hnw := nvPopRaw_not_readsWidth .full
  have h4 : 4 ≤ logWidth 1 16 := by decide
  obtain ⟨r, a, wm, K, Cbd, len, ex, bd, P', hi, ho, hlen, hlog, hel⟩ :=
    elimFriendly_space_obliviousSequence popcountFamily (nvPopRaw .full) 1 (δ := 1 / 2)
      (by norm_num)
  obtain ⟨he, hb⟩ := hlog h4
  let w := max (a * 4) wm + ex 4 + 4
  have hw : Fits w w := fits_self w
  obtain ⟨C', _, _, hpk, _, hipk, hit, _, hch, _⟩ :=
    hel (nvPopObliv .full (w := w) (stateWidth := w + 2) (Lc := 0) (L := 4)
        (by omega) (by omega))
      (fun _ => by omega) (by omega) (fits_pred_self (by omega))
      (fun _ => show Fits w 4 by fits)
  have hle := hlen 4
  have hcp : C'.initPeak = 1 + ex 4 := by
    rw [hipk]
    change max (1 + ex 4) (len 4 + 1) = 1 + ex 4
    omega
  have hit' : C'.initTime ≤ (bd 4 : ℝ≥0∞) := by
    simpa only [nvPopObliv, Randomized.StateTransitionImpl.toObliviousSequenceImpl,
      WordRAM.AddressSpace.StateTransitionImpl.toRandomized, Nat.cast_zero, mul_zero, zero_add]
      using hit
  obtain ⟨ν₀, ν_f, T_ops, he₀, hst, _, hcon, _⟩ := C'.seq_expected [11]
    (by fits) ⟨(by decide : 11 < 2 ^ 4), fun _ _ _ => trivial⟩
    ⟨by
      rw [hpk]
      change Fits w (len 4 + 1)
      fits, trivial⟩
  exact ⟨r, w, K, Cbd, ex 4, bd 4, P', C', ν₀, ν_f, T_ops, hi hnw.1, ho hnw.2, h4,
    by simpa using he, by simpa using hb, hcp, hit', hch, he₀, hst, hcon⟩

private abbrev nvSwapBank : BankSpec 1 :=
  { cMax := 2, hc2 := le_rfl, rSplit := 1, w₀ := 2, hr1 := le_rfl, hrw := by decide,
    isCompat := fun _ => true, slack := fun _ => 0, hsl := fun _ => by decide,
    subOps := fun _ _ _ => 0, nRegs := fun _ => 1, prog := fun _ => [.halt 0],
    hnw := fun _ ⟨_, hw, hr⟩ => by
      rcases List.mem_singleton.mp hw with rfl
      exact hr,
    hrun := fun _ _ _ => ⟨1, Nat.one_le_two_pow, WordRAM.Executes.of_run (fuel := 1) rfl⟩ }

private abbrev nvSwapSlot : DualBankSlot nvSwapBank := ⟨0, 8, 0, 0, 10, 0, 0⟩

private theorem nvSwap_env_fits (u : Fin 5) : Fits 8 (nvSwapSlot.shadowBank.env u) :=
  TableBank.env_bounded (nvSwapBank.bank_ok 10 8 0 0 (by
    simp only [BankSpec.tableWords, BankSpec.cap, Fin.sum_univ_one, ↓reduceIte]
    decide) (Fin.forall_fin_one.mpr (by decide))) u

private abbrev nvSwapSpec : StateTransitionSpec :=
  StateTransitionSpec.ofFn (Result := fun _ : Unit => ℕ)
    (fun (_ : Unit) (_ : Unit) => ((), nvSwapSlot.shadowBank.env 0))
    (fun _ _ => True)

private def nvSwapCode : DSCode .full .standard 2 where
  initCode := .seq (.op (.const 1 (nvSwapSlot.shadowBank.env 0))) (.op (.store .state rfl 0 1))
  opCode := .seq (.op (.load 1 .state 0)) (.op (.store .output rfl 0 1))

private theorem nvSwap_init :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 nvSwapCode.initCode
        (Data.init (callStore (zeroAddressSpace 10 12) (WordRAM.AddressSpace.empty 8) 8 0))
        (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak 12 0 0 p) 2 ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 10 ∧
      (y.addressSpaces .state).frontier = 12 ∧
      (y.addressSpaces .state).mem 0 = nvSwapSlot.shadowBank.env 0 := by
  let sh0 := nvSwapSlot.shadowBank.env 0
  let x₀ : Data ThreeAddressSpacePort 2 :=
    Data.init (callStore (zeroAddressSpace 10 12) (WordRAM.AddressSpace.empty 8) 8 0)
  have hf : Fits 8 sh0 := nvSwap_env_fits 0
  have hex : CodeExecPeak 8 nvSwapCode.initCode x₀
      (fun z pk => z = (x₀.set 1 sh0).write .state 0 sh0 ∧
        ∀ p, pk p ≤ threeAddressSpacePeak 12 0 0 p) 2 :=
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.const (x := x₀) (d := 1) hf) (fun _ => le_rfl) <|
    (CodeExecPeak.store (w := 8) (x := x₀.set 1 sh0) (t := .state) (ht := rfl) (a := 0)
      (s := 1) (by decide : 0 < 12) (hf.mono (by decide : 8 ≤ 10))).mono
      (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
        rw [hp p]
        rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> exact le_rfl⟩) le_rfl
  obtain ⟨_, _, ⟨rfl, _⟩, hbd⟩ := (hex.post_bounded (Data.bounded_init 8
    (bounded_callStore (bounded_zeroAddressSpace 10 12)
      (WordRAM.AddressSpace.bounded_empty 8)))).exists_post
  exact ⟨_, hex, hbd.2 .state, Data.write_width _ _ _ _ _, Data.write_frontier _ _ _ _ _,
    by simp [sh0]⟩

private theorem nvSwap_step {st : WordRAM.AddressSpace}
    (hfr : st.frontier = 12) (hm : st.mem 0 = nvSwapSlot.shadowBank.env 0) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 nvSwapCode.opCode
        (Data.init (callStore st (WordRAM.AddressSpace.empty 8) 8 1))
        (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak 12 0 1 p) 2 ∧
      (y.addressSpaces .output).read? 0 = some (nvSwapSlot.shadowBank.env 0) ∧
      y.addressSpaces .state = st := by
  let sh0 := nvSwapSlot.shadowBank.env 0
  let x₀ : Data ThreeAddressSpacePort 2 :=
    Data.init (callStore st (WordRAM.AddressSpace.empty 8) 8 1)
  have hf : Fits 8 sh0 := nvSwap_env_fits 0
  have hl := CodeExecPeak.load (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .standard)
    (x := x₀) (d := 1) (a := 0) (t := .state)
    (show 0 < st.frontier by omega) (show Fits 8 (st.mem 0) from hm.symm ▸ hf)
  rw [show (x₀.addressSpaces .state).mem (x₀.regs 0) = sh0 from hm] at hl
  refine ⟨(x₀.set 1 sh0).write .output 0 sh0,
    CodeExecPeak.seq_eq_same hl (fun _ => le_rfl) <|
      (CodeExecPeak.store (w := 8) (x := x₀.set 1 sh0) (t := .output) (ht := rfl) (a := 0)
        (s := 1) Nat.zero_lt_one hf).mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
          rw [hp p]
          rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> first | exact hfr.le | exact le_rfl⟩) le_rfl,
    WordRAM.AddressSpace.read?_eq_some.mpr
      ⟨Nat.zero_lt_one.trans_eq (Data.write_frontier (x₀.set 1 sh0) .output 0 sh0 .output).symm,
        by simp [sh0]⟩,
    Data.write_addressSpaces_ne _
      (fun h : ThreeAddressSpacePort.state = ThreeAddressSpacePort.output => nomatch h) _ _⟩

private noncomputable def nvSwapImpl :
    Randomized.ObliviousSequenceImpl.{0, 0, 0} nvSwapCode
      (nvSwapSpec.toObliviousSequenceSpec ()) 8 10 :=
  let D : WordRAM.AddressSpace.StateTransitionImpl nvSwapCode nvSwapSpec 8 10 () :=
    { spaceBound := fun _ => 12
      peakSpaceBound := fun _ _ => 12
      initFrontier := 12
      initPeak := 12
      initTime := 2
      charge := fun _ _ => 2
      rep := fun _ st => st.Bounded ∧ st.width = 10 ∧ st.frontier = 12 ∧
        st.mem 0 = nvSwapSlot.shadowBank.env 0
      initInput := WordRAM.AddressSpace.empty 8
      encodeOp := fun _ => WordRAM.AddressSpace.empty 8
      outLen := fun _ => 1
      decodeOp := fun _ out => out.read? 0
      initInput_bounded := WordRAM.AddressSpace.bounded_empty 8
      encodeOp_bounded := fun _ _ => WordRAM.AddressSpace.bounded_empty 8
      bounded := fun h => ⟨h.1, h.2.1⟩
      frontier_le := fun h => h.2.2.1.le
      init_exec := fun _ =>
        let ⟨y, hex, hrep⟩ := nvSwap_init
        ⟨y.addressSpaces, toHaltsPeak hex, hrep, le_rfl⟩
      step_exec := fun _ hr _ _ =>
        let ⟨y, hex, hdec, hst⟩ := nvSwap_step hr.2.2.1 hr.2.2.2
        ⟨y.addressSpaces, (), nvSwapSlot.shadowBank.env 0, 2, toHaltsPeak hex, rfl, hdec,
          hst.symm ▸ hr, le_rfl⟩ }
  D.toRandomized.toObliviousSequenceImpl (fun _ => 12) (fun _ _ => 12) (fun _ => 2)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl)

-- `dualBank_execSteps_swap` with `qTab = 1`, `slot.wordWidth = 8 < 10 = stateWidth`,
-- `activeEnvBase = 0`, `shadowEnvBase = 5`, `shadowBase = 10`, and non-empty `ops = [()]`.
private example :
    ∃ (st₀ st₁ : WordRAM.AddressSpace)
      (ν_swap : PMF (LatentState nvSwapImpl.Latent Store))
      (ν_f : PMF (SeqOutcome nvSwapImpl.Latent (fun _ : Unit => ℕ) Store)) (T_ops : ℝ≥0∞),
      ¬(copyEnvMemCode .full 1 5 0).ReadsWidth ∧
      (copyEnvMemCode .full 1 5 0).size = 20 ∧
      st₀.mem 0 = 99 ∧ st₁.mem 0 = nvSwapSlot.shadowBank.env 0 ∧
      st₁.Bounded ∧ st₁.width = 10 ∧ st₁.frontier = 12 ∧ nvSwapSlot.shadowBank.Rep st₁.mem ∧
      Randomized.CodeExecStore 8 (copyEnvMemCode .full 1 5 0)
        (callStore st₀ (WordRAM.AddressSpace.empty 8) 8 0) (threeAddressSpacePeak 12 0 0) 20
        (PMF.pure (callStore st₁ (WordRAM.AddressSpace.empty 8) 8 0)) ∧
      ν_swap = PMF.pure ⟨⟨(), (), []⟩, callStore st₁ (WordRAM.AddressSpace.empty 8) 8 0⟩ ∧
      Randomized.ExecSteps nvSwapCode (nvSwapSpec.toObliviousSequenceSpec ()) nvSwapImpl.Latent
        8 10 nvSwapImpl.outWidth nvSwapImpl.spaceBound nvSwapImpl.peakSpaceBound
        nvSwapImpl.encodeOp nvSwapImpl.outLen nvSwapImpl.decodeOp
        [] [()] (ν_swap.map SeqOutcome.ofLatentState) ν_f T_ops ∧
      (nvSwapSpec.toObliviousSequenceSpec ()).Contract [()] (ν_f.map SeqOutcome.transcript) ∧
      (20 : ℝ≥0∞) + T_ops ≤ 22 := by
  let st₀ : WordRAM.AddressSpace :=
    ⟨10, 12, fun a => if a < 5 then 99 else if h : a < 10 then
      nvSwapSlot.shadowBank.env ⟨a - 5, by omega⟩ else 0⟩
  have hst₀ : st₀.Bounded := ⟨fun a _ => by
      dsimp only [st₀]
      split_ifs
      · decide
      · exact (nvSwap_env_fits _).mono (by decide : 8 ≤ 10)
      · exact fits_zero 10,
    fun a ha => by
      dsimp only [st₀] at ha ⊢
      split_ifs <;> omega⟩
  let t₀ : LatentState nvSwapImpl.Latent WordRAM.AddressSpace := ⟨⟨(), (), []⟩, st₀⟩
  obtain ⟨swapState, ν_swap, ν_f, T_ops, hν_swap, hsw, hsteps, hcon, hcost⟩ :=
    dualBank_execSteps_swap (rm := .full) (L_peak := 12) nvSwapBank nvSwapSlot 0 5
      (Or.inl (by decide)) (Or.inl (by decide)) (by decide) (by decide) nvSwap_env_fits
      nvSwapImpl [()] ⟨trivial, fun _ _ _ => trivial⟩
      ⟨(by decide : Fits 8 12), trivial⟩ (PMF.pure t₀)
      (fun _ ht => by
        rw [(PMF.mem_support_pure_iff _ _).mp ht]
        refine ⟨hst₀, rfl, le_rfl, by decide, by decide, fun i => ?_, fun _ _ _ _ => ?_⟩
        · have hi := i.isLt
          simp only [t₀, st₀, show ¬(5 + i.val < 5) by omega, ↓reduceIte,
            show 5 + i.val < 10 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
        · rw [StorageBackend.wordAligned_read]
          dsimp only [t₀, st₀, nvSwapSlot, DualBankSlot.shadowBank, BankSpec.bank, nvSwapBank]
          split_ifs <;> omega)
      (fun swapS hp => by
        obtain ⟨hb, hw, hfr, henv, _, _⟩ := hp t₀ ((PMF.mem_support_pure_iff _ _).mpr rfl)
        refine ⟨fun θ => ?_, fun _ ht => ?_⟩
        · rw [PMF.pure_map]
          have h := PMF.pure_map
            (fun t : LatentState (SeedCoupled.TraceLatent nvSwapSpec Unit) WordRAM.AddressSpace =>
              t.latent.seed) ⟨⟨(), (), []⟩, swapS st₀⟩
          exact (congrArg (fun p : PMF Unit => p θ) h).le.trans_eq (one_mul _).symm
        · supp_cases ht with rfl
          exact ⟨rfl, rfl, ⟨hb, hw, hfr, henv 0⟩, le_rfl⟩)
  obtain ⟨hex, hb₁, hw₁, hfr₁, henv₁, hrep₁, _⟩ := hsw t₀ ((PMF.mem_support_pure_iff _ _).mpr rfl)
  have hcost' : (20 : ℝ≥0∞) + T_ops ≤ 22 := by
    have h1 : ((4 * (4 * 1 + 1) : ℕ) : ℝ≥0∞) = 20 := by norm_num
    have h2 : (nvSwapImpl.initPotential : ℝ≥0∞) = 0 := Nat.cast_zero
    have h3 : (nvSwapImpl.totalCharge [()] : ℝ≥0∞) = 2 := by
      change ((2 : ℕ) : ℝ≥0∞) = 2
      norm_num
    rw [h1, h2, h3, add_zero] at hcost
    exact hcost.trans_eq (by norm_num)
  have how : nvSwapImpl.outWidth = 8 := rfl
  exact ⟨st₀, swapState st₀, ν_swap, ν_f, T_ops, copyEnvMemCode_not_readsWidth .full 1 5 0,
    copyEnvMemCode_size .full 1 5 0, rfl, henv₁ 0, hb₁, hw₁, hfr₁, hrep₁,
    by simpa only [t₀, how, show ((4 * (4 * 1 + 1) : ℕ) : ℝ≥0∞) = 20 by norm_num] using hex,
    by simpa only [PMF.pure_map, t₀, how] using hν_swap,
    hsteps, hcon, hcost'⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians.AddressSpace
