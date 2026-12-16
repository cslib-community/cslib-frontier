/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Concat
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Sim
public import CslibFrontier.DataStructure.WordRAM.FourRussians.AddressSpace.TableBank
import CslibFrontier.Computability.WordRAM.AddressSpace.Rename
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Tactic.Fits

/-!
# Four-Russians elimination for three-address-space `StateTransitionImpl`

Compiles deterministic (`AddressSpace.StateTransitionImpl`) and seed-coupled randomized
(`AddressSpace.Randomized.StateTransitionImpl`) data-structure implementations over a
`MixedOpFamily` into plain `Basis.standard` implementations, uniformly over `rm : ResizeMode`
(`.fixed` and `.full`) for any persistent `.state` cell width `stateWidth ≥ w`.

The compilation composes three existing layers:

1. `compileMixedCode` and `buildTableCode` (`FourRussians.AddressSpace.TableBank`) lower mixed
   operations to `Basis.standard` with a separate read-only, word-aligned table bank at port `none`
   of length `L = tableLen rm B Lc Lf` (holding the `hdrW qTab = 4 * qTab + 1` environment words and
   the lookup tables).
2. `concatInitPrefix`, `concatCallCode`, and `concatAdapters` (`AddressSpace.Concat`) pack the
   table bank and the source `.state` bank into the single backing `.state` port, storing `L` in
   cell `0`, the table bank in `[1, 1 + L)`, and the source `.state` in `[1 + L, frontier)`.
   During initialization, a nonempty trailing `.input` suffix is hidden via
   `AddressSpaceAdapter.fixedSlice`. An empty suffix uses `AddressSpaceAdapter.passthrough` so no
   `Fits` bound on `initInput.frontier` is required.
3. `tableBankDSSim` packages the composed initialization and operation `WrappedSim` witnesses as a
   single computable `DSSim` certificate, lifted via `DSSim.liftDet` and `DSSim.liftRand`.

In `.full` mode, initialization grows the table bank and its transient evaluation scratch and
shrinks the scratch away before running the source `initCode`, so `extra = 1 + (hdrW qTab +
B.extraWords Lc Lf)` enters only `initPeak` while resting `spaceBound` and `peakSpaceBound` shift by
`len = 1 + L`. In `.fixed` mode, `len = extra` and the table bank is built inside a pre-allocated
zeroed prefix. Each operation begins with the 3-step `concatPrologue` loading `L` from `.state[0]`,
so `charge` becomes `K * C.charge + 3` while `initPotential` and `potential` scale by
`K = 3 * tableStepFactor qTab nScr K₀`, and `outWidth`, `initOutLen`, `encodeOp`, `outLen`, and
`decodeOp` stay unchanged.

For mixed `(Lc, Lf)` elimination, the runtime triple `[Lc, Lf, w]` is appended to `C.initInput` and
read by `loadInitParamsCode`, preserving `¬ReadsWidth` independently on `initCode` and `opCode`.
The overhead bounds on `extra` and `build` hold independently of `Fits`. All results here are
original library infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.capDSCode`: tags an uncapped `DSCode` over
  `F.toBasis B none none` with runtime lookup-table caps `(Lc, Lf)`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapInitFrontier`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapInitPeak`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapInitTime`: initial `.state` frontier,
  peak initialization `.state` frontier, and initialization prologue step bound of a wrapped
  `DSCode` in resize mode `rm`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapDSCode`: wraps an uncapped
  `MixedOpFamily` `DSCode` into `Basis.standard` with `subAuxCount qTab mScr + 6` extra registers.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.LoadsInitParams`: contract for a
  deterministic parameter-loading prefix populating `(subLcReg, subLfReg, subWReg)`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.tableBankDSSim`: computable `DSSim`
  certificate relating `capDSCode Lc Lf P` to `wrapDSCode`.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapDSCode_init_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapDSCode_op_not_readsWidth`:
  preservation of `¬ReadsWidth` on `wrapDSCode.initCode` and `wrapDSCode.opCode`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrap_overhead_bounds`: single-constant
  bound absorbing header words, table-build dilation, and parameter loading against any scale
  `X ≥ 1`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimMixed_stateTransition`: deterministic
  three-address-space Four-Russians elimination for `AddressSpace.StateTransitionImpl`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimMixed_randStateTransition`: randomized
  three-address-space Four-Russians elimination for `AddressSpace.Randomized.StateTransitionImpl`,
  preserving `Seed`, `seedLaw`, `seedSlack`, and `singleState`.

## Implementation notes

`wrapDSCode` is kept non-exposed so the 6-register concatenation layout and initialization adapter
family stay private. `wrapDSCode_init_not_readsWidth`, `wrapDSCode_op_not_readsWidth`, and the
exposed `tableBankDSSim` provide its external interface for
`FourRussians.AddressSpace.StateTransitionFriendly` and downstream `DSSim` lifters.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians.AddressSpace

open Cslib.Program (Contains)
open Cslib.WordRAM (Basis Fits fits_self ResizeMode AddressSpaceMode AddressSpaceSig
  AddressSpaceStore)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimStandard)
open Cslib.WordRAM.FourRussians hiding capMixedCode
open Cslib.WordRAM.AddressSpace
open Cslib.DataStructure (StateTransitionSpec)
open Cslib.DataStructure.WordRAM.AddressSpace
open scoped ENNReal

universe u v z

private abbrev Port := ThreeAddressSpacePort
private abbrev Sig (rm : ResizeMode) := ThreeAddressSpaceSig (.readWrite rm)

/-! ## Code tagging, resource formulas, and wrapper -/

/-- Tag an uncapped `MixedOpFamily` `DSCode` pair with runtime table-width caps `(Lc, Lf)`. -/
@[expose] def capDSCode {rm : ResizeMode} {F : MixedOpFamily} {B : Basis} {r_ds : ℕ}
    (Lc Lf : ℕ) (P : DSCode rm (F.toBasis B none none) r_ds) :
    DSCode rm (F.toBasis B (some Lc) (some Lf)) r_ds where
  initCode := capMixedCode Lc Lf P.initCode
  opCode := capMixedCode Lc Lf P.opCode

/-- Initial `.state` frontier of a wrapped certificate in resize mode `rm`: unchanged in `.full`
mode (which grows the header and table bank during initialization) and `len + initFr` in `.fixed`
mode. -/
@[expose] def wrapInitFrontier (rm : ResizeMode) (len initFr : ℕ) : ℕ :=
  match rm with
  | .full => initFr
  | .fixed => len + initFr

/-- Peak initialization `.state` frontier of a wrapped certificate in resize mode `rm`:
`max (initFr + extra) (len + initPk)` in `.full` mode (accounting for transient evaluation scratch)
and `len + initPk` in `.fixed` mode (where scratch stays inside `len`). -/
@[expose] def wrapInitPeak (rm : ResizeMode) (len extra initFr initPk : ℕ) : ℕ :=
  match rm with
  | .full => max (initFr + extra) (len + initPk)
  | .fixed => len + initPk

/-- Upper bound on the deterministic initialization prologue steps of `wrapDSCode`, summing the
`loadT`-step parameter loader, the 3-fold dilated `buildTableCode` run inside `concatInitPrefix`,
and the 3-step `.input` slice-length calculation when `inPadLen ≠ 0`. -/
@[expose] def wrapInitTime (rm : ResizeMode) {qTab : ℕ} (B : BankSpec qTab)
    (mScr loadT inPadLen Lc Lf : ℕ) : ℕ :=
  loadT + (3 * buildTableTime rm B mScr Lc Lf + (if rm = .full then 6 else 5)) +
    (if inPadLen = 0 then 0 else 3)

private theorem readOnly_le (m : AddressSpaceMode) : .readOnly ≤ m :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

private def wrapRegs (r_c : ℕ) : ConcatRegs r_c (r_c + 6) where
  regMap := Fin.castAdd 6
  rOne := Fin.natAdd r_c 0
  rLen := Fin.natAdd r_c 1
  rTail := Fin.natAdd r_c 2
  rTmp := Fin.natAdd r_c 3
  regMap_inj := Fin.castAdd_injective r_c 6
  aux_nodup := by
    simp [Fin.ext_iff]
  disjoint_aux c := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd]
    omega

private abbrev rInBase (r_c : ℕ) : Fin (r_c + 6) := Fin.natAdd r_c 4
private abbrev rInLen (r_c : ℕ) : Fin (r_c + 6) := Fin.natAdd r_c 5

private theorem natAdd_notMem_castAdd (r_c : ℕ) (k : Fin 6) :
    Fin.natAdd r_c k ∉ Set.range (wrapRegs r_c).regMap :=
  fun ⟨c, hc⟩ => Nat.ne_of_lt (Nat.lt_add_right k.val c.isLt) (congrArg Fin.val hc)

private def setInLenCode (rm : ResizeMode) (r_c inPadLen : ℕ) :
    Code (Sig rm) .standard (r_c + 6) :=
  if inPadLen = 0 then .skip
  else
    .seq (.op (.addressSpaceLen (rInLen r_c) .input)) <|
    .seq (.op (.const (wrapRegs r_c).rTmp inPadLen)) <|
    .op (.alu (.bin .sub) (rInLen r_c) ![rInLen r_c, (wrapRegs r_c).rTmp])

private def baseAdapters (rm : ResizeMode) (r_c : ℕ) :
    ∀ p : Option Port,
      AddressSpaceAdapter (Sig rm) (concatSig (Sig rm) .readOnly p) .standard (r_c + 6) :=
  concatAdapters .state .readOnly (readOnly_le _) (readOnly_le _) exactAdditiveSimStandard
    (wrapRegs r_c)

private def initAdapters (rm : ResizeMode) (r_c inPadLen : ℕ) :
    ∀ p : Option Port,
      AddressSpaceAdapter (Sig rm) (concatSig (Sig rm) .readOnly p) .standard (r_c + 6)
  | some .input =>
    if inPadLen = 0 then baseAdapters rm r_c (some .input)
    else
      AddressSpaceAdapter.fixedSlice .input .readOnly (readOnly_le _) le_rfl
        exactAdditiveSimStandard (rInBase r_c) (rInLen r_c) (wrapRegs r_c).rTmp
        (Fin.ne_of_val_ne (by simp [rInBase, wrapRegs]))
        (Fin.ne_of_val_ne (by simp [rInLen, wrapRegs]))
  | p => baseAdapters rm r_c p

private def wrapInitPrologue {rm : ResizeMode} {qTab r_ds mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    (loadParams : Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr))
    (inPadLen : ℕ) : Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr + 6) :=
  let r_c := r_ds + subAuxCount qTab mScr
  .seq (loadParams.rename (wrapRegs r_c).regMap) <|
  .seq (concatInitPrefix .state rm le_rfl exactAdditiveSimStandard (wrapRegs r_c)
    (buildTableCode rm () rfl r_ds B mScr hmB) (subLcReg r_ds qTab mScr)) <|
  setInLenCode rm r_c inPadLen

/-- Wrap an uncapped `MixedOpFamily` `DSCode` into `Basis.standard` by running `loadParams`,
building the lookup-table bank at `[1, 1 + L)` of `.state` with `L` stored in cell `0`, optionally
slicing off `inPadLen` trailing `.input` words during `initCode`, and running `opCode` through
`concatCallCode`. -/
def wrapDSCode {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (loadParams : Code (ThreeAddressSpaceSig (.readWrite rm)) .standard
      (r_ds + subAuxCount qTab mScr))
    (inPadLen : ℕ) (P : DSCode rm (F.toBasis .standard none none) r_ds) :
    DSCode rm .standard (r_ds + (subAuxCount qTab mScr + 6)) where
  initCode :=
    let r_c := r_ds + subAuxCount qTab mScr
    .seq (wrapInitPrologue L.B hmB loadParams inPadLen)
      ((adapterMacro (initAdapters rm r_c inPadLen) (wrapRegs r_c).regMap).compileCode
        (compileMixedCode hmS L.emitOp P.initCode))
  opCode :=
    concatCallCode .state .readOnly (readOnly_le _) (readOnly_le _) exactAdditiveSimStandard
      (wrapRegs (r_ds + subAuxCount qTab mScr)) (compileMixedCode hmS L.emitOp P.opCode)

/-- `wrapDSCode` preserves `¬ReadsWidth` on `initCode` whenever `loadParams` does not read the CPU
word width. -/
theorem wrapDSCode_init_not_readsWidth {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    {loadParams : Code (ThreeAddressSpaceSig (.readWrite rm)) .standard
      (r_ds + subAuxCount qTab mScr)}
    (inPadLen : ℕ) {P : DSCode rm (F.toBasis .standard none none) r_ds}
    (hload : ¬loadParams.ReadsWidth) (h : ¬P.initCode.ReadsWidth) :
    ¬(wrapDSCode L hmB hmS loadParams inPadLen P).initCode.ReadsWidth := by
  have hset : ¬(setInLenCode rm (r_ds + subAuxCount qTab mScr) inPadLen).ReadsWidth := by
    by_cases h0 : inPadLen = 0 <;> simp [setInLenCode, h0, Op.ReadsWidth]
  have hbase := concatAdapters_notReadsWidth (σ := Sig rm) .state .readOnly (readOnly_le _)
    (readOnly_le _) exactAdditiveSimStandard (wrapRegs (r_ds + subAuxCount qTab mScr))
  have had (p : Option Port) :
      (initAdapters rm (r_ds + subAuxCount qTab mScr) inPadLen p).NotReadsWidth := by
    rcases p with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact hbase none
    · exact hbase (some .state)
    · by_cases h0 : inPadLen = 0
      · simpa only [initAdapters, h0, ↓reduceIte, baseAdapters] using hbase (some .input)
      · simp only [initAdapters, h0, ↓reduceIte]
        exact AddressSpaceAdapter.fixedSlice_notReadsWidth ..
    · exact hbase (some .output)
  simp only [wrapDSCode, wrapInitPrologue, Code.readsWidth_seq, Code.readsWidth_rename, not_or]
  exact ⟨⟨hload, concatInitPrefix_not_readsWidth _ _ _ _ _ _
      (buildTableCode_not_readsWidth _ _ _ _ _ _ _), hset⟩,
    adapterMacro_compileCode_not_readsWidth _ had (compileMixedCode_not_readsWidth hmS L.hnw h)⟩

/-- `wrapDSCode` preserves `¬ReadsWidth` on `opCode`. -/
theorem wrapDSCode_op_not_readsWidth {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (loadParams : Code (ThreeAddressSpaceSig (.readWrite rm)) .standard
      (r_ds + subAuxCount qTab mScr))
    (inPadLen : ℕ) {P : DSCode rm (F.toBasis .standard none none) r_ds}
    (h : ¬P.opCode.ReadsWidth) :
    ¬(wrapDSCode L hmB hmS loadParams inPadLen P).opCode.ReadsWidth :=
  concatCallCode_not_readsWidth _ _ _ _ _ _ (compileMixedCode_not_readsWidth hmS L.hnw h)

/-- Contract for a deterministic parameter-loading prefix `loadParams` run from `Data.init st`:
within `loadT` steps and without changing any address space or exceeding entry frontiers, it leaves
all registers `w`-fitting, keeps all `r_ds` source registers `0`, and stores `(Lc, Lf, w)` in
`(subLcReg, subLfReg, subWReg)`. -/
@[expose] def LoadsInitParams {rm : ResizeMode} {r_ds qTab mScr : ℕ}
    (w Lc Lf loadT : ℕ)
    (loadParams : Code (ThreeAddressSpaceSig (.readWrite rm)) .standard
      (r_ds + subAuxCount qTab mScr))
    (st : AddressSpaceStore ThreeAddressSpacePort) : Prop :=
  ∃ y : Data ThreeAddressSpacePort (r_ds + subAuxCount qTab mScr),
    CodeExecPeak w loadParams (Data.init st)
      (fun z pk => z = y ∧ ∀ p, pk p = (st p).frontier) loadT ∧
    y.addressSpaces = st ∧ (∀ i, Fits w (y.regs i)) ∧
    y.regs (subLcReg r_ds qTab mScr) = Lc ∧
    y.regs (subLfReg r_ds qTab mScr) = Lf ∧
    y.regs (subWReg r_ds qTab mScr) = w ∧
    ∀ i : Fin r_ds, y.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0

/-- Absorb the cell-0 header, environment header, 3-fold dilated `buildTableTime`, `.input` slice
setup, and `loadT`-step parameter loader into one multiplicative constant against any real scale
`X ≥ 1`. Derives `B.extraWords Lc Lf ≤ B.buildTime Lc Lf` directly from `BankSpec`. -/
theorem wrap_overhead_bounds {rm : ResizeMode} {qTab mScr C₀ loadT inPadLen Lc Lf : ℕ}
    (B : BankSpec qTab) {X : ℝ} (hX : 1 ≤ X)
    (hbt : ((B.buildTime Lc Lf + bankSpanTime qTab + mScr : ℕ) : ℝ) ≤ (C₀ : ℝ) * X) :
    ((1 + (hdrW qTab + B.extraWords Lc Lf) : ℕ) : ℝ) ≤
      ((27 * C₀ + 21 * hdrW qTab + 60 + loadT : ℕ) : ℝ) * X ∧
    ((wrapInitTime rm B mScr loadT inPadLen Lc Lf : ℕ) : ℝ) ≤
      ((27 * C₀ + 21 * hdrW qTab + 60 + loadT : ℕ) : ℝ) * X := by
  let bt := B.buildTime Lc Lf + bankSpanTime qTab + mScr
  let k := 21 * hdrW qTab + 60 + loadT
  let S := ∑ t : Fin qTab, 2 ^ (B.cap Lc Lf t + 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1))
  have htab : B.tableWords Lc Lf ≤ S :=
    Finset.sum_le_sum fun t _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hscr : B.scrWords Lc Lf ≤ S :=
    Finset.sup_le fun t _ => (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
      (Finset.single_le_sum (f := fun s : Fin qTab =>
        2 ^ (B.cap Lc Lf s + 1) * 2 ^ (B.cMax * (B.cap Lc Lf s + 1)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  have h2S : 2 * S ≤ B.buildCostConst * S :=
    Nat.mul_le_mul_right S (Nat.le_trans (by decide : 2 ≤ 96) (Nat.le_add_left 96 _))
  have hex_bt : B.extraWords Lc Lf ≤ B.buildTime Lc Lf := by
    dsimp only [BankSpec.extraWords, BankSpec.buildTime, S] at h2S ⊢
    omega
  have hM : ((27 * bt + k : ℕ) : ℝ) ≤ ((27 * C₀ + 21 * hdrW qTab + 60 + loadT : ℕ) : ℝ) * X := by
    have hk : (k : ℝ) ≤ (k : ℝ) * X := le_mul_of_one_le_right (Nat.cast_nonneg k) hX
    have h27 : (27 : ℝ) * (bt : ℝ) ≤ 27 * ((C₀ : ℝ) * X) := by linarith
    calc ((27 * bt + k : ℕ) : ℝ) = 27 * (bt : ℝ) + (k : ℝ) := by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ 27 * ((C₀ : ℝ) * X) + (k : ℝ) * X := add_le_add h27 hk
      _ = ((27 * C₀ + 21 * hdrW qTab + 60 + loadT : ℕ) : ℝ) * X := by
            simp only [k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
            ring
  have hex_le : 1 + (hdrW qTab + B.extraWords Lc Lf) ≤ 27 * bt + k := by
    dsimp only [bt, k]
    omega
  have htm_le : wrapInitTime rm B mScr loadT inPadLen Lc Lf ≤ 27 * bt + k := by
    cases rm <;>
      dsimp only [bt, k, wrapInitTime, buildTableTime, hdrW, subAuxCount,
        BankSpec.extraWords] at hex_bt ⊢ <;>
      split_ifs <;> omega
  exact ⟨(Nat.cast_le.mpr hex_le).trans hM, (Nat.cast_le.mpr htm_le).trans hM⟩

/-! ## Initialization prologue and adapter simulation -/

private def subprogToStepSimHalt {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ exitPc : ℕ}
    {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂}
    (S : SubprogSim w₁ w₂ p₁ p₂ exitPc) (hhalt : p₂[exitPc]? = some .halt)
    (ExitRel : AddressSpaceStore ι₁ → AddressSpaceStore ι₂ → Prop)
    (hexit : ∀ {y₁ y₂}, S.ExitRel y₁ y₂ → ExitRel y₁.addressSpaces y₂.addressSpaces) :
    StepSim w₁ w₂ p₁ p₂ :=
  S.toStepSim 1 ExitRel fun {_ y₂} h _ hfr =>
    ⟨y₂.addressSpaces, .halt hhalt ⟨rfl, hfr⟩, hexit h⟩

private theorem compileMixed_cap_contains_and_halt {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr Lc Lf : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (hmS : nScr ≤ mScr)
    (c : Code (Sig rm) (F.toBasis .standard none none) r_ds) :
    Contains (compileMixedCode hmS L.emitOp c).program 0
      ((compileMixedCode hmS L.emitOp (capMixedCode Lc Lf c)).assemble 0) ∧
    (compileMixedCode hmS L.emitOp c).program[
      0 + (compileMixedCode hmS L.emitOp (capMixedCode Lc Lf c)).size]? = some .halt := by
  rw [compileMixedCode_cap_eq, Nat.zero_add]
  exact ⟨⟨[], [.halt], rfl, rfl⟩, by simp [Code.program]⟩

private theorem setInLenCode_execPeak {rm : ResizeMode} {r_c w inFr inPadLen : ℕ}
    {z : Data Port (r_c + 6)} (hin : (z.addressSpaces .input).frontier = inFr + inPadLen)
    (hfit : 0 < inPadLen → Fits w (inFr + inPadLen)) :
    CodeExecPeak (σ := Sig rm) w (setInLenCode rm r_c inPadLen) z
      (fun u pk => u.addressSpaces = z.addressSpaces ∧
        (inPadLen ≠ 0 → u.regs (rInLen r_c) = inFr) ∧
        (∀ r, r ≠ rInLen r_c → r ≠ (wrapRegs r_c).rTmp → u.regs r = z.regs r) ∧
        ∀ p, pk p = (z.addressSpaces p).frontier)
      (if inPadLen = 0 then 0 else 3) := by
  by_cases h0 : inPadLen = 0
  · simp only [setInLenCode, h0, ↓reduceIte]
    exact .skip ⟨rfl, fun h => (h rfl).elim, fun _ _ _ => rfl, fun _ => rfl⟩
  · have hf := hfit (Nat.pos_of_ne_zero h0)
    have hne : rInLen r_c ≠ (wrapRegs r_c).rTmp := Fin.ne_of_val_ne (by simp [rInLen, wrapRegs])
    let z₁ := z.set (rInLen r_c) (inFr + inPadLen)
    let z₂ := z₁.set (wrapRegs r_c).rTmp inPadLen
    have e₁ := CodeExecPeak.addressSpaceLen (σ := Sig rm) (B := .standard) (x := z)
      (d := rInLen r_c) (t := .input) (hin.symm ▸ hf)
    rw [hin] at e₁
    have e₂ := CodeExecPeak.const (σ := Sig rm) (B := .standard) (w := w) (x := z₁)
      (d := (wrapRegs r_c).rTmp) (v := inPadLen) (by fits)
    have hsub : (Op.alu (.bin .sub) (rInLen r_c) ![rInLen r_c, (wrapRegs r_c).rTmp] :
        Op (Sig rm) .standard (r_c + 6)).eval w z₂ = some (z₂.set (rInLen r_c) inFr) := by
      change (some (z₂.regs (rInLen r_c) - z₂.regs (wrapRegs r_c).rTmp)).bind
        (z₂.put w (rInLen r_c)) = _
      have hr : z₂.regs (rInLen r_c) - z₂.regs (wrapRegs r_c).rTmp = inFr := by
        simp [z₂, z₁, Data.set, hne]
      rw [hr, Option.bind_some]
      exact Data.put_eq_some.mpr ⟨by fits, rfl⟩
    simp only [setInLenCode, h0, ↓reduceIte]
    exact CodeExecPeak.seq_eq_same e₁ (fun _ => le_rfl) <|
      CodeExecPeak.seq_eq_same e₂ (fun _ => le_rfl) <|
      .op hsub ⟨rfl, fun _ => by simp [Data.set],
        fun r hr1 hr2 => by simp [z₂, z₁, Data.set, hr1, hr2],
        fun _ => max_self _⟩

private theorem wrapInitPrologue_detReach {rm : ResizeMode}
    {qTab r_ds mScr w stateWidth outW Lc Lf loadT initFr outL : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    {loadParams : Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr)}
    {initIn : WordRAM.AddressSpace} {inPad : List ℕ}
    {p : Program (Sig rm) .standard (r_ds + subAuxCount qTab mScr + 6)}
    (hp : Contains p 0 ((wrapInitPrologue B hmB loadParams inPad.length).assemble 0))
    (hsw : w ≤ stateWidth) (hw0 : B.w₀ ≤ w) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfitW : Fits w (1 + (initFr + (hdrW qTab + B.extraWords Lc Lf))))
    (hfit_in : 0 < inPad.length → Fits w (initIn.frontier + inPad.length))
    (hload : LoadsInitParams w Lc Lf loadT loadParams
      (callStore (zeroAddressSpace stateWidth
        (wrapInitFrontier rm (1 + tableLen rm B Lc Lf) initFr))
        (appendWords initIn inPad) outW outL)) :
    let r_c := r_ds + subAuxCount qTab mScr
    let len := tableLen rm B Lc Lf
    let st₂ := callStore (zeroAddressSpace stateWidth (wrapInitFrontier rm (1 + len) initFr))
      (appendWords initIn inPad) outW outL
    ∃ (tab : WordRAM.AddressSpace) (x₀ : Data Port (r_c + 6)) (k : ℕ),
      k ≤ wrapInitTime rm B mScr loadT inPad.length Lc Lf ∧
      tab.width = stateWidth ∧ tab.frontier = len ∧
      TableBankRep w (B.bank (hdrW qTab) w Lc Lf) tab ∧
      DetReach w p (threeAddressSpacePeak (1 + (initFr + (hdrW qTab + B.extraWords Lc Lf)))
        (appendWords initIn inPad).frontier outL)
        (.init st₂) ⟨(wrapInitPrologue B hmB loadParams inPad.length).size, x₀⟩ k ∧
      x₀.addressSpaces = callStore (concatBank tab (zeroAddressSpace stateWidth initFr))
        (appendWords initIn inPad) outW outL ∧
      x₀.regs (wrapRegs r_c).rOne = 1 ∧ x₀.regs (wrapRegs r_c).rLen = len ∧
      x₀.regs (wrapRegs r_c).rTail = 1 + len ∧ x₀.regs (rInBase r_c) = 0 ∧
      (inPad.length ≠ 0 → x₀.regs (rInLen r_c) = initIn.frontier) ∧
      ∀ c, x₀.regs ((wrapRegs r_c).regMap c) = 0 := by
  intro r_c len st₂
  let regs := wrapRegs r_c
  let pkB := initFr + (hdrW qTab + B.extraWords Lc Lf)
  let pkPre := threeAddressSpacePeak (1 + pkB) (appendWords initIn inPad).frontier outL
  have hlen_le : len ≤ hdrW qTab + B.extraWords Lc Lf := by
    cases rm <;> simp [len, tableLen, BankSpec.extraWords]
  obtain ⟨y, hy, has, hregs, hLc, hLf, hW, hleft⟩ := hload
  have hp23 := contains_seq_right hp
  obtain ⟨y₁, pk₁, k₁, hk₁, _, ⟨rfl, hpk₁⟩, hdr₁⟩ :=
    DetReach.of_codeExecPeak (hy.rename_eq (x := Data.init st₂) regs.regMap_inj) hp.append_left
  have hcomp : (y.extend regs.regMap (Data.init st₂)).regs ∘ regs.regMap = y.regs :=
    funext (Data.extend_regs_apply regs.regMap_inj y _)
  obtain ⟨tab, htw, htfr, htab, hbuild₀⟩ := buildTableCode_execPeak
    (σ := fun _ : Unit => .readWrite rm) (tTab := ()) rfl (tabWidth := stateWidth)
    (initFr := initFr) B hmB
    (x₀ := ⟨y.regs, fun _ => ⟨stateWidth, match (generalizing := false) rm with
      | .full => initFr | .fixed => tableLen .fixed B Lc Lf + initFr, fun _ => 0⟩⟩)
    hw0 hsw hprog (by cases rm <;> dsimp only <;> fits) hregs rfl hleft hLc hLf hW
  obtain ⟨z, k₂, hk₂, hdr₂, hz_st, hz_oth, hz1, hzL, hzT, hz_c, hz_keep⟩ :=
    concatInitPrefix_detReach (σ := Sig rm) (sw := stateWidth) (initFr := initFr) (pkPre := pkB)
      (pre := tab) ThreeAddressSpacePort.state rm le_rfl exactAdditiveSimStandard regs
      (subLcReg r_ds qTab mScr) hp23.append_left
      (Data.extend_regs_of_notMem y (Data.init st₂) (natAdd_notMem_castAdd r_c 2))
      (by
        rw [Data.extend_addressSpaces, has, htfr]
        cases rm <;> rfl)
      ((show Fits w tab.frontier by fits).mono hsw) hfitW (by
        rw [hcomp, htfr]
        refine (show (if rm = ResizeMode.full then initFr else len + initFr) =
            match (generalizing := false) rm with
            | .full => initFr | .fixed => tableLen .fixed B Lc Lf + initFr by
              cases rm <;> rfl) ▸ hbuild₀.mono (fun _ _ ⟨hu, hpk⟩ => ?_) le_rfl
        subst hu
        exact ⟨by simp [Data.init, Data.set], rfl, (hpk ()).le⟩)
  have hz_as : z.addressSpaces = callStore (concatBank tab (zeroAddressSpace stateWidth initFr))
      (appendWords initIn inPad) outW outL := funext fun
    | .state => hz_st
    | .input => (hz_oth .input (fun h => nomatch h)).trans (congrFun has .input)
    | .output => (hz_oth .output (fun h => nomatch h)).trans (congrFun has .output)
  obtain ⟨x₀, pk₃, k₃, hk₃, _, ⟨hx_as, hx_in, hx_keep, hpk₃⟩, hdr₃⟩ :=
    DetReach.of_codeExecPeak (setInLenCode_execPeak (rm := rm) (inFr := initIn.frontier)
      (congrArg (fun s => (s .input).frontier) hz_as) hfit_in) (contains_seq_right hp23)
  have hcs {s : WordRAM.AddressSpace} (hs : s.frontier ≤ 1 + pkB) :
      ∀ q, (callStore s (appendWords initIn inPad) outW outL q).frontier ≤ pkPre q
    | .state => hs
    | .input | .output => le_rfl
  have hpk₁_le : pk₁ ≤ pkPre := fun q => (hpk₁ q).le.trans <| hcs (by
    cases rm <;> dsimp only [zeroAddressSpace, wrapInitFrontier, tableLen, pkB] <;> omega) q
  have hpk₂_le : (fun t => if t = ThreeAddressSpacePort.state then 1 + pkB
      else ((y.extend regs.regMap (Data.init st₂)).addressSpaces t).frontier) ≤ pkPre := fun q => by
    rw [Data.extend_addressSpaces, has]
    rcases q with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [pkPre, callStore, threeAddressSpaceStore,
      packDSStore, zeroAddressSpace, threeAddressSpacePeak]
  have hpk₃_le : pk₃ ≤ pkPre := fun q => (hpk₃ q).le.trans <| hz_as ▸ hcs (by
    simp only [concatBank_frontier, zeroAddressSpace, htfr, pkB]
    omega) q
  have hdr := ((hdr₁.mono_peak hpk₁_le).trans (hdr₂.mono_peak hpk₂_le)).trans
    (hdr₃.mono_peak hpk₃_le)
  have hne (i j : Fin 6) (h : i ≠ j) : Fin.natAdd r_c i ≠ Fin.natAdd r_c j :=
    fun he => h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
  have hz_base : z.regs (rInBase r_c) = 0 :=
    (hz_keep _ (natAdd_notMem_castAdd r_c 4) (hne 4 0 (by decide)) (hne 4 1 (by decide))
      (hne 4 2 (by decide)) (hne 4 3 (by decide))).trans
      (Data.extend_regs_of_notMem y _ (natAdd_notMem_castAdd r_c 4))
  refine ⟨tab, x₀, k₁ + k₂ + k₃, Nat.add_le_add (Nat.add_le_add hk₁ hk₂) hk₃, htw, htfr, htab,
    (by
      simp only [wrapInitPrologue, r_c, pkPre, pkB, State.init, Cslib.Program.Code.size,
        Nat.zero_add, Nat.add_assoc] at hdr ⊢
      exact hdr), hx_as.trans hz_as,
    (hx_keep _ (hne 0 5 (by decide)) (hne 0 3 (by decide))).trans hz1,
    (hx_keep _ (hne 1 5 (by decide)) (hne 1 3 (by decide))).trans (hzL.trans htfr),
    (hx_keep _ (hne 2 5 (by decide)) (hne 2 3 (by decide))).trans
      (hzT.trans (congrArg (1 + ·) htfr)),
    (hx_keep _ (hne 4 5 (by decide)) (hne 4 3 (by decide))).trans hz_base, hx_in,
    fun c => (hx_keep _ (fun h => natAdd_notMem_castAdd r_c 5 ⟨c, h⟩)
      (fun h => natAdd_notMem_castAdd r_c 3 ⟨c, h⟩)).trans (hz_c c)⟩

private theorem initAdapters_valid {rm : ResizeMode} {r_c inPadLen : ℕ}
    {initRegs : Fin (r_c + 6) → ℕ}
    (hsep : initRegs (wrapRegs r_c).rOne + initRegs (wrapRegs r_c).rLen ≤
      initRegs (wrapRegs r_c).rTail) :
    AdaptersValid (initAdapters rm r_c inPadLen) (wrapRegs r_c).regMap initRegs := by
  have hv : AdaptersValid (baseAdapters rm r_c) (wrapRegs r_c).regMap initRegs :=
    concatAdapters_valid _ _ _ _ _ _ hsep
  have hscr : ∀ (p : Option Port) {r : Fin (r_c + 6)},
      r ≠ (wrapRegs r_c).rTmp → r ∉ (initAdapters rm r_c inPadLen p).scratch := by
    rintro (_ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)) r hr
    · exact hr
    · simpa [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.tailSlice] using hr
    · by_cases h0 : inPadLen = 0 <;>
        simp [initAdapters, h0, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough,
          AddressSpaceAdapter.fixedSlice, hr]
    · simp [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough]
  refine ⟨hv.regMap_inj, fun p c => hscr p (fun h => natAdd_notMem_castAdd r_c 3 ⟨c, h⟩),
    fun p c => ?_, fun p q r hr => hscr q ?_, fun p q hpq hw ht => ?_⟩
  · rcases p with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact hv.param_disjoint_regs none c
    · exact hv.param_disjoint_regs (some .state) c
    · by_cases h0 : inPadLen = 0
      · simpa only [initAdapters, h0, ↓reduceIte] using hv.param_disjoint_regs (some .input) c
      · simp only [initAdapters, h0, ↓reduceIte, AddressSpaceAdapter.fixedSlice,
          Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => natAdd_notMem_castAdd r_c 4 ⟨c, h⟩,
          fun h => natAdd_notMem_castAdd r_c 5 ⟨c, h⟩⟩
    · exact hv.param_disjoint_regs (some .output) c
  · rcases p with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact hv.param_disjoint_scratch none none hr
    · exact hv.param_disjoint_scratch (some .state) none hr
    · by_cases h0 : inPadLen = 0
      · simp [initAdapters, h0, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough] at hr
      · simp only [initAdapters, h0, ↓reduceIte, AddressSpaceAdapter.fixedSlice,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl <;> exact Fin.ne_of_val_ne (by simp [rInBase, rInLen, wrapRegs])
    · exact hv.param_disjoint_scratch (some .output) none hr
  · rcases p with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> rcases q with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;>
      first
      | exact (hpq rfl).elim
      | exact Bool.noConfusion hw
      | exact hv.region_disjoint _ _ hpq hw ht
      | (by_cases h0 : inPadLen = 0 <;>
          simp [initAdapters, h0, baseAdapters, concatAdapters, AddressSpaceAdapter.fixedSlice,
            AddressSpaceAdapter.tailSlice, AddressSpaceAdapter.passthrough] at ht)

private theorem initAdapters_param_eq {rm : ResizeMode} {r_c inPadLen len : ℕ}
    {x₀ y₂ : Data Port (r_c + 6)} {y₁ : Data (Option Port) r_c}
    (h1 : x₀.regs (wrapRegs r_c).rOne = 1) (hL : x₀.regs (wrapRegs r_c).rLen = len)
    (hT : x₀.regs (wrapRegs r_c).rTail = 1 + len)
    (hrel : AdapterRel (initAdapters rm r_c inPadLen) (wrapRegs r_c).regMap x₀ y₁ y₂) :
    y₂.regs (wrapRegs r_c).rOne = 1 ∧ y₂.regs (wrapRegs r_c).rLen = len ∧
      y₂.regs (wrapRegs r_c).rTail = 1 + len := by
  have hv := initAdapters_valid (rm := rm) (inPadLen := inPadLen) (initRegs := x₀.regs) (by omega)
  exact ⟨(hrel.frame.param_regs_eq hv none (by simp [initAdapters, baseAdapters, concatAdapters,
      AddressSpaceAdapter.fixedSlice])).trans h1,
    (hrel.frame.param_regs_eq hv none (by simp [initAdapters, baseAdapters, concatAdapters,
      AddressSpaceAdapter.fixedSlice])).trans hL,
    (hrel.frame.param_regs_eq hv (some .state) (by simp [initAdapters, baseAdapters,
      concatAdapters, AddressSpaceAdapter.tailSlice])).trans hT⟩

private theorem initAdapters_frontier_le {rm : ResizeMode} {r_c inPadLen len : ℕ}
    {x₀ u₂ : Data Port (r_c + 6)} {u₁ : Data (Option Port) r_c}
    (h1 : x₀.regs (wrapRegs r_c).rOne = 1) (hL : x₀.regs (wrapRegs r_c).rLen = len)
    (hT : x₀.regs (wrapRegs r_c).rTail = 1 + len)
    (hrel : AdapterRel (initAdapters rm r_c inPadLen) (wrapRegs r_c).regMap x₀ u₁ u₂) :
    (fun t => (u₂.addressSpaces t).frontier) ≤
      threeAddressSpacePeak (1 + len + (u₁.addressSpaces (some .state)).frontier)
        (x₀.addressSpaces .input).frontier (u₁.addressSpaces (some .output)).frontier := by
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · have hyT := (initAdapters_param_eq h1 hL hT hrel).2.2
    have hinv : 1 + len ≤ (u₂.addressSpaces .state).frontier := by
      simpa [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.tailSlice, hyT] using
        hrel.inv (some .state)
    have hvf := congrArg WordRAM.AddressSpace.frontier (hrel.views_eq (some .state))
    simp only [initAdapters, baseAdapters, concatAdapters, ↓reduceDIte,
      AddressSpaceAdapter.tailSlice, hyT, WordRAM.AddressSpace.slice, Nat.min_self] at hvf
    change (u₂.addressSpaces .state).frontier ≤
      1 + len + (u₁.addressSpaces (some .state)).frontier
    omega
  · have hin := hrel.frame.untouched_addressSpaces .input fun p hw => by
      rcases p with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;>
        first | exact Bool.noConfusion hw | simp [initAdapters, baseAdapters, concatAdapters,
          AddressSpaceAdapter.tailSlice, AddressSpaceAdapter.passthrough]
    exact (congrArg WordRAM.AddressSpace.frontier hin).le
  · have hout : u₂.addressSpaces .output = u₁.addressSpaces (some .output) := by
      simpa [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough] using
        hrel.views_eq (some .output)
    exact (congrArg WordRAM.AddressSpace.frontier hout).le

private theorem initAdapters_exit {rm : ResizeMode} {r_ds aux inPadLen w stateWidth len : ℕ}
    {tab : WordRAM.AddressSpace} {x₀ y₃ : Data Port (r_ds + aux + 6)}
    {y₁ : Data Port r_ds} {y₂ : Data (Option Port) (r_ds + aux)}
    (h1 : x₀.regs (wrapRegs (r_ds + aux)).rOne = 1)
    (hL : x₀.regs (wrapRegs (r_ds + aux)).rLen = len)
    (hT : x₀.regs (wrapRegs (r_ds + aux)).rTail = 1 + len)
    (hbd : (x₀.addressSpaces .state).Bounded) (hw : (x₀.addressSpaces .state).width = stateWidth)
    (hhdr : HasConcatHeader len (x₀.addressSpaces .state))
    (h12 : TableBankRel w tab y₁ y₂)
    (h23 : AdapterRel (initAdapters rm (r_ds + aux) inPadLen)
      (wrapRegs (r_ds + aux)).regMap x₀ y₂ y₃) :
    (y₃.addressSpaces .state).Bounded ∧ (y₃.addressSpaces .state).width = stateWidth ∧
      HasConcatHeader len (y₃.addressSpaces .state) ∧
      (y₃.addressSpaces .state).slice 1 len = tab ∧
      dropBank (1 + len) (y₃.addressSpaces .state) = y₁.addressSpaces .state ∧
      y₃.addressSpaces .output = y₁.addressSpaces .output := by
  obtain ⟨hy1, hyL, hyT⟩ := initAdapters_param_eq h1 hL hT h23
  have hbd' := h23.frame.bounded .state hbd
  have hfr : 1 + len ≤ (y₃.addressSpaces .state).frontier := by
    simpa [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.tailSlice, hyT] using
      h23.inv (some .state)
  have hmem0 : (y₃.addressSpaces .state).mem 0 = len := by
    refine (h23.frame.unowned_mem_eq .state 0 fun p hwr ht hown => ?_).trans hhdr.2
    rcases p with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · cases hwr
    · simp only [initAdapters, baseAdapters, concatAdapters, ↓reduceDIte,
        AddressSpaceAdapter.tailSlice, hT] at hown
      omega
    · cases hwr
    · simp [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough] at ht
  have hpre : (y₃.addressSpaces .state).slice 1 len = y₂.addressSpaces none := by
    simpa [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.fixedSlice,
      hy1, hyL] using h23.views_eq none
  have htail : (y₃.addressSpaces .state).slice (1 + len)
      ((y₃.addressSpaces .state).frontier - (1 + len)) = y₂.addressSpaces (some .state) := by
    simpa [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.tailSlice, hyT] using
      h23.views_eq (some .state)
  have hout : y₃.addressSpaces .output = y₂.addressSpaces (some .output) := by
    simpa [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough] using
      h23.views_eq (some .output)
  exact ⟨hbd', (h23.frame.width_eq .state).trans hw, ⟨hfr, hmem0⟩, hpre.trans h12.tab_eq,
    (slice_eq_dropBank (1 + len) hbd'.2).symm.trans (htail.trans (h12.port_eq .state)),
    hout.trans (h12.port_eq .output)⟩

private theorem initAdapters_entry {rm : ResizeMode} {r_c stateWidth initFr outW outL : ℕ}
    {tab initIn : WordRAM.AddressSpace} {inPad : List ℕ} {x₀ : Data Port (r_c + 6)}
    (htw : tab.width = stateWidth) (htz : ∀ a, tab.frontier ≤ a → tab.mem a = 0)
    (hin_z : ∀ a, initIn.frontier ≤ a → initIn.mem a = 0)
    (hx_as : x₀.addressSpaces = callStore (concatBank tab (zeroAddressSpace stateWidth initFr))
      (appendWords initIn inPad) outW outL)
    (h1 : x₀.regs (wrapRegs r_c).rOne = 1) (hL : x₀.regs (wrapRegs r_c).rLen = tab.frontier)
    (hT : x₀.regs (wrapRegs r_c).rTail = 1 + tab.frontier)
    (hB : x₀.regs (rInBase r_c) = 0)
    (hI : inPad.length ≠ 0 → x₀.regs (rInLen r_c) = initIn.frontier)
    (hc : ∀ c, x₀.regs ((wrapRegs r_c).regMap c) = 0) :
    AdapterRel (initAdapters rm r_c inPad.length) (wrapRegs r_c).regMap x₀
      (.init (tableBankStore tab (callStore (zeroAddressSpace stateWidth initFr)
        initIn outW outL))) x₀ := by
  refine AdapterRel.entry hc (fun p => ?_) (fun p => ?_)
  · rcases p with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · simpa [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.fixedSlice,
        h1, hL, hx_as, callStore, threeAddressSpaceStore, packDSStore, Data.init,
        tableBankStore] using slice_concatBank_left (tail := zeroAddressSpace stateWidth initFr)
          htw htz
    · have hf : (concatBank tab (zeroAddressSpace stateWidth initFr)).frontier -
          (1 + tab.frontier) = (zeroAddressSpace stateWidth initFr).frontier := by
        simp [concatBank_frontier]
      simpa [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.tailSlice,
        hT, hx_as, callStore, threeAddressSpaceStore, packDSStore, Data.init, tableBankStore,
        hf] using slice_concatBank_right tab (tail := zeroAddressSpace stateWidth initFr)
          (fun _ _ => rfl)
    · by_cases h0 : inPad.length = 0
      · have hnil : inPad = [] := List.eq_nil_of_length_eq_zero h0
        simpa [initAdapters, h0, hnil, baseAdapters, concatAdapters,
          AddressSpaceAdapter.passthrough, hx_as, callStore, threeAddressSpaceStore, packDSStore,
          Data.init, tableBankStore] using appendWords_nil hin_z
      · simp only [initAdapters, h0, ↓reduceIte, AddressSpaceAdapter.fixedSlice, hB, hI h0, hx_as,
          callStore, threeAddressSpaceStore, packDSStore, Data.init, tableBankStore]
        refine WordRAM.AddressSpace.ext_of_zero_above (fun i hi => ?_) hin_z rfl ?_ (fun i hi => ?_)
        · dsimp only [WordRAM.AddressSpace.slice, appendWords] at hi ⊢
          exact ite_eq_right (by omega)
        · dsimp only [WordRAM.AddressSpace.slice, appendWords]
          omega
        · simp only [WordRAM.AddressSpace.slice, appendWords, Nat.zero_add] at hi ⊢
          have hlt : i < initIn.frontier := by omega
          simp [hlt, show i < initIn.frontier + inPad.length by omega]
    · simp [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough,
        hx_as, callStore, threeAddressSpaceStore, packDSStore, Data.init, tableBankStore]
  · rcases p with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact Or.inr (by simp [h1, hL, hx_as, callStore, threeAddressSpaceStore, packDSStore,
        concatBank_frontier])
    · simp [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.tailSlice,
        hT, hx_as, callStore, threeAddressSpaceStore, packDSStore, concatBank_frontier]
    · by_cases h0 : inPad.length = 0
      · simp [initAdapters, h0, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough]
      · simp [initAdapters, h0, AddressSpaceAdapter.fixedSlice, hB, hI h0, hx_as, callStore,
          threeAddressSpaceStore, packDSStore, appendWords]
    · simp [initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough]

/-! ## Shared `DSSim` certificate -/

private theorem tableBank_init_sim {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr w stateWidth outW Lc Lf loadT initFr initPk initOutLen : ℕ}
    {loadParams : Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr)}
    {inPad : List ℕ} {P : DSCode rm (F.toBasis .standard none none) r_ds}
    {initIn : WordRAM.AddressSpace}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (hsw : w ≤ stateWidth) (haw : max (aMax * Lf) w₀ ≤ w) (hw0 : L.B.w₀ ≤ w)
    (hprog : ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (hfit_in : 0 < inPad.length → Fits w (initIn.frontier + inPad.length))
    (hload : LoadsInitParams w Lc Lf loadT loadParams
      (callStore (zeroAddressSpace stateWidth
        (wrapInitFrontier rm (1 + tableLen rm L.B Lc Lf) initFr))
        (appendWords initIn inPad) outW initOutLen))
    (hin_bd : initIn.Bounded) (hfr_le : initFr ≤ initPk)
    (hfit₂ : Fits w (wrapInitPeak rm (1 + tableLen rm L.B Lc Lf)
      (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk)) :
    let len := tableLen rm L.B Lc Lf
    let pk₂ := wrapInitPeak rm (1 + len) (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk
    let stateInv (st : WordRAM.AddressSpace) : Prop :=
      st.Bounded ∧ st.width = stateWidth ∧ HasConcatHeader len st ∧
        TableBankRep w (L.B.bank (hdrW qTab) w Lc Lf) (st.slice 1 len)
    ∃ W : WrappedSim w w (capDSCode Lc Lf P).initProg
        (wrapDSCode L hmB hmS loadParams inPad.length P).initProg
        (.init (callStore (zeroAddressSpace stateWidth initFr) initIn outW initOutLen))
        (.init (callStore (zeroAddressSpace stateWidth (wrapInitFrontier rm (1 + len) initFr))
          (appendWords initIn inPad) outW initOutLen)),
      W.sim.c ≤ 3 * tableStepFactor qTab nScr K₀ ∧
      W.cPre + W.sim.cHalt ≤ wrapInitTime rm L.B mScr loadT inPad.length Lc Lf + 1 ∧
      W.sim.q ≤ 0 ∧
      W.sim.peakOk (threeAddressSpacePeak initPk initIn.frontier initOutLen) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak initPk initIn.frontier initOutLen)) ≤
        threeAddressSpacePeak pk₂ (appendWords initIn inPad).frontier initOutLen ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        stateInv (fin₂ .state) ∧ dropBank (1 + len) (fin₂ .state) = fin₁ .state ∧
        fin₂ .output = fin₁ .output := by
  intro len pk₂ stateInv
  let r_c := r_ds + subAuxCount qTab mScr
  let pre := wrapInitPrologue L.B hmB loadParams inPad.length
  let ad := initAdapters rm r_c inPad.length
  let body := (adapterMacro ad (wrapRegs r_c).regMap).compileCode
    (compileMixedCode hmS L.emitOp P.initCode)
  let p₃ : Program (Sig rm) .standard (r_c + 6) :=
    (wrapDSCode L hmB hmS loadParams inPad.length P).initProg
  have hpkB_le : 1 + (initFr + (hdrW qTab + L.B.extraWords Lc Lf)) ≤ pk₂ := by
    cases rm <;> dsimp only [pk₂, len, wrapInitPeak, tableLen] <;> omega
  have hpkS_le : 1 + len + initPk ≤ pk₂ := by
    cases rm <;> dsimp only [pk₂, wrapInitPeak] <;> omega
  have hp0 : Contains p₃ 0 ((Code.seq pre body).assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  have hp_body : Contains p₃ pre.size (body.assemble pre.size) := by
    simpa only [Nat.zero_add] using contains_seq_right hp0
  obtain ⟨tab, x₀, k, hk, htw, htfr, htab, hdr, hx_as, h1, hL, hT, hB, hI, hc⟩ :=
    wrapInitPrologue_detReach L.B hmB hp0.append_left hsw hw0 hprog (by fits) hfit_in hload
  have hsteps (q : Option Port) : (ad q).maxSteps ≤ 3 := by
    rcases q with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;>
      first
      | exact concatAdapters_maxSteps ..
      | (by_cases h0 : inPad.length = 0 <;>
          simp [ad, initAdapters, h0, baseAdapters, concatAdapters, AddressSpaceAdapter.fixedSlice,
            AddressSpaceAdapter.passthrough])
  let pkMap : (Option Port → ℕ) → (Port → ℕ) := fun pk =>
    threeAddressSpacePeak (1 + len + pk (some .state))
      (x₀.addressSpaces .input).frontier (pk (some .output))
  have hpm_mono : Monotone pkMap := fun _ _ hfg => fun
    | .state => Nat.add_le_add_left (hfg (some .state)) _
    | .input => le_rfl
    | .output => hfg (some .output)
  obtain ⟨hp₂, hhalt₂⟩ := compileMixed_cap_contains_and_halt (Lc := Lc) (Lf := Lf) L hmS P.initCode
  let S₁ := compileMixedCodeSubprogSim L hmS rfl rfl haw htab hp₂
  have hv : AdaptersValid ad (wrapRegs r_c).regMap x₀.regs :=
    initAdapters_valid ((congrArg₂ (· + ·) h1 hL).trans hT.symm).le
  let MS := adapterMacroSound ad (wrapRegs r_c).regMap x₀ w 3 (by decide) hsteps
    hv pkMap hpm_mono (initAdapters_frontier_le h1 hL hT)
  let S₂ := MS.toSubprogSim hp_body (fun _ _ => trivial) (fun _ _ _ => trivial)
  have hhalt₃ : p₃[pre.size + body.size]? = some .halt :=
    show (Code.seq pre body).program[pre.size + body.size]? = some .halt by simp [Code.program]
  let st₁ := callStore (zeroAddressSpace stateWidth initFr) initIn outW initOutLen
  have hx_bd : (x₀.addressSpaces .state).Bounded := hx_as ▸
    (bounded_zeroAddressSpace stateWidth initFr).concatBank
      (fun a ha => (htab.mem_fits a ha).mono hsw) ((show Fits w tab.frontier by fits).mono hsw)
  have hx_hdr : HasConcatHeader len (x₀.addressSpaces .state) := by
    rw [hx_as, show len = tab.frontier from htfr.symm]
    exact hasConcatHeader_concatBank tab (zeroAddressSpace stateWidth initFr)
  let exitRel (fin₁ fin₂ : AddressSpaceStore Port) : Prop :=
    stateInv (fin₂ .state) ∧ dropBank (1 + len) (fin₂ .state) = fin₁ .state ∧
      fin₂ .output = fin₁ .output
  let S₁₂ := S₁.compStrictRight S₂ rfl hhalt₂
  have hexit : ∀ {y₁ y₃}, S₁₂.ExitRel y₁ y₃ → exitRel y₁.addressSpaces y₃.addressSpaces := by
    rintro y₁ y₃ ⟨_, h12, h23⟩
    obtain ⟨hb, hw, hh, hsl, hdp, ho⟩ := initAdapters_exit h1 hL hT hx_bd
      (congrArg (fun s => (s .state).width) hx_as) hx_hdr h12 h23
    exact ⟨⟨hb, hw, hh, hsl.symm ▸ htab⟩, hdp, ho⟩
  let S := subprogToStepSimHalt S₁₂ hhalt₃ exitRel hexit
  refine ⟨⟨S, wrapInitTime rm L.B mScr loadT inPad.length Lc Lf, _,
      ⟨_, k, hk, hdr, ⟨0, Data.init (tableBankStore tab st₁)⟩,
        compileMixedCodeSubprogSim_rel_entry L hmS rfl rfl haw htab (TableBankRel.init w tab st₁),
        MS.blockRel_entry (initAdapters_entry htw htab.bounded.2 hin_bd.2 hx_as h1
          (hL.trans htfr.symm) (hT.trans (congrArg (1 + ·) htfr.symm)) hB hI hc)⟩⟩,
    (Nat.mul_comm _ _).le, le_rfl, le_rfl, ⟨trivial, fun q => ?_⟩,
    sup_le (threeAddressSpacePeak_mono hpkB_le) (fun
      | .state => hpkS_le
      | .input => (congrArg (fun s => (s .input).frontier) hx_as).le
      | .output => le_rfl),
    fun _ _ h => h⟩
  have hfitS : Fits w (1 + len + initPk) := by fits
  rcases q with _ | (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · exact Or.inr (h1.symm ▸ hL.symm ▸ (Nat.le_add_right _ _).trans hfitS.le)
  · simpa [ad, r_c, initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.tailSlice,
      hT, S₁, compileMixedCodeSubprogSim, threeAddressSpacePeak] using hfitS
  · by_cases h0 : inPad.length = 0
    · simp [ad, initAdapters, h0, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough]
    · simp only [ad, r_c, initAdapters, h0, ↓reduceIte, AddressSpaceAdapter.fixedSlice,
        hB, hI h0, Nat.zero_add]
      exact Or.inr ((Nat.le_add_right _ _).trans (hfit_in (Nat.pos_of_ne_zero h0)).le)
  · simp [ad, initAdapters, baseAdapters, concatAdapters, AddressSpaceAdapter.passthrough]

private theorem tableBank_op_sim {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr w stateWidth outW Lc Lf : ℕ}
    {loadParams : Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr)}
    {inPadLen : ℕ} {P : DSCode rm (F.toBasis .standard none none) r_ds}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (haw : max (aMax * Lf) w₀ ≤ w)
    {st₂ inp₁ : WordRAM.AddressSpace} {outL₁ pk₁ : ℕ}
    (hinv : st₂.Bounded ∧ st₂.width = stateWidth ∧
      HasConcatHeader (tableLen rm L.B Lc Lf) st₂ ∧
      TableBankRep w (L.B.bank (hdrW qTab) w Lc Lf) (st₂.slice 1 (tableLen rm L.B Lc Lf)))
    (hfr_le : (dropBank (1 + tableLen rm L.B Lc Lf) st₂).frontier ≤ pk₁)
    (hfit₂ : Fits w (1 + tableLen rm L.B Lc Lf + pk₁)) :
    let len := tableLen rm L.B Lc Lf
    ∃ W : WrappedSim w w (capDSCode Lc Lf P).opProg
        (wrapDSCode L hmB hmS loadParams inPadLen P).opProg
        (.init (callStore (dropBank (1 + len) st₂) inp₁ outW outL₁))
        (.init (callStore st₂ inp₁ outW outL₁)),
      W.sim.c ≤ 3 * tableStepFactor qTab nScr K₀ ∧
      W.cPre + W.sim.cHalt ≤ 3 + 1 ∧
      W.sim.q ≤ 0 ∧
      W.sim.peakOk (threeAddressSpacePeak pk₁ inp₁.frontier outL₁) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak pk₁ inp₁.frontier outL₁)) ≤
        threeAddressSpacePeak (1 + len + pk₁) inp₁.frontier outL₁ ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        ((fin₂ .state).Bounded ∧ (fin₂ .state).width = stateWidth ∧
          HasConcatHeader len (fin₂ .state) ∧
          TableBankRep w (L.B.bank (hdrW qTab) w Lc Lf) ((fin₂ .state).slice 1 len)) ∧
        dropBank (1 + len) (fin₂ .state) = fin₁ .state ∧
        fin₂ .output = fin₁ .output := by
  intro len
  obtain ⟨hbd, hwid, hhdr, htab⟩ := hinv
  let tab := st₂.slice 1 len
  let st₁ := callStore (dropBank (1 + len) st₂) inp₁ outW outL₁
  let st₂S := callStore st₂ inp₁ outW outL₁
  obtain ⟨hp₂, hhalt₂⟩ := compileMixed_cap_contains_and_halt (Lc := Lc) (Lf := Lf) L hmS P.opCode
  let S₁ := compileMixedCodeSubprogSim L hmS rfl rfl haw htab hp₂
  let W₁ := (subprogToStepSimHalt S₁ hhalt₂ (fun f₁ f₂ => f₂ = tableBankStore tab f₁)
    fun h => h.addressSpaces_eq).toWrappedSim
      (compileMixedCodeSubprogSim_rel_entry (pc₂ := 0) L hmS rfl rfl haw htab
        (TableBankRel.init w tab st₁))
  let W₂ := concatCallCodeWrappedSim w len ThreeAddressSpacePort.state .readOnly (readOnly_le _)
    (readOnly_le _) exactAdditiveSimStandard (wrapRegs (r_ds + subAuxCount qTab mScr))
    (compileMixedCode hmS L.emitOp P.opCode) (st₁ := tableBankStore tab st₁) (st₂ := st₂S)
    hhdr (by fits) rfl (slice_eq_dropBank (1 + len) hbd.2)
    (fun i hi => by rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> first | exact (hi rfl).elim | rfl)
  have hok : W₂.sim.peakOk W₁.pkPre :=
    show Fits w (1 + len + (dropBank (1 + len) st₂).frontier) by fits
  refine ⟨W₁.compStrictRight W₂ rfl hok, (Nat.mul_comm _ _).le, le_rfl, le_rfl,
    ⟨trivial, hfit₂⟩, sup_le (sup_le ?_ ?_) ?_, ?_⟩
  · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · have := hhdr.1
      change st₂.frontier ≤ 1 + len + pk₁
      dsimp only [dropBank] at hfr_le
      omega
    · exact le_rfl
    · exact le_rfl
  · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact (ite_eq_left rfl).trans_le (Nat.add_le_add_left hfr_le (1 + len))
    · exact (ite_eq_right (fun h : ThreeAddressSpacePort.input = .state => nomatch h)).le
    · exact (ite_eq_right (fun h : ThreeAddressSpacePort.output = .state => nomatch h)).le
  · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact (ite_eq_left rfl).le
    · exact (ite_eq_right (fun h : ThreeAddressSpacePort.input = .state => nomatch h)).le
    · exact (ite_eq_right (fun h : ThreeAddressSpacePort.output = .state => nomatch h)).le
  · rintro _ _ ⟨_, rfl, hex⟩
    exact ⟨⟨hex.bounded .state hbd, (hex.width_eq .state).trans hwid, hex.header,
        (hex.prefix_preserved rfl).symm ▸ htab⟩,
      hex.dropBank_eq hbd, hex.other_eq .output (fun h => nomatch h)⟩

/-- Computable `DSSim` certificate simulating `capDSCode Lc Lf P` on
`wrapDSCode L hmB hmS loadParams inPad.length P` with zero retry probability (`qInit = qOp = 0`),
step dilation `3 * tableStepFactor qTab nScr K₀`, initialization overhead
`wrapInitTime rm L.B mScr loadT inPad.length Lc Lf`, and per-operation prologue overhead `3`. -/
@[expose] def tableBankDSSim {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr w stateWidth outW Lc Lf loadT initFr initPk initOutLen : ℕ}
    {loadParams : Code (ThreeAddressSpaceSig (.readWrite rm)) .standard
      (r_ds + subAuxCount qTab mScr)}
    {inPad : List ℕ} {P : DSCode rm (F.toBasis .standard none none) r_ds}
    {initIn : WordRAM.AddressSpace}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (hsw : w ≤ stateWidth) (haw : max (aMax * Lf) w₀ ≤ w) (hw0 : L.B.w₀ ≤ w)
    (hprog : ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (hpad_bd : ∀ v ∈ inPad, Fits initIn.width v)
    (hfit_in : 0 < inPad.length → Fits w (initIn.frontier + inPad.length))
    (hload : LoadsInitParams w Lc Lf loadT loadParams
      (callStore (zeroAddressSpace stateWidth
        (wrapInitFrontier rm (1 + tableLen rm L.B Lc Lf) initFr))
        (appendWords initIn inPad) outW initOutLen)) :
    DSSim w w stateWidth stateWidth outW outW
      (capDSCode Lc Lf P) (wrapDSCode L hmB hmS loadParams inPad.length P)
      initFr initPk initOutLen initIn where
  spaceMap n := 1 + tableLen rm L.B Lc Lf + n
  spaceMap_mono _ _ h := Nat.add_le_add_left h _
  initFr₂ := wrapInitFrontier rm (1 + tableLen rm L.B Lc Lf) initFr
  initPk₂ := wrapInitPeak rm (1 + tableLen rm L.B Lc Lf)
    (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk
  initIn₂ := appendWords initIn inPad
  initIn₂_bounded h := h.appendWords hpad_bd
  mapOpIn inp _ := inp
  mapOpIn_bounded h := h
  outLenMap := id
  decodeOut _ out := out
  stateInv st₂ := st₂.Bounded ∧ st₂.width = stateWidth ∧
    HasConcatHeader (tableLen rm L.B Lc Lf) st₂ ∧
    TableBankRep w (L.B.bank (hdrW qTab) w Lc Lf) (st₂.slice 1 (tableLen rm L.B Lc Lf))
  decodeState := dropBank (1 + tableLen rm L.B Lc Lf)
  state_bounded := fun ⟨hb, hw, _⟩ _ _ => ⟨hb, hw⟩
  state_frontier_le := fun ⟨_, _, hhdr, _⟩ => (Nat.add_sub_cancel' hhdr.1).ge
  cInit := 3 * tableStepFactor qTab nScr K₀
  ovInit := wrapInitTime rm L.B mScr loadT inPad.length Lc Lf
  qInit := 0
  qInit_lt_one := zero_lt_one
  cOp := 3 * tableStepFactor qTab nScr K₀
  ovOp := 3
  qOp := 0
  qOp_lt_one := zero_lt_one
  opCallOk _ _ _ _ := True
  init_sim hin_bd hfr_le hfit₂ _ := by
    exact tableBank_init_sim L hmB hmS hsw haw hw0 hprog hfit_in hload hin_bd hfr_le hfit₂
  op_sim hinv _ _ hfr_le _ _ hfit₂ _ := by
    exact tableBank_op_sim L hmB hmS haw hinv hfr_le hfit₂

/-! ## Mixed `(Lc, Lf)` elimination theorems -/

private theorem exists_mixed_ctx (rm : ResizeMode) (F : MixedOpFamily) {ε : ℝ} (hε : 0 < ε) :
    ∃ (qTab nScr K₀ aMax cMax w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ aMax w₀)
      (mScr C_bd wMin : ℕ) (_ : L.B.buildScr ≤ mScr) (_ : nScr ≤ mScr),
      (∀ Lc Lf, 1 + tableLen rm L.B Lc Lf ≤ 1 + (hdrW qTab + L.B.extraWords Lc Lf) ∧
        ((1 + (hdrW qTab + L.B.extraWords Lc Lf) : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((wrapInitTime rm L.B mScr 8 3 Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lf : ℕ}, max (aMax * Lf) wMin ≤ w →
        max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧
          (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Lf ≤ w := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C₀, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_lower F hε 0
  refine ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr,
    27 * C₀ + 21 * hdrW qTab + 60 + 8, wMin, hmB, hmS, fun Lc Lf => ?_, hpar⟩
  have hX : (1 : ℝ) ≤ (2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf) :=
    le_add_of_le_of_nonneg (one_le_pow₀ (by norm_num)) (by positivity)
  exact ⟨by cases rm <;> simp [tableLen, BankSpec.extraWords],
    wrap_overhead_bounds L.B hX (by simpa only [Nat.add_zero] using (hbd Lc Lf).2.2)⟩

private theorem initParams_triple_fits {w wid Lc Lf : ℕ}
    (hLf_le : Lf ≤ w) (hLc_in : Fits wid Lc) (hw_in : Fits wid w) :
    ∀ v ∈ [Lc, Lf, w], Fits wid v := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact hLc_in
  · exact hw_in.of_le hLf_le
  · exact hw_in

/-- **Deterministic three-address-space Four-Russians elimination.** Compiles a uniform `DSCode`
over `F.toBasis .standard none none` in either resize mode `rm` (`.fixed` or `.full`) into plain
`Basis.standard` with `rAux` extra registers, building lookup tables once at the front of `.state`
from the trailing `[Lc, Lf, w]` words appended to `C.initInput`. Each operation incurs the 3-step
header-loading prologue (`C'.charge s o = K * C.charge s o + 3`). Requires `w ≤ stateWidth`,
`Fits w Lc`, `Fits C.initInput.width Lc`, `Fits C.initInput.width w`, and
`Fits w (C.initInput.frontier + 3)`. The `(extra, build)` bounds hold independently of `Fits`. -/
theorem elimMixed_stateTransition (F : MixedOpFamily) {rm : ResizeMode} {r_ds : ℕ}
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
      ∀ {D : StateTransitionSpec.{u, v, z}} {w stateWidth Lc Lf : ℕ} {s₀ : D.State}
        (C : WordRAM.AddressSpace.StateTransitionImpl (capDSCode Lc Lf P) D w stateWidth s₀),
        w ≤ stateWidth → max (aMax * Lf) wMin ≤ w →
        Fits w Lc → Fits C.initInput.width Lc → Fits C.initInput.width w →
        Fits w (C.initInput.frontier + 3) →
        ∃ C' : WordRAM.AddressSpace.StateTransitionImpl P' D w stateWidth s₀,
          (∀ s, C'.spaceBound s = len Lc Lf + C.spaceBound s) ∧
          (∀ s o, C'.peakSpaceBound s o = len Lc Lf + C.peakSpaceBound s o) ∧
          C'.initFrontier = wrapInitFrontier rm (len Lc Lf) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak ∧
          C'.initTime ≤ K * C.initTime + build Lc Lf ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o + 3) ∧
          C'.outWidth = C.outWidth ∧
          C'.initInput = appendWords C.initInput [Lc, Lf, w] ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp ∧
          ∀ st, C'.potential st = K * C.potential (dropBank (len Lc Lf) st) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, _, L, mScr, C_bd, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_ctx rm F hε
  refine ⟨subAuxCount qTab mScr + 6, aMax, cMax, wMin, 3 * tableStepFactor qTab nScr K₀, C_bd,
    fun Lc Lf => 1 + tableLen rm L.B Lc Lf,
    fun Lc Lf => 1 + (hdrW qTab + L.B.extraWords Lc Lf),
    wrapInitTime rm L.B mScr 8 3,
    wrapDSCode L hmB hmS (loadInitParamsCode .input r_ds qTab mScr) 3 P,
    wrapDSCode_init_not_readsWidth L hmB hmS 3
      (loadInitParamsCode_not_readsWidth ThreeAddressSpacePort.input r_ds qTab mScr),
    wrapDSCode_op_not_readsWidth L hmB hmS _ 3, hbd,
    fun C hsw haw' hLc hLc_in hw_in hfit_in => ?_⟩
  obtain ⟨haw, hw0, hprog, hLf_le⟩ := hpar haw'
  exact ⟨DSSim.liftDet C
      (tableBankDSSim (inPad := [_, _, _]) L hmB hmS hsw haw hw0 hprog
        (initParams_triple_fits hLf_le hLc_in hw_in) (fun _ => hfit_in)
        (loadInitParamsCode_execPeak rfl hfit_in hLc ((fits_self _).of_le hLf_le)))
      (fun h => by cases rm <;> dsimp only [tableBankDSSim, wrapInitPeak] at h <;> fits)
      (fun _ _ _ _ _ h => ⟨h.of_le (Nat.le_add_left _ _), trivial⟩),
    fun _ => rfl, fun _ _ => rfl, rfl, rfl, le_rfl, rfl, fun _ _ => rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **Randomized three-address-space Four-Russians elimination.** Compiles a uniform `DSCode` over
`F.toBasis .standard none none` in either resize mode `rm` (`.fixed` or `.full`) into plain
`Basis.standard`, preserving `Seed`, state-indexed `seedLaw`, `seedSlack`, and `singleState` while
building lookup tables once at the front of `.state` from the trailing `[Lc, Lf, w]` words appended
to `C.initInput`. Each operation incurs the 3-step header-loading prologue
(`C'.charge s o = K * C.charge s o + 3`). Requires `w ≤ stateWidth`, `Fits w Lc`,
`Fits C.initInput.width Lc`, `Fits C.initInput.width w`, and `Fits w (C.initInput.frontier + 3)`.
The `initTime` bound holds across all of `ℝ≥0∞` (including `⊤`), and the `(extra, build)` bounds
hold independently of `Fits`. -/
theorem elimMixed_randStateTransition (F : MixedOpFamily) {rm : ResizeMode} {r_ds : ℕ}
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
      ∀ {D : StateTransitionSpec.{u, v, z}} {w stateWidth Lc Lf : ℕ} {s₀ : D.State}
        (C : Randomized.StateTransitionImpl (capDSCode Lc Lf P) D w stateWidth s₀),
        w ≤ stateWidth → max (aMax * Lf) wMin ≤ w →
        Fits w Lc → Fits C.initInput.width Lc → Fits C.initInput.width w →
        Fits w (C.initInput.frontier + 3) →
        ∃ C' : Randomized.StateTransitionImpl P' D w stateWidth s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧
          C'.seedSlack = C.seedSlack ∧ C'.singleState = C.singleState ∧
          (∀ s, C'.spaceBound s = len Lc Lf + C.spaceBound s) ∧
          (∀ s o, C'.peakSpaceBound s o = len Lc Lf + C.peakSpaceBound s o) ∧
          C'.initFrontier = wrapInitFrontier rm (len Lc Lf) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + (build Lc Lf : ℝ≥0∞) ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o + 3) ∧
          C'.outWidth = C.outWidth ∧
          C'.initInput = appendWords C.initInput [Lc, Lf, w] ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp ∧
          HEq C'.potential (fun θ st => K * C.potential θ (dropBank (len Lc Lf) st)) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, _, L, mScr, C_bd, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_ctx rm F hε
  let K := 3 * tableStepFactor qTab nScr K₀
  refine ⟨subAuxCount qTab mScr + 6, aMax, cMax, wMin, K, C_bd,
    fun Lc Lf => 1 + tableLen rm L.B Lc Lf,
    fun Lc Lf => 1 + (hdrW qTab + L.B.extraWords Lc Lf),
    wrapInitTime rm L.B mScr 8 3,
    wrapDSCode L hmB hmS (loadInitParamsCode .input r_ds qTab mScr) 3 P,
    wrapDSCode_init_not_readsWidth L hmB hmS 3
      (loadInitParamsCode_not_readsWidth ThreeAddressSpacePort.input r_ds qTab mScr),
    wrapDSCode_op_not_readsWidth L hmB hmS _ 3, hbd,
    fun C hsw haw' hLc hLc_in hw_in hfit_in => ?_⟩
  obtain ⟨haw, hw0, hprog, hLf_le⟩ := hpar haw'
  exact ⟨DSSim.liftRand C
      (tableBankDSSim (inPad := [_, _, _]) L hmB hmS hsw haw hw0 hprog
        (initParams_triple_fits hLf_le hLc_in hw_in) (fun _ => hfit_in)
        (loadInitParamsCode_execPeak rfl hfit_in hLc ((fits_self _).of_le hLf_le)))
      (K : ℝ≥0∞) K (by simp [tableBankDSSim, K]) (by simp [tableBankDSSim, K])
      (fun h => by cases rm <;> dsimp only [tableBankDSSim, wrapInitPeak] at h <;> fits)
      (fun _ _ _ _ _ _ h _ => ⟨h.of_le (Nat.le_add_left _ _), fun _ _ => trivial⟩),
    rfl, HEq.rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, le_rfl, rfl, fun _ _ => rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩

end Cslib.DataStructure.WordRAM.FourRussians.AddressSpace
