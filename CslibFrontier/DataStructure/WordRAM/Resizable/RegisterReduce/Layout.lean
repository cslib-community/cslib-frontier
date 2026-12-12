/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Resizable.RegisterReduce
public import CslibFrontier.DataStructure.WordRAM.RegisterReduce
public import CslibFrontier.DataStructure.WordRAM.Resizable.StateTransition
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Tactic.Fits

/-!
# Compact Register Bank, Doorstep Layout, and `ResRep` Invariant

Defines the static register-bank geometry (`resPhysRegs`, `resBase`, `resInitParam`,
`resIndexedIn`, `resIndexedOut`), the doorstep state decoder (`decodeRPhys`), the physical
representation invariant (`ResRep`), the virtual/physical state constructors (`initVirtRData`,
`liftInitRData`, `entryVirtRData`, `resExitRData`), and their indexing/preservation lemmas.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resPhysRegs`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resBase`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resInitParam`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resIndexedIn`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resIndexedOut`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resInitOverhead`: compact physical
  register bank with a single persistent register `resBase` and closed-form initialization
  overhead `4 * r_ds + 13`.
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.decodeRPhys`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.ResRep`: doorstep state decoder and
  physical representation invariant.
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.initVirtRData`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.liftInitRData`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.entryVirtRData`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resExitRData`: virtual and physical state
  constructors at initialization, operation entry, and operation exit.

## Implementation notes

This module is purely static: it depends on neither `RCode` operational semantics nor `PMF`.
Virtual registers `0 .. r_ds - 1` occupy `[base + 1, base + 1 + r_ds)` behind the `1`-word
doorstep cell `mem[base] = 0`, caller memory `[0, base)` is untouched, and active suffix words
`a ≥ base` and `frontier` are shifted up by `r_ds + 1`. Modeling `ResRep` as a `Prop`-valued
structure gives named projections (`bounded`, `base_eq`, `door_eq`, `frontier_ge`) and reusable
agreement lemmas (`ResRep.of_agree`, `ResRep.decoded_regs_eq`, `ResRep.decoded_mem_eq`) shared
across the deterministic, randomized, and oblivious-sequence reductions.
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.RegisterReduce
open Cslib.WordRAM.Resizable Cslib.WordRAM.Resizable.RegisterReduce
open Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM.RegisterReduce
open Cslib.DataStructure.WordRAM.Resizable

universe v z

/-! ## Compact register bank -/

/-- Physical register count for a reduced resizable subroutine with `k_init` init parameters,
`k_in` operation input registers, and `k_out` operation output registers (`1` persistent register
`resBase` plus overlapping scratch/I/O registers `0 .. max k_init (max k_in k_out) - 1`). -/
abbrev resPhysRegs (k_init k_in k_out : ℕ) : ℕ :=
  max 3 (1 + max k_init (max k_in k_out))

/-- First scratch physical register (`0`) used by the doorstep wrappers. -/
@[expose] def res0 {k_init k_in k_out : ℕ} : Fin (resPhysRegs k_init k_in k_out) :=
  ⟨0, by simp [resPhysRegs]⟩

/-- Second scratch physical register (`1`) used by the doorstep wrappers. -/
@[expose] def res1 {k_init k_in k_out : ℕ} : Fin (resPhysRegs k_init k_in k_out) :=
  ⟨1, by simp [resPhysRegs]⟩

/-- Unique persistent physical register holding `base` (the last register index). -/
@[expose] def resBase {k_init k_in k_out : ℕ} : Fin (resPhysRegs k_init k_in k_out) :=
  ⟨resPhysRegs k_init k_in k_out - 1, by
    dsimp only [resPhysRegs]
    omega⟩

/-- The two scratch registers `res0` and `res1` are distinct. -/
theorem res0_ne_res1 {k_init k_in k_out : ℕ} :
    (res0 (k_init := k_init) (k_in := k_in) (k_out := k_out)) ≠ res1 := by
  simp [res0, res1, Fin.ext_iff]

/-- The first scratch register `res0` is distinct from `resBase`. -/
theorem res0_ne_resBase {k_init k_in k_out : ℕ} :
    (res0 (k_init := k_init) (k_in := k_in) (k_out := k_out)) ≠ resBase := by
  simp only [res0, resBase, ne_eq, Fin.ext_iff, resPhysRegs]
  omega

/-- The second scratch register `res1` is distinct from `resBase`. -/
theorem res1_ne_resBase {k_init k_in k_out : ℕ} :
    (res1 (k_init := k_init) (k_in := k_in) (k_out := k_out)) ≠ resBase := by
  simp only [res1, resBase, ne_eq, Fin.ext_iff, resPhysRegs]
  omega

/-- Physical register embedding for the `k_init` initialization parameters (`0 .. k_init - 1`). -/
@[expose] def resInitParam {k_init k_in k_out : ℕ} :
    Fin k_init ↪ Fin (resPhysRegs k_init k_in k_out) where
  toFun j := ⟨j.val, by
    dsimp only [resPhysRegs]
    omega⟩
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Every initialization parameter register is distinct from `resBase`. -/
theorem resInitParam_ne_resBase {k_init k_in k_out : ℕ} (j : Fin k_init) :
    resInitParam (k_in := k_in) (k_out := k_out) j ≠ resBase := by
  intro h
  have hv : j.val = resPhysRegs k_init k_in k_out - 1 := congrArg Fin.val h
  dsimp only [resPhysRegs] at hv
  omega

/-- Pairs mapping physical registers `0 .. inRegs.length - 1` to the virtual inputs in `inRegs`. -/
@[expose] def resIndexedIn {r_ds : ℕ} (k_init k_out : ℕ) (inRegs : List (Fin r_ds)) :
    List (Fin (resPhysRegs k_init inRegs.length k_out) × Fin r_ds) :=
  (List.finRange inRegs.length).map fun i =>
    (⟨i.val, by
      dsimp only [resPhysRegs]
      omega⟩, inRegs.get i)

/-- Pairs mapping virtual outputs in `outRegs` to physical registers `0 .. outRegs.length - 1`. -/
@[expose] def resIndexedOut {r_ds : ℕ} (k_init k_in : ℕ) (outRegs : List (Fin r_ds)) :
    List (Fin r_ds × Fin (resPhysRegs k_init k_in outRegs.length)) :=
  (List.finRange outRegs.length).map fun i =>
    (outRegs.get i, ⟨i.val, by
      dsimp only [resPhysRegs]
      omega⟩)

/-- Exact deterministic step count executed by the initialization prologue (`4 * r_ds + 13`). -/
abbrev resInitOverhead (r_ds : ℕ) : ℕ :=
  4 * r_ds + 13

/-! ## Doorstep decoding and `ResRep` invariant -/

/-- Decode a virtual `RData r_ds` from the doorstep layout (`off = 1, slots = r_ds + 1`). -/
@[expose] def decodeRPhys {r_phys : ℕ} (base r_ds : ℕ) (z : RData r_phys) : RData r_ds where
  regs := (decodePhys base r_ds z.toData).regs
  mem := (decodePhys base r_ds z.toData).mem
  frontier := z.frontier - (r_ds + 1)

section ResRepDef

variable {r_phys : ℕ}

/-- Canonical physical representation invariant on `RData r_phys` for the doorstep layout
(`off = 1, slots = r_ds + 1`). -/
structure ResRep (base r_ds : ℕ) (pBase : Fin r_phys) (w : ℕ) (z : RData r_phys) : Prop where
  /-- The physical machine state is `w`-bounded with zeroed memory above its frontier. -/
  bounded : z.Bounded w
  /-- The persistent base register holds `base`. -/
  base_eq : z.regs pBase = base
  /-- The doorstep cell `mem[base]` is restored to `0`. -/
  door_eq : z.mem base = 0
  /-- The hardware frontier covers at least the doorstep and `r_ds` parked register slots. -/
  frontier_ge : r_ds + 1 ≤ z.frontier

end ResRepDef

namespace ResRep

section

variable {r_phys w base r_ds : ℕ} {pBase : Fin r_phys} {z z' : RData r_phys}

/-- If the decoded virtual frontier is at least `base`, the physical frontier is at least
`base + (r_ds + 1)`. -/
theorem base_add_slots_le (hr : ResRep base r_ds pBase w z)
    (hlo : base ≤ (decodeRPhys base r_ds z).frontier) :
    base + (r_ds + 1) ≤ z.frontier := by
  have hge := hr.frontier_ge
  simp only [decodeRPhys] at hlo
  omega

/-- Transport resting frontier bounds from `decodeRPhys base r_ds z` to `z`, shifting the upper
bound by `+ (r_ds + 1)`. -/
theorem frontier_le {bound : ℕ} (hr : ResRep base r_ds pBase w z)
    (hlo : base ≤ (decodeRPhys base r_ds z).frontier)
    (hhi : (decodeRPhys base r_ds z).frontier ≤ base + bound) :
    base ≤ z.frontier ∧ z.frontier ≤ base + (bound + (r_ds + 1)) ∧ z.regs pBase = base := by
  have hge := hr.frontier_ge
  simp only [decodeRPhys] at hlo hhi
  exact ⟨by omega, by omega, hr.base_eq⟩

/-- Decoding a bounded physical state whose frontier covers `[base, base + r_ds + 1)` yields a
`w`-bounded virtual state. -/
theorem decodeRPhys_bounded (hz : z.Bounded w) (hge : base + (r_ds + 1) ≤ z.frontier) :
    (decodeRPhys base r_ds z).Bounded w := by
  refine ⟨decodePhys_bounded hz.1, hz.frontier_fits.of_le (Nat.sub_le _ _), fun a ha => ?_⟩
  simp only [decodeRPhys, decodePhys] at ha ⊢
  rw [shiftAddr_ge (by omega)]
  exact hz.zero_above (by omega)

/-- `ResRep` is preserved across any bounded state `z'` agreeing with `z` on `pBase`, `frontier`,
and live memory `[base, z.frontier)`. -/
theorem of_agree (hr : ResRep base r_ds pBase w z)
    (hlo : base ≤ (decodeRPhys base r_ds z).frontier)
    (hreg : z'.regs pBase = z.regs pBase) (hfr : z'.frontier = z.frontier)
    (hmem : ∀ a, base ≤ a → a < z.frontier → z'.mem a = z.mem a) (hb' : z'.Bounded w) :
    ResRep base r_ds pBase w z' := by
  have hge := hr.base_add_slots_le hlo
  exact ⟨hb', hreg.trans hr.base_eq, (hmem base le_rfl (by omega)).trans hr.door_eq,
    hfr ▸ hr.frontier_ge⟩

/-- Agreement on `[base, z.frontier)` implies agreement on decoded virtual registers. -/
theorem decoded_regs_eq (hr : ResRep base r_ds pBase w z)
    (hlo : base ≤ (decodeRPhys base r_ds z).frontier)
    (hmem : ∀ a, base ≤ a → a < z.frontier → z'.mem a = z.mem a) (i : Fin r_ds) :
    (decodeRPhys base r_ds z').regs i = (decodeRPhys base r_ds z).regs i := by
  have hge := hr.base_add_slots_le hlo
  exact hmem (base + 1 + i.val) (by omega) (by omega)

/-- Agreement on `frontier` implies agreement on the decoded virtual frontier. -/
theorem decoded_frontier_eq (hfr : z'.frontier = z.frontier) :
    (decodeRPhys base r_ds z').frontier = (decodeRPhys base r_ds z).frontier := by
  simp [decodeRPhys, hfr]

/-- Agreement on `[base, z.frontier)` implies agreement on decoded virtual memory in
`[base, (decodeRPhys base r_ds z).frontier)`. -/
theorem decoded_mem_eq (hr : ResRep base r_ds pBase w z)
    (hlo : base ≤ (decodeRPhys base r_ds z).frontier)
    (hmem : ∀ a, base ≤ a → a < z.frontier → z'.mem a = z.mem a)
    {a : ℕ} (ha1 : base ≤ a) (ha2 : a < (decodeRPhys base r_ds z).frontier) :
    (decodeRPhys base r_ds z').mem a = (decodeRPhys base r_ds z).mem a := by
  have hge := hr.base_add_slots_le hlo
  simp only [decodeRPhys, decodePhys] at ha2 ⊢
  rw [shiftAddr_ge ha1]
  exact hmem (a + (r_ds + 1)) (by omega) (by omega)

end

end ResRep

/-! ## Virtual and physical state constructors -/

/-- Virtual initial state constructed before executing `P.initCode`: each initialization parameter
register `P.initParams j` holds `params j`, all other virtual registers hold `0`, and `frontier`
is `base`. -/
@[expose] def initVirtRData {B : Basis} {r_ds k_init : ℕ} (P : SubroutineCode B r_ds k_init)
    (base : ℕ) (params : Fin k_init → ℕ) (mem : ℕ → ℕ) : RData r_ds where
  regs v := match (List.finRange k_init).find? (fun j => decide (P.initParams j = v)) with
    | some j => params j
    | none => 0
  mem := mem
  frontier := base

/-- Finding `P.initParams j` in `List.finRange k_init` uniquely returns `some j`. -/
theorem find?_initParams {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init) (j : Fin k_init) :
    (List.finRange k_init).find? (fun i => decide (P.initParams i = P.initParams j)) = some j :=
  List.find?_eq_some_of_nodup_map ((List.nodup_finRange k_init).map P.initParams.injective)
    (List.mem_finRange j)

/-- `initVirtRData` places each initialization parameter `params j` in `P.initParams j`. -/
theorem initVirtRData_params {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init) (base : ℕ) (params : Fin k_init → ℕ) (mem : ℕ → ℕ)
    (j : Fin k_init) : (initVirtRData P base params mem).regs (P.initParams j) = params j := by
  simp only [initVirtRData, find?_initParams]

/-- `initVirtRData` is `w`-bounded whenever the physical initial state `x₀` is `w`-bounded with
frontier `base` and matching parameter registers. -/
theorem initVirtRData_bounded {B : Basis} {r_ds k_init k_in k_out w base : ℕ}
    (P : SubroutineCode B r_ds k_init) (params : Fin k_init → ℕ)
    {x₀ : RData (resPhysRegs k_init k_in k_out)} (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (resInitParam j) = params j) :
    (initVirtRData P base params x₀.mem).Bounded w := by
  refine ⟨⟨fun v => ?_, fun a => hx₀.mem_fits a⟩, hfr₀ ▸ hx₀.frontier_fits,
    fun a ha => hx₀.zero_above (hfr₀ ▸ ha)⟩
  dsimp only [initVirtRData, RData.toData_regs]
  cases (List.finRange k_init).find? (fun j => decide (P.initParams j = v)) with
  | none => exact fits_zero w
  | some j =>
    dsimp only
    rw [← hpar j]
    exact hx₀.regs_fits _

/-- Physical state obtained after running the compiled initialization routine from initial
registers `initRegs` and virtual post-initialization state `y`. -/
@[expose] def liftInitRData {r_ds k_init k_in k_out : ℕ} (base : ℕ)
    (initRegs : Fin (resPhysRegs k_init k_in k_out) → ℕ) (y : RData r_ds) :
    RData (resPhysRegs k_init k_in k_out) :=
  ⟨clearCoreRegs res0 res1 (Function.update initRegs resBase base),
    embMem base 1 (r_ds + 1) 0 y.toData, y.frontier + (r_ds + 1)⟩

/-- Decoding `liftInitRData` recovers the virtual state `y`. -/
@[simp] theorem decodeRPhys_liftInitRData {r_ds k_init k_in k_out : ℕ} (base : ℕ)
    (initRegs : Fin (resPhysRegs k_init k_in k_out) → ℕ) (y : RData r_ds) :
    decodeRPhys base r_ds (liftInitRData base initRegs y) = y := by
  have hd := decodePhys_embMem base 0
    (clearCoreRegs res0 res1 (Function.update initRegs
      (resBase (k_init := k_init) (k_in := k_in) (k_out := k_out)) base)) y.toData
  exact RData.ext (congrArg Data.regs hd) (congrArg Data.mem hd) (Nat.add_sub_cancel _ _)

/-- Below `base`, `liftInitRData` preserves caller memory verbatim. -/
theorem liftInitRData_mem_lt {r_ds k_init k_in k_out : ℕ} (base : ℕ)
    (initRegs : Fin (resPhysRegs k_init k_in k_out) → ℕ) (y : RData r_ds)
    {addr : ℕ} (hlt : addr < base) :
    (liftInitRData base initRegs y).mem addr = y.mem addr :=
  embMem_eq_of_lt base 1 (r_ds + 1) 0 y.toData hlt

private theorem liftInitRData_bounded {r_ds k_init k_in k_out w base : ℕ}
    {x₀ : RData (resPhysRegs k_init k_in k_out)} (hx₀ : x₀.Bounded w) {y : RData r_ds}
    (hyb : y.Bounded w) (hylo : base ≤ y.frontier) (hfit : Fits w (y.frontier + (r_ds + 1))) :
    (liftInitRData base x₀.regs y).Bounded w := by
  refine ⟨⟨fun q => ?_, (emb_bounded (by fits) (fits_zero w) hyb.1).2⟩, hfit,
    fun a ha => ?_⟩
  · by_cases h1 : q = res1
    · subst h1
      simp [liftInitRData, clearCoreRegs]
    · by_cases h0 : q = res0
      · subst h0
        simp [liftInitRData, clearCoreRegs, h1]
      · by_cases hb : q = resBase
        · subst hb
          have hrb : (liftInitRData base x₀.regs y).regs resBase = base := by
            simp [liftInitRData, clearCoreRegs, res1_ne_resBase.symm, res0_ne_resBase.symm]
          change Fits w ((liftInitRData base x₀.regs y).regs resBase)
          rw [hrb]
          fits
        · simp [liftInitRData, clearCoreRegs, h1, h0, hb, hx₀.regs_fits q]
  · simp only [liftInitRData, embMem, memInsert] at ha ⊢
    have h1 : ¬a < base := by omega
    have h2 : ¬a < base + (r_ds + 1) := by omega
    simp only [h1, h2, ↓reduceIte]
    exact hyb.zero_above (by omega)

/-- `liftInitRData` establishes `ResRep` whenever `x₀` and `y` are `w`-bounded with `y.frontier`
in `[base, 2 ^ w - (r_ds + 1))`. -/
theorem liftInitRData_resRep {r_ds k_init k_in k_out w base : ℕ}
    {x₀ : RData (resPhysRegs k_init k_in k_out)} (hx₀ : x₀.Bounded w) {y : RData r_ds}
    (hyb : y.Bounded w) (hylo : base ≤ y.frontier) (hfit : Fits w (y.frontier + (r_ds + 1))) :
    ResRep base r_ds resBase w (liftInitRData base x₀.regs y) :=
  ⟨liftInitRData_bounded hx₀ hyb hylo hfit,
    by simp [liftInitRData, clearCoreRegs, res1_ne_resBase.symm, res0_ne_resBase.symm],
    embMem_door (by omega) (by omega) _, Nat.le_add_left _ _⟩

/-- Physical state produced upon exiting `reduceResizableSubroutineCode.code` from entry
registers `initRegs` and virtual post-operation state `y`. -/
@[expose] def resExitRData {r_ds : ℕ} (k_init k_in : ℕ) (base : ℕ) (outRegs : List (Fin r_ds))
    (initRegs : Fin (resPhysRegs k_init k_in outRegs.length) → ℕ) (y : RData r_ds) :
    RData (resPhysRegs k_init k_in outRegs.length) where
  regs := (exitData base res0 res1 (resIndexedOut k_init k_in outRegs) initRegs y.toData).regs
  mem := (exitData base res0 res1 (resIndexedOut k_init k_in outRegs) initRegs y.toData).mem
  frontier := y.frontier + (r_ds + 1)

/-- Decoding `resExitRData` recovers the virtual state `y`. -/
@[simp] theorem decodeRPhys_resExitRData {r_ds : ℕ} (k_init k_in : ℕ) (base : ℕ)
    (outRegs : List (Fin r_ds))
    (initRegs : Fin (resPhysRegs k_init k_in outRegs.length) → ℕ) (y : RData r_ds) :
    decodeRPhys base r_ds (resExitRData k_init k_in base outRegs initRegs y) = y := by
  have hd :=
    decodePhys_exitData base res0 res1 (resIndexedOut k_init k_in outRegs) initRegs y.toData
  exact RData.ext (congrArg Data.regs hd) (congrArg Data.mem hd) (Nat.add_sub_cancel _ _)

/-- The frontier of `resExitRData` shifts `y.frontier` by `+ (r_ds + 1)`. -/
@[simp] theorem resExitRData_frontier {r_ds : ℕ} (k_init k_in : ℕ) (base : ℕ)
    (outRegs : List (Fin r_ds))
    (initRegs : Fin (resPhysRegs k_init k_in outRegs.length) → ℕ) (y : RData r_ds) :
    (resExitRData k_init k_in base outRegs initRegs y).frontier = y.frontier + (r_ds + 1) := rfl

/-- Below `base`, `resExitRData` preserves caller memory verbatim. -/
theorem resExitRData_mem_lt {r_ds : ℕ} (k_init k_in : ℕ) (base : ℕ) (outRegs : List (Fin r_ds))
    (initRegs : Fin (resPhysRegs k_init k_in outRegs.length) → ℕ) (y : RData r_ds)
    {addr : ℕ} (hlt : addr < base) :
    (resExitRData k_init k_in base outRegs initRegs y).mem addr = y.mem addr :=
  embMem_eq_of_lt base 1 (r_ds + 1) 0 y.toData hlt

/-- Virtual state presented to `P.code` after `parkPairs` copies operation inputs from `z.regs`
into the decoded virtual registers. -/
@[expose] def entryVirtRData {r_ds r_phys : ℕ} (base : ℕ) (inPairs : List (Fin r_phys × Fin r_ds))
    (z : RData r_phys) : RData r_ds :=
  let x := decodeRPhys base r_ds z
  ⟨(updateVirtRegs inPairs z.regs x.toData).regs, x.mem, x.frontier⟩

/-- Below `base`, `entryVirtRData` agrees with physical memory `z.mem`. -/
theorem entryVirtRData_mem_lt {r_ds r_phys : ℕ} (base : ℕ)
    (inPairs : List (Fin r_phys × Fin r_ds)) (z : RData r_phys) {addr : ℕ} (hlt : addr < base) :
    (entryVirtRData base inPairs z).mem addr = z.mem addr := by
  simp [entryVirtRData, decodeRPhys, decodePhys, shiftAddr_lt hlt]

/-- `entryVirtRData` is `w`-bounded whenever both `z` and `decodeRPhys base r_ds z` are
`w`-bounded. -/
theorem entryVirtRData_bounded {r_ds r_phys w : ℕ} (base : ℕ)
    (inPairs : List (Fin r_phys × Fin r_ds)) {z : RData r_phys}
    (hz : z.Bounded w) (hx : (decodeRPhys base r_ds z).Bounded w) :
    (entryVirtRData base inPairs z).Bounded w := by
  refine ⟨⟨fun i => ?_, fun a => hx.mem_fits a⟩, hx.frontier_fits, fun a ha => hx.zero_above ha⟩
  dsimp only [entryVirtRData, updateVirtRegs, RData.toData_regs]
  cases inPairs.find? (fun p => decide (p.2 = i)) with
  | none => exact hx.regs_fits i
  | some p => exact hz.regs_fits p.1

/-! ## Indexing lemmas for `resIndexedIn` and `resIndexedOut` -/

section Indexing

variable {r_ds k_init k_in k_out : ℕ}

/-- Distinct input register lists induce consistent physical register values on `resIndexedIn`. -/
theorem resIndexedIn_agree (inRegs : List (Fin r_ds)) (hin_nd : inRegs.Nodup)
    (regs : Fin (resPhysRegs k_init inRegs.length k_out) → ℕ) :
    ∀ q₁ ∈ resIndexedIn k_init k_out inRegs, ∀ q₂ ∈ resIndexedIn k_init k_out inRegs,
      q₁.2 = q₂.2 → regs q₁.1 = regs q₂.1 := by
  intro q₁ hq₁ q₂ hq₂ heq
  obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hq₁
  obtain ⟨i₂, _, rfl⟩ := List.mem_map.mp hq₂
  cases (List.nodup_iff_injective_get.mp hin_nd) heq
  rfl

private theorem resIndexedOut_snd_nodup (outRegs : List (Fin r_ds)) :
    ((resIndexedOut k_init k_in outRegs).map Prod.snd).Nodup := by
  rw [resIndexedOut, List.map_map]
  exact (List.nodup_finRange _).map fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)

/-- No output register index in `resIndexedOut` collides with `resBase`. -/
theorem resIndexedOut_ne_base (outRegs : List (Fin r_ds)) :
    ∀ p ∈ resIndexedOut k_init k_in outRegs,
      p.2 ≠ resBase (k_init := k_init) (k_in := k_in) (k_out := outRegs.length) := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  simp only [resBase, ne_eq, Fin.ext_iff, resPhysRegs]
  omega

/-- The physical register indices in `resIndexedIn` are pairwise distinct. -/
theorem resIndexedIn_fst_nodup (inRegs : List (Fin r_ds)) :
    ((resIndexedIn k_init k_out inRegs).map Prod.fst).Nodup := by
  rw [resIndexedIn, List.map_map]
  exact (List.nodup_finRange _).map fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)

private theorem resIndexedIn_snd_nodup {inRegs : List (Fin r_ds)} (hnd : inRegs.Nodup) :
    ((resIndexedIn k_init k_out inRegs).map Prod.snd).Nodup := by
  have heq : (resIndexedIn k_init k_out inRegs).map Prod.snd = inRegs := by
    apply List.ext_getElem <;> simp [resIndexedIn]
  rwa [heq]

/-- No input register index in `resIndexedIn` collides with `resBase`. -/
theorem resIndexedIn_ne_base (inRegs : List (Fin r_ds)) :
    ∀ p ∈ resIndexedIn k_init k_out inRegs,
      p.1 ≠ resBase (k_init := k_init) (k_in := inRegs.length) (k_out := k_out) := by
  rintro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  simp only [resBase, ne_eq, Fin.ext_iff, resPhysRegs]
  omega

/-- If every register in `inRegs` is a virtual input, so is every second component of
`resIndexedIn`. -/
theorem resIndexedIn_only {B : Basis} (P : SubroutineCode B r_ds k_init)
    (inRegs : List (Fin r_ds)) (hin_only : ∀ v ∈ inRegs, P.input v = true) :
    ∀ p ∈ resIndexedIn k_init k_out inRegs, P.input p.2 = true := by
  rintro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact hin_only _ (List.get_mem inRegs i)

/-- Coverage of `inRegs` transfers to coverage of `resIndexedIn`. -/
theorem resIndexedIn_cov {Op : Type v} (inRegs : List (Fin r_ds))
    {encode : Op → Fin r_ds → ℕ} {argMatch : Op → (Fin r_ds → ℕ) → Prop} {o : Op}
    (hcov : ∀ rv : Fin r_ds → ℕ, (∀ v ∈ inRegs, rv v = encode o v) → argMatch o rv) :
    ∀ rv : Fin r_ds → ℕ, (∀ p ∈ resIndexedIn k_init k_out inRegs, rv p.2 = encode o p.2) →
      argMatch o rv := fun rv hrv =>
  hcov rv fun _ hv =>
    let ⟨i, hi⟩ := List.mem_iff_get.mp hv
    hi ▸ hrv _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem resIndexedOut_cov {Op : Type v} {Result : Op → Type z}
    (outRegs : List (Fin r_ds)) {decode : (o : Op) → (Fin r_ds → ℕ) → Option (Result o)}
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → decode o r₁ = decode o r₂) :
    ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ p ∈ resIndexedOut k_init k_in outRegs, r₁ p.1 = r₂ p.1) →
        decode o r₁ = decode o r₂ := fun o r₁ r₂ h =>
  hout_cov o r₁ r₂ fun _ hv =>
    let ⟨i, hi⟩ := List.mem_iff_get.mp hv
    hi ▸ h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- `entryVirtRData` preserves all persistent (non-input) virtual registers of `P`. -/
theorem entryVirtRData_persistent {B : Basis} (P : SubroutineCode B r_ds k_init) (base : ℕ)
    (inRegs : List (Fin r_ds)) (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (z : RData (resPhysRegs k_init inRegs.length k_out)) :
    ∀ i, P.input i = false →
      (entryVirtRData base (resIndexedIn k_init k_out inRegs) z).regs i =
        (decodeRPhys base r_ds z).regs i := fun _ hi =>
  updateVirtRegs_of_not_input (resIndexedIn_only P inRegs hin_only) z.regs _ hi

/-- Physical `argMatchPhys` transfers to virtual `argMatch` on `entryVirtRData`. -/
theorem entryVirtRData_argMatch {Op : Type v} (base : ℕ) (inRegs : List (Fin r_ds))
    (hin_nd : inRegs.Nodup) {argMatch : Op → (Fin r_ds → ℕ) → Prop} {o : Op}
    {z : RData (resPhysRegs k_init inRegs.length k_out)}
    (harg : argMatchPhys (resIndexedIn k_init k_out inRegs) argMatch o z.regs) :
    argMatch o (entryVirtRData base (resIndexedIn k_init k_out inRegs) z).regs :=
  updateVirtRegs_argMatch harg (resIndexedIn_snd_nodup hin_nd) (decodeRPhys base r_ds z).toData

/-- `resExitRData` establishes `ResRep` whenever `y` is bounded with frontier in
`[base, 2 ^ w - (r_ds + 1))`. -/
theorem resExitRData_resRep {w base : ℕ} (outRegs : List (Fin r_ds))
    {initRegs : Fin (resPhysRegs k_init k_in outRegs.length) → ℕ}
    (hr : ∀ q, Fits w (initRegs q)) (hb : initRegs resBase = base)
    {y : RData r_ds} (hyb : y.Bounded w) (hylo : base ≤ y.frontier)
    (hyhi : Fits w (y.frontier + (r_ds + 1))) :
    ResRep base r_ds resBase w (resExitRData k_init k_in base outRegs initRegs y) := by
  refine ⟨⟨exitData_bounded base res0 res1 (by fits)
        (resIndexedOut k_init k_in outRegs) hr hyb.1,
      hyhi, fun a ha => ?_⟩,
    exitData_base res0_ne_resBase res1_ne_resBase (resIndexedOut k_init k_in outRegs)
      (resIndexedOut_ne_base outRegs) hb y.toData,
    exitData_door base res0 res1 (resIndexedOut k_init k_in outRegs) initRegs y.toData,
    Nat.le_add_left _ _⟩
  simp only [resExitRData, exitData, embMem, memInsert] at ha ⊢
  have h1 : ¬a < base := by omega
  have h2 : ¬a < base + (r_ds + 1) := by omega
  simp only [h1, h2, ↓reduceIte]
  exact hyb.zero_above (by omega)

/-- Physical output decoding on `resExitRData` agrees with virtual decoding on `y`. -/
theorem decodeOutPhys_resExitRData {Op : Type v} {Result : Op → Type z}
    (base : ℕ) (outRegs : List (Fin r_ds))
    {decode : (o : Op) → (Fin r_ds → ℕ) → Option (Result o)}
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → decode o r₁ = decode o r₂)
    (initRegs : Fin (resPhysRegs k_init k_in outRegs.length) → ℕ) (o : Op) (y : RData r_ds) :
    decodeOutPhys (resIndexedOut k_init k_in outRegs) decode o
      (resExitRData k_init k_in base outRegs initRegs y).regs = decode o y.regs :=
  decodeOutPhys_exitData (resIndexedOut_snd_nodup outRegs) (resIndexedOut_cov outRegs hout_cov)
    base initRegs o y.toData

end Indexing

end Cslib.DataStructure.WordRAM.Resizable.RegisterReduce
