/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Defs
public import CslibFrontier.Computability.WordRAM.FourRussians.Table
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand
public import CslibFrontier.Computability.WordRAM.FourRussians.Compile.Emitter
public import CslibFrontier.Computability.WordRAM.FourRussians.Compile.Unshifted
public import CslibFrontier.Computability.WordRAM.FourRussians.Compile.Reloc
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Extended Word RAM, Certified Table Banks, and Relocated Lowering

Umbrella module re-exporting `Compile.Emitter`, `Compile.Unshifted`, and `Compile.Reloc`,
together with the resizable relocated lowering theorems (`relocEmbR`,
`compileRCodeReloc_demonicExec`, `compileRCodeReloc_execRCodeDist`).

## Main definitions

* `Cslib.WordRAM.FourRussians.relocEmbR`: resizable relocated machine-state embedding.

## Main results

* `Cslib.WordRAM.FourRussians.compileRCodeReloc_demonicExec`,
  `Cslib.WordRAM.FourRussians.compileRCodeReloc_execRCodeDist`: resizable relocated compilation.
* `Cslib.WordRAM.FourRussians.relocEmbR_regs_natAdd`: public `Fin.natAdd` register characterization
  for `relocEmbR`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.Resizable
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Probability
open scoped ENNReal

/-! ## §5. Relocated Resizable Lowering (`relocEmbR`) -/

/-- Relocated resizable machine-state embedding inserting read-only table memory at `[0, len)`
and shifting virtual frontier `z.frontier` to `z.frontier + len`. -/
def relocEmbR {S : StorageBackend} {q r : ℕ} (E : LookupEmitter S)
    (bank : TableBank S q) (len : ℕ) (tabMem : ℕ → ℕ) (z : RData r) :
    RData (r + (4 * q + 3 + max 1 E.nScr)) :=
  { regs := (relocEmb E bank 0 len tabMem z.toData).regs
    mem := (relocEmb E bank 0 len tabMem z.toData).mem
    frontier := shiftAddr 0 len z.frontier }

/-- `relocEmbR` preserves original client registers at `Fin.castAdd`. -/
@[simp] theorem relocEmbR_regs_castAdd {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (len : ℕ) (tabMem : ℕ → ℕ) (z : RData r) (i : Fin r) :
    (relocEmbR E bank len tabMem z).regs (Fin.castAdd (4 * q + 3 + max 1 E.nScr) i) =
      z.regs i :=
  relocEmb_regs_castAdd E bank 0 len tabMem z.toData i

/-- `relocEmbR` stores `bank.env`, `[0, len]`, and zeroed scratch at `Fin.natAdd`. -/
@[simp] theorem relocEmbR_regs_natAdd {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (len : ℕ) (tabMem : ℕ → ℕ) (z : RData r)
    (u : Fin (4 * q + 3 + max 1 E.nScr)) :
    (relocEmbR E bank len tabMem z).regs (Fin.natAdd r u) =
      Fin.append (Fin.append bank.env ![0, len]) (fun _ => 0) u :=
  relocEmb_regs_natAdd E bank 0 len tabMem z.toData u

/-- `relocEmbR` inserts `tabMem` over `[0, len)` into memory. -/
@[simp] theorem relocEmbR_mem {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (len : ℕ) (tabMem : ℕ → ℕ) (z : RData r) :
    (relocEmbR E bank len tabMem z).mem = memInsert 0 len tabMem z.mem := by
  simp [relocEmbR]

/-- `relocEmbR` shifts the virtual frontier to `z.frontier + len`. -/
@[simp] theorem relocEmbR_frontier {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (len : ℕ) (tabMem : ℕ → ℕ) (z : RData r) :
    (relocEmbR E bank len tabMem z).frontier = z.frontier + len := by
  simp [relocEmbR, shiftAddr_ge]

private theorem relocEmbR_set {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (len : ℕ) (tabMem : ℕ → ℕ) (z : RData r) (d : Fin r) (v : ℕ) :
    (relocEmbR E bank len tabMem z).set (Fin.castAdd (4 * q + 3 + max 1 E.nScr) d) v =
      relocEmbR E bank len tabMem (z.set d v) :=
  RData.ext (congrArg Data.regs (relocEmb_set E bank 0 len tabMem z.toData d v)) rfl rfl

private theorem tableBank_region_lt {S : StorageBackend} {q w len : ℕ}
    {bank : TableBank S q} (hok : bank.Ok w) (hle : bank.tableEnd ≤ len) :
    ∀ a ∈ bank.region, a < len := fun a ha => by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  exact lt_of_lt_of_le hi.2 ((hok.2 i).2.1.2.2.trans hle)

private theorem reloc_op_rdemonic {S : StorageBackend} (E : LookupEmitter S) {q r w L_peak : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a < len, Fits w (tabMem a)) (hle : bank.tableEnd ≤ len)
    (hfit_end : Fits w len) (hfit_peak : Fits w (L_peak + len))
    {o : Op (extendBitOps .standard ops caps?) r} {z y : RData r}
    (hz_fr : z.frontier ≤ L_peak) (hz : z.Bounded w) (ho : evalResizable w o z = some y) :
    y.Bounded w ∧ RDemonicExec w (L_peak + len)
      (RCode.ofCode (compileCustomOpReloc E q o)) (relocEmbR E bank len tabMem z)
      (max 5 (E.cost + max 1 E.nScr)) (· = relocEmbR E bank len tabMem y) := by
  obtain ⟨hb, he_op, hy_fr⟩ := evalResizable_eq_some ho
  have hfr_z : (relocEmbR E bank len tabMem z).frontier = z.frontier + len :=
    relocEmbR_frontier E bank len tabMem z
  have hfr_peak : (relocEmbR E bank len tabMem z).frontier ≤ L_peak + len := by omega
  have hstep := (reloc_op_execBounded (L := z.frontier) (L' := z.frontier + len)
    E bank hops hcaps hok tabMem hrep
    (fun a _ ha => htab_bd a (by simpa only [zero_add] using ha)) (hle.trans (Nat.le_add_left _ _))
    (fun a ha => ⟨Nat.zero_le a, by simpa only [zero_add] using tableBank_region_lt hok hle a ha⟩)
    (fits_zero w) hfit_end le_rfl
    ((Nat.add_le_add_right hz_fr len).trans_lt hfit_peak) hz.1 hb he_op).2
  have heq : RData.mk (relocEmb E bank 0 len tabMem y.toData).regs
      (relocEmb E bank 0 len tabMem y.toData).mem (relocEmbR E bank len tabMem z).frontier =
      relocEmbR E bank len tabMem y :=
    RData.ext rfl rfl (by simp only [relocEmbR_frontier, hy_fr])
  exact ⟨hz.evalResizable ho, heq ▸ RDemonicExec.of_execBounded hfr_peak le_rfl (hfr_z ▸ hstep)⟩

private theorem reloc_grow_rdemonic {S : StorageBackend} (E : LookupEmitter S) {q r w L_peak : ℕ}
    (bank : TableBank S q) {len : ℕ} (tabMem : ℕ → ℕ)
    (hfit_peak : Fits w (L_peak + len)) (dst : Fin r) (z : RData r)
    (hz_fr : z.frontier + 1 ≤ L_peak) (hfit : Fits w (z.frontier + 1)) (hz : z.Bounded w) :
    let lift := Fin.castAdd (4 * q + 3 + max 1 E.nScr)
    let rLen : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))
    RDemonicExec w (L_peak + len)
      (.seq (.grow (lift dst)) (.op (Op.bin .sub (lift dst) (lift dst) rLen)))
      (relocEmbR E bank len tabMem z) (max 5 (E.cost + max 1 E.nScr)) fun y' =>
        ∃ mem₀, DemonicGrow w z.frontier 1 z.mem mem₀ ∧
          y' = relocEmbR E bank len tabMem ⟨Function.update z.regs dst z.frontier, mem₀,
            z.frontier + 1⟩ ∧
          (⟨Function.update z.regs dst z.frontier, mem₀, z.frontier + 1⟩ : RData r).Bounded w := by
  intro lift rLen
  have hfr' : (relocEmbR E bank len tabMem z).frontier + 1 ≤ L_peak + len := by
    simp only [relocEmbR_frontier]
    omega
  have hfit' : Fits w ((relocEmbR E bank len tabMem z).frontier + 1) :=
    lt_of_le_of_lt hfr' hfit_peak
  have hstep : RDemonicExec w (L_peak + len)
      (.seq (.grow (lift dst)) (.op (Op.bin .sub (lift dst) (lift dst) rLen)))
      (relocEmbR E bank len tabMem z) (1 + 1) fun y' =>
        ∃ mem₀, DemonicGrow w z.frontier 1 z.mem mem₀ ∧
          y' = relocEmbR E bank len tabMem ⟨Function.update z.regs dst z.frontier, mem₀,
            z.frontier + 1⟩ ∧
          (⟨Function.update z.regs dst z.frontier, mem₀, z.frontier + 1⟩ : RData r).Bounded w := by
    refine RDemonicExec.seq (Q := fun y' => ∃ mem₀, DemonicGrow w z.frontier 1 z.mem mem₀ ∧
        y' = RData.mk (Function.update (relocEmbR E bank len tabMem z).regs (lift dst)
            (relocEmbR E bank len tabMem z).frontier) (memInsert 0 len tabMem mem₀)
            ((relocEmbR E bank len tabMem z).frontier + 1) ∧
        (⟨Function.update z.regs dst z.frontier, mem₀, z.frontier + 1⟩ : RData r).Bounded w)
      (.grow hfr' hfit' fun mem' hm' => ?_) fun s' hs' => ?_
    · obtain ⟨mem₀, hm₀, heq⟩ := demonicGrow_memInsert (Nat.zero_le _)
        (by simpa [relocEmbR, relocEmb] using hm')
      exact ⟨mem₀, hm₀, RData.ext rfl heq.symm rfl, hz.grow hfit hm₀⟩
    · rcases hs' with ⟨mem₀, hm₀, rfl, hbd⟩
      have hrlen : Function.update (relocEmbR E bank len tabMem z).regs (lift dst)
          (z.frontier + len) rLen = len := by
        rw [Function.update_of_ne (Fin.castAdd_ne_natAdd _ _).symm]
        simp
      have hzf : Fits w z.frontier := lt_of_lt_of_le (Nat.lt_succ_self _) hfit.le
      refine .op (by
          simp only [relocEmbR_frontier]
          omega)
        (by
          simp [evalResizable, Op.bin, StandardOp.eval, BinOp.eval, Bind.bind, Option.bind,
            Function.update_self, hrlen, RData.put, hzf]
          rfl) ?_
      have heq_sub :
          (RData.mk (Function.update (relocEmbR E bank len tabMem z).regs (lift dst)
              (z.frontier + len)) (memInsert 0 len tabMem mem₀) (z.frontier + len + 1)).set
            (lift dst) z.frontier =
            relocEmbR E bank len tabMem
              ⟨Function.update z.regs dst z.frontier, mem₀, z.frontier + 1⟩ := by
        rw [show (RData.mk (Function.update (relocEmbR E bank len tabMem z).regs (lift dst)
              (z.frontier + len)) (memInsert 0 len tabMem mem₀) (z.frontier + len + 1)).set
            (lift dst) z.frontier =
            (relocEmbR E bank len tabMem ⟨z.regs, mem₀, z.frontier + 1⟩).set (lift dst)
              z.frontier from
          RData.ext (by simp [RData.set, relocEmbR, relocEmb, embedData]) rfl (by
            simp only [RData.set_frontier, relocEmbR_frontier]
            omega)]
        exact relocEmbR_set E bank len tabMem ⟨z.regs, mem₀, z.frontier + 1⟩ dst z.frontier
      exact ⟨mem₀, hm₀, heq_sub, hbd⟩
  exact hstep.mono (Nat.le_trans (by decide) (le_max_left _ _)) fun _ h => h

private theorem reloc_shrink_step {S : StorageBackend} (E : LookupEmitter S) {q r w : ℕ}
    (bank : TableBank S q) {len : ℕ} (tabMem : ℕ → ℕ) (z : RData r)
    (h1 : 1 ≤ z.frontier) (hz : z.Bounded w) :
    1 ≤ (relocEmbR E bank len tabMem z).frontier ∧
      RData.mk (relocEmbR E bank len tabMem z).regs
        (clear (relocEmbR E bank len tabMem z).mem
          ((relocEmbR E bank len tabMem z).frontier - 1) 1)
        ((relocEmbR E bank len tabMem z).frontier - 1) =
        relocEmbR E bank len tabMem
          (RData.mk z.regs (clear z.mem (z.frontier - 1) 1) (z.frontier - 1)) ∧
      (RData.mk z.regs (clear z.mem (z.frontier - 1) 1) (z.frontier - 1)).Bounded w :=
  ⟨by
      simp only [relocEmbR_frontier]
      omega,
    RData.ext rfl (by
        dsimp only [relocEmbR, relocEmb, shiftAddr_ge]
        exact memInsert_clear_top tabMem z.mem h1)
      (by
        simp only [relocEmbR_frontier]
        omega),
    hz.shrink h1⟩

theorem compileRCodeReloc_demonicExec {S : StorageBackend} (E : LookupEmitter S) {q r w L_peak : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a < len, Fits w (tabMem a))
    (hle : bank.tableEnd ≤ len) (hfit_peak : Fits w (L_peak + len))
    {c : RCode (extendBitOps .standard ops caps?) r} {x : RData r} {T : ℕ}
    {P : RData r → Prop} (hx : x.Bounded w) (hd : RDemonicExec w L_peak c x T P) :
    RDemonicExec w (L_peak + len) (compileRCodeReloc E q c) (relocEmbR E bank len tabMem x)
      (max 5 (E.cost + max 1 E.nScr) * T)
      (fun y' => ∃ y, y' = relocEmbR E bank len tabMem y ∧ P y ∧ y.Bounded w) := by
  have hfit_end : Fits w len := (Nat.le_add_left len L_peak).trans_lt hfit_peak
  refine expandRCodeWithGrow_demonicExec_if (relocEmbR E bank len tabMem)
    (fun z => z.Bounded w) (fun _ => True) True
    (Nat.le_trans (by decide) (le_max_left 5 _))
    (fun z hz => by
      simp only [relocEmbR_frontier]
      omega)
    (fun z i v => (relocEmbR_set E bank len tabMem z i v).symm)
    (fun z dst src v hz hv => hz.set (lt_of_le_of_lt hv (hz.regs_fits src)))
    (fun o z y _ hz_fr hz ho => reloc_op_rdemonic E bank hops hcaps hok tabMem hrep htab_bd hle
      hfit_end hfit_peak hz_fr hz ho)
    (fun dst z hz_fr hfit hz =>
      reloc_grow_rdemonic E bank tabMem hfit_peak dst z hz_fr hfit hz)
    (fun _ z _ h1 hz => reloc_shrink_step E bank tabMem z h1 hz)
    (RCode.allOps_true c) (Or.inl trivial) hd hx

theorem compileRCodeReloc_execRCodeDist {S : StorageBackend} (E : LookupEmitter S)
    {q r w L_peak : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a < len, Fits w (tabMem a))
    (hle : bank.tableEnd ≤ len) (hfit_peak : Fits w (L_peak + len))
    {c : RCode (extendBitOps .standard ops caps?) r} {x : RData r}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (hx : x.Bounded w)
    (h : ExecRCodeDist w c x μ T L_peak) :
    ExecRCodeDist w (compileRCodeReloc E q c) (relocEmbR E bank len tabMem x)
      (μ.map (relocEmbR E bank len tabMem))
      ((max 5 (E.cost + max 1 E.nScr) : ℝ≥0∞) * T) (L_peak + len) := by
  have hinj : Function.Injective (relocEmbR E bank len tabMem : RData r → _) :=
    fun _ _ h => RData.ext (funext fun i => by
        simpa [relocEmbR, relocEmb, embedData] using
          congrFun (congrArg RData.regs h) (Fin.castAdd _ i))
      (memInsert_injective 0 len tabMem (congrArg RData.mem h))
      (shiftAddr_injective 0 len (congrArg RData.frontier h))
  have hfit_end : Fits w len := (Nat.le_add_left len L_peak).trans_lt hfit_peak
  rw [← reloc_cost_cast E]
  refine (expandRCodeWithGrow_execRCodeDist_if (relocEmbR E bank len tabMem)
    hinj (fun z => z.Bounded w) (fun _ => True) True
    (Nat.le_trans (by decide) (le_max_left 5 _))
    (fun z hz => by
      simp only [relocEmbR_frontier]
      omega)
    (fun z i v => (relocEmbR_set E bank len tabMem z i v).symm)
    (fun z dst src v hz hv => hz.set (lt_of_le_of_lt hv (hz.regs_fits src)))
    (fun o z y _ hz_fr hz ho => reloc_op_rdemonic E bank hops hcaps hok tabMem hrep htab_bd
      hle hfit_end hfit_peak hz_fr hz ho)
    (fun dst z hz_fr hfit hz =>
      reloc_grow_rdemonic E bank tabMem hfit_peak dst z hz_fr hfit hz)
    (fun _ z _ h1 hz => reloc_shrink_step E bank tabMem z h1 hz)
    (RCode.allOps_true c) (Or.inl trivial) h hx).1

end Cslib.WordRAM.FourRussians
