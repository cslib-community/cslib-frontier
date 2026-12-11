/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.Rename

/-! Boundary witnesses for `CslibFrontier.Computability.WordRAM.AddressSpace.Rename`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpaceRename

open Cslib.WordRAM (AddressSpace AddressSpaceSig AddressSpaceStore Fits)
open Cslib.WordRAM.AddressSpace

private def fullSig (ι : Type*) : AddressSpaceSig ι :=
  fun _ => .readWrite .full

private def emb : Fin 2 → Fin 4 :=
  ![1, 3]

private theorem emb_inj : Function.Injective emb := by
  decide

private def growAndTag {ι : Type*} (t : ι) : Code (fullSig ι) .standard 2 :=
  .seq (.grow 1 t rfl) (.op (.const 0 5))

private def tagOnly {ι : Type*} : Code (fullSig ι) .standard 2 :=
  .op (.const 0 5)

example (s : AddressSpaceStore Unit) (hs : s.Bounded) :
    let x : Data Unit 4 := ⟨![7, 1, 11, 2], s⟩
    let u : Data Unit 2 := ⟨![5, 0], s⟩
    (u.extend emb x).comap emb = u ∧
    (u.extend emb x).regs 1 = 5 ∧
    (u.extend emb x).regs 0 = 7 ∧
    (u.extend emb x).regs 2 = 11 ∧
    (x.comap emb).Bounded 4 ∧
    (u.extend emb x).Bounded 4 := by
  intro x u
  have hx : x.Bounded 4 := ⟨fun i => by fin_cases i <;> simp [x, Fits], hs⟩
  have hu : u.Bounded 4 := ⟨fun i => by fin_cases i <;> simp [u, Fits], hs⟩
  exact ⟨Data.comap_extend emb_inj u x, Data.extend_regs_apply emb_inj u x 0,
    Data.extend_regs_of_notMem u x (by simp [emb]),
    Data.extend_regs_of_notMem u x (by simp [emb]),
    hx.comap emb, hu.extend fun j _ => hx.1 j⟩

example :
    ¬ ((growAndTag ()).rename emb).ReadsWidth ∧
    ¬ ((growAndTag ()).program.rename emb).ReadsWidth ∧
    ((Code.op (σ := fullSig Unit) (B := .standard) (r := 2) (.alu .width 0 Fin.elim0)).rename
      emb).ReadsWidth :=
  ⟨(Code.readsWidth_rename emb _).not.mpr (by decide),
    (Program.readsWidth_rename emb _).not.mpr ((Code.readsWidth_program _).not.mpr (by decide)),
    (Code.readsWidth_rename emb _).mpr (by decide)⟩

private theorem growAndTag_rename_spec {ι : Type*} [DecidableEq ι] (t : ι)
    (x : Data ι 4) (h0 : (x.addressSpaces t).frontier = 0)
    (hr0 : x.regs 0 = 7) (hr2 : x.regs 2 = 11) :
    CodeExecPeak 4 ((growAndTag t).rename emb) x
      (fun z peak => z.regs 1 = 5 ∧ z.regs 3 = 0 ∧ z.regs 0 = 7 ∧ z.regs 2 = 11 ∧ peak t = 1)
      2 := by
  have hbase : CodeExecPeak 4 (growAndTag t) (x.comap emb)
      (fun u peak => u.regs 0 = 5 ∧ u.regs 1 = 0 ∧ peak t = 1) 2 := by
    refine .seq (n₂ := 1)
      (mid := fun u peak => u.regs 1 = 0 ∧ peak t = 1 ∧ (u.addressSpaces t).frontier = 1)
      (.grow (by simp [h0, Fits]) fun v bank hpush => by
        obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
        simp [Data.set, Data.setAddressSpace, h0])
      fun u peak₁ ⟨hu1, hpk1, hfr1⟩ =>
        .op (y := u.set 0 5) (by simp [Op.eval, Data.put, Fits])
          ⟨by simp [Data.set], by simp [Data.set, hu1], by simp [hpk1, hfr1]⟩
  refine (hbase.rename emb_inj).mono ?_ le_rfl
  rintro _ peak ⟨u, ⟨hu0, hu1, hpk⟩, rfl⟩
  exact ⟨(Data.extend_regs_apply emb_inj u x 0).trans hu0,
    (Data.extend_regs_apply emb_inj u x 1).trans hu1,
    (Data.extend_regs_of_notMem u x (by simp [emb])).trans hr0,
    (Data.extend_regs_of_notMem u x (by simp [emb])).trans hr2, hpk⟩

example (s : AddressSpaceStore (ULift.{1} Unit)) (h0 : (s (ULift.up ())).frontier = 0) :
    let x : Data (ULift.{1} Unit) 4 := ⟨![7, 0, 11, 0], s⟩
    CodeExecPeak 4 ((growAndTag (ULift.up ())).rename emb) x
      (fun z peak => z.regs 1 = 5 ∧ z.regs 3 = 0 ∧ z.regs 0 = 7 ∧ z.regs 2 = 11 ∧
        peak (ULift.up ()) = 1) 2 ∧
    CodeExecPeak 4 ((tagOnly (ι := ULift.{1} Unit)).rename emb) x
      (fun z peak => z = ((x.comap emb).set 0 5).extend emb x ∧
        peak = fun i => (s i).frontier) 1 ∧
    DemonicHaltsPeak 4 ((tagOnly (ι := ULift.{1} Unit)).program.rename emb) ⟨0, x⟩
      (fun fin peak => fin = s ∧ peak = fun i => (s i).frontier) 2 := by
  intro x
  have htag : CodeExecPeak 4 (tagOnly (ι := ULift.{1} Unit)) (x.comap emb)
      (fun u peak => u = (x.comap emb).set 0 5 ∧ peak = fun i => (s i).frontier) 1 :=
    .op (by simp [Op.eval, Data.put, Fits]) ⟨rfl, rfl⟩
  have hhalts : DemonicHaltsPeak 4 (tagOnly (ι := ULift.{1} Unit)).program ⟨0, x.comap emb⟩
      (fun fin peak => fin = s ∧ peak = fun i => (s i).frontier) 2 :=
    htag.program_halts.mono (fun _ _ ⟨_, hfin, hEq, hpk⟩ => ⟨hfin ▸ hEq ▸ rfl, hpk⟩) le_rfl
  exact ⟨growAndTag_rename_spec (ULift.up ()) x h0 rfl rfl,
    htag.rename_eq emb_inj, hhalts.rename emb_inj⟩

end CslibFrontierTests.WordRAMAddressSpaceRename
