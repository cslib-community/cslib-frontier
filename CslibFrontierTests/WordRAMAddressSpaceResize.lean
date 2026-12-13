/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.Resize

/-! Boundary witnesses for `Cslib.WordRAM.AddressSpace.Resize` covering `Unit` single-port and
`Bool` multi-port signatures, disjoint fixed-port framing, non-CPU cell widths, per-port peak
bounds, bounded post-states, and `not_readsWidth` on compiled programs. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpaceResize

open Cslib.WordRAM (AddressSpace AddressSpaceSig AddressSpaceStore Fits fits_one)
open Cslib.WordRAM.AddressSpace

private theorem fit8_one : Fits 8 1 := fits_one (by decide)

private theorem nodup_dirty : ([0, 1, 2, 3, 5] : List (Fin 7)).Nodup := by decide

private theorem nodup_zero : ([0, 1, 2, 3, 4, 5] : List (Fin 7)).Nodup := by decide

private theorem nodup_shrink : ([0, 3, 5] : List (Fin 7)).Nodup := by decide

/-! ### Single-port `Unit` witnesses -/

private def unitSig : AddressSpaceSig Unit := fun () => .readWrite .full

private def unitInit : Data Unit 7 :=
  (Data.init fun () => AddressSpace.ofList 8 [10, 20, 30]).set 0 2

private theorem unitInit_bounded : unitInit.Bounded 8 :=
  (Data.bounded_init 8 fun () => AddressSpace.bounded_ofList_iff.mpr (by decide)).set (by decide)

private theorem unit_growDirty :
    CodeExecPeak (σ := unitSig) 8
      (growDirtyCode () rfl 0 1 2 3 5) unitInit
      (fun y peak =>
        y.Bounded 8 ∧ (y.addressSpaces ()).frontier = 5 ∧ (y.addressSpaces ()).width = 8 ∧
          (y.addressSpaces ()).mem 1 = 20 ∧ y.regs 1 = 3 ∧ y.regs 6 = 0 ∧ peak () = 5) 13 := by
  refine (growDirtyCode_exec (σ := unitSig) (t := ()) (hg := rfl) unitInit_bounded nodup_dirty
    fit8_one (by decide)).mono ?_ le_rfl
  rintro y peak ⟨⟨hb, hgb, -, hres, hfr⟩, hpk, -⟩
  exact ⟨hb, hgb.frontier_eq, hgb.width_eq, hgb.mem_lt 1 (by decide), hres,
    hfr 6 (by decide) (by decide) (by decide) (by decide), hpk⟩

private theorem unit_growZero :
    CodeExecPeak (σ := unitSig) 8
      (growZeroCode () rfl 0 1 2 3 4 5) unitInit
      (fun y peak =>
        y.Bounded 8 ∧ (y.addressSpaces ()).toList = [10, 20, 30, 0, 0] ∧ peak () = 5) 17 := by
  refine (growZeroCode_exec (σ := unitSig) (t := ()) (hg := rfl) (unitInit_bounded.2 ()).2
    nodup_zero fit8_one (by decide)).mono ?_ le_rfl
  rintro _ peak ⟨rfl, hpk⟩
  exact ⟨growZeroPost_bounded unitInit_bounded fit8_one (by decide), by decide, hpk ()⟩

private theorem unit_shrink :
    CodeExecPeak (σ := unitSig) 8
      (shrinkCode () rfl 0 3 5) unitInit
      (fun y peak =>
        y.Bounded 8 ∧ (y.addressSpaces ()).toList = [10] ∧
          (y.addressSpaces ()).mem 2 = 0 ∧ peak () = 3) 12 := by
  refine (shrinkCode_exec (σ := unitSig) (t := ()) (hs := rfl) (x := unitInit) nodup_shrink
    fit8_one (by decide) (by decide)).mono ?_ le_rfl
  rintro _ peak ⟨rfl, hpk⟩
  exact ⟨shrinkPost_bounded unitInit_bounded fit8_one, by decide, by decide, hpk ()⟩

private theorem unit_growDirty_zero :
    CodeExecPeak (σ := unitSig) 8
      (growDirtyCode () rfl 6 1 2 3 5) unitInit
      (fun y peak =>
        y.Bounded 8 ∧ y.addressSpaces () = unitInit.addressSpaces () ∧
          y.regs 1 = 3 ∧ peak () = 3) 5 := by
  refine (growDirtyCode_exec (σ := unitSig) (t := ()) (hg := rfl) unitInit_bounded (by decide)
    fit8_one (by decide)).mono ?_ le_rfl
  rintro y peak ⟨⟨hb, hgb, -, hres, -⟩, hpk, -⟩
  exact ⟨hb, (AddressSpace.ext_of_zero_above (unitInit_bounded.2 ()).2 (hb.2 ()).2
    hgb.width_eq.symm hgb.frontier_eq.symm fun a ha => (hgb.mem_lt a ha).symm).symm, hres, hpk⟩

private theorem unit_growZero_zero :
    CodeExecPeak (σ := unitSig) 8
      (growZeroCode () rfl 6 1 2 3 4 5) unitInit
      (fun y peak => (y.addressSpaces ()).toList = [10, 20, 30] ∧ peak () = 3) 7 := by
  refine (growZeroCode_exec (σ := unitSig) (t := ()) (hg := rfl) (unitInit_bounded.2 ()).2
    (by decide) fit8_one (by decide)).mono ?_ le_rfl
  rintro _ peak ⟨rfl, hpk⟩
  exact ⟨by decide, hpk ()⟩

private theorem unit_shrink_zero :
    CodeExecPeak (σ := unitSig) 8
      (shrinkCode () rfl 6 3 5) unitInit
      (fun y peak => (y.addressSpaces ()).toList = [10, 20, 30] ∧ peak () = 3) 4 := by
  refine (shrinkCode_exec (σ := unitSig) (t := ()) (hs := rfl) (x := unitInit) (by decide)
    fit8_one (by decide) (by decide)).mono ?_ le_rfl
  rintro _ peak ⟨rfl, hpk⟩
  exact ⟨by decide, hpk ()⟩

private theorem unit_shrink_all :
    CodeExecPeak (σ := unitSig) 8
      (shrinkCode () rfl 0 3 5) (unitInit.set 0 3)
      (fun y peak =>
        y.Bounded 8 ∧ (y.addressSpaces ()).frontier = 0 ∧
          (y.addressSpaces ()).mem 0 = 0 ∧ peak () = 3) 16 := by
  refine (shrinkCode_exec (σ := unitSig) (t := ()) (hs := rfl) (x := unitInit.set 0 3) nodup_shrink
    fit8_one (by decide) (by decide)).mono ?_ le_rfl
  rintro _ peak ⟨rfl, hpk⟩
  exact ⟨shrinkPost_bounded (unitInit_bounded.set (by decide)) fit8_one, rfl, by decide, hpk ()⟩

example : ¬(growDirtyCode (σ := unitSig) (r := 7) () rfl 0 1 2 3 5).program.ReadsWidth :=
  (Code.readsWidth_program _).not.mpr (growDirtyCode_not_readsWidth _ _ _ _ _ _ _)

example : ¬(growZeroCode (σ := unitSig) (r := 7) () rfl 0 1 2 3 4 5).program.ReadsWidth :=
  (Code.readsWidth_program _).not.mpr (growZeroCode_not_readsWidth _ _ _ _ _ _ _ _)

example : ¬(shrinkCode (σ := unitSig) (r := 7) () rfl 0 3 5).program.ReadsWidth :=
  (Code.readsWidth_program _).not.mpr (shrinkCode_not_readsWidth _ _ _ _ _)

/-! ### Multi-port `Bool` witnesses with a fixed untouched port and `width ≠ w` -/

private def boolSig : AddressSpaceSig Bool
  | true => .readWrite .full
  | false => .readWrite .fixed

private def boolStore : AddressSpaceStore Bool
  | true => AddressSpace.ofList 3 [5, 6]
  | false => AddressSpace.ofList 16 [1000]

private def boolInit : Data Bool 7 :=
  (Data.init boolStore).set 0 1

private theorem boolInit_bounded : boolInit.Bounded 8 := by
  refine (Data.bounded_init 8 ?_).set (by decide)
  rintro (_ | _) <;>
    exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem bool_growDirty :
    CodeExecPeak (σ := boolSig) 8
      (growDirtyCode true rfl 0 1 2 3 5) boolInit
      (fun y peak =>
        y.Bounded 8 ∧ (y.addressSpaces true).frontier = 3 ∧
          Fits 3 ((y.addressSpaces true).mem 2) ∧
          y.addressSpaces false = boolStore false ∧
          peak true = 3 ∧ peak false = 1) 9 := by
  refine (growDirtyCode_exec (σ := boolSig) (t := true) (hg := rfl) boolInit_bounded nodup_dirty
    fit8_one (by decide)).mono ?_ le_rfl
  rintro y peak ⟨⟨hb, hgb, hother, -, -⟩, hpkt, hpkf⟩
  exact ⟨hb, hgb.frontier_eq, hgb.mem_new_fits 2 (by decide) (by decide),
    hother false Bool.false_ne_true, hpkt, hpkf false Bool.false_ne_true⟩

private theorem bool_growZero :
    CodeExecPeak (σ := boolSig) 8
      (growZeroCode true rfl 0 1 2 3 4 5) boolInit
      (fun y peak =>
        y.Bounded 8 ∧ (y.addressSpaces true).toList = [5, 6, 0] ∧
          y.addressSpaces false = boolStore false ∧
          peak true = 3 ∧ peak false = 1) 12 := by
  refine (growZeroCode_exec (σ := boolSig) (t := true) (hg := rfl) (boolInit_bounded.2 true).2
    nodup_zero fit8_one (by decide)).mono ?_ le_rfl
  rintro _ peak ⟨rfl, hpk⟩
  exact ⟨growZeroPost_bounded boolInit_bounded fit8_one (by decide), by decide, rfl,
    hpk true, hpk false⟩

private theorem bool_shrink :
    CodeExecPeak (σ := boolSig) 8
      (shrinkCode true rfl 0 3 5) boolInit
      (fun y peak =>
        y.Bounded 8 ∧ (y.addressSpaces true).toList = [5] ∧
          y.addressSpaces false = boolStore false ∧
          peak true = 2 ∧ peak false = 1) 8 := by
  refine (shrinkCode_exec (σ := boolSig) (t := true) (hs := rfl) (x := boolInit) nodup_shrink
    fit8_one (by decide) (by decide)).mono ?_ le_rfl
  rintro _ peak ⟨rfl, hpk⟩
  exact ⟨shrinkPost_bounded boolInit_bounded fit8_one, by decide, rfl, hpk true, hpk false⟩

end CslibFrontierTests.WordRAMAddressSpaceResize
