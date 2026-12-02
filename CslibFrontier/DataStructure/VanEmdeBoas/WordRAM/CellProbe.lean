/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Call
public import CslibFrontier.DataStructure.CellProbe.OfWordRAM

/-!
# Cell-Probe Realization of Dynamic van Emde Boas Trees

This module lifts the certified Word-RAM van Emde Boas realizations of
`CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Call` (`stateTransitionImpl` for the six-operation
`Finset ℕ` specification `spec d w` and `orderedSetImpl` for the shared
`Cslib.DataStructure.OrderedSet.spec (Fin (universeSize d))` interface) to the deterministic
adaptive cell-probe model [Miltersen1999] via `Cslib.DataStructure.CellProbe.OfWordRAM`.

Because `subroutineCode` has exactly `persistentRegCount subroutineCode = 2` persistent registers
(`root` and `stackBase`) and `potential = 0`, the deterministic bridges yield worst-case
`O(d + 1) = O(log log U)` cell-probe schemes with zero initial potential:
* **Standard `w`-bit layout** (`cellProbe`, `orderedSetCellProbe`):
  `span d + 4 * (d + 1) + 2` cells of width `w` and at most `76 * (d + 1) + 29` cell probes per
  operation, together with a fresh-memory initializer tree (`simInit`) reaching `P_cp.init` from
  zeroed cell memory in at most `8 * span d + 28 * d + 47` probes.
* **Wide-cell single-spill layout** (`cellProbeWide`, `orderedSetCellProbeWide`):
  `span d + 4 * (d + 1) + 1` cells of width `2 * w` and at most `76 * (d + 1) + 27` cell probes
  per operation.

## Main definitions

* `Cslib.DataStructure.VanEmdeBoas.WordRAM.mkInitData`: canonical zeroed-memory Word-RAM initial
  register state for `subroutineCode` (`tableBase = base`, `depth = d`).
* `Cslib.DataStructure.VanEmdeBoas.WordRAM.cellProbe`,
  `Cslib.DataStructure.VanEmdeBoas.WordRAM.cellProbeWide`: deterministic cell-probe schemes and
  certified `CellProbe.StateTransitionImpl` realizations for the six-operation specification
  `spec d w`.
* `Cslib.DataStructure.VanEmdeBoas.WordRAM.orderedSetCellProbe`,
  `Cslib.DataStructure.VanEmdeBoas.WordRAM.orderedSetCellProbeWide`: deterministic cell-probe
  schemes and certified `CellProbe.StateTransitionImpl` realizations for
  `Cslib.DataStructure.OrderedSet.spec (Fin (universeSize d))`.

## Main results

* `Cslib.DataStructure.VanEmdeBoas.WordRAM.persistentRegCount_subroutineCode`,
  `Cslib.DataStructure.VanEmdeBoas.WordRAM.wideSubroutineWidth_subroutineCode`: exact spill-cell
  count (`2`) and wide-cell width (`2 * w`) of `subroutineCode`.
* `Cslib.DataStructure.VanEmdeBoas.WordRAM.cellProbe_seq_spec`,
  `Cslib.DataStructure.VanEmdeBoas.WordRAM.cellProbe_seqProbes_log`,
  `Cslib.DataStructure.VanEmdeBoas.WordRAM.cellProbe_client_spec`,
  `Cslib.DataStructure.VanEmdeBoas.WordRAM.cellProbe_simInit_spec`: multi-operation transcript
  correctness, adaptive-client `O(log log U)` probe bounds, and fresh initialization for `spec d w`.
* `Cslib.DataStructure.VanEmdeBoas.WordRAM.orderedSetCellProbe_seq_spec`,
  `Cslib.DataStructure.VanEmdeBoas.WordRAM.orderedSetCellProbe_seqProbes_log`,
  `Cslib.DataStructure.VanEmdeBoas.WordRAM.orderedSetCellProbe_client_spec`,
  `Cslib.DataStructure.VanEmdeBoas.WordRAM.orderedSetCellProbe_simInit_spec`: the corresponding
  `O(log log U)` cell-probe bounds for `Cslib.DataStructure.OrderedSet.spec (Fin (universeSize d))`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 17.3 and Chapter 20][CLRS2009]
* [E. Demaine, *Divide and conquer: van Emde Boas trees*, Lecture 4][Demaine2015VanEmdeBoas]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*, §1.2][Miltersen1999]
* [P. van Emde Boas, R. Kaas and E. Zijlstra, *Design and Implementation of an Efficient Priority
  Queue*][VanEmdeBoasKaasZijlstra1977]
-/

public section

namespace Cslib.DataStructure.VanEmdeBoas.WordRAM

open Cslib.WordRAM Cslib.CellProbe Cslib.DataStructure

/-- `subroutineCode` preserves exactly two persistent registers across operations (`root` and
`stackBase`). -/
theorem persistentRegCount_subroutineCode : persistentRegCount subroutineCode = 2 := by
  decide

/-- Packing the two persistent registers of `subroutineCode` into one wide spill cell uses
`2 * w`-bit cells. -/
theorem wideSubroutineWidth_subroutineCode (w : ℕ) :
    wideSubroutineWidth subroutineCode w = 2 * w := by
  rw [wideSubroutineWidth, persistentRegCount_subroutineCode]
  rfl

/-- Canonical zeroed-memory initial machine state for `subroutineCode.initFresh`: places the bump
frontier `base` in `tableBase` and the tree depth `d` in `depth`. -/
@[expose] def mkInitData (base d : ℕ) : Data 32 where
  regs i := if i = tableBase then base else if i = depth then d else 0
  mem _ := 0

/-- `mkInitData base d` satisfies all initial-state preconditions of `toCellProbe` and `simInit`
whenever `base + span d + 4 * (d + 1)` fits in `w`-bit words. -/
theorem mkInitData_spec {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    (mkInitData base d).Bounded w ∧
      (mkInitData base d).regs subroutineCode.frontierReg = base ∧
      (∀ j, (mkInitData base d).regs (subroutineCode.initParams j) = (![d] : Fin 1 → ℕ) j) ∧
      ∀ a, (mkInitData base d).mem a = 0 := by
  refine ⟨⟨fun i => ?_, fun _ => fits_zero w⟩, ?_, fun j => ?_, fun _ => rfl⟩
  · dsimp only [mkInitData]
    split_ifs
    · exact ha.of_le (by omega)
    · exact ha.of_le (by omega)
    · exact fits_zero w
  · simp [mkInitData, subroutineCode]
  · fin_cases j
    simp +decide [mkInitData, subroutineCode]

private theorem totalCost_const {D : StateTransitionSpec}
    {f : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn f]
    {charge : D.State → D.Op → ℕ} {c : ℕ} (hc : ∀ s o, charge s o = c)
    (s : D.State) (ops : List D.Op) :
    D.totalCost charge s ops = ops.length * c := by
  induction ops generalizing s with
  | nil => simp [StateTransitionSpec.totalCost]
  | cons o rest ih =>
    simp only [StateTransitionSpec.totalCost_cons, hc, ih, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

/-! ## Six-operation `spec d w` deterministic cell-probe realization -/

/-- Deterministic cell-probe scheme and certified `CellProbe.StateTransitionImpl` realizing the
six-operation van Emde Boas specification `spec d w` in `span d + 4 * (d + 1) + 2` cells of width
`w` (`persistentRegCount subroutineCode = 2`) with `initPotential = 0` and worst-case per-operation
probe charge `76 * (d + 1) + 29`. -/
noncomputable def cellProbe {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    Σ P_cp : Cslib.CellProbe.Scheme Operation Operation.Result
        ((span d + 4 * (d + 1)) + persistentRegCount subroutineCode) w,
      { C_cp : Cslib.DataStructure.CellProbe.StateTransitionImpl (spec d w) P_cp
          (∅ : Finset ℕ) //
        C_cp.initPotential = 0 ∧ ∀ s o, C_cp.charge s o = 76 * (d + 1) + 29 } :=
  let ⟨hbdd, hfr, hpar, _⟩ := mkInitData_spec ha
  let ⟨P_cp, ⟨C_cp, hinit, hcharge⟩⟩ := (stateTransitionImpl ha).toCellProbe hbdd hfr hpar
  ⟨P_cp, ⟨C_cp, hinit, fun s o => by
    rw [hcharge, persistentRegCount_subroutineCode]
    rfl⟩⟩

/-- Wide-cell deterministic cell-probe scheme realizing `spec d w` in `span d + 4 * (d + 1) + 1`
cells of width `wideSubroutineWidth subroutineCode w = 2 * w`, with `initPotential = 0` and
worst-case per-operation probe charge `76 * (d + 1) + 27`. -/
noncomputable def cellProbeWide {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    Σ P_cp : Cslib.CellProbe.Scheme Operation Operation.Result
        ((span d + 4 * (d + 1)) + 1) (wideSubroutineWidth subroutineCode w),
      { C_cp : Cslib.DataStructure.CellProbe.StateTransitionImpl (spec d w) P_cp
          (∅ : Finset ℕ) //
        C_cp.initPotential = 0 ∧ ∀ s o, C_cp.charge s o = 76 * (d + 1) + 27 } :=
  let ⟨hbdd, hfr, hpar, _⟩ := mkInitData_spec ha
  let ⟨P_cp, ⟨C_cp, hinit, hcharge⟩⟩ := (stateTransitionImpl ha).toCellProbeWide hbdd hfr hpar
  ⟨P_cp, ⟨C_cp, hinit, fun s o => by
    rw [hcharge, persistentRegCount_subroutineCode]
    rfl⟩⟩

/-- Multi-operation transcript correctness and `O(d + 1)` worst-case cell-probe bound for
`cellProbe ha` on any admissible six-operation history. -/
theorem cellProbe_seq_spec {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1)))
    (ops : List Operation) (hv : (spec d w).ValidHistory (∅ : Finset ℕ) ops) :
    ((cellProbe ha).1.runSeq ops).1 = ((spec d w).run (∅ : Finset ℕ) ops).2 ∧
      (cellProbe ha).1.seqProbes ops ≤ ops.length * (76 * (d + 1) + 29) := by
  obtain ⟨htr, _, hpr⟩ := (cellProbe ha).2.val.runSeq_ofFn ops hv
  refine ⟨htr, (Nat.le_of_add_right_le hpr).trans_eq ?_⟩
  rw [(cellProbe ha).2.property.1, Nat.zero_add,
    totalCost_const (cellProbe ha).2.property.2]

/-- The `spec d w` multi-operation cell-probe bound written directly via `universeSize d`. -/
theorem cellProbe_seqProbes_log {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1)))
    (ops : List Operation) (hv : (spec d w).ValidHistory (∅ : Finset ℕ) ops) :
    (cellProbe ha).1.seqProbes ops ≤
      ops.length * (76 * (Nat.log 2 (Nat.log 2 (universeSize d)) + 1) + 29) := by
  rw [log_log_universeSize]
  exact (cellProbe_seq_spec ha ops hv).2

/-- Adaptive-client soundness and `O(d + 1)` per-operation cell-probe bound for `cellProbe ha`. -/
theorem cellProbe_client_spec {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1)))
    {α : Type*} (p : (spec d w).Client α)
    (hv : (spec d w).ValidHistory (∅ : Finset ℕ) ((spec d w).clientHistory (∅ : Finset ℕ) p)) :
    ∃ m' traces,
      DataStructure.Executes (DataStructure.CellProbe.ExecOp (cellProbe ha).1) p
        (cellProbe ha).1.init ((spec d w).clientResult (∅ : Finset ℕ) p) m' traces ∧
      (cellProbe ha).2.val.rep ((spec d w).clientState (∅ : Finset ℕ) p) m' ∧
      DataStructure.total DataStructure.CellProbe.OperationTrace.probes traces ≤
        ((spec d w).clientHistory (∅ : Finset ℕ) p).length * (76 * (d + 1) + 29) := by
  obtain ⟨m', traces, he, hr, hpr⟩ := (cellProbe ha).2.val.run_client_amortized p hv
  refine ⟨m', traces, he, hr, (Nat.le_of_add_right_le hpr).trans_eq ?_⟩
  rw [(cellProbe ha).2.property.1, Nat.zero_add,
    totalCost_const (cellProbe ha).2.property.2]

/-- Fresh-memory initialization tree for `cellProbe ha`: starting from all-zero cell memory,
`simInit` produces `(cellProbe ha).1.init` in at most `8 * span d + 28 * d + 47` cell probes. -/
theorem cellProbe_simInit_spec {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    ((stateTransitionImpl ha).simInit (mkInitData base d)).run (fun _ => 0) =
      (PUnit.unit, (cellProbe ha).1.init) ∧
    ((stateTransitionImpl ha).simInit (mkInitData base d)).probes (fun _ => 0) ≤
      8 * span d + 28 * d + 47 := by
  obtain ⟨hbdd, hfr, hpar, _⟩ := mkInitData_spec ha
  obtain ⟨hrun, hpr⟩ := (stateTransitionImpl ha).simInit_spec hbdd hfr hpar
  refine ⟨hrun, hpr.trans_eq ?_⟩
  change (8 * d + 16) + (8 * span d + 20 * d + 29) + persistentRegCount subroutineCode = _
  rw [persistentRegCount_subroutineCode]
  omega

/-! ## Shared `OrderedSet.spec (Fin (universeSize d))` deterministic cell-probe realization -/

/-- Deterministic cell-probe scheme and certified `CellProbe.StateTransitionImpl` realizing the
shared `Cslib.DataStructure.OrderedSet.spec (Fin (universeSize d))` interface in
`span d + 4 * (d + 1) + 2` cells of width `w`, with `initPotential = 0` and worst-case
per-operation probe charge `76 * (d + 1) + 29`. -/
noncomputable def orderedSetCellProbe {d w base : ℕ}
    (ha : Fits w (base + span d + 4 * (d + 1))) :
    Σ P_cp : Cslib.CellProbe.Scheme (OrderedSet.Op (Fin (universeSize d)))
        (OrderedSet.Op.Result (α := Fin (universeSize d)))
        ((span d + 4 * (d + 1)) + persistentRegCount subroutineCode) w,
      { C_cp : Cslib.DataStructure.CellProbe.StateTransitionImpl
          (OrderedSet.spec (Fin (universeSize d))) P_cp (∅ : Finset (Fin (universeSize d))) //
        C_cp.initPotential = 0 ∧ ∀ s o, C_cp.charge s o = 76 * (d + 1) + 29 } :=
  letI : ∀ o : OrderedSet.Op (Fin (universeSize d)), Inhabited o.Result :=
    fun o => by cases o <;> infer_instance
  let ⟨hbdd, hfr, hpar, _⟩ := mkInitData_spec ha
  let ⟨P_cp, ⟨C_cp, hinit, hcharge⟩⟩ := (orderedSetImpl ha).toCellProbe hbdd hfr hpar
  ⟨P_cp, ⟨C_cp, hinit, fun s o => by
    rw [hcharge, persistentRegCount_subroutineCode]
    rfl⟩⟩

/-- Wide-cell deterministic cell-probe scheme realizing
`Cslib.DataStructure.OrderedSet.spec (Fin (universeSize d))` in `span d + 4 * (d + 1) + 1` cells of
width `wideSubroutineWidth subroutineCode w = 2 * w`, with `initPotential = 0` and worst-case
per-operation probe charge `76 * (d + 1) + 27`. -/
noncomputable def orderedSetCellProbeWide {d w base : ℕ}
    (ha : Fits w (base + span d + 4 * (d + 1))) :
    Σ P_cp : Cslib.CellProbe.Scheme (OrderedSet.Op (Fin (universeSize d)))
        (OrderedSet.Op.Result (α := Fin (universeSize d)))
        ((span d + 4 * (d + 1)) + 1) (wideSubroutineWidth subroutineCode w),
      { C_cp : Cslib.DataStructure.CellProbe.StateTransitionImpl
          (OrderedSet.spec (Fin (universeSize d))) P_cp (∅ : Finset (Fin (universeSize d))) //
        C_cp.initPotential = 0 ∧ ∀ s o, C_cp.charge s o = 76 * (d + 1) + 27 } :=
  letI : ∀ o : OrderedSet.Op (Fin (universeSize d)), Inhabited o.Result :=
    fun o => by cases o <;> infer_instance
  let ⟨hbdd, hfr, hpar, _⟩ := mkInitData_spec ha
  let ⟨P_cp, ⟨C_cp, hinit, hcharge⟩⟩ := (orderedSetImpl ha).toCellProbeWide hbdd hfr hpar
  ⟨P_cp, ⟨C_cp, hinit, fun s o => by
    rw [hcharge, persistentRegCount_subroutineCode]
    rfl⟩⟩

private theorem orderedSet_validHistory {d : ℕ} (s : Finset (Fin (universeSize d)))
    (ops : List (OrderedSet.Op (Fin (universeSize d)))) :
    (OrderedSet.spec (Fin (universeSize d))).ValidHistory s ops := by
  induction ops generalizing s with
  | nil => trivial
  | cons o rest ih => exact ⟨trivial, ih _⟩

/-- Multi-operation transcript correctness and `O(d + 1)` worst-case cell-probe bound for
`orderedSetCellProbe ha` on any sequence of `OrderedSet.Op (Fin (universeSize d))` operations. -/
theorem orderedSetCellProbe_seq_spec {d w base : ℕ}
    (ha : Fits w (base + span d + 4 * (d + 1)))
    (ops : List (OrderedSet.Op (Fin (universeSize d)))) :
    ((orderedSetCellProbe ha).1.runSeq ops).1 =
        ((OrderedSet.spec (Fin (universeSize d))).run ∅ ops).2 ∧
      (orderedSetCellProbe ha).1.seqProbes ops ≤ ops.length * (76 * (d + 1) + 29) := by
  obtain ⟨htr, _, hpr⟩ :=
    (orderedSetCellProbe ha).2.val.runSeq_ofFn ops (orderedSet_validHistory ∅ ops)
  refine ⟨htr, (Nat.le_of_add_right_le hpr).trans_eq ?_⟩
  rw [(orderedSetCellProbe ha).2.property.1, Nat.zero_add,
    totalCost_const (orderedSetCellProbe ha).2.property.2]

/-- The `OrderedSet.spec (Fin (universeSize d))` multi-operation cell-probe bound written directly
in terms of `universeSize d`. -/
theorem orderedSetCellProbe_seqProbes_log {d w base : ℕ}
    (ha : Fits w (base + span d + 4 * (d + 1)))
    (ops : List (OrderedSet.Op (Fin (universeSize d)))) :
    (orderedSetCellProbe ha).1.seqProbes ops ≤
      ops.length * (76 * (Nat.log 2 (Nat.log 2 (universeSize d)) + 1) + 29) := by
  rw [log_log_universeSize]
  exact (orderedSetCellProbe_seq_spec ha ops).2

/-- Adaptive-client soundness and `O(d + 1)` per-operation cell-probe bound for
`orderedSetCellProbe ha` on any `OrderedSet.spec (Fin (universeSize d))` client (such as
`OrderedSet.extractMin`). -/
theorem orderedSetCellProbe_client_spec {d w base : ℕ}
    (ha : Fits w (base + span d + 4 * (d + 1)))
    {α : Type*} (p : (OrderedSet.spec (Fin (universeSize d))).Client α) :
    ∃ m' traces,
      DataStructure.Executes (DataStructure.CellProbe.ExecOp (orderedSetCellProbe ha).1) p
        (orderedSetCellProbe ha).1.init
        ((OrderedSet.spec (Fin (universeSize d))).clientResult ∅ p) m' traces ∧
      (orderedSetCellProbe ha).2.val.rep
        ((OrderedSet.spec (Fin (universeSize d))).clientState ∅ p) m' ∧
      DataStructure.total DataStructure.CellProbe.OperationTrace.probes traces ≤
        ((OrderedSet.spec (Fin (universeSize d))).clientHistory ∅ p).length *
          (76 * (d + 1) + 29) := by
  obtain ⟨m', traces, he, hr, hpr⟩ :=
    (orderedSetCellProbe ha).2.val.run_client_amortized p (orderedSet_validHistory ∅ _)
  refine ⟨m', traces, he, hr, (Nat.le_of_add_right_le hpr).trans_eq ?_⟩
  rw [(orderedSetCellProbe ha).2.property.1, Nat.zero_add,
    totalCost_const (orderedSetCellProbe ha).2.property.2]

/-- Fresh-memory initialization tree for `orderedSetCellProbe ha`: starting from all-zero cell
memory, `simInit` produces `(orderedSetCellProbe ha).1.init` in at most
`8 * span d + 28 * d + 47` cell probes. -/
theorem orderedSetCellProbe_simInit_spec {d w base : ℕ}
    (ha : Fits w (base + span d + 4 * (d + 1))) :
    ((orderedSetImpl ha).simInit (mkInitData base d)).run (fun _ => 0) =
      (PUnit.unit, (orderedSetCellProbe ha).1.init) ∧
    ((orderedSetImpl ha).simInit (mkInitData base d)).probes (fun _ => 0) ≤
      8 * span d + 28 * d + 47 := by
  let _ : ∀ o : OrderedSet.Op (Fin (universeSize d)), Inhabited o.Result :=
    fun o => by cases o <;> infer_instance
  obtain ⟨hbdd, hfr, hpar, _⟩ := mkInitData_spec ha
  obtain ⟨hrun, hpr⟩ := (orderedSetImpl ha).simInit_spec hbdd hfr hpar
  refine ⟨hrun, hpr.trans_eq ?_⟩
  change (8 * d + 16) + (8 * span d + 20 * d + 29) + persistentRegCount subroutineCode = _
  rw [persistentRegCount_subroutineCode]
  omega

end Cslib.DataStructure.VanEmdeBoas.WordRAM
