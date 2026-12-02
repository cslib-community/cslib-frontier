/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.OfWordRAM
public import CslibFrontier.DataStructure.CellProbe.OfWordRAM
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Existence
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Lookup

/-!
# `w`-Bit Static Cell-Probe Dictionary Bridge for Word-RAM FKS Perfect Hashing

This file lifts the concrete `w`-bit Word-RAM FKS table (`Table w₀`) and fixed `O(1)` lookup
program (`lookupCode`) through `CslibFrontier.Computability.CellProbe.OfWordRAM` (`simExecWithin`)
and `CslibFrontier.DataStructure.CellProbe.OfWordRAM` (`StateTransitionImpl.toCellProbe`) to obtain
a concrete **`w`-bit static cell-probe dictionary** ([Yao1981], [Miltersen1999], §1.2;
[FredmanKomlosSzemeredi1984]):

* **Zero persistent-register overhead:** Because `subroutineCode.input = fun _ => true` (passing
  `(base, key)` as input registers), `persistentRegCount subroutineCode = 0`, so the standard
  `w`-bit Word-RAM-to-cell-probe simulation adds `0` extra cells and `0` extra probes.
* **Concrete static `CellProbe.Scheme` and `CellProbe.StateTransitionImpl` (`staticScheme`,
  `staticImpl`):** For any secondary-injective `T : Table w₀` storing `keys` with
  `Fits w (T.wordSize keys)`, packing `T.wordAt keys` into `T.wordSize keys` cells of width `w`
  yields a deterministic `CellProbe.Scheme` and `CellProbe.StateTransitionImpl` for
  `staticMemberSpec w` starting at `s₀ = keySet keys`, answering every `w`-bit membership query
  `Query.member x` in at most `lookupTime = 41` worst-case cell probes (`potential = 0`) without
  mutating cell memory.
* **Unconditional linear-cell `O(1)`-probe static dictionary (`exists_static_cellProbe`):**
  Combining `exists_valid_table` with `staticImpl` and `StateTransitionImpl.padCells`, every key
  list `keys : List (Fin (2 ^ w₀))` (`0 < w₀`, `2 * w₀ ≤ w`, `Fits w (spaceBound keys.length)`)
  admits a `w`-bit static cell-probe dictionary in `28 * keys.length + 6` cells of width `w` with
  worst-case `41` cell probes per membership query.

## Main definitions

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.tableMem`: concrete `T.wordSize keys`-cell
  `w`-bit memory encoding of a Word-RAM FKS table.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.staticScheme`,
  `staticImpl`: deterministic `w`-bit `CellProbe.Scheme` and `CellProbe.StateTransitionImpl` for
  any secondary-injective `Table w₀` starting at `keySet keys`.

## Main results

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.persistentRegCount_subroutineCode`:
  `subroutineCode` has `0` persistent registers.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.staticScheme_step`: every `w`-bit
  membership query on `staticScheme` returns exact `decide (x ∈ keySet keys)`, preserves memory,
  and performs at most `lookupTime = 41` cell probes.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.exists_static_cellProbe`: unconditional
  existence of a `w`-bit static cell-probe FKS dictionary in `28 * keys.length + 6` cells and
  worst-case `41` probes per query.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.impl_toCellProbe_charge`: lifting
  `implStandard` through `WordRAM.StateTransitionImpl.toCellProbe` incurs `0` additive cell or
  probe overhead.

## References

* [M. L. Fredman, J. Komlós and E. Szemerédi, *Storing a Sparse Table with O(1) Worst Case Access
  Time*][FredmanKomlosSzemeredi1984]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*, §1.2][Miltersen1999]
* [A. C.-C. Yao, *Should Tables Be Sorted?*][Yao1981]
-/

public section

namespace Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM

open Cslib.WordRAM Cslib.CellProbe

/-- `subroutineCode` marks every register caller-input, so it has `0` persistent registers and
incurs `0` extra cells and `0` extra probes in `CellProbe.OfWordRAM`. -/
@[simp]
theorem persistentRegCount_subroutineCode : persistentRegCount subroutineCode = 0 :=
  persistentRegCount_eq_zero_of_all_input fun _ => rfl

@[simp]
private theorem persCount_subroutineCode : persCount subroutineCode.input = 0 :=
  persCount_eq_zero_of_all_input fun _ => rfl

/-- Pack the concrete Word-RAM FKS table `T` for `keys` into `T.wordSize keys` cells of `w` bits.
-/
@[expose]
def tableMem {w₀ : ℕ} (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (w : ℕ) :
    Mem (T.wordSize keys) w :=
  fun c => wordOfNat w (T.wordAt keys c.val)

/-- Raw simulated `CellProbe.Scheme` over `T.wordSize keys + persCount subroutineCode.input` cells
obtained directly from `simProgDetAuto` on `lookupCode`. -/
private noncomputable def staticSchemeRaw {w₀ : ℕ} (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    (w : ℕ) :
    Scheme Query (fun _ => Bool) (T.wordSize keys + persCount subroutineCode.input) w where
  init := fun c => wordOfNat w (T.wordAt keys c.val)
  step q :=
    simProgDetAuto (standardLayout subroutineCode.input 0 (T.wordSize keys) w)
      (lookupCode.program Reg.regOut) (encode 0 q) (fun _ regs => decode q regs) false

private theorem staticSchemeRaw_step {w₀ w : ℕ} {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (T.wordSize keys))
    (hT : T.SecondaryInjective keys) (q : Query) (hv : (staticMemberSpec w).valid (keySet keys) q) :
    ((staticSchemeRaw T keys w).step q).run (staticSchemeRaw T keys w).init =
        ((staticMemberSpec w).stepFn (keySet keys) q |>.2, (staticSchemeRaw T keys w).init) ∧
      ((staticSchemeRaw T keys w).step q).probes (staticSchemeRaw T keys w).init ≤ lookupTime := by
  cases q with
  | member key =>
    let m := (staticSchemeRaw T keys w).init
    let d := unpackData subroutineCode.input (encode 0 (.member key)) 0 (T.wordSize keys) w m
    have hstored : T.StoredAt keys 0 d.mem := by
      intro off hoff
      have hfit_w : Fits w (T.wordAt keys off) := T.wordAt_fits hw₀ hw hfit off
      simp only [d, m, staticSchemeRaw, unpackData, Nat.zero_add, Nat.zero_le, true_and, hoff,
        ↓reduceDIte, Nat.sub_zero, Fin.val_castAdd]
      exact wordOfNat_val_of_lt hfit_w
    have hbase : d.regs Reg.regBase = 0 := by simp [d, unpackData, subroutineCode, encode]
    have hkey : d.regs Reg.regKey = key := by simp [d, unpackData, subroutineCode, encode]
    obtain ⟨y, he, hmem, _, _, hout⟩ :=
      lookupCode_execWithin hw₀ hw (by simpa only [Nat.zero_add] using hfit) hT hstored hbase hkey
    have harg : ∀ i, subroutineCode.input i = true → Fits w (encode 0 (.member key) i) := by
      intro i _
      dsimp only [encode]
      split_ifs
      · exact fits_zero w
      · exact hv
      · exact fits_zero w
    obtain ⟨hrun, hpr⟩ := simExecWithin lookupCode Reg.regOut (encode 0 (.member key))
      (decode (.member key)) false harg m he
    have hpack : packMem subroutineCode.input 0 (T.wordSize keys) w y = m := by
      funext c
      have hc : c.val < T.wordSize keys :=
        lt_of_lt_of_le c.isLt (by rw [persCount_subroutineCode, Nat.add_zero])
      have hst : d.mem c.val = T.wordAt keys c.val := by
        simpa only [Nat.zero_add] using hstored c.val hc
      simp only [packMem, hc, ↓reduceDIte, Nat.zero_add, hmem, hst]
      rfl
    have hdec : (decode (.member key) y.regs).getD false = decide (key ∈ keySet keys) := by
      dsimp only [decode]
      rw [hout]
      by_cases hk : key ∈ keySet keys <;> simp [hk]
    rw [hpack, hdec] at hrun
    exact ⟨hrun, hpr.trans (by rw [persCount_subroutineCode, mul_zero, add_zero])⟩

private noncomputable def staticImplRaw {w₀ w : ℕ} {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (T.wordSize keys))
    (hT : T.SecondaryInjective keys) :
    Cslib.DataStructure.CellProbe.StateTransitionImpl
      (staticMemberSpec w) (staticSchemeRaw T keys w) (keySet keys) :=
  Cslib.DataStructure.CellProbe.StateTransitionImpl.ofFn
    (rep := fun s m => s = keySet keys ∧ m = (staticSchemeRaw T keys w).init)
    (charge := fun _ _ => lookupTime)
    (init_rep := ⟨rfl, rfl⟩)
    (step_exec := fun s m q ⟨hs, hm⟩ hv => by
      subst hs hm
      obtain ⟨hrun, hpr⟩ := staticSchemeRaw_step hw₀ hw hfit hT q hv
      refine ⟨by rw [hrun], ⟨rfl, by rw [hrun]⟩, by simpa using hpr⟩)

/-- **Concrete `w`-bit static cell-probe FKS dictionary scheme**: stores `T` for `keys` in exactly
`T.wordSize keys` cells of width `w`, answering membership queries via `CellProbe.OfWordRAM`
simulation of the fixed Word-RAM `lookupCode`. -/
noncomputable def staticScheme {w₀ : ℕ} (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (w : ℕ) :
    Scheme Query (fun _ => Bool) (T.wordSize keys) w :=
  (staticSchemeRaw T keys w).padCells (by rw [persCount_subroutineCode, Nat.add_zero])

/-- Initial memory of `staticScheme` coincides with `tableMem`. -/
theorem staticScheme_init {w₀ : ℕ} (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (w : ℕ) :
    (staticScheme T keys w).init = tableMem T keys w := by
  funext c
  simp [staticScheme, Scheme.padCells, padMem, staticSchemeRaw, tableMem]

/-- Certified `CellProbe.StateTransitionImpl` for `staticScheme T keys w` at `s₀ = keySet keys`,
with `T.wordSize keys` cells of width `w`, `potential = 0`, and worst-case `lookupTime = 41` cell
probes per query. -/
noncomputable def staticImpl {w₀ w : ℕ} {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (T.wordSize keys))
    (hT : T.SecondaryInjective keys) :
    Cslib.DataStructure.CellProbe.StateTransitionImpl
      (staticMemberSpec w) (staticScheme T keys w) (keySet keys) :=
  (staticImplRaw hw₀ hw hfit hT).padCells (by rw [persCount_subroutineCode, Nat.add_zero])

/-- Single-query correctness, memory preservation, and worst-case `41`-probe bound for
`staticScheme`. -/
theorem staticScheme_step {w₀ w : ℕ} {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (T.wordSize keys))
    (hT : T.SecondaryInjective keys) {key : ℕ} (hkey : Fits w key) :
    ((staticScheme T keys w).step (.member key)).run (tableMem T keys w) =
        (decide (key ∈ keySet keys), tableMem T keys w) ∧
      ((staticScheme T keys w).step (.member key)).probes (tableMem T keys w) ≤ lookupTime := by
  rw [← staticScheme_init]
  have hraw := staticSchemeRaw_step hw₀ hw hfit hT (.member key) hkey
  refine ⟨?_, ?_⟩
  · simp only [staticScheme, Scheme.padCells, ProbeTree.run_padCells]
    rw [hraw.1]
  · simp only [staticScheme, Scheme.padCells, ProbeTree.probes_padCells]
    exact hraw.2

/-- **Unconditional `w`-bit static cell-probe FKS dictionary (`O(n)` cells, `O(1)` worst-case
probes)**: for any `w₀ > 0`, `2 * w₀ ≤ w`, and any key list `keys : List (Fin (2 ^ w₀))` with
`Fits w (spaceBound keys.length)`, there exists a deterministic `w`-bit cell-probe scheme and
`CellProbe.StateTransitionImpl` for `staticMemberSpec w` at `s₀ = keySet keys` using
`28 * keys.length + 6` cells of width `w`, zero potential, and at most `41` worst-case cell probes
per membership query. -/
theorem exists_static_cellProbe {w₀ w : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (keys : List (Fin (2 ^ w₀))) (hfit : Fits w (spaceBound keys.length)) :
    ∃ P : Scheme Query (fun _ => Bool) (spaceBound keys.length) w,
      ∃ C : Cslib.DataStructure.CellProbe.StateTransitionImpl (staticMemberSpec w) P (keySet keys),
        C.initPotential = 0 ∧
        (∀ m, C.potential m = 0) ∧
        (∀ s q, C.charge s q = lookupTime) ∧
        ∀ (ops : List Query), (staticMemberSpec w).ValidHistory (keySet keys) ops →
          (P.runSeq ops).1 = ((staticMemberSpec w).run (keySet keys) ops).2 ∧
          P.seqProbes ops ≤ ops.length * lookupTime := by
  obtain ⟨T, hvalid, _, hsz⟩ := exists_valid_table hw₀ keys
  let C₀ := (staticImpl hw₀ hw (hfit.of_le hsz) hvalid.secondaryInjective).padCells hsz
  refine ⟨(staticScheme T keys w).padCells hsz, C₀, rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro ops hv
  obtain ⟨htr, _, hpr⟩ := C₀.runSeq_ofFn ops hv
  refine ⟨htr, ?_⟩
  have htot : ∀ (st : Finset ℕ) (os : List Query),
      (staticMemberSpec w).totalCost (fun _ _ => lookupTime) st os = os.length * lookupTime := by
    intro st os
    induction os generalizing st with
    | nil => rfl
    | cons o os ih =>
      simp only [StateTransitionSpec.totalCost_cons, ih, List.length_cons, Nat.add_mul, one_mul]
      omega
  have hpr' : ((staticScheme T keys w).padCells hsz).seqProbes ops ≤
      0 + (staticMemberSpec w).totalCost (fun _ _ => lookupTime) (keySet keys) ops :=
    Nat.le_of_add_right_le hpr
  rw [Nat.zero_add, htot] at hpr'
  exact hpr'

/-- Lifting the deterministic `WordRAM.StateTransitionImpl` (`implStandard`) through
`WordRAM.StateTransitionImpl.toCellProbe` incurs `0` additive cell overhead and `0` additive probe
overhead (`charge = lookupTime = 41`). -/
theorem impl_toCellProbe_charge {w₀ w base space : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hspace : 6 ≤ space) (hfit_end : Fits w (base + space))
    {d₀ : Data rLookup} (hd₀ : d₀.Bounded w)
    (hfr : d₀.regs subroutineCode.toStandard.frontierReg = base)
    (hpar : ∀ j, d₀.regs (subroutineCode.toStandard.initParams j) = ![w₀, space] j) :
    let bundle := (implStandard hw₀ hw hspace hfit_end).toCellProbe hd₀ hfr hpar
    ∀ s q, bundle.2.val.charge s q = lookupTime := by
  intro bundle s q
  have hpers : persistentRegCount subroutineCode.toStandard = 0 :=
    persistentRegCount_eq_zero_of_all_input fun _ => rfl
  have hchg : (implStandard hw₀ hw hspace hfit_end).charge s q = lookupTime := rfl
  simpa only [bundle, hpers, hchg, mul_zero, add_zero] using bundle.2.property.2 s q

end Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
