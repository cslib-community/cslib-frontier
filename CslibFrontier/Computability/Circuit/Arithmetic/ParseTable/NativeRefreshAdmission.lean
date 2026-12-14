/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshHeader
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PayloadWidthCheck
public import CslibFrontier.Computability.WordRAM.PackedFieldStream
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Tactic.FinIndex

/-!
# The fixed native admission check of a refresh port

Compare the physical incident headers, pack the actual anchor into selector
words, and verify the full announced arc-width vector on those words. The
selector buffer is retained for extracting the admitted base-table entries.

## Main definitions

* `Layout.Valid` separates the selector buffer from the incident headers and width table.
* `code` runs the comparisons, packs the anchor and scans each declared width column.

## Main results

* `exec` relates the verdict to `readPortSelectors` and bounds the running time by `ticks`.
-/

public section

namespace Cslib.RotationMap.NativeRefreshAdmission

open Cslib.WordRAM Cslib.Circuits.Frontier.SixPartyLayout

/-- Addresses of the literal field headers, public width table and private selector buffer. -/
structure Layout (E : Type*) where
  /-- One raw header address per incident arc. -/
  header : E → ℕ
  /-- The fixed public row-major base-width table. -/
  table : ℕ
  /-- The start of the private numeric selector buffer. -/
  numbers : ℕ

/-- The literal header and table addresses fit before the output selector buffer. -/
structure Layout.Valid {E : Type*} (L : Layout E) (columns w N u s : ℕ) : Prop where
  /-- Each raw incident header lies in read-only memory. -/
  header_before : ∀ e, L.header e + u * s ≤ L.numbers
  /-- The width table for all public coordinates is also read-only. -/
  table_before : L.table + columns * N ≤ L.numbers
  /-- The whole selector output buffer fits the word addresses. -/
  endpoint : Fits w (L.numbers + u)
  /-- A packed selector fits one word. -/
  selector_fits : s ≤ w
  /-- The bit-packing routine can use its constant two. -/
  two_fits : Fits w 2

/-- Register count of the incident-header checks. -/
abbrev headerRegs (probes : ℕ) := probes * 8 + 1

/-- Register count of the numeric all-arc width checks. -/
abbrev widthRegs (columns : ℕ) := columns * 13 + 1

/-- The register count is fixed by the port's incident and global public arc counts. -/
abbrev registers (probes columns : ℕ) := headerRegs probes + (14 + widthRegs columns)

private abbrev headerBank {probes columns : ℕ} : Fin (headerRegs probes) →
    Fin (registers probes columns) := Fin.castAdd (14 + widthRegs columns)

private abbrev numberBank {probes columns : ℕ} (i : Fin 14) : Fin (registers probes columns) :=
  Fin.natAdd (headerRegs probes) (Fin.castAdd (widthRegs columns) i)

private abbrev widthBank {probes columns : ℕ} (i : Fin (widthRegs columns)) :
    Fin (registers probes columns) := Fin.natAdd (headerRegs probes) (Fin.natAdd 14 i)

/-- The final admission bit. -/
abbrev verdict (probes columns : ℕ) : Fin (registers probes columns) :=
  Fin.natAdd (headerRegs probes) (Fin.natAdd 14 (ReadOnlyTests.verdict columns 13))

private def joint (probes columns : ℕ) : Code .exact (registers probes columns) :=
  .op (.exactBin .mul (verdict probes columns) (verdict probes columns)
    (headerBank (ReadOnlyTests.verdict probes 8)))

/-- This code depends only on the fixed port arities, and every row can supply its own widths. -/
def code (probes columns : ℕ) : Code .exact (registers probes columns) :=
  .seq (((NativeRefreshHeader.code probes).rename headerBank).seq
    (PackedFieldStream.code.rename numberBank)) <|
  .seq ((NativeWidth.columnsCode columns).rename widthBank) (joint probes columns)

/-- Include every incident comparison, the native packer and every announced arc check. -/
@[expose] def ticks (probes columns u s : ℕ) : ℕ :=
  ((10 * (u * s) + 3) * probes + 1) + (u * (11 * s + 16) + 2) +
    ((10 * u + 6) * columns + 1) + 1

variable {V D : Type*} (G : RotationMap V D) (v : V) (i₀ : D) {probes columns : ℕ}
  (ports : Fin probes → G.PortArcs v) (arcs : Fin columns → V × D) (L : Layout (G.PortArcs v))

/-- Supply the three scratch-separated register banks on the same physical memory. -/
@[expose] def initial (N u s : ℕ) (payload : V × D → ℕ) (mem : ℕ → ℕ) :
    Data (registers probes columns) :=
  ⟨fun i => Fin.addCases (NativeRefreshHeader.initial G v i₀ ports L.header (u * s) mem).regs
    (Fin.addCases
      (PackedFieldStream.initial (L.header ⟨(v, i₀), Or.inl rfl⟩) L.numbers u s mem).regs
      (NativeWidth.columnsInitial L.numbers u L.table N (payload ∘ arcs) mem).regs) i, mem⟩

/-- The header comparison leaves the packing registers alone. Both operations together
preserve the width registers and prepare the numeric stream for the width test. -/
private theorem compare_pack {w N u s : ℕ} (cover : Function.Surjective ports)
    (payload : V × D → ℕ)
    (fields : (e : G.PortArcs v) → SelectorField u s (payload e.val)) (mem : ℕ → ℕ)
    (valid : L.Valid columns w N u s)
    (hRead : ∀ (e : G.PortArcs v) (i : Fin u) (j : Fin s),
      mem (L.header e + i.val * s + j.val) = ((fields e).header i j).toNat) :
    let bit := headerBank (columns := columns) (ReadOnlyTests.verdict probes 8)
    ∃ t, ExecWithin w (((NativeRefreshHeader.code probes).rename headerBank).seq
        (PackedFieldStream.code.rename numberBank)) (initial G v i₀ ports arcs L N u s payload mem)
        t ((10 * (u * s) + 3) * probes + 1 + (u * (11 * s + 16) + 2)) ∧
      (∀ a, a < L.numbers ∨ L.numbers + u ≤ a → t.mem a = mem a) ∧
      (∀ i : Fin u, t.mem (L.numbers + i.val) =
        (BitString.equivFin s (anchorHeader G v i₀ payload fields i)).val) ∧
      t.comap widthBank = NativeWidth.columnsInitial L.numbers u L.table N (payload ∘ arcs) t.mem ∧
      t.regs bit ≤ 1 ∧ (t.regs bit = 1 ↔
        ∀ e, (fields e).header = anchorHeader G v i₀ payload fields) := by
  let x := initial G v i₀ ports arcs L N u s payload mem
  let anchor : G.PortArcs v := ⟨(v, i₀), Or.inl rfl⟩
  have hh := Fin.castAdd_injective (headerRegs probes) (14 + widthRegs columns)
  have hn : (numberBank (probes := probes) (columns := columns)).Injective :=
    (Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _)
  have headerView : x.comap (headerBank (probes := probes) (columns := columns)) =
      NativeRefreshHeader.initial G v i₀ ports L.header (u * s) mem := by
    refine Data.ext (funext fun i => ?_) rfl
    simp only [x, Data.comap_regs, initial, Fin.addCases_left]
  have headerFit (e : G.PortArcs v) : Fits w (L.header e + u * s) :=
    valid.endpoint.of_le ((valid.header_before e).trans (Nat.le_add_right ..))
  have hOne : Fits w 1 := valid.two_fits.of_le (by decide)
  have headerBits (e : G.PortArcs v) (i : Fin u) (j : Fin s) :
      mem (L.header e + (finProdFinEquiv (i, j)).val) = ((fields e).header i j).toNat := by
    have offset : (finProdFinEquiv (i, j)).val = i.val * s + j.val := by
      change j.val + s * i.val = _
      ac_rfl
    rw [offset, ← Nat.add_assoc]
    exact hRead e i j
  obtain ⟨hstate, hHeader, hmH, hbH, hvH⟩ := NativeRefreshHeader.exec G v i₀ ports
    L.header cover payload fields mem headerFit hOne headerBits
  let z := hstate.extend headerBank x
  have hH := ExecWithin.rename hh (headerView.symm ▸ hHeader)
  have numbersView : z.comap numberBank =
      PackedFieldStream.initial (L.header anchor) L.numbers u s mem := by
    refine Data.ext (funext fun i => ?_) hmH
    rw [Data.comap_regs, Data.extend_regs_of_forall_ne hstate x _
      (fun j => by fin_index [headerBank, numberBank])]
    simp only [x, initial, numberBank, Fin.addCases_right, Fin.addCases_left]
    rfl
  obtain ⟨pstate, hNumber, hNumeric, hmP⟩ := PackedFieldStream.exec
    (L.header anchor) L.numbers (fields anchor).header mem valid.two_fits valid.selector_fits
      (valid.header_before _) valid.endpoint (hRead anchor)
  let t := pstate.extend numberBank z
  have hP := ExecWithin.rename hn (numbersView.symm ▸ hNumber)
  have widthsView : t.comap widthBank =
      NativeWidth.columnsInitial L.numbers u L.table N (payload ∘ arcs) t.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs, Data.extend_regs_of_forall_ne pstate z _
      (fun j => by fin_index [numberBank, widthBank]),
      Data.extend_regs_of_forall_ne hstate x _ (fun j => by fin_index [headerBank, widthBank])]
    simp only [x, initial, widthBank, Fin.addCases_right]
    rfl
  let headBit := ReadOnlyTests.verdict probes 8
  have bit : t.regs (headerBank headBit) = hstate.regs headBit :=
    (Data.extend_regs_of_forall_ne pstate z _
      (fun i => by fin_index [numberBank, headerBank])).trans
      (Data.extend_regs_of_eq hh hstate x _ _ rfl)
  exact ⟨t, hH.seq hP, hmP, hNumeric, widthsView, bit.symm ▸ hbH, bit.symm ▸ hvH⟩

variable [Fintype V] [DecidableEq V] [Fintype D]

/-- The verdict is one exactly when the refresh selectors decode with the declared widths.
Probes and table columns may repeat arcs, provided both enumerations cover their domains.
Only the anchor's selected row sums must fit. The packed words remain in the selector buffer
even on rejection. -/
theorem exec {w N u s : ℕ} (cover : Function.Surjective ports)
    (allArcs : Function.Surjective arcs) (width : Fin N → V × D → ℕ) (payload : V × D → ℕ)
    (fields : (e : G.PortArcs v) → SelectorField u s (payload e.val)) (mem : ℕ → ℕ)
    (valid : L.Valid columns w N u s)
    (hBudget : ∀ e, Fits w (∑ i : Fin u,
      let j := (BitString.equivFin s (anchorHeader G v i₀ payload fields i)).val
      if h : j < N then width ⟨j, h⟩ e else 0))
    (hTable : ∀ (k : Fin N) (j : Fin columns),
      mem (L.table + columns * k.val + j.val) = width k (arcs j))
    (hRead : ∀ (e : G.PortArcs v) (i : Fin u) (j : Fin s),
      mem (L.header e + i.val * s + j.val) = ((fields e).header i j).toNat) :
    ∃ y, ExecWithin w (code probes columns) (initial G v i₀ ports arcs L N u s payload mem) y
        (ticks probes columns u s) ∧
      (∀ a, a < L.numbers ∨ L.numbers + u ≤ a → y.mem a = mem a) ∧
      (∀ i : Fin u, y.mem (L.numbers + i.val) =
        (BitString.equivFin s (anchorHeader G v i₀ payload fields i)).val) ∧
      y.regs (verdict probes columns) ≤ 1 ∧ (y.regs (verdict probes columns) = 1 ↔
        (G.readPortSelectors i₀ width payload v fields).isSome) := by
  obtain ⟨t, run, hmP, hNumeric, widthsView, hbH, hvH⟩ :=
    compare_pack G v i₀ ports arcs L cover payload fields mem valid hRead
  have hOne : Fits w 1 := valid.two_fits.of_le (by decide)
  have hw : (widthBank (probes := probes) (columns := columns)).Injective :=
    (Fin.natAdd_injective _ _).comp (Fin.natAdd_injective _ _)
  have readTable (k : Fin N) (j : Fin columns) :
      t.mem (L.table + columns * k.val + j.val) = width k (arcs j) := by
    have row : columns * k.val + columns ≤ columns * N := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left columns k.isLt
    have hOld := valid.table_before
    have hCol := j.isLt
    exact (hmP _ (Or.inl (by omega))).trans (hTable k j)
  obtain ⟨j₀, _⟩ := allArcs (v, i₀)
  have tableFit := valid.endpoint.of_le (valid.table_before.trans (Nat.le_add_right ..))
  have budget (e : V × D) :
      Fits w (StridedColumn.widthSum (fun i => width i e) t.mem L.numbers u) := by
    unfold StridedColumn.widthSum
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hNumeric] using hBudget e
  obtain ⟨wstate, hWidth, hmW, hbW, hvW⟩ := NativeWidth.exec_anchor_columns width
    arcs allArcs L.table L.numbers payload t.mem (anchorHeader G v i₀ payload fields)
    (Nat.zero_lt_of_lt j₀.isLt)
    tableFit valid.endpoint budget hOne readTable hNumeric
  let after := wstate.extend widthBank t
  have hW := ExecWithin.rename hw (widthsView.symm ▸ hWidth)
  have hWidthBit : after.regs (verdict probes columns) =
      wstate.regs (ReadOnlyTests.verdict columns 13) :=
    Data.extend_regs_of_eq hw wstate t _ _ rfl
  let headBit := ReadOnlyTests.verdict probes 8
  have hHeaderBit : after.regs (headerBank headBit) = t.regs (headerBank headBit) :=
    Data.extend_regs_of_forall_ne wstate t _ (fun i => by fin_index [widthBank, headerBank])
  let product := wstate.regs (ReadOnlyTests.verdict columns 13) * t.regs (headerBank headBit)
  let y := after.set (verdict probes columns) product
  have hb : product ≤ 1 := Nat.mul_le_mul hbW hbH
  have hJoin : ExecWithin w (joint probes columns) after y 1 := by
    apply ExecWithin.op
    rw [Op.eval_exactBin, hWidthBit, hHeaderBit]
    exact Data.put_of_fits (hOne.of_le hb)
  have hm : y.mem = t.mem := hmW
  have hv : y.regs (verdict probes columns) = product := by
    dsimp only [y]
    rw [Data.set_regs, Function.update_self]
  refine ⟨y, (run.seq (hW.seq hJoin)).mono (by unfold ticks; omega),
    fun a ha => (congrFun hm a).trans (hmP a ha), fun i => (congrFun hm _).trans (hNumeric i),
    hv.symm ▸ hb, ?_⟩
  rw [hv, readPortSelectors_iff, ← hvH, ← hvW]
  exact ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_left h, Nat.eq_one_of_mul_eq_one_right h⟩,
    fun ⟨h, g⟩ => by simp only [product, headBit, h, g, one_mul]⟩

end Cslib.RotationMap.NativeRefreshAdmission
