/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Program
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.Input
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.Exec
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.Groups
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Query routing, saved group arrays, tile arguments and reconstruction for queried products

Executes the coordinate router in the low register bank, copies the resulting prefix offsets,
grouped query codes and original-index permutation into protected buffers, sets up per-tile kernel
arguments, and reconstructs answers in original request order.

## Main definitions

* `QueriedProduct.SavedGroups`: protected routing arrays agreeing with an executed router state.
* `QueriedProduct.snapshotTime`, `QueriedProduct.routingFromSnapshotTime`,
  `QueriedProduct.routingTimeBound`: charged routing allowances.

## Main results

* `QueriedProduct.exec_tileArguments`: per-tile kernel ABI construction from saved offsets.
* `QueriedProduct.exec_wanted`, `QueriedProduct.exec_saveGroups`,
  `QueriedProduct.SavedGroups.decode_span`: router execution, protected copy and span decoding.
* `QueriedProduct.exec_prepareSnapshot`, `QueriedProduct.exec_routingFromSnapshot`,
  `QueriedProduct.exec_prepareRouting`: end-to-end routing preparation.
* `QueriedProduct.exec_reconstruct`: answer reconstruction in original request order.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Computing each tile's kernel arguments -/

section

attribute [local wram_arith] memoryEnd stampBase scratchBase outputBase groupedBase originalBase
  codeBase BandPreparation.memoryEnd

/-- Actual tile-index arithmetic and kernel-argument setup cost twenty-one instructions.
Only the two real offset words are read. Every unsigned arithmetic fit follows from the
original allocation bound and the computed span bounds. -/
public theorem exec_tileArguments {w L m N Q t a b : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x) (hx : x.regs Reg.index = t) (ht : t < numBands L m N ^ 2)
    (ha : x.mem (offsetBase L m N Q + t) = a)
    (hb : x.mem (offsetBase L m N Q + t + 1) = b) (hab : a ≤ b) (hbQ : b ≤ Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w tileArguments x y 21 ∧ Parameters L m N Q y ∧ y.mem = x.mem ∧
      y.regs Reg.index = t ∧ y.regs Reg.epoch = x.regs Reg.epoch ∧
      (y.comap bank).regs PrunedQuery.inputDepth = L ∧
      (y.comap bank).regs PrunedQuery.arrayA =
        BandPreparation.catalogueBase L m N + t / numBands L m N * 10 ^ L ∧
      (y.comap bank).regs PrunedQuery.arrayB =
        BandPreparation.catalogueBase L m N +
          (numBands L m N + t % numBands L m N) * 10 ^ L ∧
      (y.comap bank).regs PrunedQuery.queries = codeBase L m N Q + a ∧
      (y.comap bank).regs PrunedQuery.queryCount = b - a ∧
      (y.comap bank).regs PrunedQuery.output = groupedBase L m N Q + a ∧
      (y.comap bank).regs PrunedQuery.scratch = scratchBase L m N Q ∧
      (y.comap bank).regs PrunedQuery.epoch = x.regs Reg.epoch := by
  let B := numBands L m N
  let H := 10 ^ L
  let C := BandPreparation.catalogueBase L m N
  have hB : 0 < B := by dsimp [B] at *; nlinarith only [ht, Nat.zero_le t]
  have hH : 1 ≤ H := Nat.one_le_pow L _ (by decide)
  have hr : t / B < B := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [B, pow_two] using ht)
  have hc : t % B < B := Nat.mod_lt t hB
  have hcH : (t % B + B) * H ≤ 2 * B * H := Nat.mul_le_mul_right H (by omega)
  have horder : C + 2 * B * H ≤ memoryEnd L m N Q := by
    wram_omega [(producers_le_snapshot L m N Q).1, (transfer_bounds L m N Q).2.1]
  have hcodes : codeBase L m N Q + Q ≤ memoryEnd L m N Q := by wram_omega [Nat.zero_le (10 ^ L)]
  have hgroups : groupedBase L m N Q + Q ≤ memoryEnd L m N Q := by wram_omega [Nat.zero_le (10 ^ L)]
  have htiles : offsetBase L m N Q + B ^ 2 + 1 ≤ memoryEnd L m N Q := by wram_omega
  have hmem : Fits w (memoryEnd L m N Q) := allocated_fits hfit (Nat.le_add_right _ _)
  dsimp only [B, H, C] at hB hH hr hc hcH horder htiles
  wram_exec * [tileArguments, ha, hb]
  refine ⟨by regs_frame, rfl, ?_⟩
  simp only [Data.comap_regs]
  wram_simp [hx]
  exact ⟨by ring, by ring⟩

end

/-! ### Restoring original scalar headers -/

/-- Actual native layout calculation, preserving all original memory. -/
public theorem exec_layout {w L m N Q : ℕ} (x : Data 160)
    (hp : BandPreparation.BandParameters L m N (x.comap bank)) (hQ : x.mem 4 = Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w layout x y 50 ∧ Parameters L m N Q y ∧ y.mem = x.mem := by
  have hl := caller_fits hfit
  have h2 : 2 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  have h7 : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  have hsmall (v : ℕ) (hv : v ≤ 16 * (L + N + Q + memoryEnd L m N Q + 16)) :
      Fits w v := hl.of_le hv
  have reg {r v} (h : (x.comap bank).regs r = v) : x.regs (bank r) = v := h
  wram_exec (disch := refine hsmall _ ?_; simp only [memoryEnd, stampBase, scratchBase,
    outputBase, groupedBase, originalBase, codeBase, offsetBase, snapshotBase, inputEnd,
    BandPreparation.memoryEnd, Wanted.memoryLimit_eq]; ring_nf; omega)
    [layout, hQ, reg hp.fixed.levels, reg hp.fixed.inner, reg hp.fixed.rows, reg hp.columns,
      reg hp.masks, reg hp.cells, reg hp.leaves, reg hp.bands, reg hp.catalogue]
  refine ⟨?_, rfl⟩
  constructor <;> solve
    | wram_simp
    | (wram_simp; ring)
    | (wram_simp
       simp only [inputEnd, queryInputBase, snapshotBase, offsetBase, codeBase,
         originalBase, groupedBase, outputBase, scratchBase, stampBase, memoryEnd,
         BandPreparation.memoryEnd, Wanted.memoryLimit_eq, pow_two]
       ring)

/-! ### Routing in the product caller's register bank -/

/-- The existing actual router runs in the low bank and preserves every caller scalar.
Its stable permutation retains separate occurrences of duplicate requests. -/
public theorem exec_wanted {w L m N : ℕ} (hm : m ≤ L) (qs : List (Fin N × Fin N))
    (x : Data 160) (hp : Parameters L m N qs.length x)
    (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N)
    (hQ : x.mem 4 = qs.length)
    (hinput : ∀ i < qs.length,
      x.mem (5 + 2 * i) = (Wanted.inputPairs qs i).1 ∧
        x.mem (5 + 2 * i + 1) = (Wanted.inputPairs qs i).2)
    (hfit : Fits w (wordBudget L m N qs.length)) :
    ∃ y, ExecWithin w (Wanted.program.rename bank) x y (Wanted.timeBound L m N qs.length) ∧
      Parameters L m N qs.length y ∧ Wanted.Parameters L m N qs.length (y.comap bank) ∧
      (∀ i : Fin qs.length,
        y.mem (Wanted.codeAddress L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
            (PrunedQuery.queryIndex
              (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val ∧
          y.mem (Wanted.originalAddress L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
              i.val) ∧
      (∀ t ≤ numBands L m N ^ 2,
        y.mem (Wanted.offsetAddress L m N qs.length + t) =
          Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < t) qs.length) ∧
      y.mem (Wanted.offsetAddress L m N qs.length + numBands L m N ^ 2) = qs.length ∧
      (∀ a, a < Wanted.inputLimit qs.length ∨ Wanted.memoryLimit L m N qs.length ≤ a →
        y.mem a = x.mem a) := by
  obtain ⟨y, he, ⟨zp, zv, zo, zlast, zframe⟩, outside⟩ :=
    ExecWithin.rename_post bank_injective (Wanted.exec_program hm (Wanted.inputPairs qs)
      (Wanted.inputPairs_lt qs) (x.comap bank) hL hmemory hN hQ hinput (producer_fits hfit).2)
  refine ⟨y, he, hp.reframe fun i hi => outside i fun j hj =>
      not_lt_of_ge hi (congrArg Fin.val hj ▸ j.isLt),
    zp, fun i => by simpa only [Data.comap_mem, Wanted.inputPairs_get] using zv i.val i.isLt,
    zo, zlast, zframe⟩

/-! ### Saving router outputs into protected arrays -/

section

attribute [local wram_arith] Wanted.memoryLimit Wanted.originalAddress Wanted.codeAddress
  Wanted.cursorAddressBase offsetBase snapshotBase memoryEnd stampBase scratchBase outputBase
  groupedBase originalBase codeBase

/-- Every low routing source precedes the protected destinations. -/
public theorem group_copy_bounds (L m N Q : ℕ) :
    Wanted.offsetAddress L m N Q + numBands L m N ^ 2 + 1 ≤ Wanted.memoryLimit L m N Q ∧
      Wanted.codeAddress L m N Q + Q ≤ Wanted.memoryLimit L m N Q ∧
      Wanted.originalAddress L m N Q + Q ≤ Wanted.memoryLimit L m N Q ∧
      Wanted.memoryLimit L m N Q ≤ offsetBase L m N Q ∧
      offsetBase L m N Q + numBands L m N ^ 2 + 1 ≤ memoryEnd L m N Q ∧
      codeBase L m N Q + Q ≤ memoryEnd L m N Q ∧
      originalBase L m N Q + Q ≤ memoryEnd L m N Q := by
  wram_omega [Nat.zero_le (10 ^ L)]

/-- Actual argument setup and native copying preserve the caller protocol and every other
register beyond the copy routine. This is an internal producer-consumer execution interface. -/
public theorem exec_saveOffsets {w L m N Q : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x)
    (hsrc : x.regs (bank Wanted.offsets) = Wanted.offsetAddress L m N Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w saveOffsets x y (7 * numBands L m N ^ 2 + 17) ∧ Parameters L m N Q y ∧
      y.mem = ArrayCopy.copyPrefix x.mem (Wanted.offsetAddress L m N Q)
        (offsetBase L m N Q) (numBands L m N ^ 2 + 1) ∧
      (∀ i, 7 ≤ i.val → i ≠ Reg.source → i ≠ Reg.destination → i ≠ Reg.length →
        y.regs i = x.regs i) := by
  have hb := group_copy_bounds L m N Q
  have hn : Fits w (numBands L m N ^ 2 + 1) := allocated_fits hfit (by omega)
  have hz :
      ExecWithin (B := .standard) w (.seq (.op (.copy Reg.source (bank Wanted.offsets))) (ram[
        Reg.destination ← Reg.offsets; Reg.length ← Reg.tiles + Reg.one ])) x
        (((x.set Reg.source (Wanted.offsetAddress L m N Q)).set Reg.destination
          (offsetBase L m N Q)).set Reg.length (numBands L m N ^ 2 + 1)) 3 := by
    wram_exec * [hn]
  obtain ⟨y, he, hy⟩ := exec_setupCopy x hp hfit hz (by omega) (by omega) (Or.inl (by omega))
  exact ⟨y, he.mono (by omega), hy⟩

/-- Actual argument setup and native copying preserve the caller protocol and every other
register beyond the copy routine. This is an internal producer-consumer execution interface. -/
public theorem exec_saveCodes {w L m N Q : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x)
    (hsrc : x.regs (bank Wanted.codes) = Wanted.codeAddress L m N Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w saveCodes x y (7 * Q + 10) ∧ Parameters L m N Q y ∧
      y.mem = ArrayCopy.copyPrefix x.mem (Wanted.codeAddress L m N Q)
        (codeBase L m N Q) (Q) ∧
      (∀ i, 7 ≤ i.val → i ≠ Reg.source → i ≠ Reg.destination → i ≠ Reg.length →
        y.regs i = x.regs i) := by
  have hb := group_copy_bounds L m N Q
  have horder : offsetBase L m N Q ≤ codeBase L m N Q := by wram_omega
  have hz : ExecWithin (B := .standard) w (.seq (.op (.copy Reg.source (bank Wanted.codes))) (ram[
      Reg.destination ← Reg.codes; Reg.length ← Reg.queryCount ])) x
      (((x.set Reg.source (Wanted.codeAddress L m N Q)).set Reg.destination
        (codeBase L m N Q)).set Reg.length Q) 3 := by
    wram_exec *
  exact exec_setupCopy x hp hfit hz (by omega) (by omega) (Or.inl (by omega))

/-- Actual argument setup and native copying preserve the caller protocol and every other
register beyond the copy routine. This is an internal producer-consumer execution interface. -/
public theorem exec_saveOriginals {w L m N Q : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x)
    (hsrc : x.regs (bank Wanted.originals) = Wanted.originalAddress L m N Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w saveOriginals x y (7 * Q + 10) ∧ Parameters L m N Q y ∧
      y.mem = ArrayCopy.copyPrefix x.mem (Wanted.originalAddress L m N Q)
        (originalBase L m N Q) (Q) ∧
      (∀ i, 7 ≤ i.val → i ≠ Reg.source → i ≠ Reg.destination → i ≠ Reg.length →
        y.regs i = x.regs i) := by
  have hb := group_copy_bounds L m N Q
  have horder : offsetBase L m N Q ≤ originalBase L m N Q := by wram_omega
  have hz :
      ExecWithin (B := .standard) w (.seq (.op (.copy Reg.source (bank Wanted.originals))) (ram[
        Reg.destination ← Reg.originals; Reg.length ← Reg.queryCount ])) x
        (((x.set Reg.source (Wanted.originalAddress L m N Q)).set Reg.destination
          (originalBase L m N Q)).set Reg.length Q) 3 := by
    wram_exec *
  exact exec_setupCopy x hp hfit hz (by omega) (by omega) (Or.inl (by omega))

/-- Save all three actual routing arrays before the second producer reuses low memory.
Every protected value is read from the router's executed memory, and the complete outside
frame includes the protected original input and all untouched low cells. -/
public theorem exec_saveGroups {w L m N Q : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x) (wp : Wanted.Parameters L m N Q (x.comap bank))
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w saveGroups x y (7 * numBands L m N ^ 2 + 14 * Q + 37) ∧
      Parameters L m N Q y ∧
      (∀ t ≤ numBands L m N ^ 2,
        y.mem (offsetBase L m N Q + t) = x.mem (Wanted.offsetAddress L m N Q + t)) ∧
      (∀ j < Q, y.mem (codeBase L m N Q + j) = x.mem (Wanted.codeAddress L m N Q + j)) ∧
      (∀ j < Q, y.mem (originalBase L m N Q + j) =
        x.mem (Wanted.originalAddress L m N Q + j)) ∧
      (∀ a, a < offsetBase L m N Q ∨ originalBase L m N Q + Q ≤ a → y.mem a = x.mem a) := by
  obtain ⟨a, ha, ap, am, af⟩ := exec_saveOffsets x hp wp.offsets hfit
  obtain ⟨b, hb, bp, bm, bf⟩ := exec_saveCodes a ap (by regs_frame) hfit
  obtain ⟨y, hy, yp, ym, _⟩ := exec_saveOriginals b bp (by regs_frame) hfit
  have hbounds := group_copy_bounds L m N Q
  have hoff : offsetBase L m N Q + (numBands L m N ^ 2 + 1) = codeBase L m N Q := rfl
  have hcode : codeBase L m N Q + Q = originalBase L m N Q := rfl
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by omega), yp, fun t ht => ?_, fun j hj => ?_,
    fun j hj => ?_, fun p hp => ?_⟩
  · rw [ym, ArrayCopy.copyPrefix_outside (by omega), bm, ArrayCopy.copyPrefix_outside (by omega),
      am, ArrayCopy.copyPrefix_read (by omega)]
  · rw [ym, ArrayCopy.copyPrefix_outside (by omega), bm, ArrayCopy.copyPrefix_read hj,
      am, ArrayCopy.copyPrefix_outside (by omega)]
  · rw [ym, ArrayCopy.copyPrefix_read hj, bm, ArrayCopy.copyPrefix_outside (by omega),
      am, ArrayCopy.copyPrefix_outside (by omega)]
  · rw [ym, ArrayCopy.copyPrefix_outside (by omega), bm, ArrayCopy.copyPrefix_outside (by omega),
      am, ArrayCopy.copyPrefix_outside (by omega)]

end

/-! ### Memory invariants for the saved routing arrays -/

/-- Values copied from the actual router state into protected caller-owned arrays. -/
public structure SavedGroups (L m N Q : ℕ) (old μ : ℕ → ℕ) : Prop where
  /-- All actual offsets, including the terminal offset. -/
  offsets : ∀ t ≤ numBands L m N ^ 2,
    μ (offsetBase L m N Q + t) = old (Wanted.offsetAddress L m N Q + t)
  /-- All actual grouped codes. -/
  codes : ∀ j < Q, μ (codeBase L m N Q + j) = old (Wanted.codeAddress L m N Q + j)
  /-- All actual original-position words. -/
  originals : ∀ j < Q,
    μ (originalBase L m N Q + j) = old (Wanted.originalAddress L m N Q + j)

/-- Preserving the protected readonly interval preserves the saved routing arrays. -/
public theorem SavedGroups.reframe {L m N Q : ℕ} {old μ ν : ℕ → ℕ}
    (h : SavedGroups L m N Q old μ)
    (hf : ∀ a, offsetBase L m N Q ≤ a → a < groupedBase L m N Q → ν a = μ a) :
    SavedGroups L m N Q old ν := by
  have hc : offsetBase L m N Q + numBands L m N ^ 2 + 1 = codeBase L m N Q := by
    unfold codeBase; omega
  have ho : codeBase L m N Q + Q = originalBase L m N Q := rfl
  have hg : originalBase L m N Q + Q = groupedBase L m N Q := rfl
  exact ⟨fun t ht => (hf _ (by omega) (by omega)).trans (h.offsets t ht),
    fun j hj => (hf _ (by omega) (by omega)).trans (h.codes j hj),
    fun j hj => (hf _ (by omega) (by omega)).trans (h.originals j hj)⟩

/-- Stable scatter covers every grouped cell, so every stored code is a valid query index.
The proof uses the existing permutation theorem rather than a supplied inverse table. -/
public theorem router_code_lt {L m N : ℕ} (hm : m ≤ L) (qs : List (Fin N × Fin N))
    (old : ℕ → ℕ)
    (hvalues : ∀ i : Fin qs.length,
      old (Wanted.codeAddress L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        (PrunedQuery.queryIndex
          (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val)
    (j : ℕ) (hj : j < qs.length) :
    old (Wanted.codeAddress L m N qs.length + j) < 10 ^ L := by
  obtain ⟨i, hi⟩ := (CountingSort.position_bijective
    (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length).surjective ⟨j, hj⟩
  have hp : CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i = j :=
    (congrArg Fin.val hi :)
  rw [← hp, hvalues i]
  exact (PrunedQuery.queryIndex _).isLt

/-- The actual protected offset words satisfy the kernel's monotone span and count bounds.
These inequalities follow from the executed prefix-count meanings, not input certificates. -/
public theorem SavedGroups.span_bounds {L m N Q : ℕ} {old μ : ℕ → ℕ}
    (h : SavedGroups L m N Q old μ) (key : ℕ → ℕ)
    (hoffsets : ∀ t ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N Q + t) = Nat.count (fun k => key k < t) Q)
    {t : ℕ} (ht : t < numBands L m N ^ 2) :
    μ (offsetBase L m N Q + t) ≤ μ (offsetBase L m N Q + t + 1) ∧
      μ (offsetBase L m N Q + t + 1) ≤ Q := by
  rw [show offsetBase L m N Q + t + 1 = offsetBase L m N Q + (t + 1) by omega,
    h.offsets t ht.le, h.offsets (t + 1) (by omega), hoffsets t ht.le,
    hoffsets (t + 1) (by omega)]
  exact ⟨Nat.count_mono_left (fun k _ hk => by omega), Nat.count_le _⟩

/-- The length of a saved tile span is the number of input positions with that tile's key. -/
public theorem SavedGroups.span_length {L m N Q : ℕ} {old μ : ℕ → ℕ}
    (h : SavedGroups L m N Q old μ) (key : ℕ → ℕ)
    (hoffsets : ∀ t ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N Q + t) = Nat.count (fun k => key k < t) Q)
    {t : ℕ} (ht : t < numBands L m N ^ 2) :
    μ (offsetBase L m N Q + t + 1) - μ (offsetBase L m N Q + t) =
      Nat.count (fun k => key k = t) Q := by
  rw [Nat.add_assoc, h.offsets _ ht, h.offsets _ ht.le, hoffsets _ ht, hoffsets _ ht.le,
    CountingSort.count_lt_succ, Nat.add_sub_cancel_left]

/-- Earlier-key positions precede a tile's saved lower offset. -/
public theorem SavedGroups.position_lt_span {L m N Q : ℕ} {old μ : ℕ → ℕ}
    (h : SavedGroups L m N Q old μ) (key : ℕ → ℕ)
    (hoffsets : ∀ t ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N Q + t) = Nat.count (fun k => key k < t) Q)
    {t i : ℕ} (ht : t ≤ numBands L m N ^ 2) (hi : i < Q) (hk : key i < t) :
    CountingSort.position key Q i < μ (offsetBase L m N Q + t) := by
  rw [h.offsets t ht, hoffsets t ht]
  exact (CountingSort.position_mem key hi).2.trans_le
    (Nat.count_mono_left fun k _ hkt => hkt.trans_le hk)

/-- Decode the protected words at a tile's actual saved offsets. The decoded queries have
exactly the original tile's finite request set, including when its span is empty, and every
request routed to the tile is decoded at its grouped position, in the tile's two bands. -/
public theorem SavedGroups.decode_span {L m N t : ℕ} (hm : m ≤ L)
    (qs : List (Fin N × Fin N)) {old μ : ℕ → ℕ} (h : SavedGroups L m N qs.length old μ)
    (hvalues : ∀ i : Fin qs.length,
      old (Wanted.codeAddress L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        (PrunedQuery.queryIndex
          (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val)
    (hoffsets : ∀ t ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N qs.length + t) =
        Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < t) qs.length)
    (ht : t < numBands L m N ^ 2) :
    let B := numBands L m N
    let T := (t / B, t % B)
    let a := μ (offsetBase L m N qs.length + t)
    let b := μ (offsetBase L m N qs.length + t + 1)
    T ∈ tiles L m N ∧ T.1 * B + T.2 = t ∧ (a ≤ b ∧ b ≤ qs.length) ∧
      ∃ queries : Fin (b - a) → OutStr L,
        (∀ i, μ (codeBase L m N qs.length + (a + i.val)) =
          (PrunedQuery.queryIndex (queries i)).val) ∧
        Finset.univ.image queries = wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2 ∧
        ∀ i : Fin qs.length, (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) i.val = t →
          ∃ k : Fin (b - a),
            a + k.val =
              CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i ∧
            queries k = outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2 ∧
            bandOf L m (qs.get i).1.val = t / B ∧ bandOf L m (qs.get i).2.val = t % B := by
  intro B T a b
  have hB : 0 < B := Nat.pos_of_ne_zero fun h₀ : numBands L m N = 0 => by simp [h₀] at ht
  have hT : T ∈ tiles L m N :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hB).mpr (by
      simpa only [B, pow_two] using ht)), Finset.mem_range.mpr (Nat.mod_lt t hB)⟩
  have hnum : T.1 * numBands L m N + T.2 = t := by
    simpa only [T, Nat.mul_comm] using Nat.div_add_mod t B
  have habQ : a ≤ b ∧ b ≤ qs.length :=
    h.span_bounds (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) hoffsets ht
  have hpos (i : Fin (b - a)) : a + i.val < qs.length := by
    have hi := i.isLt
    lia
  let queries (i : Fin (b - a)) := PrunedQuery.queryAt
    ⟨μ (codeBase L m N qs.length + (a + i.val)), by
      rw [h.codes _ (hpos i)]
      exact router_code_lt hm qs old hvalues _ (hpos i)⟩
  have hinput (i : Fin (b - a)) : μ (codeBase L m N qs.length + (a + i.val)) =
      (PrunedQuery.queryIndex (queries i)).val := by
    simp only [queries, PrunedQuery.queryIndex_queryAt]
  have ha : old (Wanted.offsetAddress L m N qs.length + t) = a := (h.offsets _ ht.le).symm
  have hb : old (Wanted.offsetAddress L m N qs.length + (t + 1)) = b := by
    simpa only [b, Nat.add_assoc] using (h.offsets (t + 1) ht).symm
  have hword (i : Fin (b - a)) : old (Wanted.codeAddress L m N qs.length + (a + i.val)) =
      (PrunedQuery.queryIndex (queries i)).val :=
    (h.codes _ (hpos i)).symm.trans (hinput i)
  have hinj : Function.Injective (fun v : OutStr L => (PrunedQuery.queryIndex v).val) :=
    fun u v he => by
      simpa only [PrunedQuery.queryAt_queryIndex] using congrArg PrunedQuery.queryAt (Fin.ext he)
  refine ⟨hT, hnum, habQ, queries, hinput, ?_, fun i hkey => ?_⟩
  · have hspan := Wanted.code_span_eq_wantedStrings hm qs old T hT hvalues hoffsets
    rw [hnum, ha, hb] at hspan
    apply Finset.image_injective hinj
    rw [Finset.image_image, ← hspan]
    ext word
    simp only [Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨a + i.val, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by have hi := i.isLt; lia⟩,
        hword i⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
      let i : Fin (b - a) := ⟨j - a, by lia⟩
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [← hword i, show a + i.val = j from Nat.add_sub_of_le hlo]
  · let p := CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i
    have hspan := (CountingSort.position_mem_iff _ i.isLt t).mpr hkey
    rw [← hoffsets t ht.le, ← hoffsets (t + 1) ht, ha, hb] at hspan
    let k : Fin (b - a) := ⟨p - a, by lia⟩
    have hak : a + k.val = p := Nat.add_sub_of_le hspan.1
    refine ⟨k, hak, hinj ((hword k).symm.trans ?_), (Wanted.tileKey_eq_iff hm _ _ T hT).mp ?_⟩
    · rw [hak, hvalues i]
    · simpa only [Function.comp_apply, Wanted.inputPairs_get, hnum] using hkey

/-! ### Native routing preparation from original coordinates -/

/-- Compute parameters and layout, then preserve the complete original input. -/
@[expose] public def prepareSnapshot : Code .standard 160 :=
  .seq parameters (.seq layout saveInput)

/-- Actual coordinate adaptation, routing and protected group copies after a snapshot. -/
@[expose] public def routingFromSnapshot : Code .standard 160 :=
  .seq prepareQueries (.seq (Wanted.program.rename bank) saveGroups)

/-- The sum of the actual preparation phases, before matrix adaptation and encoding. -/
@[expose] public def routingTimeBound (L m N Q : ℕ) : ℕ :=
  ((16 * L + 49) + ((6 * L + 16) * 2 ^ L + 16)) + 50 +
    (7 * inputEnd m N Q + 10) + (14 * Q + 10) + Wanted.timeBound L m N Q +
      (7 * numBands L m N ^ 2 + 14 * Q + 37)

/-- Charge parameter/layout calculation and the complete original snapshot copy. -/
@[expose] public def snapshotTime (L m N Q : ℕ) : ℕ :=
  ((16 * L + 49) + ((6 * L + 16) * 2 ^ L + 16)) + 50 + (7 * inputEnd m N Q + 10)

/-- Charge only coordinate adaptation, routing and protected group copies. -/
@[expose] public def routingFromSnapshotTime (L m N Q : ℕ) : ℕ :=
  (14 * Q + 10) + Wanted.timeBound L m N Q + (7 * numBands L m N ^ 2 + 14 * Q + 37)

/-- Execute the ordinary contiguous-input prefix; the snapshot may initially be dirty. -/
public theorem exec_prepareSnapshot {w L m N Q : ℕ} (hm : m ≤ L) (x : Data 160)
    (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N) (hQ : x.mem 4 = Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w prepareSnapshot x y (snapshotTime L m N Q) ∧ Parameters L m N Q y ∧
      (∀ j < inputEnd m N Q, y.mem (snapshotBase L m N Q + j) = x.mem j) ∧
      (∀ a, a < snapshotBase L m N Q ∨ snapshotBase L m N Q + inputEnd m N Q ≤ a →
        y.mem a = x.mem a) := by
  obtain ⟨p, hp, pp, pm, _⟩ := exec_parameters hm x hL hmemory hN hfit
  obtain ⟨l, hl, lp, lm⟩ := exec_layout p pp (by rw [pm]; exact hQ) hfit
  obtain ⟨y, hy, yp, ym⟩ := exec_saveInput l lp hfit
  refine ⟨y, (hp.seq (hl.seq hy)).mono (by unfold snapshotTime; omega), yp,
    fun j hj => by rw [ym, ArrayCopy.copyPrefix_read hj, Nat.zero_add, lm, pm],
    fun a ha => by rw [ym, ArrayCopy.copyPrefix_outside (by omega), lm, pm]⟩

/-- Continue actual routing from computed parameters and actual original snapshot words. -/
public theorem exec_routingFromSnapshot {w L m N : ℕ} (hm : m ≤ L) (qs : List (Fin N × Fin N))
    (x : Data 160) (xp : Parameters L m N qs.length x)
    (original : ℕ → ℕ)
    (hsnapshot : ∀ j < inputEnd m N qs.length,
      x.mem (snapshotBase L m N qs.length + j) = original j)
    (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N)
    (hQ : x.mem 4 = qs.length)
    (hqueries : ∀ i < qs.length,
      original (queryInputBase m N + 2 * i) = (Wanted.inputPairs qs i).1 ∧
        original (queryInputBase m N + 2 * i + 1) = (Wanted.inputPairs qs i).2)
    (hfit : Fits w (wordBudget L m N qs.length)) :
    ∃ (y : Data 160) (old : ℕ → ℕ),
      ExecWithin w routingFromSnapshot x y (routingFromSnapshotTime L m N qs.length) ∧
      Parameters L m N qs.length y ∧ SavedGroups L m N qs.length old y.mem ∧
      (∀ i : Fin qs.length,
        old (Wanted.codeAddress L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
            (PrunedQuery.queryIndex
              (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val ∧
          old (Wanted.originalAddress L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
              i.val) ∧
      (∀ t ≤ numBands L m N ^ 2,
        old (Wanted.offsetAddress L m N qs.length + t) =
          Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < t) qs.length) ∧
      (∀ j < inputEnd m N qs.length,
        y.mem (snapshotBase L m N qs.length + j) = original j) ∧
      (∀ a, a < 5 ∨ groupedBase L m N qs.length ≤ a → y.mem a = x.mem a) := by
  have hgeom : 5 ≤ inputEnd m N qs.length ∧
      5 + 2 * qs.length ≤ inputEnd m N qs.length ∧
      inputEnd m N qs.length ≤ snapshotBase L m N qs.length ∧
      snapshotBase L m N qs.length + inputEnd m N qs.length ≤ groupedBase L m N qs.length := by
    simp only [inputEnd, snapshotBase, groupedBase, originalBase, codeBase, offsetBase]
    omega
  obtain ⟨q, hq, qp, qm⟩ := exec_prepareQueries x xp hfit
  have qsnapshot (j : ℕ) (hj : j < inputEnd m N qs.length) :
      q.mem (snapshotBase L m N qs.length + j) = original j := by
    rw [qm, ArrayCopy.copyPrefix_outside (by omega)]
    exact hsnapshot j hj
  have qframe (a : ℕ) (ha : a < 5 ∨ groupedBase L m N qs.length ≤ a) : q.mem a = x.mem a := by
    rw [qm, ArrayCopy.copyPrefix_outside (by omega)]
  have qinput (i : ℕ) (hi : i < qs.length) :
      q.mem (5 + 2 * i) = (Wanted.inputPairs qs i).1 ∧
        q.mem (5 + 2 * i + 1) = (Wanted.inputPairs qs i).2 := by
    have hr := ArrayCopy.copyPrefix_read (mem := x.mem)
      (src := snapshotBase L m N qs.length + queryInputBase m N) (dst := 5)
      (k := 2 * qs.length) (j := 2 * i) (by omega)
    have hc := ArrayCopy.copyPrefix_read (mem := x.mem)
      (src := snapshotBase L m N qs.length + queryInputBase m N) (dst := 5)
      (k := 2 * qs.length) (j := 2 * i + 1) (by omega)
    have hrow := hsnapshot (queryInputBase m N + 2 * i) (query_address_lt hi (by decide : 0 < 2))
    have hcol := hsnapshot (queryInputBase m N + 2 * i + 1)
      (query_address_lt hi (by decide : 1 < 2))
    constructor
    · rw [qm, hr]
      simpa only [Nat.add_assoc] using hrow.trans (hqueries i hi).1
    · rw [qm, show 5 + 2 * i + 1 = 5 + (2 * i + 1) by omega, hc]
      simpa only [Nat.add_assoc] using hcol.trans (hqueries i hi).2
  obtain ⟨w, hw, wp, wparams, wv, wo, _, wf⟩ := exec_wanted hm qs q qp
    ((qframe 1 (Or.inl (by decide))).trans hL)
    ((qframe 2 (Or.inl (by decide))).trans hmemory)
    ((qframe 3 (Or.inl (by decide))).trans hN)
    ((qframe 4 (Or.inl (by decide))).trans hQ) qinput hfit
  obtain ⟨y, hy, yp, yo, yc, yi, yf⟩ := exec_saveGroups w wp wparams hfit
  have hlow : Wanted.memoryLimit L m N qs.length ≤ snapshotBase L m N qs.length :=
    (producers_le_snapshot L m N qs.length).2.1
  have hoff : snapshotBase L m N qs.length + inputEnd m N qs.length =
      offsetBase L m N qs.length := rfl
  have hg : originalBase L m N qs.length + qs.length = groupedBase L m N qs.length := rfl
  refine ⟨y, w.mem, (hq.seq (hw.seq hy)).mono (by unfold routingFromSnapshotTime; omega), yp,
    ⟨yo, yc, yi⟩, wv, wo, fun j hj => ?_, fun a ha => ?_⟩
  · rw [yf _ (Or.inl (by omega)), wf _ (Or.inr (by omega))]; exact qsnapshot j hj
  · rw [yf _ (by omega), wf _ (by unfold Wanted.inputLimit; omega)]; exact qframe a ha

/-- Real original coordinates suffice to establish all routing invariants and a protected
copy of the entire original input. Header zero and outside memory may be arbitrary. -/
public theorem exec_prepareRouting {w L m N : ℕ} (hm : m ≤ L) (qs : List (Fin N × Fin N))
    (x : Data 160) (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N)
    (hQ : x.mem 4 = qs.length)
    (hqueries : ∀ i < qs.length,
      x.mem (queryInputBase m N + 2 * i) = (Wanted.inputPairs qs i).1 ∧
        x.mem (queryInputBase m N + 2 * i + 1) = (Wanted.inputPairs qs i).2)
    (hfit : Fits w (wordBudget L m N qs.length)) :
    ∃ (y : Data 160) (old : ℕ → ℕ),
      ExecWithin w prepareRouting x y (routingTimeBound L m N qs.length) ∧
      Parameters L m N qs.length y ∧ SavedGroups L m N qs.length old y.mem ∧
      (∀ i : Fin qs.length,
        old (Wanted.codeAddress L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
            (PrunedQuery.queryIndex
              (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val ∧
          old (Wanted.originalAddress L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
              i.val) ∧
      (∀ t ≤ numBands L m N ^ 2,
        old (Wanted.offsetAddress L m N qs.length + t) =
          Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < t) qs.length) ∧
      (∀ j < inputEnd m N qs.length,
        y.mem (snapshotBase L m N qs.length + j) = x.mem j) ∧
      (∀ a, a < 5 ∨ groupedBase L m N qs.length ≤ a → y.mem a = x.mem a) := by
  have hgeom : 5 ≤ snapshotBase L m N qs.length ∧
      snapshotBase L m N qs.length + inputEnd m N qs.length ≤ groupedBase L m N qs.length := by
    simp only [snapshotBase, groupedBase, originalBase, codeBase, offsetBase, inputEnd]
    omega
  obtain ⟨s, hs, sp, ss, sf⟩ := exec_prepareSnapshot hm x hL hmemory hN hQ hfit
  obtain ⟨y, old, hy, yp, yg, yv, yo, ys, yf⟩ := exec_routingFromSnapshot hm qs s sp x.mem ss
    ((sf 1 (Or.inl (by omega))).trans hL) ((sf 2 (Or.inl (by omega))).trans hmemory)
    ((sf 3 (Or.inl (by omega))).trans hN) ((sf 4 (Or.inl (by omega))).trans hQ) hqueries hfit
  refine ⟨y, old, ?_, yp, yg, yv, yo, ys, fun a ha => (yf a ha).trans (sf a (by omega))⟩
  obtain ⟨p, A, B, hp, hr, hAB⟩ := ExecWithin.seq_iff.mp hs
  obtain ⟨l, C, E, hl, hs, hCE⟩ := ExecWithin.seq_iff.mp hr
  exact (hp.seq (hl.seq (hs.seq hy))).mono (by
    unfold snapshotTime routingFromSnapshotTime routingTimeBound at *
    omega)

/-! ### Reconstruction in original request order -/

/-- Actual reconstruction retains repeated input occurrences, input words and outside memory.
Only the designated original-order answer block is written. -/
public theorem exec_reconstruct {w L m N : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (old : ℕ → ℕ) (x : Data 160)
    (hp : Parameters L m N qs.length x) (hg : SavedGroups L m N qs.length old x.mem)
    (horiginals : ∀ i : Fin qs.length,
      old (Wanted.originalAddress L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) = i.val)
    (hanswers : ∀ i : Fin qs.length,
      x.mem (groupedBase L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2))
    (hfit : Fits w (wordBudget L m N qs.length)) :
    ∃ y, ExecWithin w reconstruct x y (9 * qs.length + 3) ∧
      Parameters L m N qs.length y ∧
      (∀ i : Fin qs.length, y.mem (outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < outputBase L m N qs.length ∨ scratchBase L m N qs.length ≤ a →
        y.mem a = x.mem a) := by
  let key := Wanted.tileKey L m N ∘ Wanted.inputPairs qs
  let pos := CountingSort.position key qs.length
  let P (k : ℕ) (z : Data 160) : Prop :=
    (∀ i : Fin qs.length, pos i.val < k →
      z.mem (outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
    (∀ a, a < outputBase L m N qs.length ∨ scratchBase L m N qs.length ≤ a → z.mem a = x.mem a)
  have hout : outputBase L m N qs.length + qs.length = scratchBase L m N qs.length := rfl
  have hgroup : groupedBase L m N qs.length + qs.length = outputBase L m N qs.length := rfl
  have horig : originalBase L m N qs.length + qs.length = groupedBase L m N qs.length := rfl
  have hfree : scratchBase L m N qs.length ≤ memoryEnd L m N qs.length := by
    unfold memoryEnd stampBase
    have h10 := Nat.zero_le (10 ^ L)
    omega
  wram_exec [reconstruct]
  wram_loop_count P limit qs.length cost 7 [hp.queryCount]
  · intro k hi v m' hk ⟨hzj, hza⟩
    obtain ⟨i, hip⟩ := (CountingSort.position_bijective key qs.length).surjective ⟨k, hi⟩
    have hpos := congrArg (fun j : Fin qs.length => j.val) hip
    change pos i.val = k at hpos
    have hreadIndex : m' (originalBase L m N qs.length + k) = i.val := by
      rw [hza _ (Or.inl (by omega)), hg.originals _ hi, ← hpos]
      exact horiginals i
    have hreadValue : m' (groupedBase L m N qs.length + k) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2) := by
      rw [hza _ (Or.inl (by omega)), ← hpos]
      exact hanswers i
    have fo : Fits w (originalBase L m N qs.length + k) := allocated_fits hfit (by omega)
    have fg : Fits w (groupedBase L m N qs.length + k) := allocated_fits hfit (by omega)
    have fy : Fits w (outputBase L m N qs.length + i.val) := allocated_fits hfit (by
      have h := i.isLt
      omega)
    have fn : Fits w (k + 1) := allocated_fits hfit (by omega)
    wram_exec * [reconstructStep, hp.originals, hp.grouped, hp.output, hp.one, hk,
      hreadIndex, hreadValue, fo, fg, fy, fn]
    refine ⟨by wram_simp [hk], fun j hj => ?_, fun a ha => ?_⟩
    · by_cases hij : j = i
      · subst hij
        wram_simp
      · have hne : j.val ≠ i.val := fun heq => hij (Fin.ext heq)
        wram_simp [hne]
        have hpne : pos j.val ≠ pos i.val := fun heq => hij
          (CountingSort.position_injective key qs.length heq)
        exact hzj j (by omega)
    · have hne : a ≠ outputBase L m N qs.length + i.val := by
        have h := i.isLt
        rcases ha with ha | ha <;> omega
      wram_simp [hne]
      exact hza a ha
  · rintro v m' - ⟨hyj, hya⟩
    exact ⟨by omega, by regs_frame, fun i => hyj i (CountingSort.position_lt key i.isLt), hya⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct
